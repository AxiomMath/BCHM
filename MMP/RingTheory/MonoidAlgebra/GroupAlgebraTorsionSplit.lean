module
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# Splitting off the torsion of a group algebra

Let `Γ` be an abelian group with finite torsion subgroup `Γₜ`, let `Γ_f = Γ ⧸ Γₜ` with quotient
map `g ↦ ḡ`, and for each character `κ : Γₜ → kˣ` let `κ̃ : Γ → kˣ` be a character extending `κ`.
The `k`-algebra map `π : k[Γ] → ∏_κ k[Γ_f]`, `χ^g ↦ (κ̃(g) χ^ḡ)_κ`, maps, for every subset
`S ⊆ Γ_f`, the span `⨁_{ḡ ∈ S} k χ^g` bijectively onto `∏_κ ⨁_{x ∈ S} k χ^x`.

Indeed, for `x ∈ Γ_f` and `g_x` a lift of `x`, the monomials `χ^{g_x + t}` (`t ∈ Γₜ`) form a basis
of the part of `k[Γ]` over `x`, which `π` maps to `∏_κ k χ^x` by the matrix
`(κ̃(g_x) κ(t))_{κ,t}`. Since `k` is algebraically closed of characteristic zero there are
`|Γₜ|` characters, and they are linearly independent, so this square matrix is invertible.

## Main results

* `bijOn_supported_preimage_mk_torsion`: the bijectivity of `π` on the parts supported over `S`.

## Implementation notes

* [Abramovich–Temkin] work over `ℂ` with `Γ` finitely generated. Here `k` is any algebraically
  closed field of characteristic zero, and only the finiteness of the torsion subgroup is assumed;
  for a finitely generated `Γ` it follows from `AddCommGroup.finite_of_fg_torsion`.
* Characters `Γₜ → kˣ` and `Γ → kˣ` are additive characters `AddChar Γₜ k` and `AddChar Γ k`;
  their values are automatically units. The extensions `κ̃` form a family `κ' : AddChar Γₜ k →
  AddChar Γ k` with `κ' κ t = κ t` for `t ∈ Γₜ`.
* `π` is any `k`-algebra map with the prescribed values on the monomials `χ^g = single g 1`; such
  a map exists and is unique, since the monomials span `k[Γ]`.
* The span `⨁_{ḡ ∈ S} k χ^g` is `AddMonoidAlgebra.supported k k (mk ⁻¹' S)`, and
  `∏_κ ⨁_{x ∈ S} k χ^x` is the set product `Set.univ.pi` of copies of
  `AddMonoidAlgebra.supported k k S`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open AddMonoidAlgebra

namespace MMP

private lemma exists_addChar_apply_ne {k T : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [AddCommGroup T] [Finite T] {t : T} (ht : t ≠ 0) : ∃ κ : AddChar T k, κ t ≠ 1 := by
  haveI : NeZero (Monoid.exponent (Multiplicative T)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  haveI : NeZero ((Monoid.exponent (Multiplicative T) : ℕ) : k) := ⟨by exact_mod_cast NeZero.ne _⟩
  haveI := IsSepClosed.hasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative T))
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative T) k
    (a := Multiplicative.ofAdd t) (by simpa using ht)
  refine ⟨AddChar.toMonoidHomEquiv.symm ((Units.coeHom k).comp φ), ?_⟩
  intro h
  apply hφ
  ext
  simpa using h

private lemma addChar_apply_ne_zero {k A : Type*} [Field k] [AddCommGroup A] (κ : AddChar A k)
    (a : A) : κ a ≠ 0 := by
  intro h0
  have := AddChar.map_add_eq_mul κ a (-a)
  rw [h0, zero_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
  exact one_ne_zero this

private lemma linearIndependent_addChar {k T : Type*} [Field k] [AddCommGroup T] :
    LinearIndependent k (fun κ : AddChar T k => (κ : T → k)) := by
  have h := linearIndependent_monoidHom (Multiplicative T) k
  exact h.comp (fun κ : AddChar T k => AddChar.toMonoidHomEquiv κ)
    (AddChar.toMonoidHomEquiv.injective)

private lemma linearIndependent_eval {k T : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [AddCommGroup T] [Finite T] :
    LinearIndependent k (fun t : T => (fun κ : AddChar T k => κ t)) := by
  let ev : T → (AddChar T k →* k) := fun t =>
    { toFun := fun κ => κ t
      map_one' := by simp
      map_mul' := by intros; simp [AddChar.mul_apply] }
  have hev : Function.Injective ev := by
    intro t t' h
    by_contra hne
    obtain ⟨κ, hκ⟩ := exists_addChar_apply_ne (k := k) (sub_ne_zero.2 hne)
    have h1 : κ t = κ t' := congrArg (fun f => f κ) h
    have h2 : κ t = κ (t - t') * κ t' := by
      rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    apply hκ
    have : κ (t - t') * κ t' = 1 * κ t' := by rw [← h2, h1, one_mul]
    exact mul_right_cancel₀ (addChar_apply_ne_zero κ t') this
  exact (linearIndependent_monoidHom (AddChar T k) k).comp ev hev

private lemma eq_zero_of_forall_sum_eq_zero {k T : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [AddCommGroup T] [Fintype T] (c : T → k) (h : ∀ κ : AddChar T k, ∑ t, c t * κ t = 0) :
    c = 0 := by
  have := Fintype.linearIndependent_iff.1 (linearIndependent_eval (k := k) (T := T)) c
    (by ext κ; simpa using h κ)
  exact funext this

private lemma exists_sum_eq {k T : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [AddCommGroup T] [Fintype T] [Fintype (AddChar T k)] (b : AddChar T k → k) :
    ∃ c : T → k, ∀ κ : AddChar T k, ∑ t, c t * κ t = b κ := by
  let Φ : (T → k) →ₗ[k] (AddChar T k → k) :=
    { toFun := fun c κ => ∑ t, c t * κ t
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact eq_zero_of_forall_sum_eq_zero c (congrFun hc)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := (linearIndependent_addChar (k := k) (T := T)).fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have heq : Module.finrank k (T → k) = Module.finrank k (AddChar T k → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact le_antisymm h1 h2
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj b
  exact ⟨c, congrFun hc⟩

private lemma coeff_single_apply {k Γ : Type*} [Semiring k] [AddCommMonoid Γ] [DecidableEq Γ]
    (g g' : Γ) (c : k) : (single g c).coeff g' = if g = g' then c else 0 := by
  rw [coeff_single, Finsupp.single_apply]

section

variable {k Γ : Type*} [Field k] [AddCommGroup Γ] [Fintype (AddCommGroup.torsion Γ)]
  (κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k)
  (π : AddMonoidAlgebra k Γ →ₐ[k]
      (AddChar (AddCommGroup.torsion Γ) k → AddMonoidAlgebra k (Γ ⧸ AddCommGroup.torsion Γ)))
  (hπ : ∀ g : Γ, π (single g 1) = fun κ ↦ single (QuotientAddGroup.mk g) (κ' κ g))
  (s : Γ ⧸ AddCommGroup.torsion Γ → Γ) (hs : ∀ y, QuotientAddGroup.mk (s y) = y)

include hπ hs in
private lemma coeff_map_eq_sum (a : AddMonoidAlgebra k Γ) (κ : AddChar (AddCommGroup.torsion Γ) k)
    (y : Γ ⧸ AddCommGroup.torsion Γ) :
    (π a κ).coeff y = ∑ t : AddCommGroup.torsion Γ, a.coeff (s y + t) * κ' κ (s y + t) := by
  classical
  induction a using AddMonoidAlgebra.induction_on with
  | of g =>
    have e : (of k Γ) (Multiplicative.ofAdd g) = single g 1 := by
      simp [AddMonoidAlgebra.of_apply]
    rw [e, hπ]
    simp only [coeff_single_apply]
    by_cases h : QuotientAddGroup.mk g = y
    · have hmem : g - s y ∈ AddCommGroup.torsion Γ := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs, h, sub_self]
      rw [if_pos h, Finset.sum_eq_single ⟨g - s y, hmem⟩]
      · simp
      · intro t _ ht
        rw [if_neg, zero_mul]
        intro hg
        apply ht
        ext
        simp [hg]
      · simp
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg, zero_mul]
      intro hg
      apply h
      rw [hg, QuotientAddGroup.mk_add, hs, (QuotientAddGroup.eq_zero_iff _).2 t.2, add_zero]
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, coeff_add, Finsupp.add_apply, ha, hb, add_mul,
      Finset.sum_add_distrib]
  | smul r a ha =>
    simp only [map_smul, Pi.smul_apply, coeff_smul, Finsupp.smul_apply, ha, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

include hπ hs in
private lemma injective_map [IsAlgClosed k] [CharZero k]
    (hκ' : ∀ κ (t : AddCommGroup.torsion Γ), κ' κ t = κ t) : Function.Injective π := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply AddMonoidAlgebra.ext
  ext g
  set y : Γ ⧸ AddCommGroup.torsion Γ := QuotientAddGroup.mk g with hy
  have h : ∀ κ : AddChar (AddCommGroup.torsion Γ) k,
      ∑ t : AddCommGroup.torsion Γ, a.coeff (s y + t) * κ t = 0 := by
    intro κ
    have h1 := coeff_map_eq_sum κ' π hπ s hs a κ y
    rw [ha] at h1
    simp only [Pi.zero_apply, coeff_zero, Finsupp.coe_zero] at h1
    have h2 : ∀ t : AddCommGroup.torsion Γ,
        a.coeff (s y + t) * κ' κ (s y + t) = κ' κ (s y) * (a.coeff (s y + t) * κ t) := by
      intro t
      rw [AddChar.map_add_eq_mul, hκ' κ t]
      ring
    simp only [h2, ← Finset.mul_sum] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (addChar_apply_ne_zero _ _)
  have h3 := congrFun (eq_zero_of_forall_sum_eq_zero
    (fun t : AddCommGroup.torsion Γ => a.coeff (s y + t)) h)
    ⟨g - s y, by rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs, hy, sub_self]⟩
  simpa using h3

include hπ hs in
private lemma mem_supported_map [IsAlgClosed k] [CharZero k] (S : Set (Γ ⧸ AddCommGroup.torsion Γ))
    (a : AddMonoidAlgebra k Γ) (ha : a ∈ supported k k (QuotientAddGroup.mk ⁻¹' S))
    (κ : AddChar (AddCommGroup.torsion Γ) k) : π a κ ∈ supported k k S := by
  classical
  rw [mem_supported] at ha ⊢
  intro y hy
  have h1 : (π a κ).coeff y ≠ 0 := by simpa using hy
  rw [coeff_map_eq_sum κ' π hπ s hs] at h1
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h2 : a.coeff (s y + t) ≠ 0 := left_ne_zero_of_mul ht
  have h3 := ha (by simpa using h2)
  simpa [QuotientAddGroup.mk_add, hs, (QuotientAddGroup.eq_zero_iff _).2 t.2] using h3

include hπ hs in
private lemma exists_map_eq_pi_single [IsAlgClosed k] [CharZero k]
    [Fintype (AddChar (AddCommGroup.torsion Γ) k)]
    (hκ' : ∀ κ (t : AddCommGroup.torsion Γ), κ' κ t = κ t)
    (S : Set (Γ ⧸ AddCommGroup.torsion Γ)) {x : Γ ⧸ AddCommGroup.torsion Γ} (hx : x ∈ S)
    (κ0 : AddChar (AddCommGroup.torsion Γ) k) :
    ∃ a ∈ supported k k (QuotientAddGroup.mk ⁻¹' S), π a = Pi.single κ0 (single x 1) := by
  classical
  obtain ⟨c, hc⟩ := exists_sum_eq (T := AddCommGroup.torsion Γ)
    (fun κ : AddChar (AddCommGroup.torsion Γ) k => if κ = κ0 then (κ' κ0 (s x))⁻¹ else 0)
  have hmk : ∀ t : AddCommGroup.torsion Γ, (QuotientAddGroup.mk (s x + (t : Γ)) :
      Γ ⧸ AddCommGroup.torsion Γ) = x := by
    intro t
    rw [QuotientAddGroup.mk_add, hs, (QuotientAddGroup.eq_zero_iff _).2 t.2, add_zero]
  have hmem : ∀ t : AddCommGroup.torsion Γ,
      single (s x + (t : Γ)) (c t) ∈ supported k k (QuotientAddGroup.mk ⁻¹' S) := by
    intro t
    rw [mem_supported, coeff_single]
    intro g hg
    have := Finsupp.support_single_subset (Finset.mem_coe.1 hg)
    rw [Finset.mem_singleton] at this
    show QuotientAddGroup.mk g ∈ S
    rw [this, hmk]
    exact hx
  refine ⟨∑ t : AddCommGroup.torsion Γ, single (s x + (t : Γ)) (c t),
    Submodule.sum_mem _ (fun t _ => hmem t), ?_⟩
  funext κ
  have h1 : π (∑ t : AddCommGroup.torsion Γ, single (s x + (t : Γ)) (c t)) κ
      = ∑ t, single x (c t * κ' κ (s x + (t : Γ))) := by
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e : single (s x + (t : Γ)) (c t) = c t • single (s x + (t : Γ)) 1 := by
      rw [smul_single', mul_one]
    rw [e, map_smul, hπ, Pi.smul_apply, smul_single', hmk]
  have h2 : ∑ t, single x (c t * κ' κ (s x + (t : Γ)))
      = single x (κ' κ (s x) * ∑ t, c t * κ t) := by
    apply AddMonoidAlgebra.ext
    simp only [coeff_sum, coeff_single, ← Finsupp.single_finset_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [AddChar.map_add_eq_mul, hκ' κ t]
    ring
  rw [h1, h2, hc κ]
  by_cases h : κ = κ0
  · subst h
    rw [if_pos rfl, Pi.single_eq_same, mul_inv_cancel₀ (addChar_apply_ne_zero _ _)]
  · rw [if_neg h, Pi.single_eq_of_ne h, mul_zero, single_zero]

end

/-- **Splitting off the torsion of a group algebra.** Let `Γ` be an abelian group with finite
torsion subgroup `Γₜ`, `k` an algebraically closed field of characteristic zero, and
`κ' κ : AddChar Γ k` an extension of each character `κ` of `Γₜ`. If
`π : k[Γ] → ∏_κ k[Γ ⧸ Γₜ]` is the `k`-algebra map with `π(χ^g) = (κ' κ g • χ^ḡ)_κ`, then for every
`S ⊆ Γ ⧸ Γₜ`, `π` maps the elements of `k[Γ]` supported on `{g | ḡ ∈ S}` bijectively onto the
families of elements of `k[Γ ⧸ Γₜ]` supported on `S`. -/
@[mmp "lem_tzn1_base_change_chart_torsion_split"]
public theorem bijOn_supported_preimage_mk_torsion {k Γ : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [AddCommGroup Γ] [Finite (AddCommGroup.torsion Γ)]
    (κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k)
    (hκ' : ∀ κ (t : AddCommGroup.torsion Γ), κ' κ t = κ t)
    (π : AddMonoidAlgebra k Γ →ₐ[k]
      (AddChar (AddCommGroup.torsion Γ) k → AddMonoidAlgebra k (Γ ⧸ AddCommGroup.torsion Γ)))
    (hπ : ∀ g : Γ, π (single g 1) = fun κ ↦ single (QuotientAddGroup.mk g) (κ' κ g))
    (S : Set (Γ ⧸ AddCommGroup.torsion Γ)) :
    Set.BijOn π (supported k k (QuotientAddGroup.mk ⁻¹' S))
      (Set.univ.pi fun _ ↦
        (supported k k S : Set (AddMonoidAlgebra k (Γ ⧸ AddCommGroup.torsion Γ)))) := by
  classical
  haveI : Fintype (AddCommGroup.torsion Γ) := Fintype.ofFinite _
  haveI : Finite (AddChar (AddCommGroup.torsion Γ) k) :=
    (linearIndependent_addChar (k := k) (T := AddCommGroup.torsion Γ)).finite
  haveI : Fintype (AddChar (AddCommGroup.torsion Γ) k) := Fintype.ofFinite _
  obtain ⟨s, hs⟩ : ∃ s : Γ ⧸ AddCommGroup.torsion Γ → Γ,
      ∀ y, (QuotientAddGroup.mk (s y) : Γ ⧸ AddCommGroup.torsion Γ) = y :=
    ⟨Quotient.out, QuotientAddGroup.out_eq'⟩
  refine ⟨fun a ha κ _ => mem_supported_map κ' π hπ s hs S a ha κ,
    (injective_map κ' π hπ s hs hκ').injOn, ?_⟩
  · intro f hf
    have hN : f ∈ Submodule.map (π : _ →ₗ[k] _) (supported k k (QuotientAddGroup.mk ⁻¹' S)) := by
      rw [← Finset.univ_sum_single f]
      refine Submodule.sum_mem _ fun κ0 _ => ?_
      have hle : supported k k S ≤ Submodule.comap
          (LinearMap.single k (fun _ => AddMonoidAlgebra k (Γ ⧸ AddCommGroup.torsion Γ)) κ0)
          (Submodule.map (π : _ →ₗ[k] _) (supported k k (QuotientAddGroup.mk ⁻¹' S))) := by
        rw [supported_eq_span_single, Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨a, ha, h⟩ := exists_map_eq_pi_single κ' π hπ s hs hκ' S hx κ0
        refine ⟨a, ha, ?_⟩
        simpa using h
      exact hle (Set.mem_univ_pi.1 hf κ0)
    obtain ⟨a, ha, rfl⟩ := hN
    exact ⟨a, ha, rfl⟩

end MMP
