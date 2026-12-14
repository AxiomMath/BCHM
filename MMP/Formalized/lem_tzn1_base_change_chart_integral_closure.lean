module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tzn1_base_change_chart_saturated_pushout
public import MMP.Formalized.lem_tzn1_base_change_chart_localized_pushout
public import MMP.Formalized.def_tzn1_toric_monoid
public import MMP.Formalized.lem_tzn1_base_change_chart_torsion_split
public import MMP.Formalized.lem_tzn1_base_change_chart_saturated_pushout_toric
public import MMP.Formalized.lem_tzn1_affine_toric_normal

/-!
# The normalization of the pushout algebra

Let `Q` be a toric monoid, `θ : P → Q` and `ϑ : P → ℕ^ι` homomorphisms of commutative monoids,
with `ι` finite. Let `Γ = ((ℕ^ι)ᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}`, with classes `[(y, q)]`, let `Γₜ`
be its torsion subgroup and `(Q'', θ'', ι)` the saturated pushout of `(θ, ϑ)` (`saturatedPushout`).
Let `A = k[ℕ^ι] ⊗_{k[P]} k[Q]` and `Ā ⊆ k[Γ]` the image of `A` under `χ^y ⊗ χ^q ↦ χ^{[(y, q)]}`.
For every character `κ : Γₜ → kˣ` let `κ̃ : Γ → kˣ` extend `κ`.

Then the integral closure of `Ā` in its total ring of fractions is isomorphic, as an `Ā`-algebra,
to `∏_κ k[Q'']`, where `Ā` acts on the `κ`-th factor through `χ^g ↦ κ̃(g) χ^ḡ`; on the monomial
`χ^{[(y, q)]}` this is `κ̃([(y, q)]) χ^{θ''(y) + ι(q)}`.

## Main results

* `exists_algEquiv_integralClosure_fractionRing_range`: the isomorphism of the integral closure
  of `Ā` in its total ring of fractions with `∏_κ k[Q'']`.

## Implementation notes

* Abramovich–Karu work over `ℂ` with `P = ℕ^r` and `θᵍᵖ` injective. Here `k` is any algebraically
  closed field of characteristic zero, `P` is any commutative monoid and `θᵍᵖ` need not be
  injective; `Q` is toric and `ι` finite, as in Abramovich–Karu.
* `Γ` is written out as the quotient used in the body of `saturatedPushout`. Characters `Γₜ → kˣ`
  and `Γ → kˣ` are additive characters `AddChar (AddCommGroup.torsion Γ) k` and `AddChar Γ k`,
  and the family of extensions is a map `κ'` with `κ' κ t = κ t` on `Γₜ`.
* The homomorphism `A → k[Γ]` is any `k`-algebra map `φ` with the prescribed values on the
  monomials `χ^y ⊗ χ^q`, and `Ā` is its range. The total ring of fractions of `Ā` is
  `FractionRing Ā`, the localization at the non-zero-divisors.
* An isomorphism of `Ā`-algebras onto `∏_κ k[Q'']` with the stated `Ā`-action is a `k`-algebra
  isomorphism `e` whose composite with `Ā → FractionRing Ā` sends each monomial `χ^{[(y, q)]}`
  of `Ā` to `(κ̃([(y, q)]) χ^{θ''(y) + ι(q)})_κ`; since these monomials span `Ā` over `k`, this
  determines the composite.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open Algebra (GrothendieckAddGroup)
open scoped AddMonoidAlgebra TensorProduct

universe u

namespace MMP

section Aux

open AddMonoidAlgebra

namespace IntClosAux

variable {k : Type*} [Field k] {Γ : Type*} [AddCommGroup Γ]

/-- The `k`-algebra map `k[Γ] → ∏_κ k[Γ_f]`, `χ^g ↦ (κ̃(g) χ^ḡ)_κ`. -/
private noncomputable def splitMap (κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k) :
    k[Γ] →ₐ[k] (AddChar (AddCommGroup.torsion Γ) k → k[Γ ⧸ AddCommGroup.torsion Γ]) :=
  AddMonoidAlgebra.lift k _ Γ
    { toFun := fun g κ => single (QuotientAddGroup.mk (Multiplicative.toAdd g))
        (κ' κ (Multiplicative.toAdd g))
      map_one' := by
        funext κ
        simp [AddMonoidAlgebra.one_def]
      map_mul' := fun g h => by
        funext κ
        simp [single_mul_single, AddChar.map_add_eq_mul] }

private theorem splitMap_single (κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k) (g : Γ) :
    splitMap κ' (single g 1) = fun κ ↦ single (QuotientAddGroup.mk g) (κ' κ g) := by
  simp [splitMap, AddMonoidAlgebra.lift_single]

private theorem single_mem_supported' {M : Type*} [AddCommMonoid M] {S : Set M} {g : M}
    (hg : g ∈ S) (c : k) : (single g c : k[M]) ∈ supported k k S := by
  rw [mem_supported]
  intro x hx
  have := Finsupp.support_single_subset (Finset.mem_coe.1 hx)
  rw [Finset.mem_singleton] at this
  rw [this]; exact hg

variable (Γ) in
/-- The monoid-theoretic data of the normalization problem. -/
private structure Data where
  Q0 : AddSubmonoid Γ
  u : Γ
  Sbar : AddSubmonoid (Γ ⧸ AddCommGroup.torsion Γ)
  hu : u ∈ Q0
  hstar : ∀ g : Γ, (∃ N : ℕ, N ≠ 0 ∧ N • g ∈ Q0) → ∃ m : ℕ, g + m • u ∈ Q0
  hS : ∀ x, x ∈ Sbar ↔ ∃ n : ℕ, n ≠ 0 ∧ ∃ q ∈ Q0, n • x = QuotientAddGroup.mk q

namespace Data

variable (D : Data Γ)

private theorem mk_mem {g : Γ} (hg : g ∈ D.Q0) :
    (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ D.Sbar :=
  (D.hS _).2 ⟨1, one_ne_zero, g, hg, by simp⟩

private theorem exists_nsmul_mem {g : Γ}
    (hg : (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ D.Sbar) :
    ∃ N : ℕ, N ≠ 0 ∧ N • g ∈ D.Q0 := by
  obtain ⟨n, hn, q, hq, h⟩ := (D.hS _).1 hg
  have h1 : n • g - q ∈ AddCommGroup.torsion Γ := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, h,
      sub_self]
  obtain ⟨M, hM, hMx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ((AddCommGroup.mem_torsion _).1 h1)
  refine ⟨M * n, mul_ne_zero hM.ne' hn, ?_⟩
  have h2 : M • (n • g) = M • q := by rw [← sub_eq_zero, ← smul_sub, hMx]
  rw [mul_smul, h2]
  exact D.Q0.nsmul_mem hq M

private theorem exists_add_mem {g : Γ}
    (hg : (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ D.Sbar) :
    ∃ m : ℕ, ∀ m' : ℕ, m ≤ m' → g + m' • D.u ∈ D.Q0 := by
  obtain ⟨N, hN, hNg⟩ := D.exists_nsmul_mem hg
  obtain ⟨m, hm⟩ := D.hstar g ⟨N, hN, hNg⟩
  refine ⟨m, fun m' hm' => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
  rw [add_smul, ← add_assoc]
  exact D.Q0.add_mem hm (D.Q0.nsmul_mem D.hu d)

/-- Multiplying by a large power of `χ^u` moves elements supported over `Sbar` into `k[Q0]`. -/
private theorem exists_mul_mem_supported (a : k[Γ])
    (ha : a ∈ supported k k
      {g : Γ | (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ D.Sbar}) :
    ∃ m : ℕ, ∀ m' : ℕ, m ≤ m' →
      (single (m' • D.u) (1 : k) : k[Γ]) * a ∈ supported k k (D.Q0 : Set Γ) := by
  let N : Submodule k k[Γ] :=
    { carrier := {a | ∃ m : ℕ, ∀ m' : ℕ, m ≤ m' →
        (single (m' • D.u) (1 : k) : k[Γ]) * a ∈ supported k k (D.Q0 : Set Γ)}
      zero_mem' := ⟨0, fun m' _ => by simp⟩
      add_mem' := by
        rintro a b ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
        refine ⟨max m₁ m₂, fun m' hm' => ?_⟩
        rw [mul_add]
        exact add_mem (h₁ m' (le_trans (le_max_left _ _) hm'))
          (h₂ m' (le_trans (le_max_right _ _) hm'))
      smul_mem' := by
        rintro c a ⟨m, h⟩
        refine ⟨m, fun m' hm' => ?_⟩
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c (h m' hm') }
  have hle : supported k k
      {g : Γ | (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ D.Sbar} ≤ N := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨m, hm⟩ := D.exists_add_mem hg
    refine ⟨m, fun m' hm' => ?_⟩
    rw [single_mul_single, one_mul, mem_supported, coeff_single]
    intro x hx
    have := Finsupp.support_single_subset (Finset.mem_coe.1 hx)
    rw [Finset.mem_singleton] at this
    rw [this, add_comm]
    exact hm m' hm'
  exact hle ha

end Data

variable (k) in
/-- The embedding `k[S] → k[G]` of the monoid algebra of a submonoid. -/
private noncomputable abbrev incl {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G) :
    k[S] →ₐ[k] k[G] :=
  mapDomainAlgHom k k S.subtype

private theorem incl_single {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G) (s : S) (c : k) :
    incl k S (single s c) = single (s : G) c := by
  simp [incl, mapDomainAlgHom_apply, mapDomain_single]

private theorem incl_injective {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G) :
    Function.Injective (incl k S) := by
  intro a b h
  simp only [incl, mapDomainAlgHom_apply] at h
  exact mapDomain_injective S.subtype_injective h

private theorem mem_range_incl {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G) (x : k[G]) :
    x ∈ (incl k S).range ↔ x ∈ supported k k (S : Set G) := by
  classical
  constructor
  · rintro ⟨y, rfl⟩
    rw [mem_supported]
    intro z hz
    simp only [incl, mapDomainAlgHom_apply, coeff_mapDomain] at hz
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hz))
    exact s.2
  · intro hx
    refine ⟨comapDomain S.subtype S.subtype_injective x, ?_⟩
    simp only [incl, mapDomainAlgHom_apply]
    refine mapDomain_comapDomain ?_ S.subtype_injective
    intro z hz
    rw [mem_supported] at hx
    exact ⟨⟨z, hx hz⟩, rfl⟩

variable (k Γ) in
/-- The configuration of the normalization problem. -/
private structure Cfg extends Data Γ where
  κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k
  hκ' : ∀ κ (t : AddCommGroup.torsion Γ), κ' κ t = κ t
  Abar : Subalgebra k k[Γ]
  hA : ∀ a, a ∈ Abar ↔ a ∈ supported k k (Q0 : Set Γ)

namespace Cfg

variable [IsAlgClosed k] [CharZero k] [Finite (AddCommGroup.torsion Γ)] (C : Cfg k Γ)

private theorem bij (S : Set (Γ ⧸ AddCommGroup.torsion Γ)) :
    Set.BijOn (splitMap C.κ') (supported k k (QuotientAddGroup.mk ⁻¹' S))
      (Set.univ.pi fun _ ↦ (supported k k S : Set k[Γ ⧸ AddCommGroup.torsion Γ])) :=
  bijOn_supported_preimage_mk_torsion C.κ' C.hκ' (splitMap C.κ') (splitMap_single C.κ') S

private theorem pi_injective : Function.Injective (splitMap C.κ') := by
  intro a b h
  refine (C.bij Set.univ).injOn ?_ ?_ h
  · rw [SetLike.mem_coe, mem_supported]; intro _ _; trivial
  · rw [SetLike.mem_coe, mem_supported]; intro _ _; trivial

private theorem supported_Q0_le :
    supported k k (C.Q0 : Set Γ) ≤
      supported k k (QuotientAddGroup.mk ⁻¹' (C.Sbar : Set (Γ ⧸ AddCommGroup.torsion Γ))) := by
  apply supported_mono
  intro g hg
  exact C.toData.mk_mem hg

private theorem pi_mem_range (a : k[Γ]) (ha : a ∈ C.Abar)
    (κ : AddChar (AddCommGroup.torsion Γ) k) :
    splitMap C.κ' a κ ∈ (incl k C.Sbar).range := by
  rw [mem_range_incl]
  have h1 : a ∈ supported k k
      (QuotientAddGroup.mk ⁻¹' (C.Sbar : Set (Γ ⧸ AddCommGroup.torsion Γ))) :=
    C.supported_Q0_le ((C.hA a).1 ha)
  exact Set.mem_univ_pi.1 ((C.bij (C.Sbar : Set _)).mapsTo h1) κ

/-- The `κ`-th component of the splitting map, restricted to `Ā`, with values in `k[Q'']`. -/
private noncomputable def psi (κ : AddChar (AddCommGroup.torsion Γ) k) :
    C.Abar →ₐ[k] k[C.Sbar] :=
  (((AlgEquiv.ofInjective (incl k C.Sbar) (incl_injective C.Sbar)).symm :
      (incl k C.Sbar).range →ₐ[k] k[C.Sbar])).comp
    (((Pi.evalAlgHom k (fun _ => k[Γ ⧸ AddCommGroup.torsion Γ]) κ).comp
      ((splitMap C.κ').comp C.Abar.val)).codRestrict (incl k C.Sbar).range
      (fun a => C.pi_mem_range a.1 a.2 κ))

private theorem incl_psi (κ : AddChar (AddCommGroup.torsion Γ) k) (a : C.Abar) :
    incl k C.Sbar (C.psi κ a) = splitMap C.κ' a.1 κ := by
  have := (AlgEquiv.ofInjective (incl k C.Sbar) (incl_injective C.Sbar)).apply_symm_apply
    (⟨splitMap C.κ' a.1 κ, C.pi_mem_range a.1 a.2 κ⟩ : (incl k C.Sbar).range)
  exact congrArg Subtype.val this

private theorem psi_single (κ : AddChar (AddCommGroup.torsion Γ) k) {g : Γ} (hg : g ∈ C.Q0)
    (h : (single g 1 : k[Γ]) ∈ C.Abar) :
    C.psi κ ⟨single g 1, h⟩ = single ⟨QuotientAddGroup.mk g, C.toData.mk_mem hg⟩ (C.κ' κ g) := by
  apply incl_injective C.Sbar
  rw [C.incl_psi, incl_single]
  simp [splitMap_single]

private theorem psi_ext {a b : C.Abar} (h : ∀ κ, C.psi κ a = C.psi κ b) : a = b := by
  apply Subtype.ext
  apply C.pi_injective
  funext κ
  rw [← C.incl_psi, ← C.incl_psi, h]

private theorem addChar_ne_zero {A : Type*} [AddCommGroup A] (κ : AddChar A k) (a : A) :
    κ a ≠ 0 := by
  intro h0
  have := AddChar.map_add_eq_mul κ a (-a)
  rw [h0, zero_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
  exact one_ne_zero this

private theorem psi_ne_zero (κ : AddChar (AddCommGroup.torsion Γ) k) (s : C.Abar)
    (hs : s ∈ nonZeroDivisors C.Abar) : C.psi κ s ≠ 0 := by
  classical
  intro h0
  obtain ⟨a₀, ha₀, hπa₀⟩ := (C.bij ({0} : Set (Γ ⧸ AddCommGroup.torsion Γ))).surjOn
    (show (Pi.single κ (single (0 : Γ ⧸ AddCommGroup.torsion Γ) (1 : k)) :
      AddChar (AddCommGroup.torsion Γ) k → k[Γ ⧸ AddCommGroup.torsion Γ]) ∈
      Set.univ.pi fun _ ↦ (supported k k ({0} : Set (Γ ⧸ AddCommGroup.torsion Γ)) :
        Set k[Γ ⧸ AddCommGroup.torsion Γ]) from by
      rw [Set.mem_univ_pi]
      intro κ₀
      by_cases h : κ₀ = κ
      · subst h
        rw [Pi.single_eq_same, SetLike.mem_coe, mem_supported, coeff_single]
        intro x hx
        have := Finsupp.support_single_subset (Finset.mem_coe.1 hx)
        simpa using this
      · rw [Pi.single_eq_of_ne h]; exact zero_mem _)
  have ha₀' : a₀ ∈ supported k k
      {g : Γ | (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ C.Sbar} := by
    rw [SetLike.mem_coe, mem_supported] at ha₀
    rw [mem_supported]
    intro g hg
    have := ha₀ hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
    show (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ C.Sbar
    rw [this]; exact C.Sbar.zero_mem
  obtain ⟨m, hm⟩ := C.toData.exists_mul_mem_supported a₀ ha₀'
  have hb : (single (m • C.u) (1 : k) : k[Γ]) * a₀ ∈ C.Abar := (C.hA _).2 (hm m le_rfl)
  have hzero : s * ⟨_, hb⟩ = 0 := by
    apply C.psi_ext
    intro κ₀
    rw [map_mul, map_zero]
    by_cases h : κ₀ = κ
    · subst h; rw [h0, zero_mul]
    · have : C.psi κ₀ ⟨_, hb⟩ = 0 := by
        apply incl_injective C.Sbar
        rw [C.incl_psi, map_zero]
        show splitMap C.κ' (single (m • C.u) 1 * a₀) κ₀ = 0
        rw [map_mul, Pi.mul_apply, hπa₀, Pi.single_eq_of_ne h, mul_zero]
      rw [this, mul_zero]
  have hb0 : (⟨_, hb⟩ : C.Abar) = 0 :=
    (mem_nonZeroDivisors_iff.1 hs).2 _ (by rw [mul_comm]; exact hzero)
  have h1 : (single (m • C.u) (1 : k) : k[Γ]) * a₀ = 0 := congrArg Subtype.val hb0
  have h2 := congrFun (congrArg (splitMap C.κ') h1) κ
  rw [map_mul, splitMap_single, Pi.mul_apply, hπa₀, Pi.single_eq_same, single_mul_single, mul_one,
    add_zero, map_zero, Pi.zero_apply] at h2
  have h3 := congrArg
    (fun f : k[Γ ⧸ AddCommGroup.torsion Γ] => f.coeff (QuotientAddGroup.mk (m • C.u))) h2
  simp only [coeff_single, coeff_zero, Finsupp.single_eq_same, Finsupp.coe_zero,
    Pi.zero_apply] at h3
  exact addChar_ne_zero _ _ h3

section Frac

variable [IsDomain k[C.Sbar]] [IsIntegrallyClosed k[C.Sbar]]

/-- The `κ`-th component of the map from the total ring of fractions of `Ā` to the fraction field
of `k[Q'']`. -/
private noncomputable def theta (κ : AddChar (AddCommGroup.torsion Γ) k) :
    FractionRing C.Abar →ₐ[k] FractionRing k[C.Sbar] :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors C.Abar)
    (f := (IsScalarTower.toAlgHom k k[C.Sbar] (FractionRing k[C.Sbar])).comp (C.psi κ))
    (fun y => by
      have h1 : C.psi κ y.1 ≠ 0 := C.psi_ne_zero κ y.1 y.2
      have h2 : algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) (C.psi κ y.1) ≠ 0 := fun h =>
        h1 (IsFractionRing.injective k[C.Sbar] (FractionRing k[C.Sbar]) (by rw [h, map_zero]))
      exact (isUnit_iff_ne_zero.2 h2))

private theorem theta_algebraMap (κ : AddChar (AddCommGroup.torsion Γ) k) (a : C.Abar) :
    C.theta κ (algebraMap C.Abar (FractionRing C.Abar) a) =
      algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) (C.psi κ a) := by
  simp [theta]

private theorem eq_zero_of_theta (x : FractionRing C.Abar) (h : ∀ κ, C.theta κ x = 0) :
    x = 0 := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors C.Abar) x
  have ha : a = 0 := by
    apply C.psi_ext
    intro κ
    have h1 := congrArg (C.theta κ) hx
    rw [map_mul, h κ, zero_mul, theta_algebraMap] at h1
    rw [map_zero]
    exact IsFractionRing.injective _ (FractionRing k[C.Sbar]) (by rw [← h1, map_zero])
  rw [ha, map_zero] at hx
  exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units (FractionRing C.Abar) s)).1 hx

private theorem exists_eq_of_isIntegral (x : FractionRing C.Abar) (hx : IsIntegral C.Abar x)
    (κ : AddChar (AddCommGroup.torsion Γ) k) :
    ∃ y : k[C.Sbar], algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) y = C.theta κ x := by
  have := IsIntegral.map_of_comp_eq (C.psi κ).toRingHom (C.theta κ).toRingHom
    (RingHom.ext fun a => (C.theta_algebraMap κ a).symm) hx
  exact IsIntegrallyClosed.isIntegral_iff.1 this

private theorem single_ne_zero' {M : Type*} [AddCommMonoid M] {c : k} (hc : c ≠ 0) (a : M) :
    (single a c : k[M]) ≠ 0 := by
  intro h
  apply hc
  simpa [coeff_single] using congrArg (fun f : k[M] => f.coeff a) h

private theorem exists_integral_single {g : Γ}
    (hg : (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ C.Sbar) :
    ∃ x ∈ integralClosure C.Abar (FractionRing C.Abar), ∀ κ, C.theta κ x =
      algebraMap k[C.Sbar] (FractionRing k[C.Sbar])
        (single ⟨QuotientAddGroup.mk g, hg⟩ (C.κ' κ g)) := by
  obtain ⟨m, hm⟩ := C.toData.exists_add_mem hg
  have hmu : m • C.u ∈ C.Q0 := C.Q0.nsmul_mem C.hu m
  have hgm : g + m • C.u ∈ C.Q0 := hm m le_rfl
  have hnum : (single (g + m • C.u) (1 : k) : k[Γ]) ∈ C.Abar :=
    (C.hA _).2 (single_mem_supported' hgm 1)
  have hden : (single (m • C.u) (1 : k) : k[Γ]) ∈ C.Abar :=
    (C.hA _).2 (single_mem_supported' hmu 1)
  let bn : C.Abar := ⟨_, hnum⟩
  let bd : C.Abar := ⟨_, hden⟩
  have hbd : bd ∈ nonZeroDivisors C.Abar := by
    rw [mem_nonZeroDivisors_iff]
    have key : ∀ x : C.Abar, bd * x = 0 → x = 0 := by
      intro x hx
      apply C.psi_ext
      intro κ
      have := congrArg (C.psi κ) hx
      rw [map_mul, map_zero] at this
      rw [show C.psi κ bd = _ from C.psi_single κ hmu hden] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (single_ne_zero' (addChar_ne_zero _ _) _)
      · rw [h, map_zero]
    exact ⟨key, fun x hx => key x (by rwa [mul_comm])⟩
  have hx := IsLocalization.mk'_spec (FractionRing C.Abar) bn ⟨bd, hbd⟩
  have hθ : ∀ κ, C.theta κ (IsLocalization.mk' (FractionRing C.Abar) bn ⟨bd, hbd⟩) =
      algebraMap k[C.Sbar] (FractionRing k[C.Sbar])
        (single ⟨QuotientAddGroup.mk g, hg⟩ (C.κ' κ g)) := by
    intro κ
    have h1 := congrArg (C.theta κ) hx
    rw [map_mul, theta_algebraMap, theta_algebraMap] at h1
    have h2 : C.psi κ bn = C.psi κ bd * single ⟨QuotientAddGroup.mk g, hg⟩ (C.κ' κ g) := by
      show C.psi κ ⟨single (g + m • C.u) 1, hnum⟩ =
        C.psi κ ⟨single (m • C.u) 1, hden⟩ * _
      rw [C.psi_single κ hgm hnum, C.psi_single κ hmu hden, single_mul_single]
      congr 1
      · exact Subtype.ext (by simp [QuotientAddGroup.mk_add, add_comm])
      · rw [AddChar.map_add_eq_mul, mul_comm]
    have h3 : algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) (C.psi κ bd) ≠ 0 := by
      intro h
      have := IsFractionRing.injective k[C.Sbar] (FractionRing k[C.Sbar])
        (show algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) (C.psi κ bd) =
          algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) 0 by rw [h, map_zero])
      exact C.psi_ne_zero κ bd hbd this
    rw [h2, map_mul] at h1
    exact mul_right_cancel₀ h3 (h1.trans (mul_comm _ _))
  refine ⟨IsLocalization.mk' (FractionRing C.Abar) bn ⟨bd, hbd⟩, ?_, hθ⟩
  obtain ⟨N, hN, hNg⟩ := C.toData.exists_nsmul_mem hg
  have hbN : (single (N • g) (1 : k) : k[Γ]) ∈ C.Abar :=
    (C.hA _).2 (single_mem_supported' hNg 1)
  have hpow : (IsLocalization.mk' (FractionRing C.Abar) bn ⟨bd, hbd⟩) ^ N =
      algebraMap C.Abar (FractionRing C.Abar) ⟨_, hbN⟩ := by
    rw [← sub_eq_zero]
    apply C.eq_zero_of_theta
    intro κ
    rw [map_sub, map_pow, hθ, theta_algebraMap, ← map_pow,
      C.psi_single κ hNg hbN, sub_eq_zero, single_pow]
    congr 2
    rw [AddChar.map_nsmul_eq_pow]
  rw [mem_integralClosure_iff]
  exact IsIntegral.of_pow (Nat.pos_of_ne_zero hN) (hpow ▸ isIntegral_algebraMap)

private theorem exists_integral_of_pi
    (r : AddChar (AddCommGroup.torsion Γ) k → k[C.Sbar]) :
    ∃ x ∈ integralClosure C.Abar (FractionRing C.Abar), ∀ κ,
      C.theta κ x = algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) (r κ) := by
  let Nsub : Submodule k k[Γ] :=
    { carrier := {a | ∃ x ∈ integralClosure C.Abar (FractionRing C.Abar), ∀ κ,
        ∃ y : k[C.Sbar], incl k C.Sbar y = splitMap C.κ' a κ ∧
          C.theta κ x = algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) y}
      zero_mem' := ⟨0, zero_mem _, fun κ => ⟨0, by simp, by simp⟩⟩
      add_mem' := by
        rintro a b ⟨x, hx, hxa⟩ ⟨x', hx', hxb⟩
        refine ⟨x + x', add_mem hx hx', fun κ => ?_⟩
        obtain ⟨y, hy1, hy2⟩ := hxa κ
        obtain ⟨y', hy1', hy2'⟩ := hxb κ
        exact ⟨y + y', by rw [map_add, hy1, hy1', map_add, Pi.add_apply],
          by rw [map_add, hy2, hy2', map_add]⟩
      smul_mem' := by
        rintro c a ⟨x, hx, hxa⟩
        refine ⟨c • x, Submodule.smul_of_tower_mem
          (Subalgebra.toSubmodule (integralClosure C.Abar (FractionRing C.Abar))) c hx,
          fun κ => ?_⟩
        obtain ⟨y, hy1, hy2⟩ := hxa κ
        refine ⟨c • y, ?_, ?_⟩
        · rw [map_smul, hy1, map_smul, Pi.smul_apply]
        · rw [map_smul, hy2]
          exact (map_smul (IsScalarTower.toAlgHom k k[C.Sbar] (FractionRing k[C.Sbar])) c y).symm }
  have hle : supported k k (QuotientAddGroup.mk ⁻¹'
      (C.Sbar : Set (Γ ⧸ AddCommGroup.torsion Γ))) ≤ Nsub := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨x, hx, hθx⟩ := C.exists_integral_single hg
    refine ⟨x, hx, fun κ => ⟨single ⟨QuotientAddGroup.mk g, hg⟩ (C.κ' κ g), ?_, hθx κ⟩⟩
    rw [incl_single, splitMap_single]
  obtain ⟨a, ha, hπa⟩ := (C.bij (C.Sbar : Set (Γ ⧸ AddCommGroup.torsion Γ))).surjOn
    (show (fun κ => incl k C.Sbar (r κ)) ∈ Set.univ.pi fun _ ↦
      (supported k k (C.Sbar : Set (Γ ⧸ AddCommGroup.torsion Γ)) :
        Set k[Γ ⧸ AddCommGroup.torsion Γ]) from
      Set.mem_univ_pi.2 fun κ => (mem_range_incl _ _).1 ⟨r κ, rfl⟩)
  obtain ⟨x, hx, hxa⟩ := hle (SetLike.mem_coe.1 ha)
  refine ⟨x, hx, fun κ => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := hxa κ
  rw [hπa] at hy1
  rw [hy2, incl_injective _ hy1]

/-- The embedding `∏_κ k[Q''] → ∏_κ Frac k[Q'']`. -/
private noncomputable def jmap :
    (AddChar (AddCommGroup.torsion Γ) k → k[C.Sbar]) →ₐ[k]
      (AddChar (AddCommGroup.torsion Γ) k → FractionRing k[C.Sbar]) :=
  Pi.algHom k (fun _ => FractionRing k[C.Sbar])
    (fun κ => (IsScalarTower.toAlgHom k k[C.Sbar] (FractionRing k[C.Sbar])).comp
      (Pi.evalAlgHom k (fun _ => k[C.Sbar]) κ))

private theorem jmap_apply (r : AddChar (AddCommGroup.torsion Γ) k → k[C.Sbar]) (κ) :
    C.jmap r κ = algebraMap k[C.Sbar] (FractionRing k[C.Sbar]) (r κ) := rfl

private theorem jmap_injective : Function.Injective C.jmap := fun r r' h =>
  funext fun κ => IsFractionRing.injective k[C.Sbar] (FractionRing k[C.Sbar])
    (by rw [← jmap_apply, ← jmap_apply, h])

/-- The componentwise map from the integral closure to `∏_κ Frac k[Q'']`. -/
private noncomputable def thetaT :
    integralClosure C.Abar (FractionRing C.Abar) →ₐ[k]
      (AddChar (AddCommGroup.torsion Γ) k → FractionRing k[C.Sbar]) :=
  (Pi.algHom k (fun _ => FractionRing k[C.Sbar]) C.theta).comp
    ((integralClosure C.Abar (FractionRing C.Abar)).val.restrictScalars k)

private theorem thetaT_apply (t : integralClosure C.Abar (FractionRing C.Abar)) (κ) :
    C.thetaT t κ = C.theta κ t.1 := rfl

private theorem thetaT_mem (t : integralClosure C.Abar (FractionRing C.Abar)) :
    C.thetaT t ∈ C.jmap.range := by
  choose y hy using fun κ =>
    C.exists_eq_of_isIntegral t.1 ((mem_integralClosure_iff _ _).1 t.2) κ
  exact ⟨y, funext fun κ => by
    show C.jmap y κ = _
    rw [jmap_apply, hy κ, thetaT_apply]⟩

/-- The comparison map from the integral closure to `∏_κ k[Q'']`. -/
private noncomputable def EE : integralClosure C.Abar (FractionRing C.Abar) →ₐ[k]
    (AddChar (AddCommGroup.torsion Γ) k → k[C.Sbar]) :=
  ((AlgEquiv.ofInjective C.jmap C.jmap_injective).symm : C.jmap.range →ₐ[k] _).comp
    (C.thetaT.codRestrict C.jmap.range C.thetaT_mem)

private theorem jmap_EE (t : integralClosure C.Abar (FractionRing C.Abar)) :
    C.jmap (C.EE t) = C.thetaT t := by
  have := (AlgEquiv.ofInjective C.jmap C.jmap_injective).apply_symm_apply
    (⟨C.thetaT t, C.thetaT_mem t⟩ : C.jmap.range)
  exact congrArg Subtype.val this

private theorem EE_injective : Function.Injective C.EE := by
  intro t t' h
  have h1 : C.thetaT t = C.thetaT t' := by rw [← jmap_EE, ← jmap_EE, h]
  apply Subtype.ext
  have h2 : (t.1 - t'.1) = 0 := by
    apply C.eq_zero_of_theta
    intro κ
    rw [map_sub]
    have := congrFun h1 κ
    rw [thetaT_apply, thetaT_apply] at this
    rw [this, sub_self]
  exact sub_eq_zero.1 h2

private theorem EE_surjective : Function.Surjective C.EE := by
  intro r
  obtain ⟨x, hx, hθ⟩ := C.exists_integral_of_pi r
  refine ⟨⟨x, hx⟩, C.jmap_injective ?_⟩
  rw [jmap_EE]
  funext κ
  rw [thetaT_apply, jmap_apply]
  exact hθ κ

/-- The normalization of `Ā` is `∏_κ k[Q'']`, in the abstract setting. -/
private theorem exists_algEquiv :
    ∃ e : integralClosure C.Abar (FractionRing C.Abar) ≃ₐ[k]
        (AddChar (AddCommGroup.torsion Γ) k → k[C.Sbar]),
      ∀ (g : Γ) (hg : g ∈ C.Q0) (h : (single g 1 : k[Γ]) ∈ C.Abar),
        e (algebraMap C.Abar (integralClosure C.Abar (FractionRing C.Abar))
            ⟨single g 1, h⟩) =
          fun κ ↦ single ⟨QuotientAddGroup.mk g, C.toData.mk_mem hg⟩ (C.κ' κ g) := by
  refine ⟨AlgEquiv.ofBijective C.EE ⟨C.EE_injective, C.EE_surjective⟩, fun g hg h => ?_⟩
  apply C.jmap_injective
  show C.jmap (C.EE _) = _
  rw [jmap_EE]
  funext κ
  rw [thetaT_apply, jmap_apply]
  show C.theta κ (algebraMap C.Abar (FractionRing C.Abar) ⟨single g 1, h⟩) = _
  rw [theta_algebraMap, C.psi_single κ hg h]

end Frac

end Cfg

/-- The abstract normalization theorem. -/
private theorem exists_algEquiv_of_data [IsAlgClosed k] [CharZero k]
    [Finite (AddCommGroup.torsion Γ)] (D : Data Γ)
    (κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k)
    (hκ' : ∀ κ (t : AddCommGroup.torsion Γ), κ' κ t = κ t)
    (Abar : Subalgebra k k[Γ]) (hA : ∀ a, a ∈ Abar ↔ a ∈ supported k k (D.Q0 : Set Γ))
    [IsDomain k[D.Sbar]] [IsIntegrallyClosed k[D.Sbar]] :
    ∃ e : integralClosure Abar (FractionRing Abar) ≃ₐ[k]
        (AddChar (AddCommGroup.torsion Γ) k → k[D.Sbar]),
      ∀ (g : Γ) (hg : g ∈ D.Q0) (h : (single g 1 : k[Γ]) ∈ Abar),
        e (algebraMap Abar (integralClosure Abar (FractionRing Abar)) ⟨single g 1, h⟩) =
          fun κ ↦ single ⟨QuotientAddGroup.mk g, D.mk_mem hg⟩ (κ' κ g) :=
  Cfg.exists_algEquiv (⟨D, κ', hκ', Abar, hA⟩ : Cfg k Γ)

section Bridge

private theorem gg_exists {M : Type*} [AddCommMonoid M] (x : GrothendieckAddGroup M) :
    ∃ a b : M, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of b := by
  induction x using AddLocalization.ind with
  | _ y =>
    obtain ⟨m, s⟩ := y
    refine ⟨m, s, ?_⟩
    show AddLocalization.mk m s = _
    rw [eq_sub_iff_add_eq]
    have h1 : GrothendieckAddGroup.of (s : M) = AddLocalization.mk (s : M) 0 := rfl
    have h2 : GrothendieckAddGroup.of m = AddLocalization.mk m 0 := rfl
    rw [h1, h2, AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff,
      AddLocalization.r_iff_exists]
    refine ⟨0, ?_⟩
    simp [add_comm]

private theorem lift_of_apply' {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G)
    (m : M) : GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m :=
  congrArg (fun g : M →+ G => g m) (GrothendieckAddGroup.lift.symm_apply_apply f)

private theorem exists_nsmul_one_eq_add' {ι : Type*} [Fintype ι] (x : ι →₀ ℕ) :
    ∃ (m : ℕ) (r : ι →₀ ℕ), m • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) = x + r := by
  classical
  refine ⟨∑ i, x i, ?_⟩
  have hle : x ≤ (∑ i, x i) • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) := by
    intro i
    simp only [Finsupp.smul_apply, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul, mul_one]
    exact Finset.single_le_sum (f := fun j => x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨r, hr⟩ := exists_add_of_le hle
  exact ⟨r, hr⟩

/-- The group `Γ = ((ℕ^ι)ᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}`. -/
private abbrev Gam {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q)
    (ϑ : P →+ (ι →₀ ℕ)) : Type _ :=
  (GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
    ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
      (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range

/-- The image `Q₀` of `ℕ^ι × Q` in `Γ`. -/
private noncomputable def q0 {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q)
    (ϑ : P →+ (ι →₀ ℕ)) : AddSubmonoid (Gam θ ϑ) :=
  AddMonoidHom.mrange ((QuotientAddGroup.mk' _).comp
    (GrothendieckAddGroup.of.prodMap GrothendieckAddGroup.of))

/-- The class of `(e₁ + ⋯ + e_n, 0)` in `Γ`. -/
private noncomputable def uu {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] [Fintype ι]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) : Gam θ ϑ :=
  QuotientAddGroup.mk (GrothendieckAddGroup.of (∑ i, Finsupp.single i 1 : ι →₀ ℕ),
    GrothendieckAddGroup.of (0 : Q))

private theorem mk_mem_q0 {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) (y : ι →₀ ℕ) (q : Q) :
    (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q) : Gam θ ϑ) ∈
      q0 θ ϑ :=
  ⟨(y, q), rfl⟩

private theorem uu_mem {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] [Fintype ι]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) : uu θ ϑ ∈ q0 θ ϑ :=
  mk_mem_q0 θ ϑ _ _

/-- The saturation step: if `N • g ∈ Q₀` for some `N ≠ 0`, then `g + m • u ∈ Q₀` for some `m`. -/
private theorem hstar_gam {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] [IsToricAddMonoid Q]
    [Fintype ι] (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) (g : Gam θ ϑ)
    (hg : ∃ N : ℕ, N ≠ 0 ∧ N • g ∈ q0 θ ϑ) : ∃ m : ℕ, g + m • uu θ ϑ ∈ q0 θ ϑ := by
  classical
  obtain ⟨N, hN, hg⟩ := hg
  obtain ⟨⟨y, q⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨⟨y₀, q₀⟩, h0⟩ := hg
  have h1 : (QuotientAddGroup.mk (GrothendieckAddGroup.of y₀, GrothendieckAddGroup.of q₀) :
      Gam θ ϑ) = QuotientAddGroup.mk (N • (y, q)) := by
    rw [QuotientAddGroup.mk_nsmul]
    exact h0
  rw [QuotientAddGroup.eq] at h1
  obtain ⟨w, hw⟩ := h1
  obtain ⟨p₁, p₂, rfl⟩ := gg_exists w
  simp only [AddMonoidHom.prod_apply, map_sub, lift_of_apply', AddMonoidHom.comp_apply,
    AddMonoidHom.neg_apply, Prod.neg_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk,
    Prod.mk.injEq] at hw
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hq : (N' + 1) • q = GrothendieckAddGroup.of q₀ +
      (GrothendieckAddGroup.of (θ p₂) - GrothendieckAddGroup.of (θ p₁)) := by
    have h := hw.2
    calc (N' + 1) • q = (-GrothendieckAddGroup.of q₀ + (N' + 1) • q) +
          GrothendieckAddGroup.of q₀ := by abel
      _ = _ := by rw [← h]; abel
  have hz : (N' + 1) • (q + GrothendieckAddGroup.of (θ p₁)) =
      GrothendieckAddGroup.of (q₀ + θ p₂ + N' • θ p₁) := by
    rw [smul_add, hq, map_add, map_add, map_nsmul, add_smul, one_smul]
    abel
  obtain ⟨q₁, hq₁⟩ := IsToricAddMonoid.mem_range_of_nsmul_mem_range
    (q + GrothendieckAddGroup.of (θ p₁)) hN ⟨_, hz.symm⟩
  obtain ⟨a, b, rfl⟩ := gg_exists y
  have hg' : (QuotientAddGroup.mk (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b, q) :
      Gam θ ϑ) = QuotientAddGroup.mk (GrothendieckAddGroup.of a -
        GrothendieckAddGroup.of (b + ϑ p₁), GrothendieckAddGroup.of q₁) := by
    rw [QuotientAddGroup.eq]
    refine ⟨-GrothendieckAddGroup.of p₁, ?_⟩
    simp only [AddMonoidHom.prod_apply, map_neg, lift_of_apply', AddMonoidHom.comp_apply,
      AddMonoidHom.neg_apply, neg_neg, Prod.neg_mk, Prod.mk_add_mk, map_add]
    refine Prod.ext ?_ ?_
    · simp only
      abel
    · simp only
      rw [hq₁]
      abel
  obtain ⟨m, c, hmc⟩ := exists_nsmul_one_eq_add' (b + ϑ p₁)
  refine ⟨m, ?_⟩
  have : (QuotientAddGroup.mk (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b, q) :
      Gam θ ϑ) + m • uu θ ϑ = QuotientAddGroup.mk (GrothendieckAddGroup.of (a + c),
        GrothendieckAddGroup.of q₁) := by
    rw [hg', uu, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, Prod.mk_add_mk, ← map_nsmul, hmc, map_add]
      abel
    · simp
  rw [this]
  exact mk_mem_q0 θ ϑ _ _

/-- The image of `φ` is the span of the monomials `χ^g`, `g ∈ Q₀`. -/
private theorem mem_range_iff {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    [IsScalarTower k k[P] k[ι →₀ ℕ]] [IsScalarTower k k[P] k[Q]]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))
    (φ : k[ι →₀ ℕ] ⊗[k[P]] k[Q] →ₐ[k] k[Gam θ ϑ])
    (hφ : ∀ (y : ι →₀ ℕ) (q : Q),
      φ ((single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]] (single q (1 : k) : k[Q])) =
        single (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q)) 1)
    (a : k[Gam θ ϑ]) : a ∈ φ.range ↔ a ∈ supported k k (q0 θ ϑ : Set (Gam θ ϑ)) := by
  constructor
  · rintro ⟨x, rfl⟩
    change φ x ∈ supported k k (q0 θ ϑ : Set (Gam θ ϑ))
    have hmon : ∀ (y : ι →₀ ℕ) (q : Q),
        φ ((single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]] (single q (1 : k) : k[Q])) ∈
          supported k k (q0 θ ϑ : Set (Gam θ ϑ)) := by
      intro y q
      rw [hφ]
      exact single_mem_supported' (mk_mem_q0 θ ϑ y q) 1
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      induction f using AddMonoidAlgebra.induction_on generalizing g
      · rename_i m
        induction g using AddMonoidAlgebra.induction_on
        · rename_i n
          rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd, toAdd_ofAdd]
          exact hmon m n
        · rename_i x y hx hy
          rw [TensorProduct.tmul_add, map_add]
          exact add_mem hx hy
        · rename_i r x hx
          rw [TensorProduct.tmul_smul, map_smul]
          exact Submodule.smul_mem _ r hx
      · rename_i x y hx hy
        rw [TensorProduct.add_tmul, map_add]
        exact add_mem (hx g) (hy g)
      · rename_i r x hx
        rw [← TensorProduct.smul_tmul', map_smul]
        exact Submodule.smul_mem _ r (hx g)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  · intro ha
    have : supported k k (q0 θ ϑ : Set (Gam θ ϑ)) ≤ Subalgebra.toSubmodule φ.range := by
      rw [supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨g, ⟨⟨y, q⟩, rfl⟩, rfl⟩
      exact ⟨_, hφ y q⟩
    exact this ha

/-- The map `ℕ^ι × Q → Γ_f`. -/
private noncomputable def piMap {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) :
    (ι →₀ ℕ) × Q →+ Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ) :=
  (QuotientAddGroup.mk' _).comp ((QuotientAddGroup.mk' _).comp
    (GrothendieckAddGroup.of.prodMap GrothendieckAddGroup.of))

/-- The saturated pushout `Q''` as a submonoid of `Γ_f`. -/
private noncomputable def satSub {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) :
    AddSubmonoid (Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ)) :=
  { carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ AddMonoidHom.mrange (piMap θ ϑ)}
    zero_mem' := ⟨1, one_ne_zero, by simpa using (AddMonoidHom.mrange (piMap θ ϑ)).zero_mem⟩
    add_mem' := by
      rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
      refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
      rw [smul_add, mul_comm m n, mul_smul, mul_comm n m, mul_smul]
      exact (AddMonoidHom.mrange (piMap θ ϑ)).add_mem
        ((AddMonoidHom.mrange (piMap θ ϑ)).nsmul_mem hx n)
        ((AddMonoidHom.mrange (piMap θ ϑ)).nsmul_mem hy m) }

private theorem mem_satSub_iff {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) (x : Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ)) :
    x ∈ satSub θ ϑ ↔ ∃ n : ℕ, n ≠ 0 ∧ ∃ q ∈ q0 θ ϑ, n • x = QuotientAddGroup.mk q := by
  constructor
  · rintro ⟨n, hn, z, hz⟩
    exact ⟨n, hn, _, ⟨z, rfl⟩, hz.symm⟩
  · rintro ⟨n, hn, q, ⟨z, rfl⟩, h⟩
    exact ⟨n, hn, z, h.symm⟩

private theorem mk_mem_satSub {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) (y : ι →₀ ℕ) (q : Q) :
    (QuotientAddGroup.mk (QuotientAddGroup.mk (GrothendieckAddGroup.of y,
      GrothendieckAddGroup.of q) : Gam θ ϑ) : Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ)) ∈
      satSub θ ϑ :=
  (mem_satSub_iff θ ϑ _).2 ⟨1, one_ne_zero, _, mk_mem_q0 θ ϑ y q, by simp⟩

private theorem finite_torsion (G : Type*) [AddCommGroup G] [hG : AddGroup.FG G] :
    Finite (AddCommGroup.torsion G) := by
  haveI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 hG
  haveI : Module.Finite ℤ (AddCommGroup.torsion G) := by
    have : Module.Finite ℤ (AddSubgroup.toIntSubmodule (AddCommGroup.torsion G)) := inferInstance
    exact this
  haveI : AddGroup.FG (AddCommGroup.torsion G) := Module.Finite.iff_addGroup_fg.1 inferInstance
  apply AddCommGroup.finite_of_fg_torsion
  intro x
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ((AddCommGroup.mem_torsion _).1 x.2)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, Subtype.ext (by simpa using h)⟩

end Bridge

end IntClosAux

private theorem pt_domain_closed {k : Type*} [Field k] {P Q ι : Type u} [AddCommMonoid P]
    [AddCommMonoid Q] [IsToricAddMonoid Q] [Finite ι] (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) :
    IsDomain k[(saturatedPushout θ ϑ).pt] ∧ IsIntegrallyClosed k[(saturatedPushout θ ϑ).pt] := by
  haveI : AddMonoid.FG Q := inferInstance
  haveI : AddMonoid.FG (ι →₀ ℕ) := AddCommMonoid.fg_of_wellQuasiOrderedLE
  have htoric : IsToricAddMonoid (saturatedPushout θ ϑ).pt :=
    isToricAddMonoid_saturatedPushout θ ϑ
  have := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k
    (saturatedPushout θ ϑ).pt
  exact ⟨this.1, this.2.2⟩

private theorem satSub_domain_closed {k : Type*} [Field k] {P Q ι : Type u} [AddCommMonoid P]
    [AddCommMonoid Q] [IsToricAddMonoid Q] [Finite ι] (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) :
    IsDomain k[IntClosAux.satSub θ ϑ] ∧ IsIntegrallyClosed k[IntClosAux.satSub θ ϑ] :=
  pt_domain_closed θ ϑ

/-- The statement of the normalization, with `Q''` presented as a submonoid of `Γ_f`. -/
private theorem main_aux {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {P Q ι : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    [IsToricAddMonoid Q] [Finite ι] (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))
    [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    [IsScalarTower k k[P] k[ι →₀ ℕ]] [IsScalarTower k k[P] k[Q]]
    (φ : k[ι →₀ ℕ] ⊗[k[P]] k[Q] →ₐ[k]
      k[(GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range])
    (hφ : ∀ (y : ι →₀ ℕ) (q : Q),
      φ ((AddMonoidAlgebra.single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (AddMonoidAlgebra.single q (1 : k) : k[Q])) =
        AddMonoidAlgebra.single
          (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q)) 1)
    (κ' : AddChar (AddCommGroup.torsion
        ((GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
          ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
            (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range)) k →
      AddChar ((GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range) k)
    (hκ' : ∀ κ (t : AddCommGroup.torsion _), κ' κ t = κ t) :
    ∃ e : integralClosure φ.range (FractionRing φ.range) ≃ₐ[k]
        (AddChar (AddCommGroup.torsion
          ((GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
            ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
              (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range)) k →
          k[IntClosAux.satSub θ ϑ]),
      ∀ (y : ι →₀ ℕ) (q : Q),
        e (algebraMap φ.range (integralClosure φ.range (FractionRing φ.range))
            ⟨φ ((AddMonoidAlgebra.single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
              (AddMonoidAlgebra.single q (1 : k) : k[Q])), AlgHom.mem_range_self _ _⟩) =
          fun κ ↦ AddMonoidAlgebra.single
            (⟨QuotientAddGroup.mk (QuotientAddGroup.mk
                (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q)),
              IntClosAux.mk_mem_satSub θ ϑ y q⟩ : IntClosAux.satSub θ ϑ)
            (κ' κ (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q))) := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  haveI : AddMonoid.FG Q := inferInstance
  haveI : AddMonoid.FG (ι →₀ ℕ) := AddCommMonoid.fg_of_wellQuasiOrderedLE
  haveI hfg : AddGroup.FG (IntClosAux.Gam θ ϑ) := inferInstance
  haveI : Finite (AddCommGroup.torsion (IntClosAux.Gam θ ϑ)) := IntClosAux.finite_torsion _
  have h := satSub_domain_closed (k := k) θ ϑ
  let D : IntClosAux.Data (IntClosAux.Gam θ ϑ) :=
    { Q0 := IntClosAux.q0 θ ϑ
      u := IntClosAux.uu θ ϑ
      Sbar := IntClosAux.satSub θ ϑ
      hu := IntClosAux.uu_mem θ ϑ
      hstar := IntClosAux.hstar_gam θ ϑ
      hS := IntClosAux.mem_satSub_iff θ ϑ }
  haveI : IsDomain k[D.Sbar] := h.1
  haveI : IsIntegrallyClosed k[D.Sbar] := h.2
  have key := IntClosAux.exists_algEquiv_of_data D κ' hκ' φ.range
    (fun a => IntClosAux.mem_range_iff θ ϑ φ hφ a)
  refine key.elim fun e he => ⟨e, fun y q => ?_⟩
  have hmem : (single (QuotientAddGroup.mk (GrothendieckAddGroup.of y,
      GrothendieckAddGroup.of q)) (1 : k) : k[IntClosAux.Gam θ ϑ]) ∈ φ.range :=
    ⟨_, hφ y q⟩
  have hsub : (⟨φ ((single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]] (single q (1 : k) : k[Q])),
      AlgHom.mem_range_self _ _⟩ : φ.range) = ⟨_, hmem⟩ := Subtype.ext (hφ y q)
  have h2 := he _ (IntClosAux.mk_mem_q0 θ ϑ y q) hmem
  have h3 := congrArg (fun z : φ.range =>
    e (algebraMap φ.range (integralClosure φ.range (FractionRing φ.range)) z)) hsub
  exact h3.trans h2

private theorem inr_add_inl {P Q ι : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) (y : ι →₀ ℕ) (q : Q) :
    ((saturatedPushout θ ϑ).inr.hom y + (saturatedPushout θ ϑ).inl.hom q :
      (saturatedPushout θ ϑ).pt) =
      ((⟨QuotientAddGroup.mk (QuotientAddGroup.mk
          (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q)),
        IntClosAux.mk_mem_satSub θ ϑ y q⟩ : IntClosAux.satSub θ ϑ) :
        (saturatedPushout θ ϑ).pt) := by
  apply Subtype.ext
  show IntClosAux.piMap θ ϑ (y, 0) + IntClosAux.piMap θ ϑ (0, q) = IntClosAux.piMap θ ϑ (y, q)
  rw [← map_add]
  congr 1
  ext <;> simp

end Aux

/-- **The normalization of the pushout algebra.** Let `Q` be a toric monoid, `θ : P → Q`,
`ϑ : P → ℕ^ι` (`ι` finite), `Γ = ((ℕ^ι)ᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}` and `(Q'', θ'', ι)` the
saturated pushout of `(θ, ϑ)`. Let `Ā ⊆ k[Γ]` be the image of `k[ℕ^ι] ⊗_{k[P]} k[Q]` under
`χ^y ⊗ χ^q ↦ χ^{[(y, q)]}`, and `κ' κ : Γ → kˣ` an extension of each character `κ` of the
torsion subgroup `Γₜ`. Then the integral closure of `Ā` in its total ring of fractions is
isomorphic to `∏_κ k[Q'']` as an `Ā`-algebra, `Ā` acting on the `κ`-th factor by
`χ^{[(y, q)]} ↦ κ̃([(y, q)]) χ^{θ''(y) + ι(q)}`. -/
@[mmp "lem_tzn1_base_change_chart_integral_closure"]
public theorem exists_algEquiv_integralClosure_fractionRing_range {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {P Q ι : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    [IsToricAddMonoid Q] [Finite ι] (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))
    [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    [IsScalarTower k k[P] k[ι →₀ ℕ]] [IsScalarTower k k[P] k[Q]]
    (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)
    (φ : k[ι →₀ ℕ] ⊗[k[P]] k[Q] →ₐ[k]
      k[(GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range])
    (hφ : ∀ (y : ι →₀ ℕ) (q : Q),
      φ ((AddMonoidAlgebra.single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (AddMonoidAlgebra.single q (1 : k) : k[Q])) =
        AddMonoidAlgebra.single
          (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q)) 1)
    (κ' : AddChar (AddCommGroup.torsion
        ((GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
          ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
            (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range)) k →
      AddChar ((GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range) k)
    (hκ' : ∀ κ (t : AddCommGroup.torsion _), κ' κ t = κ t) :
    ∃ e : integralClosure φ.range (FractionRing φ.range) ≃ₐ[k]
        (AddChar (AddCommGroup.torsion
          ((GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
            ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
              (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range)) k →
          k[(saturatedPushout θ ϑ).pt]),
      ∀ (y : ι →₀ ℕ) (q : Q),
        e (algebraMap φ.range (integralClosure φ.range (FractionRing φ.range))
            ⟨φ ((AddMonoidAlgebra.single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
              (AddMonoidAlgebra.single q (1 : k) : k[Q])), AlgHom.mem_range_self _ _⟩) =
          fun κ ↦ AddMonoidAlgebra.single
            ((saturatedPushout θ ϑ).inr.hom y + (saturatedPushout θ ϑ).inl.hom q)
            (κ' κ (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q))) := by
  have key := main_aux θ ϑ φ hφ κ' hκ'
  let eqv : IntClosAux.satSub θ ϑ ≃+ (saturatedPushout θ ϑ).pt := AddEquiv.refl _
  refine key.elim fun e he => ⟨e.trans (AlgEquiv.piCongrRight fun _ =>
    AddMonoidAlgebra.domCongr k k eqv), fun y q => ?_⟩
  rw [AlgEquiv.trans_apply, he y q]
  funext κ
  rw [AlgEquiv.piCongrRight_apply, AddMonoidAlgebra.domCongr_single]
  have h3 := inr_add_inl θ ϑ y q
  rw [h3]
  rfl

end MMP
