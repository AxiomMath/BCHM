module
public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.TensorProduct.Basic
public import MMP.Attr
public import MMP.Formalized.def_tzn1_base_change_chart_saturated_pushout

/-!
# The localized pushout algebra embeds in the group algebra

Let `θ : P → Q` and `ϑ : P → ℕ^ι` be homomorphisms of commutative monoids, with `ι` finite, and
let `Γ` be the quotient of `(ℕ^ι)ᵍᵖ × Qᵍᵖ` by the subgroup `{(ϑᵍᵖ v, -θᵍᵖ v) : v ∈ Pᵍᵖ}`, with
classes `[(y, q)]`; this is the group underlying the saturated pushout `saturatedPushout θ ϑ`. Let
`A = k[ℕ^ι] ⊗_{k[P]} k[Q]`, formed with the homomorphisms induced by `ϑ` and `θ`, and
`v = χ^{∑ᵢ eᵢ} ⊗ 1`, with `eᵢ` the standard basis of `ℕ^ι`. If `Q` is cancellative, the `k`-algebra
homomorphism `A[v⁻¹] → k[Γ]`, `χ^y ⊗ χ^q ↦ χ^{[(y, q)]}`, is injective.

## Main results

* `injective_localizationAway_tensorProduct_addMonoidAlgebra`: the injectivity of `A[v⁻¹] → k[Γ]`.

## Implementation notes

* Abramovich and Karu work over `ℂ` with `P = ℕ^r`, `Q` toric and `θᵍᵖ` injective. Injectivity
  holds over any commutative ring `k`, for any commutative monoid `P`, as soon as `Q` is
  cancellative: `A[v⁻¹]` is the monoid algebra of the pushout `ℤ^ι ⊔_P Q`, which is the quotient
  of the cancellative monoid `ℤ^ι × Q_θ` (with `Q_θ` the localization of `Q` at `θ(P)`) by the
  free translation action of the group `Pᵍᵖ`, hence cancellative with group completion `Γ`.
* The algebra structures `k[P] → k[ℕ^ι]` and `k[P] → k[Q]` are taken as instances, together with
  the equations identifying their structure maps with `AddMonoidAlgebra.mapDomainRingHom` of `ϑ`
  and `θ`, and the scalar towers over `k`.
* The homomorphism `A[v⁻¹] → k[Γ]` is any `k`-algebra homomorphism `φ` with
  `χ^y ⊗ χ^q ↦ χ^{[(y, q)]}` on the monomials; these values determine it.
* The proof shows that two monomials `χ^y ⊗ χ^q`, `χ^{y'} ⊗ χ^{q'}` with the same class in `Γ`
  agree after multiplication by a power of `v`. Hence they have the same image in `A[v⁻¹]`, and
  `φ` has a `k`-linear left inverse `k[Γ] → A[v⁻¹]` on the image of `A`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

open scoped AddMonoidAlgebra TensorProduct
open Algebra

namespace MMP

private theorem exists_of_add {M : Type*} [AddCommMonoid M] (x : GrothendieckAddGroup M) :
    ∃ a b : M, x + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  induction x using AddLocalization.induction_on with
  | H y =>
    refine ⟨y.1, y.2.1, ?_⟩
    have := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).mk'_spec y.1 y.2
    rwa [← AddLocalization.mk_eq_addMonoidOf_mk'] at this

private theorem lift_of_apply {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G)
    (m : M) : GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m := by
  have := congrArg (fun g : M →+ G => g m) (GrothendieckAddGroup.lift.symm_apply_apply f)
  exact this

private theorem key_group {P R Q : Type*} [AddCommMonoid P] [AddCommMonoid R] [IsCancelAdd R]
    [AddCommMonoid Q] [IsCancelAdd Q] (ϑ : P →+ R) (θ : P →+ Q) (y y' : R) (q q' : Q)
    (h : (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q) :
        (GrothendieckAddGroup R × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range) =
      QuotientAddGroup.mk (GrothendieckAddGroup.of y', GrothendieckAddGroup.of q')) :
    ∃ p₁ p₂ : P, y' + ϑ p₂ = y + ϑ p₁ ∧ q + θ p₂ = q' + θ p₁ := by
  rw [QuotientAddGroup.eq] at h
  obtain ⟨w, hw⟩ := h
  obtain ⟨p₁, p₂, hp⟩ := exists_of_add w
  simp only [AddMonoidHom.prod_apply, Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq] at hw
  have h1 := congrArg (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)) hp
  have h2 := congrArg (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ)) hp
  rw [map_add, lift_of_apply, lift_of_apply, hw.1] at h1
  rw [map_add, lift_of_apply, lift_of_apply] at h2
  have h2' := hw.2
  simp only [AddMonoidHom.neg_apply] at h2'
  rw [neg_eq_iff_eq_neg] at h2'
  rw [h2'] at h2
  refine ⟨p₁, p₂, ?_, ?_⟩
  · apply GrothendieckAddGroup.of_injective
    simp only [AddMonoidHom.comp_apply] at h1
    rw [map_add, map_add]
    calc _ = GrothendieckAddGroup.of y + (-GrothendieckAddGroup.of y +
          GrothendieckAddGroup.of y' + GrothendieckAddGroup.of (ϑ p₂)) := by abel
      _ = _ := by rw [h1]
  · apply GrothendieckAddGroup.of_injective
    simp only [AddMonoidHom.comp_apply] at h2
    rw [map_add, map_add]
    calc _ = GrothendieckAddGroup.of q' + (-(-GrothendieckAddGroup.of q +
          GrothendieckAddGroup.of q') + GrothendieckAddGroup.of (θ p₂)) := by abel
      _ = _ := by rw [h2]

private theorem exists_nsmul_one_eq_add {ι : Type*} [Fintype ι] (x : ι →₀ ℕ) :
    ∃ (m : ℕ) (r : ι →₀ ℕ), m • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) = x + r := by
  classical
  refine ⟨∑ i, x i, ?_⟩
  have hle : x ≤ (∑ i, x i) • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) := by
    intro i
    simp only [Finsupp.smul_apply, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul, mul_one]
    exact Finset.single_le_sum (f := ⇑x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact exists_add_of_le hle

/-- The group `Γ = ((ℕ^ι)ᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}`. -/
private abbrev Gam {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q)
    (ϑ : P →+ (ι →₀ ℕ)) : Type _ :=
  (GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
    ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
      (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range

/-- The element `v = χ^{∑ᵢ eᵢ} ⊗ 1` of `k[ℕ^ι] ⊗_{k[P]} k[Q]`. -/
private noncomputable abbrev chartV (k P Q ι : Type*) [CommRing k] [AddCommMonoid P]
    [AddCommMonoid Q] [Fintype ι] [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]] :
    k[ι →₀ ℕ] ⊗[k[P]] k[Q] :=
  (AddMonoidAlgebra.single (∑ i, Finsupp.single i 1 : ι →₀ ℕ) (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
    (1 : k[Q])

section

variable {k : Type*} [CommRing k] {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]

private theorem smul_single_one {N : Type*} [AddCommMonoid N] [Algebra k[P] k[N]] (f : P →+ N)
    (hf : algebraMap k[P] k[N] = AddMonoidAlgebra.mapDomainRingHom k f)
    (p : P) (a : N) :
    (AddMonoidAlgebra.single p (1 : k) : k[P]) • (AddMonoidAlgebra.single a (1 : k) : k[N]) =
      AddMonoidAlgebra.single (f p + a) 1 := by
  rw [Algebra.smul_def, hf]
  simp [AddMonoidAlgebra.single_mul_single]

private theorem single_add_tmul_eq (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))
    [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)
    (a : ι →₀ ℕ) (b : Q) (p : P) :
    (AddMonoidAlgebra.single (a + ϑ p) (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
        (AddMonoidAlgebra.single b (1 : k) : k[Q]) =
      (AddMonoidAlgebra.single a (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
        (AddMonoidAlgebra.single (b + θ p) (1 : k) : k[Q]) := by
  have h1 := smul_single_one ϑ hϑ p a
  have h2 := smul_single_one θ hθ p b
  rw [add_comm a, ← h1, add_comm b, ← h2, TensorProduct.smul_tmul]

private theorem key_tmul [Fintype ι] [IsCancelAdd Q] (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))
    [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)
    (y y' : ι →₀ ℕ) (q q' : Q)
    (h : (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q) :
        (GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range) =
      QuotientAddGroup.mk (GrothendieckAddGroup.of y', GrothendieckAddGroup.of q')) :
    ∃ m : ℕ, (AddMonoidAlgebra.single (m • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) + y) (1 : k) :
          k[ι →₀ ℕ]) ⊗ₜ[k[P]] (AddMonoidAlgebra.single q (1 : k) : k[Q]) =
      (AddMonoidAlgebra.single (m • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) + y') (1 : k) :
          k[ι →₀ ℕ]) ⊗ₜ[k[P]] (AddMonoidAlgebra.single q' (1 : k) : k[Q]) := by
  obtain ⟨p₁, p₂, hy, hq⟩ := key_group ϑ θ y y' q q' h
  obtain ⟨m, r, hr⟩ := exists_nsmul_one_eq_add (ϑ p₂)
  refine ⟨m, ?_⟩
  have e1 : m • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) + y = (y + r) + ϑ p₂ := by
    rw [hr]; abel
  have e2 : m • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) + y' = (y + r) + ϑ p₁ := by
    rw [hr]
    calc ϑ p₂ + r + y' = (y' + ϑ p₂) + r := by abel
      _ = _ := by rw [hy]; abel
  rw [e1, e2, single_add_tmul_eq θ ϑ hϑ hθ, single_add_tmul_eq θ ϑ hϑ hθ, hq]

private theorem single_nsmul_tmul [Fintype ι] (m : ℕ) (a : ι →₀ ℕ) (b : Q)
    [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]] :
    (AddMonoidAlgebra.single (m • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) + a) (1 : k) :
          k[ι →₀ ℕ]) ⊗ₜ[k[P]] (AddMonoidAlgebra.single b (1 : k) : k[Q]) =
      ((AddMonoidAlgebra.single (∑ i, Finsupp.single i 1 : ι →₀ ℕ) (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (1 : k[Q])) ^ m *
        ((AddMonoidAlgebra.single a (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (AddMonoidAlgebra.single b (1 : k) : k[Q])) := by
  rw [Algebra.TensorProduct.tmul_pow, one_pow, AddMonoidAlgebra.single_pow,
    Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, one_mul, one_pow,
    one_mul]

private theorem exists_linearMap_single {X Γ B : Type*} [AddCommGroup Γ]
    [AddCommMonoid B] [Module k B] (f : X → Γ) (T : X → B) (h : ∀ x x', f x = f x' → T x = T x') :
    ∃ Λ : k[Γ] →ₗ[k] B, ∀ x, Λ (AddMonoidAlgebra.single (f x) (1 : k)) = T x := by
  classical
  let τ : Γ → B := fun γ => if hγ : ∃ x, f x = γ then T hγ.choose else 0
  let L : k[Γ] →ₗ[k] B :=
    { toFun := (fun a => Finsupp.linearCombination k τ (AddMonoidAlgebra.coeff a))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  refine ⟨L, fun x => ?_⟩
  have hx : ∃ x', f x' = f x := ⟨x, rfl⟩
  change Finsupp.linearCombination k τ (AddMonoidAlgebra.coeff _) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single, one_smul]
  simp only [τ, dif_pos hx]
  exact h _ _ hx.choose_spec

private theorem inj_aux {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (v : A)
    [IsLocalization.Away v B] {Γ : Type*} [AddCommGroup Γ] (φ : B →ₐ[k] k[Γ])
    (Λ : k[Γ] →ₗ[k] B)
    (hΛ : ∀ a : A, Λ (φ (algebraMap A B a)) = algebraMap A B a) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers v) x
  have h1 : φ (algebraMap A B a) = 0 := by
    rw [← hs, map_mul, hx, zero_mul]
  have h2 : algebraMap A B a = 0 := by rw [← hΛ a, h1, map_zero]
  have h3 : x * algebraMap A B s = 0 := hs.trans h2
  exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units B s)).1 h3

private theorem algebraMap_chartV_eq [Fintype ι] [IsCancelAdd Q] (θ : P →+ Q)
    (ϑ : P →+ (ι →₀ ℕ)) [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)
    (z z' : (ι →₀ ℕ) × Q)
    (h : (QuotientAddGroup.mk (GrothendieckAddGroup.of z.1, GrothendieckAddGroup.of z.2) :
        Gam θ ϑ) =
      QuotientAddGroup.mk (GrothendieckAddGroup.of z'.1, GrothendieckAddGroup.of z'.2)) :
    algebraMap _ (Localization.Away (chartV k P Q ι))
        ((AddMonoidAlgebra.single z.1 (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (AddMonoidAlgebra.single z.2 (1 : k) : k[Q])) =
      algebraMap _ (Localization.Away (chartV k P Q ι))
        ((AddMonoidAlgebra.single z'.1 (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (AddMonoidAlgebra.single z'.2 (1 : k) : k[Q])) := by
  obtain ⟨m, hm⟩ := key_tmul θ ϑ hϑ hθ z.1 z'.1 z.2 z'.2 h
  rw [single_nsmul_tmul, single_nsmul_tmul] at hm
  have hu := (IsLocalization.map_units (Localization.Away (chartV k P Q ι))
    (⟨_, Submonoid.mem_powers (chartV k P Q ι)⟩ : Submonoid.powers _)).pow m
  have := congrArg (algebraMap _ (Localization.Away (chartV k P Q ι))) hm
  rw [map_mul, map_mul, map_pow] at this
  exact (hu.mul_right_inj).1 this

private theorem algebraMap_smul_chartV [Fintype ι] [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    [IsScalarTower k k[P] k[ι →₀ ℕ]] [IsScalarTower k k[P] k[Q]]
    (r : k) (a : k[ι →₀ ℕ] ⊗[k[P]] k[Q]) :
    algebraMap _ (Localization.Away (chartV k P Q ι)) (r • a) =
      r • algebraMap _ (Localization.Away (chartV k P Q ι)) a :=
  map_smul (IsScalarTower.toAlgHom k (k[ι →₀ ℕ] ⊗[k[P]] k[Q])
    (Localization.Away (chartV k P Q ι))) r a

end

/-- Let `A = k[ℕ^ι] ⊗_{k[P]} k[Q]`, formed with `ϑ : P → ℕ^ι` and `θ : P → Q`, and
`v = χ^{∑ᵢ eᵢ} ⊗ 1`, with `eᵢ` the standard basis of `ℕ^ι`. If `Q` is cancellative, then the
`k`-algebra homomorphism `A[v⁻¹] → k[Γ]`, `χ^y ⊗ χ^q ↦ χ^{[(y, q)]}`, is injective, where
`Γ = ((ℕ^ι)ᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}`. -/
@[mmp "lem_tzn1_base_change_chart_localized_pushout"]
public theorem injective_localizationAway_tensorProduct_addMonoidAlgebra {k : Type*} [CommRing k]
    {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] [IsCancelAdd Q] [Fintype ι]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))
    [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    [IsScalarTower k k[P] k[ι →₀ ℕ]] [IsScalarTower k k[P] k[Q]]
    (hϑ : algebraMap k[P] k[ι →₀ ℕ] = AddMonoidAlgebra.mapDomainRingHom k ϑ)
    (hθ : algebraMap k[P] k[Q] = AddMonoidAlgebra.mapDomainRingHom k θ)
    (φ : Localization.Away
        ((AddMonoidAlgebra.single (∑ i, Finsupp.single i 1 : ι →₀ ℕ) (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (1 : k[Q])) →ₐ[k]
      k[(GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
        ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
          (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range])
    (hφ : ∀ (y : ι →₀ ℕ) (q : Q), φ (algebraMap _ _
        ((AddMonoidAlgebra.single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (AddMonoidAlgebra.single q (1 : k) : k[Q]))) =
      AddMonoidAlgebra.single
        (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q)) 1) :
    Function.Injective φ := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_single (k := k)
    (fun z : (ι →₀ ℕ) × Q => (QuotientAddGroup.mk
      (GrothendieckAddGroup.of z.1, GrothendieckAddGroup.of z.2) : Gam θ ϑ))
    (fun z : (ι →₀ ℕ) × Q => algebraMap _ (Localization.Away (chartV k P Q ι))
        ((AddMonoidAlgebra.single z.1 (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]]
          (AddMonoidAlgebra.single z.2 (1 : k) : k[Q])))
    (algebraMap_chartV_eq θ ϑ hϑ hθ)
  refine inj_aux (chartV k P Q ι) φ Λ ?_
  intro a
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    induction f using AddMonoidAlgebra.induction_on generalizing g
    · rename_i m
      induction g using AddMonoidAlgebra.induction_on
      · rename_i n
        rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd, toAdd_ofAdd]
        rw [hφ]
        exact hΛ (m, n)
      · rename_i x y hx hy
        simp only [TensorProduct.tmul_add, map_add, hx, hy]
      · rename_i r x hx
        simp only [TensorProduct.tmul_smul, algebraMap_smul_chartV, map_smul, hx]
    · rename_i x y hx hy
      simp only [TensorProduct.add_tmul, map_add, hx g, hy g]
    · rename_i r x hx
      simp only [← TensorProduct.smul_tmul', algebraMap_smul_chartV, map_smul, hx g]
  | add x y hx hy => simp only [map_add, hx, hy]

end MMP

end
