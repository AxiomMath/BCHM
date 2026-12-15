module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.DiagonalizableAction.ActionGrading

/-!
# Invariants of a graded slice

Let `M` be a commutative group (for a split torus `T`, the character group `X(T)`) and let the
diagonalizable group `D(M) = Spec k[M]` act on `Spec A` for a commutative `k`-algebra `A`, with
graded pieces `A_χ = homogeneousSections χ (Spec A) ⊤`. Let `χ_i ∈ M` be linearly
independent characters spanning `Λ ⊆ M`, and let `f_i ∈ A_{χ_i}` be units. The quotient
`Ā = A ⧸ (f_i - 1)` inherits a grading by `M ⧸ Λ`, whose piece in degree `c` is the image of
`⨁_{χ ∈ c} A_χ`; in particular `Ā_{0̄}` is the image of `⨁_{χ ∈ Λ} A_χ`. The natural map
`A_0 → Ā_{0̄}` is an isomorphism.

## Main results

* `injOn_mk_homogeneousSections_zero_and_map_eq`: the quotient map `A → A ⧸ (f_i - 1)` is injective
  on `A_0`, and the image of `A_0` is the image of `⨆_{χ ∈ Λ} A_χ`.

## Implementation notes

* As for `homogeneousSections`, the action is a `CategoryTheory.ModObj` structure of `Spec k[M]` on
  `Spec A`, both viewed over `Spec k`, and the graded pieces are transported to `A` along
  `Γ(Spec A, ⊤) ≅ A` (`AlgebraicGeometry.Scheme.ΓSpecIso`).
* The induced `M ⧸ Λ`-grading of `Ā` is not constructed: only its degree-`0̄` piece is used, and
  it is the image of `⨆_{χ ∈ Λ} A_χ`, which is `⨁_{χ ∈ Λ} A_χ` since `A = ⨁_χ A_χ`. That
  `A_0 → Ā_{0̄}` is an isomorphism is stated as injectivity of the quotient map on `A_0`
  together with equality of the images.
* Włodarczyk takes `M = X(T) ≅ ℤⁿ` and finitely many characters; here `M` is any commutative
  group, the characters form any `ℤ`-linearly independent family, and `k` is any field.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

section graded

variable {M : Type*} [AddCommGroup M] [DecidableEq M] {R : Type*} [CommRing R]
  (𝒜 : M → AddSubgroup R) [GradedRing 𝒜]

/-- A component of a graded ring element vanishing off one degree puts it in that degree. -/
private theorem mem_of_decompose_eq_zero {x : R} {i : M}
    (h : ∀ ψ, ψ ≠ i → DirectSum.decompose 𝒜 x ψ = 0) : x ∈ 𝒜 i := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  have : ∑ ψ ∈ (DirectSum.decompose 𝒜 x).support, (DirectSum.decompose 𝒜 x ψ : R) =
      (DirectSum.decompose 𝒜 x i : R) := by
    refine Finset.sum_eq_single i (fun ψ _ hψ => by simp [h ψ hψ]) (fun hi => ?_)
    have : DirectSum.decompose 𝒜 x i = 0 := by
      by_contra hne
      exact hi (DFinsupp.mem_support_iff.2 hne)
    simp [this]
  rw [this]
  exact (DirectSum.decompose 𝒜 x i).2

/-- The inverse of a homogeneous unit of a graded ring is homogeneous of the opposite degree. -/
private theorem inv_mem_of_mem {u : Rˣ} {χ : M} (hu : (u : R) ∈ 𝒜 χ) :
    ((u⁻¹ : Rˣ) : R) ∈ 𝒜 (-χ) := by
  refine mem_of_decompose_eq_zero 𝒜 fun ψ hψ => ?_
  have h1 : (DirectSum.decompose 𝒜 (1 : R) (χ + ψ) : R) = 0 :=
    DirectSum.decompose_of_mem_ne 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜)) (by
      intro h
      apply hψ
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h.symm)
  have h2 : (DirectSum.decompose 𝒜 ((u : R) * ((u⁻¹ : Rˣ) : R)) (χ + ψ) : R) =
      (u : R) * (DirectSum.decompose 𝒜 ((u⁻¹ : Rˣ) : R) ψ : R) :=
    DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hu
  rw [Units.mul_inv] at h2
  rw [h1] at h2
  have h3 : (DirectSum.decompose 𝒜 ((u⁻¹ : Rˣ) : R) ψ : R) = 0 := by
    have := congrArg (fun y => ((u⁻¹ : Rˣ) : R) * y) h2
    simpa [← mul_assoc] using this.symm
  exact Subtype.ext h3

private theorem zpow_mem_of_mem {u : Rˣ} {χ : M} (hu : (u : R) ∈ 𝒜 χ) (n : ℤ) :
    ((u ^ n : Rˣ) : R) ∈ 𝒜 (n • χ) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, natCast_zsmul]
    exact SetLike.pow_mem_graded m hu
  · rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul]
    refine inv_mem_of_mem 𝒜 ?_
    rw [Units.val_pow_eq_pow_val]
    exact SetLike.pow_mem_graded m hu

/-- In a ring graded by a commutative group, let `f_i` be units homogeneous of linearly independent
degrees `χ_i`. Then the quotient by `(f_i - 1)` is injective on the degree-`0` piece, and the image
of the degree-`0` piece is the image of the sum of the pieces in the span of the `χ_i`. -/
private theorem injOn_and_map_eq_of_graded {ι : Type*} {χ : ι → M}
    (hχ : LinearIndependent ℤ χ) {f : ι → R} (hunit : ∀ i, IsUnit (f i))
    (hf : ∀ i, f i ∈ 𝒜 (χ i)) :
    Set.InjOn (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ f i - 1))).toAddMonoidHom
        (𝒜 0) ∧
      (𝒜 0).map (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ f i - 1))).toAddMonoidHom =
        (⨆ ψ ∈ AddSubgroup.closure (Set.range χ), 𝒜 ψ).map
          (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ f i - 1))).toAddMonoidHom := by
  classical
  set I : Ideal R := Ideal.span (Set.range fun i ↦ f i - 1) with hI
  let u : ι → Rˣ := fun i => (hunit i).unit
  have hu : ∀ i, ((u i : Rˣ) : R) = f i := fun i => IsUnit.unit_spec _
  let e : (ι →₀ ℤ) → Rˣ := fun c => c.prod fun i n => (u i) ^ n
  have e_zero : e 0 = 1 := Finsupp.prod_zero_index
  have e_add : ∀ c c', e (c + c') = e c * e c' := fun c c' =>
    Finsupp.prod_add_index' (fun i => zpow_zero _) (fun i a b => zpow_add _ _ _)
  have e_single : ∀ i n, e (Finsupp.single i n) = u i ^ n := fun i n =>
    Finsupp.prod_single_index (zpow_zero _)
  let ϕ : (ι →₀ ℤ) →+ M := (Finsupp.linearCombination ℤ χ).toAddMonoidHom
  have ϕ_single : ∀ i n, ϕ (Finsupp.single i n) = n • χ i := by
    intro i n
    simp [ϕ]
  have ϕ_inj : Function.Injective ϕ := hχ
  have e_mem : ∀ c, ((e c : Rˣ) : R) ∈ 𝒜 (ϕ c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rw [e_zero, map_zero]; exact SetLike.GradedOne.one_mem
    | add c c' hc hc' =>
      rw [e_add, map_add, Units.val_mul]
      exact SetLike.mul_mem_graded hc hc'
    | single i n =>
      rw [e_single, ϕ_single]
      exact zpow_mem_of_mem 𝒜 (by rw [hu]; exact hf i) n
  let w : M → R := fun ψ => if h : ∃ c, ϕ c = ψ then (((e h.choose)⁻¹ : Rˣ) : R) else 0
  have w_apply : ∀ c, w (ϕ c) = (((e c)⁻¹ : Rˣ) : R) := by
    intro c
    have h : ∃ c', ϕ c' = ϕ c := ⟨c, rfl⟩
    simp only [w, dif_pos h]
    rw [ϕ_inj h.choose_spec]
  have w_zero : ∀ ψ, (¬ ∃ c, ϕ c = ψ) → w ψ = 0 := fun ψ h => by simp only [w, dif_neg h]
  let ρ : R →+ R := (DirectSum.toAddMonoid fun ψ =>
    (AddMonoidHom.mulRight (w ψ)).comp (𝒜 ψ).subtype).comp
      (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom
  have ρ_apply : ∀ ψ (x : R), x ∈ 𝒜 ψ → ρ x = x * w ψ := by
    intro ψ x hx
    simp only [ρ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      DirectSum.decomposeAddEquiv_apply]
    rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.toAddMonoid_of]
    rfl
  have ρ_mul : ∀ i x, ρ (x * f i) = ρ x := by
    intro i x
    refine DirectSum.Decomposition.inductionOn 𝒜
      (motive := fun x => ρ (x * f i) = ρ x) ?_ ?_ ?_ x
    · simp
    · intro ψ m
      have hm : (m : R) * f i ∈ 𝒜 (ψ + χ i) := SetLike.mul_mem_graded m.2 (hf i)
      by_cases h : ∃ c, ϕ c = ψ
      · obtain ⟨c, rfl⟩ := h
        rw [ρ_apply _ _ m.2, ρ_apply _ _ hm]
        have h1 : ϕ c + χ i = ϕ (c + Finsupp.single i 1) := by
          rw [map_add, ϕ_single, one_smul]
        rw [h1, w_apply, w_apply, e_add, e_single, zpow_one, mul_inv, Units.val_mul]
        have hab : ((u i : Rˣ) : R) * ((u i)⁻¹ : Rˣ) = 1 := Units.mul_inv _
        rw [← hu i]
        linear_combination ((m : R) * (((e c)⁻¹ : Rˣ) : R)) * hab
      · have hne : ¬ ∃ c, ϕ c = ψ + χ i := by
          rintro ⟨c, hc⟩
          apply h
          refine ⟨c - Finsupp.single i 1, ?_⟩
          rw [map_sub, ϕ_single, one_smul, hc, add_sub_cancel_right]
        rw [ρ_apply _ _ m.2, ρ_apply _ _ hm, w_zero _ h, w_zero _ hne]
        simp
    · intro x y hx hy
      rw [add_mul, map_add, map_add, hx, hy]
  have ρ_I : ∀ y ∈ I, ρ y = 0 := by
    intro y hy
    have hy' : y ∈ Submodule.span R (Set.range fun i ↦ f i - 1) := hy
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hy'
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_eq_mul, mul_sub, mul_one, map_sub, ρ_mul, sub_self]
  let g : R →* R ⧸ I := (Ideal.Quotient.mk I).toMonoidHom
  have hu1 : ∀ i, Units.map g (u i) = 1 := by
    intro i
    refine Units.ext ?_
    simp only [Units.coe_map, Units.val_one]
    show Ideal.Quotient.mk I ((u i : Rˣ) : R) = 1
    rw [hu, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hE : ∀ c, Units.map g (e c) = 1 := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rw [e_zero, map_one]
    | add c c' hc hc' => rw [e_add, map_mul, hc, hc', mul_one]
    | single i n => rw [e_single, map_zpow, hu1 i, one_zpow]
  have hmk : ∀ c, Ideal.Quotient.mk I (((e c)⁻¹ : Rˣ) : R) = 1 := by
    intro c
    have := congrArg Units.val (show Units.map g ((e c)⁻¹) = 1 by rw [map_inv, hE c, inv_one])
    simpa [g] using this
  have hw0 : w 0 = 1 := by
    have := w_apply 0
    rw [map_zero, e_zero] at this
    simpa using this
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hd : x - y ∈ I := Ideal.Quotient.eq.1 hxy
    have h0 := ρ_I _ hd
    have hxy0 : x - y ∈ 𝒜 0 := sub_mem hx hy
    rw [ρ_apply 0 _ hxy0, hw0, mul_one] at h0
    exact sub_eq_zero.1 h0
  · refine le_antisymm
      (AddSubgroup.map_mono (le_iSup₂_of_le 0 (zero_mem _) le_rfl)) ?_
    rw [AddSubgroup.map_le_iff_le_comap]
    refine iSup₂_le fun ψ hψ x hx => ?_
    have hψ' : ψ ∈ ϕ.range := by
      refine ((AddSubgroup.closure_le _).2 ?_) hψ
      rintro _ ⟨i, rfl⟩
      exact ⟨Finsupp.single i 1, by rw [ϕ_single, one_smul]⟩
    obtain ⟨c, rfl⟩ := hψ'
    have hmem : x * (((e c)⁻¹ : Rˣ) : R) ∈ 𝒜 0 := by
      have := SetLike.mul_mem_graded hx (inv_mem_of_mem 𝒜 (e_mem c))
      rwa [add_neg_cancel] at this
    refine ⟨x * (((e c)⁻¹ : Rˣ) : R), hmem, ?_⟩
    show Ideal.Quotient.mk I (x * (((e c)⁻¹ : Rˣ) : R)) = Ideal.Quotient.mk I x
    rw [map_mul, hmk, mul_one]

end graded

/-- Let `Spec k[M]` (`M` a commutative group) act on `Spec A`, let `χ_i ∈ M` be linearly
independent with span `Λ`, and let `f_i ∈ A_{χ_i}` be units. Then the quotient map
`A → Ā = A ⧸ (f_i - 1)` restricts to an isomorphism from the invariants `A_0` onto the
degree-`0̄` piece `Ā_{0̄}` of the induced `M ⧸ Λ`-grading, the image of `⨆_{χ ∈ Λ} A_χ`. -/
@[mmp "lem_tzn1_qt_slice_invariants"]
public theorem injOn_mk_homogeneousSections_zero_and_map_eq {k : Type u} [Field k]
    {M : Type u} [AddCommGroup M] {A : Type u} [CommRing A] [Algebra k A]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))]
    {ι : Type*} {χ : ι → M} (hχ : LinearIndependent ℤ χ) {f : ι → A} (hunit : ∀ i, IsUnit (f i))
    (hf : ∀ i, (Scheme.ΓSpecIso (.of A)).inv (f i) ∈
      homogeneousSections (χ i) ((Spec (.of A)).asOver (Spec (.of k))) ⊤) :
    let X := (Spec (.of A)).asOver (Spec (.of k))
    let 𝒜 : M → AddSubgroup A := fun ψ ↦
      (homogeneousSections ψ X ⊤).map (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom
    let Λ := AddSubgroup.closure (Set.range χ)
    let q := (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ f i - 1))).toAddMonoidHom
    Set.InjOn q (𝒜 0) ∧ (𝒜 0).map q = (⨆ ψ ∈ Λ, 𝒜 ψ).map q := by
  intro X 𝒜 Λ q
  classical
  obtain ⟨𝒜', h𝒜', hi, hg⟩ : ∃ 𝒜' : M → Submodule k A,
      (∀ ψ, (𝒜' ψ).toAddSubgroup = 𝒜 ψ) ∧ DirectSum.IsInternal 𝒜' ∧
        SetLike.GradedMonoid 𝒜' := by
    have h := (homogeneousSections_injective_and_range_eq (k := k) (M := M) A).2
    rw [Set.ext_iff] at h
    exact (h 𝒜).1 ⟨inferInstance, rfl⟩
  have hf' : ∀ i, f i ∈ 𝒜 (χ i) := fun i => ⟨_, hf i, by simp⟩
  clear_value 𝒜
  obtain rfl : 𝒜 = fun ψ => (𝒜' ψ).toAddSubgroup := funext fun ψ => (h𝒜' ψ).symm
  have hi' : DirectSum.IsInternal (fun ψ => (𝒜' ψ).toAddSubgroup) := hi
  have hg' : SetLike.GradedMonoid (fun ψ => (𝒜' ψ).toAddSubgroup) :=
    { one_mem := hg.one_mem
      mul_mem := fun _ _ _ _ hi hj => hg.mul_mem hi hj }
  haveI : GradedRing (fun ψ => (𝒜' ψ).toAddSubgroup) :=
    { toGradedMonoid := hg'
      toDecomposition := hi'.chooseDecomposition }
  exact injOn_and_map_eq_of_graded (fun ψ => (𝒜' ψ).toAddSubgroup) hχ hunit hf'

end MMP

end
