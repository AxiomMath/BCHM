module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve

/-!
Degrees of divisors on curves and their relative classes, used to test nefness on the curves of a
cone decomposition (`MMP/AlgebraicGeometry/MMP/BoundaryPolytope/NefTestConeDecomposition.lean`).
-/

@[expose] public section

namespace MMP.NefTestConeDecomposition

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Pointwise
open MMP.Mori
open scoped TensorProduct





section Helpers

variable {k : Type u} [Field k] {Y U : Scheme.{u}} [CompactSpace Y] [IsLocallyNoetherian Y] [IsNormal Y] {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY] (π : Y ⟶ U)

/-- The degree of `𝒪_Y(M + N)` on a relative class is the sum of the degrees. -/
theorem degree_divisorialSheaf_add (M N : Divisor Y) (hM : M.IsCartier)
    (hN : N.IsCartier) (z : RelativeNumericalCurveClasses sY π) :
    (haveI := (hM.add hN).isInvertibleModule_divisorialSheaf;
        RelativeNumericalCurveClasses.degree sY π (M + N).divisorialSheaf z) =
      (haveI := hM.isInvertibleModule_divisorialSheaf;
        RelativeNumericalCurveClasses.degree sY π M.divisorialSheaf z) +
      (haveI := hN.isInvertibleModule_divisorialSheaf;
        RelativeNumericalCurveClasses.degree sY π N.divisorialSheaf z) := by
  obtain ⟨Zc, rfl⟩ := relativeNumericalClass_surjective sY π z
  simp only [RelativeNumericalCurveClasses.degree_relativeNumericalClass, OneCycle.degree_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun C _ => ?_
  have h := Divisor.degreeOn_add k sY C.ι C.dim_le M N hM hN
  have e1 : ∀ (D : Divisor Y) (hD : D.IsCartier),
      (haveI := hD.isInvertibleModule_divisorialSheaf; C.degree k D.divisorialSheaf) =
        D.degreeOn k sY C.ι C.dim_le hD := fun D hD => rfl
  rw [e1 _ (hM.add hN), e1 _ hM, e1 _ hN, h]
  push_cast
  ring

/-- `M ↦ (z · 𝒪_Y(M))` as an additive map on Cartier divisors. -/
noncomputable def cartierDegree (z : RelativeNumericalCurveClasses sY π) :
    Divisor.cartierSubgroup (X := Y) →+ ℝ :=
  AddMonoidHom.mk' (fun M =>
    haveI := (Divisor.mem_cartierSubgroup.mp M.2).isInvertibleModule_divisorialSheaf
    RelativeNumericalCurveClasses.degree sY π (M : Divisor Y).divisorialSheaf z)
    fun M N => degree_divisorialSheaf_add π _ _ (Divisor.mem_cartierSubgroup.mp M.2)
      (Divisor.mem_cartierSubgroup.mp N.2) z

/-- The extension `Ca(Y) ⊗ ℝ → ℝ` of `cartierDegree`. -/
noncomputable def tensorDegree (z : RelativeNumericalCurveClasses sY π) :
    Divisor.cartierSubgroup (X := Y) ⊗[ℤ] ℝ →+ ℝ :=
  TensorProduct.liftAddHom (AddMonoidHom.mul.comp (cartierDegree π z))
    fun n M r => by simp [mul_assoc, mul_left_comm]

theorem tensorDegree_tmul (z : RelativeNumericalCurveClasses sY π)
    (M : Divisor.cartierSubgroup (X := Y)) (r : ℝ) :
    tensorDegree π z (M ⊗ₜ r) = cartierDegree π z M * r := by
  simp [tensorDegree]

/-- The degree `(z · 𝒪_Y(M))` of a Cartier divisor `M` on a relative class `z`. -/
noncomputable def degreeOf (z : RelativeNumericalCurveClasses sY π) (M : Divisor Y)
    (hM : M.IsCartier) : ℝ :=
  haveI := hM.isInvertibleModule_divisorialSheaf
  RelativeNumericalCurveClasses.degree sY π M.divisorialSheaf z

/-- Two presentations of the same `ℝ`-divisor by Cartier divisors give the same degree on every
relative class. -/
theorem sum_mul_degree_eq_of_sum_smul_eq {α β : Type*} [Fintype α] [Fintype β]
    (z : RelativeNumericalCurveClasses sY π) (c : α → ℝ) (M : α → Divisor Y)
    (hM : ∀ a, (M a).IsCartier) (c' : β → ℝ) (M' : β → Divisor Y) (hM' : ∀ b, (M' b).IsCartier)
    (h : ∑ a, c a • Divisor.toRDivisor (M a) = ∑ b, c' b • Divisor.toRDivisor (M' b)) :
    ∑ a, c a * degreeOf π z (M a) (hM a) = ∑ b, c' b * degreeOf π z (M' b) (hM' b) := by
  have ht : ∑ a, (⟨M a, Divisor.mem_cartierSubgroup.mpr (hM a)⟩ :
      Divisor.cartierSubgroup (X := Y)) ⊗ₜ[ℤ] c a =
      ∑ b, (⟨M' b, Divisor.mem_cartierSubgroup.mpr (hM' b)⟩ :
        Divisor.cartierSubgroup (X := Y)) ⊗ₜ[ℤ] c' b := by
    apply MMP.Flips.rDivisorTensorMap_cartierSubgroup_injective
    simpa only [map_sum, MMP.Flips.rDivisorTensorMap_tmul, AddSubgroup.coe_subtype] using h
  have := congrArg (tensorDegree π z) ht
  simp only [map_sum, tensorDegree_tmul] at this
  calc _ = ∑ a, cartierDegree π z ⟨M a, Divisor.mem_cartierSubgroup.mpr (hM a)⟩ * c a :=
        Finset.sum_congr rfl fun a _ => mul_comm _ _
    _ = _ := this
    _ = _ := Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The linear form `z ↦ ∑ᵢ sᵢ (z · 𝒪_Y(Nᵢ))` on `N₁(Y/U)` attached to a presentation. -/
noncomputable def pairing {n : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
    (hN : ∀ i, (N i).IsCartier) : RelativeNumericalCurveClasses sY π →ₗ[ℝ] ℝ :=
  ∑ i, s i • (haveI := (hN i).isInvertibleModule_divisorialSheaf
    RelativeNumericalCurveClasses.degree sY π (N i).divisorialSheaf)

theorem pairing_apply {n : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
    (hN : ∀ i, (N i).IsCartier) (z : RelativeNumericalCurveClasses sY π) :
    pairing π s N hN z = ∑ i, s i * degreeOf π z (N i) (hN i) := by
  simp [pairing, degreeOf]

theorem continuous_pairing {n : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
    (hN : ∀ i, (N i).IsCartier) : Continuous (pairing (sY := sY) π s N hN) := by
  have : ⇑(pairing (sY := sY) π s N hN) = fun z => ∑ i, s i * degreeOf π z (N i) (hN i) :=
    funext (pairing_apply π s N hN)
  rw [this]
  refine continuous_finset_sum _ fun i _ => ?_
  have := (hN i).isInvertibleModule_divisorialSheaf
  exact continuous_const.mul
    (RelativeNumericalCurveClasses.continuous_degree sY π (N i).divisorialSheaf)

theorem degreeOf_relativeClass (C : ProperCurve sY) (hC : C.IsContractedBy π)
    (L : Divisor Y) (hL : L.IsCartier) :
    degreeOf π (C.relativeClass π hC) L hL = (L.degreeOn k sY C.ι C.dim_le hL : ℝ) := by
  haveI := hL.isInvertibleModule_divisorialSheaf
  unfold degreeOf ProperCurve.relativeClass
  rw [RelativeNumericalCurveClasses.degree_relativeNumericalClass]
  show OneCycle.degree ℝ sY _ (C.cycle ℝ) = _
  rw [OneCycle.degree_cycle]
  rfl

theorem degreeOf_relativeNumericalClass (Z : relativeOneCycles sY π) (L : Divisor Y)
    (hL : L.IsCartier) :
    degreeOf π (relativeNumericalClass sY π Z) L hL =
      (Z : OneCycle ℝ sY).sum fun C a => a * (L.degreeOn k sY C.ι C.dim_le hL : ℝ) := by
  haveI := hL.isInvertibleModule_divisorialSheaf
  unfold degreeOf
  rw [RelativeNumericalCurveClasses.degree_relativeNumericalClass, OneCycle.degree_apply]
  rfl


theorem pairing_eq_zero_of_forall {n : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
    (hN : ∀ i, (N i).IsCartier)
    (h : ∀ (C : ProperCurve sY) (hC : C.IsContractedBy π),
      pairing π s N hN (C.relativeClass π hC) = 0)
    (z : RelativeNumericalCurveClasses sY π) : pairing π s N hN z = 0 := by
  obtain ⟨Z, rfl⟩ := relativeNumericalClass_surjective sY π z
  simp only [pairing_apply, degreeOf_relativeNumericalClass, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun C hC => ?_
  have hCc : C.IsContractedBy π := (Finsupp.mem_supported _ _).1 Z.2 hC
  have := h C hCc
  rw [pairing_apply] at this
  simp only [degreeOf_relativeClass] at this
  calc _ = (Z : OneCycle ℝ sY) C * ∑ i, s i * (((N i).degreeOn k sY C.ι C.dim_le (hN i) : ℤ) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [this, mul_zero]

theorem nonneg_of_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E →ₗ[ℝ] ℝ)
    {S : Set E} (hS : ∀ z ∈ S, 0 ≤ φ z) {z : E} (hz : z ∈ PointedCone.hull ℝ S) : 0 ≤ φ z := by
  unfold PointedCone.hull at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  | smul a x _ hx =>
    have : a • x = (a : ℝ) • x := rfl
    rw [this, map_smul, smul_eq_mul]
    exact mul_nonneg a.2 hx

theorem pairing_append {n m : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
    (hN : ∀ i, (N i).IsCartier) (t : Fin m → ℝ) (N' : Fin m → Divisor Y)
    (hN' : ∀ i, (N' i).IsCartier) :
    ∃ hA : ∀ i, (Fin.append N N' i).IsCartier,
      ∑ i, Fin.append s t i • Divisor.toRDivisor (Fin.append N N' i) =
        ∑ i, s i • Divisor.toRDivisor (N i) + ∑ i, t i • Divisor.toRDivisor (N' i) ∧
      ∀ z : RelativeNumericalCurveClasses sY π,
        pairing π (Fin.append s t) (Fin.append N N') hA z =
        pairing π s N hN z + pairing π t N' hN' z := by
  have hA : ∀ i, (Fin.append N N' i).IsCartier := fun i =>
    Fin.addCases (motive := fun i => (Fin.append N N' i).IsCartier)
      (fun i => by simpa using hN i) (fun i => by simpa using hN' i) i
  refine ⟨hA, by simp [Fin.sum_univ_add], fun z => ?_⟩
  simp only [pairing_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]



end Helpers

end MMP.NefTestConeDecomposition
