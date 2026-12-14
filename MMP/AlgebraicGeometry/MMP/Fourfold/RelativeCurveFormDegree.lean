module

public import MMP.AlgebraicGeometry.MMP.Fourfold.DltProgram
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Degrees of Cartier divisors on relative curve classes

Let `π : X ⟶ U` be a morphism from a normal scheme `X` over a field `k`. A Cartier divisor `M`
on `X` has a degree `(z · 𝒪_X(M))` on every relative class `z ∈ N₁(X/U)`. This degree is
additive in `M`, so for an `ℝ`-divisor written as a real combination `∑ₐ cₐ Mₐ` of Cartier
divisors the number `∑ₐ cₐ (z · 𝒪_X(Mₐ))` depends only on the `ℝ`-divisor and not on the
presentation. For a `ℚ`-Cartier `ℚ`-divisor `D` with Cartier index `m_D`, the value of the form
`MMP.Fourfold.QDivisor.relativeCurveForm` on `z` is `(1 / m_D) (z · 𝒪_X(m_D D))`.

## Main definitions

* `MMP.Mori.RelativeNumericalCurveClasses.cartierDegree`: the degree `(z · 𝒪_X(M))` of a Cartier
  divisor `M` on a relative class `z`.

## Main results

* `MMP.Mori.RelativeNumericalCurveClasses.sum_mul_cartierDegree_eq_of_sum_smul_eq`: two
  presentations of the same `ℝ`-divisor by Cartier divisors give the same degree on every
  relative class.
* `MMP.Fourfold.QDivisor.relativeCurveForm_apply`: the form of a `ℚ`-Cartier `ℚ`-divisor `D` on
  `z` is `(1 / m_D) (z · 𝒪_X(m_D D))`.
* `MMP.Mori.QDivisor.toRDivisor_eq_smul_cartierIndexSMul`: `D = (1 / m_D) • (m_D D)`.

## Implementation notes

Independence of the presentation is proved by extending `M ↦ (z · 𝒪_X(M))` additively to
`Ca(X) ⊗_ℤ ℝ` and using that `Ca(X) ⊗_ℤ ℝ → Div(X)_ℝ` is injective on a normal scheme
(`MMP.Flips.rDivisorTensorMap_cartierSubgroup_injective`).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

/-- If `∑ᵢ wᵢ = 1`, then `x + ∑ᵢ wᵢ vᵢ = ∑ᵢ wᵢ (x + vᵢ)`. -/
theorem Finset.add_sum_smul_of_sum_eq_one {R E ι : Type*} [Semiring R] [AddCommMonoid E]
    [Module R E] {s : Finset ι} {w : ι → R} (hw : ∑ i ∈ s, w i = 1) (x : E) (v : ι → E) :
    x + ∑ i ∈ s, w i • v i = ∑ i ∈ s, w i • (x + v i) := by
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]

namespace MMP.Mori

/-- `D = (1 / m_D) • (m_D D)` as `ℝ`-divisors, for a `ℚ`-Cartier `ℚ`-divisor `D` with Cartier
index `m_D`. -/
theorem QDivisor.toRDivisor_eq_smul_cartierIndexSMul {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (D : QDivisor X) (hD : D.IsQCartier) :
    QDivisor.toRDivisor D =
      (1 / (D.cartierIndex hD : ℝ)) • Divisor.toRDivisor (D.cartierIndexSMul hD : Divisor X) := by
  have hm : (D.cartierIndex hD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (QDivisor.cartierIndex_pos hD).ne'
  rw [← QDivisor.toRDivisor_toQDivisor, QDivisor.toQDivisor_cartierIndexSMul, map_zsmul,
    ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  push_cast
  rw [one_div_mul_cancel hm, one_smul]

namespace RelativeNumericalCurveClasses

variable {k : Type u} [Field k] {X U : Scheme.{u}} [CompactSpace X] [IsLocallyNoetherian X]
  [IsNormal X] {sX : X ⟶ Spec (.of k)} (π : X ⟶ U)

/-- The degree `(z · 𝒪_X(M))` of a Cartier divisor `M` on a relative class `z ∈ N₁(X/U)`. -/
def cartierDegree (z : RelativeNumericalCurveClasses sX π) (M : Divisor X)
    (hM : M.IsCartier) : ℝ :=
  haveI := hM.isInvertibleModule_divisorialSheaf
  RelativeNumericalCurveClasses.degree sX π M.divisorialSheaf z

variable [QuasiCompact sX]

/-- The degree of `𝒪_X(M + N)` on a relative class is the sum of the degrees. -/
private theorem cartierDegree_add (z : RelativeNumericalCurveClasses sX π) (M N : Divisor X)
    (hM : M.IsCartier) (hN : N.IsCartier) :
    cartierDegree π z (M + N) (hM.add hN) = cartierDegree π z M hM + cartierDegree π z N hN := by
  obtain ⟨Zc, rfl⟩ := relativeNumericalClass_surjective sX π z
  simp only [cartierDegree, RelativeNumericalCurveClasses.degree_relativeNumericalClass,
    OneCycle.degree_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun C _ => ?_
  have e : ∀ (D : Divisor X) (hD : D.IsCartier),
      (haveI := hD.isInvertibleModule_divisorialSheaf; C.degree k D.divisorialSheaf) =
        D.degreeOn k sX C.ι C.dim_le hD := fun D hD => rfl
  rw [e _ (hM.add hN), e _ hM, e _ hN, Divisor.degreeOn_add k sX C.ι C.dim_le M N hM hN]
  push_cast
  ring

/-- `cartierDegree` as an additive map on the group of Cartier divisors. -/
private def cartierDegreeHom (z : RelativeNumericalCurveClasses sX π) :
    Divisor.cartierSubgroup (X := X) →+ ℝ :=
  AddMonoidHom.mk' (fun M => cartierDegree π z M (Divisor.mem_cartierSubgroup.mp M.2))
    fun M N => cartierDegree_add π z _ _ (Divisor.mem_cartierSubgroup.mp M.2)
      (Divisor.mem_cartierSubgroup.mp N.2)

/-- The extension `Ca(X) ⊗_ℤ ℝ → ℝ` of `cartierDegreeHom`. -/
private def tensorDegree (z : RelativeNumericalCurveClasses sX π) :
    Divisor.cartierSubgroup (X := X) ⊗[ℤ] ℝ →+ ℝ :=
  TensorProduct.liftAddHom (AddMonoidHom.mul.comp (cartierDegreeHom π z))
    fun n M r => by simp [mul_assoc, mul_left_comm]

/-- `tensorDegree` sends `M ⊗ r` to `r (z · 𝒪_X(M))`. -/
private theorem tensorDegree_tmul (z : RelativeNumericalCurveClasses sX π)
    (M : Divisor.cartierSubgroup (X := X)) (r : ℝ) :
    tensorDegree π z (M ⊗ₜ r) = r * cartierDegree π z M (Divisor.mem_cartierSubgroup.mp M.2) := by
  simp [tensorDegree, cartierDegreeHom, mul_comm]

/-- Two presentations of the same `ℝ`-divisor by Cartier divisors give the same degree on every
relative class: if `∑ₐ cₐ Mₐ = ∑_b c'_b M'_b`, then
`∑ₐ cₐ (z · 𝒪_X(Mₐ)) = ∑_b c'_b (z · 𝒪_X(M'_b))`. -/
theorem sum_mul_cartierDegree_eq_of_sum_smul_eq {α β : Type*} [Fintype α] [Fintype β]
    (z : RelativeNumericalCurveClasses sX π) (c : α → ℝ) (M : α → Divisor X)
    (hM : ∀ a, (M a).IsCartier) (c' : β → ℝ) (M' : β → Divisor X) (hM' : ∀ b, (M' b).IsCartier)
    (h : ∑ a, c a • Divisor.toRDivisor (M a) = ∑ b, c' b • Divisor.toRDivisor (M' b)) :
    ∑ a, c a * cartierDegree π z (M a) (hM a) = ∑ b, c' b * cartierDegree π z (M' b) (hM' b) := by
  have ht : ∑ a, (⟨M a, Divisor.mem_cartierSubgroup.mpr (hM a)⟩ :
      Divisor.cartierSubgroup (X := X)) ⊗ₜ[ℤ] c a =
      ∑ b, (⟨M' b, Divisor.mem_cartierSubgroup.mpr (hM' b)⟩ :
        Divisor.cartierSubgroup (X := X)) ⊗ₜ[ℤ] c' b := by
    apply MMP.Flips.rDivisorTensorMap_cartierSubgroup_injective
    simpa only [map_sum, MMP.Flips.rDivisorTensorMap_tmul, AddSubgroup.coe_subtype] using h
  simpa only [map_sum, tensorDegree_tmul] using congrArg (tensorDegree π z) ht

end RelativeNumericalCurveClasses

end MMP.Mori

namespace MMP.Fourfold.QDivisor

open MMP.Mori

variable {k : Type u} [Field k] {X U : Scheme.{u}} [CompactSpace X] [IsLocallyNoetherian X]
  [IsNormal X] {sX : X ⟶ Spec (.of k)} (π : X ⟶ U)

/-- The form `relativeCurveForm` of a `ℚ`-Cartier `ℚ`-divisor `D` with Cartier index `m_D` takes
the value `(1 / m_D) (z · 𝒪_X(m_D D))` on a relative class `z`. -/
theorem relativeCurveForm_apply (D : QDivisor X) (hD : D.IsQCartier)
    (z : RelativeNumericalCurveClasses sX π) :
    relativeCurveForm sX π D hD z =
      (1 / (D.cartierIndex hD : ℝ)) * RelativeNumericalCurveClasses.cartierDegree π z
        (D.cartierIndexSMul hD) (Divisor.mem_cartierSubgroup.mp (D.cartierIndexSMul hD).2) := by
  rw [relativeCurveForm, QDivisor.associatedCartier, CartierDivisorWithCoeffs.ofCartier,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index]
  · rw [LinearMap.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · simp

end MMP.Fourfold.QDivisor
