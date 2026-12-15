module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve

/-!
# Nefness is tested on the curves of a cone decomposition

Let `π : Y ⟶ U` be a proper morphism of varieties with `Y` normal, `D` an `ℝ`-Cartier divisor on
`Y` and `C₁, …, C_k` curves contracted by `π` such that
`NE̅(Y/U) = NE̅(Y/U)_{D ≥ 0} + ∑ⱼ ℝ_{≥0} [Cⱼ]`. If `M` is an `ℝ`-divisor with `M - D ≡_U H` for a
`π`-ample `ℝ`-Cartier divisor `H`, then `M` is nef over `U` if and only if `M · Cⱼ ≥ 0` for every
`j`.

Indeed, the class of a contracted curve `C` is `z₀ + ∑ⱼ aⱼ [Cⱼ]` with `D · z₀ ≥ 0` and `aⱼ ≥ 0`;
the numerically `π`-trivial divisor `M - D - H` pairs to zero with `z₀`, and `H · z₀ ≥ 0` since
`H` is positive on contracted curves, so `M · C ≥ ∑ⱼ aⱼ (M · Cⱼ) ≥ 0`.

## Main results

* `isRelativelyNef_iff_of_relativeClosedConeOfCurves_eq_add_hull`: if
  `NE̅(Y/U) = NE̅(Y/U)_{D ≥ 0} + ∑ⱼ ℝ_{≥0} [Cⱼ]` and `M - D` is numerically equivalent over `U`
  to a `π`-ample divisor, then `M` is nef over `U` if and only if `M · Cⱼ ≥ 0` for every `j`.

## Implementation notes

In [BCHM] `D = K_Y + Ξ₁` is an adjoint divisor; the statement is made for an arbitrary
`ℝ`-Cartier divisor `D`, given with a presentation `D = ∑ᵢ rᵢ Lᵢ` by Cartier divisors `Lᵢ`. The
pairing `D · z` with a class `z ∈ N₁(Y/U)` is computed from this presentation as
`∑ᵢ rᵢ (z · 𝒪_Y(Lᵢ))`, as in
`IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_of_isRelativelyAmple`. The curves
are indexed by an arbitrary type `ι`, and `∑ⱼ ℝ_{≥0} [Cⱼ]` is the convex cone `PointedCone.hull ℝ`
spanned by their classes.

[BCHM] asks for `Y` and `U` to be normal projective varieties and for `M` to be `ℝ`-Cartier.
Only properness of `π` is used, the normality of `U` plays no role, and `M` is `ℝ`-Cartier because
`M - D - H`, `D` and `H` are. The intersection numbers `M · Cⱼ` are asked to be non-negative for
every presentation of `M`, as in `IsRelativelyNef`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Theorem 3.11.1
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Pointwise

namespace MMP.Flips

open MMP.Mori
open scoped TensorProduct

section Helpers

variable {k : Type u} [Field k] {Y U : Scheme.{u}} [CompactSpace Y] [IsLocallyNoetherian Y]
  [IsNormal Y] {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY] (π : Y ⟶ U)

/-- The degree of `𝒪_Y(M + N)` on a relative class is the sum of the degrees. -/
private theorem degree_divisorialSheaf_add (M N : Divisor Y) (hM : M.IsCartier)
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
private noncomputable def cartierDegree (z : RelativeNumericalCurveClasses sY π) :
    Divisor.cartierSubgroup (X := Y) →+ ℝ :=
  AddMonoidHom.mk' (fun M =>
    haveI := (Divisor.mem_cartierSubgroup.mp M.2).isInvertibleModule_divisorialSheaf
    RelativeNumericalCurveClasses.degree sY π (M : Divisor Y).divisorialSheaf z)
    fun M N => degree_divisorialSheaf_add π _ _ (Divisor.mem_cartierSubgroup.mp M.2)
      (Divisor.mem_cartierSubgroup.mp N.2) z

/-- The extension `Ca(Y) ⊗ ℝ → ℝ` of `cartierDegree`. -/
private noncomputable def tensorDegree (z : RelativeNumericalCurveClasses sY π) :
    Divisor.cartierSubgroup (X := Y) ⊗[ℤ] ℝ →+ ℝ :=
  TensorProduct.liftAddHom (AddMonoidHom.mul.comp (cartierDegree π z))
    fun n M r => by simp [mul_assoc, mul_left_comm]

private theorem tensorDegree_tmul (z : RelativeNumericalCurveClasses sY π)
    (M : Divisor.cartierSubgroup (X := Y)) (r : ℝ) :
    tensorDegree π z (M ⊗ₜ r) = cartierDegree π z M * r := by
  simp [tensorDegree]

/-- The degree `(z · 𝒪_Y(M))` of a Cartier divisor `M` on a relative class `z`. -/
private noncomputable def degreeOf (z : RelativeNumericalCurveClasses sY π) (M : Divisor Y)
    (hM : M.IsCartier) : ℝ :=
  haveI := hM.isInvertibleModule_divisorialSheaf
  RelativeNumericalCurveClasses.degree sY π M.divisorialSheaf z

/-- Two presentations of the same `ℝ`-divisor by Cartier divisors give the same degree on every
relative class. -/
private theorem sum_mul_degree_eq_of_sum_smul_eq {α β : Type*} [Fintype α] [Fintype β]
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
private noncomputable def pairing {n : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
    (hN : ∀ i, (N i).IsCartier) : RelativeNumericalCurveClasses sY π →ₗ[ℝ] ℝ :=
  ∑ i, s i • (haveI := (hN i).isInvertibleModule_divisorialSheaf
    RelativeNumericalCurveClasses.degree sY π (N i).divisorialSheaf)

private theorem pairing_apply {n : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
    (hN : ∀ i, (N i).IsCartier) (z : RelativeNumericalCurveClasses sY π) :
    pairing π s N hN z = ∑ i, s i * degreeOf π z (N i) (hN i) := by
  simp [pairing, degreeOf]

private theorem continuous_pairing {n : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
    (hN : ∀ i, (N i).IsCartier) : Continuous (pairing (sY := sY) π s N hN) := by
  have : ⇑(pairing (sY := sY) π s N hN) = fun z => ∑ i, s i * degreeOf π z (N i) (hN i) :=
    funext (pairing_apply π s N hN)
  rw [this]
  refine continuous_finset_sum _ fun i _ => ?_
  have := (hN i).isInvertibleModule_divisorialSheaf
  exact continuous_const.mul
    (RelativeNumericalCurveClasses.continuous_degree sY π (N i).divisorialSheaf)

private theorem degreeOf_relativeClass (C : ProperCurve sY) (hC : C.IsContractedBy π)
    (L : Divisor Y) (hL : L.IsCartier) :
    degreeOf π (C.relativeClass π hC) L hL = (L.degreeOn k sY C.ι C.dim_le hL : ℝ) := by
  haveI := hL.isInvertibleModule_divisorialSheaf
  unfold degreeOf ProperCurve.relativeClass
  rw [RelativeNumericalCurveClasses.degree_relativeNumericalClass]
  change OneCycle.degree ℝ sY _ (C.cycle ℝ) = _
  rw [OneCycle.degree_cycle]
  rfl

private theorem degreeOf_relativeNumericalClass (Z : relativeOneCycles sY π) (L : Divisor Y)
    (hL : L.IsCartier) :
    degreeOf π (relativeNumericalClass sY π Z) L hL =
      (Z : OneCycle ℝ sY).sum fun C a => a * (L.degreeOn k sY C.ι C.dim_le hL : ℝ) := by
  haveI := hL.isInvertibleModule_divisorialSheaf
  unfold degreeOf
  rw [RelativeNumericalCurveClasses.degree_relativeNumericalClass, OneCycle.degree_apply]
  rfl

/-- The intersection numbers of a presentation with a contracted curve are given by `pairing`. -/
private theorem isRIntersectionNumber_iff (D : RDivisor Y) {n : ℕ} (s : Fin n → ℝ)
    (N : Fin n → Divisor Y) (C : ProperCurve sY) (hC : C.IsContractedBy π) (x : ℝ) :
    IsRIntersectionNumber k sY D s N C x ↔
      ∃ hN : ∀ i, (N i).IsCartier, D = ∑ i, s i • Divisor.toRDivisor (N i) ∧
        x = ∑ i, s i * degreeOf π (C.relativeClass π hC) (N i) (hN i) := by
  constructor
  · rintro ⟨hN, d, hD, hd, hx⟩
    refine ⟨hN, hD, ?_⟩
    rw [hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degreeOf_relativeClass,
      (isCartierIntersectionNumber_iff_eq_degreeOn C (N i) (hN i) (d i)).1 (hd i)]
  · rintro ⟨hN, hD, hx⟩
    refine ⟨hN, fun i => (N i).degreeOn k sY C.ι C.dim_le (hN i), hD, fun i => ?_, ?_⟩
    · exact (isCartierIntersectionNumber_iff_eq_degreeOn C (N i) (hN i) _).2 rfl
    · rw [hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [degreeOf_relativeClass]

private theorem pairing_eq_zero_of_forall {n : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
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
  calc _ = (Z : OneCycle ℝ sY) C *
        ∑ i, s i * (((N i).degreeOn k sY C.ι C.dim_le (hN i) : ℤ) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [this, mul_zero]

private theorem nonneg_of_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E →ₗ[ℝ] ℝ)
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

private theorem pairing_append {n m : ℕ} (s : Fin n → ℝ) (N : Fin n → Divisor Y)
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

private theorem pairing_append₃ {n m h : ℕ} (s₁ : Fin n → ℝ) (N₁ : Fin n → Divisor Y)
    (hN₁ : ∀ i, (N₁ i).IsCartier) (s₂ : Fin m → ℝ) (N₂ : Fin m → Divisor Y)
    (hN₂ : ∀ i, (N₂ i).IsCartier) (s₃ : Fin h → ℝ) (N₃ : Fin h → Divisor Y)
    (hN₃ : ∀ i, (N₃ i).IsCartier) :
    ∃ (s : Fin (n + m + h) → ℝ) (N : Fin (n + m + h) → Divisor Y) (hA : ∀ i, (N i).IsCartier),
      ∑ i, s i • Divisor.toRDivisor (N i) =
        ∑ i, s₁ i • Divisor.toRDivisor (N₁ i) + ∑ i, s₂ i • Divisor.toRDivisor (N₂ i) +
          ∑ i, s₃ i • Divisor.toRDivisor (N₃ i) ∧
      ∀ z : RelativeNumericalCurveClasses sY π, pairing π s N hA z =
        pairing π s₁ N₁ hN₁ z + pairing π s₂ N₂ hN₂ z + pairing π s₃ N₃ hN₃ z := by
  obtain ⟨hA₁, hsum₁, hp₁⟩ := pairing_append (sY := sY) π s₁ N₁ hN₁ s₂ N₂ hN₂
  obtain ⟨hA₂, hsum₂, hp₂⟩ :=
    pairing_append (sY := sY) π (Fin.append s₁ s₂) (Fin.append N₁ N₂) hA₁ s₃ N₃ hN₃
  exact ⟨_, _, hA₂, by rw [hsum₂, hsum₁], fun z => by rw [hp₂, hp₁]⟩

/-- An `f`-ample Cartier divisor is ample over an affine neighbourhood of every point. -/
private theorem isRelativelyAmple_of_isRelativelyAmpleCartier {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier π W) : W.IsRelativelyAmple π hW.1 := by
  obtain ⟨hWc, hamp⟩ := hW
  have := hWc.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hamp V hV⟩

/-- A relatively ample Cartier divisor has positive degree on every contracted curve. -/
private theorem degreeOn_pos_of_isRelativelyAmpleCartier {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier π W) (C : ProperCurve sY) (hC : C.IsContractedBy π) :
    (0 : ℝ) < (W.degreeOn k sY C.ι C.dim_le hW.1 : ℝ) := by
  haveI := hW.1.isInvertibleModule_divisorialSheaf
  exact_mod_cast MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy π
    W.divisorialSheaf (isRelativelyAmple_of_isRelativelyAmpleCartier π hW) C hC

/-- A positive combination of relatively ample Cartier divisors pairs non-negatively with the
closed cone of curves. -/
private theorem pairing_nonneg_of_isRelativelyAmpleCartier {h : ℕ} (rh : Fin h → ℝ)
    (Lh : Fin h → Divisor Y) (hLh : ∀ i, (Lh i).IsCartier) (hrh : ∀ i, 0 < rh i)
    (hamp : ∀ i, IsRelativelyAmpleCartier π (Lh i)) {z : RelativeNumericalCurveClasses sY π}
    (hz : z ∈ (relativeClosedConeOfCurves sY π : Set (RelativeNumericalCurveClasses sY π))) :
    0 ≤ pairing π rh Lh hLh z := by
  rw [coe_relativeClosedConeOfCurves] at hz
  refine closure_minimal (s := (relativeConeOfCurves sY π : Set _))
    (t := {z | 0 ≤ pairing π rh Lh hLh z}) (fun z hz => ?_)
    (isClosed_le continuous_const (continuous_pairing π rh Lh hLh)) hz
  refine nonneg_of_mem_hull (pairing π rh Lh hLh) ?_ hz
  rintro _ ⟨⟨C0, hC0⟩, rfl⟩
  rw [pairing_apply]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hrh i).le ?_
  rw [degreeOf_relativeClass]
  exact (degreeOn_pos_of_isRelativelyAmpleCartier π (hamp i) C0 hC0).le

end Helpers

/-- **Nefness is tested on the curves of a cone decomposition.** Let `π : Y ⟶ U` be a proper
morphism of varieties with `Y` normal, `D = ∑ᵢ rᵢ Lᵢ` an `ℝ`-Cartier divisor and `C j` curves
contracted by `π` with `NE̅(Y/U) = NE̅(Y/U)_{D ≥ 0} + ∑ⱼ ℝ_{≥0} [C j]`. If `M - D` is numerically
equivalent over `U` to a `π`-ample `ℝ`-Cartier divisor `H`, then `M` is nef over `U` if and only
if `M · C j ≥ 0` for every `j`. -/
@[mmp "lem_bcv_poly_nef_test"]
public theorem isRelativelyNef_iff_of_relativeClosedConeOfCurves_eq_add_hull
    {k : Type u} [Field k] {Y U : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [QuasiCompact sY]
    (hY : AlgebraicGeometry.IsVariety k sY) (hU : AlgebraicGeometry.IsVariety k sU)
    (π : Y ⟶ U) (hπ : π ≫ sU = sY) [IsProper π]
    {D : RDivisor Y} {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ i, (L i).IsCartier) (hD : D = ∑ i, r i • Divisor.toRDivisor (L i))
    {ι : Type*} (C : ι → ProperCurve sY) (hC : ∀ j, (C j).IsContractedBy π)
    (hcone : (relativeClosedConeOfCurves sY π : Set (RelativeNumericalCurveClasses sY π)) =
      {z | z ∈ relativeClosedConeOfCurves sY π ∧
        0 ≤ ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
          RelativeNumericalCurveClasses.degree sY π (L i).divisorialSheaf z)} +
      (PointedCone.hull ℝ (Set.range fun j => (C j).relativeClass π (hC j)) :
        Set (RelativeNumericalCurveClasses sY π)))
    {M H : RDivisor Y} (hH : IsRelativelyAmple π H)
    (hMH : IsWeilNumericallyEquivalentOver k sY π (M - D) H) :
    IsRelativelyNef k sY π M ↔
      ∀ j, ∀ (n : ℕ) (s : Fin n → ℝ) (N : Fin n → Divisor Y) (x : ℝ),
        IsRIntersectionNumber k sY M s N (C j) x → 0 ≤ x := by
  classical
  constructor
  · rintro ⟨m', r', L', hL', hMeq, hnef⟩ j n s N x hx
    obtain ⟨hN, hMN, hxeq⟩ := (isRIntersectionNumber_iff π M s N (C j) (hC j) x).1 hx
    have hind := sum_mul_degree_eq_of_sum_smul_eq π ((C j).relativeClass π (hC j)) s N hN r' L'
      hL' (hMN.symm.trans hMeq)
    rw [hxeq, hind]
    exact hnef (C j) (hC j) _
      ((isRIntersectionNumber_iff π M r' L' (C j) (hC j) _).2 ⟨hL', hMeq, rfl⟩)
  · intro hcurves
    obtain ⟨⟨n, rn, Ln, hLn, hNeq⟩, -, hnum⟩ := hMH
    obtain ⟨h, rh, Lh, -, hrh, hamp, hHeq⟩ := hH
    have hNeq : M - D - H = ∑ i, rn i • Divisor.toRDivisor (Ln i) := hNeq
    have hLh : ∀ j, (Lh j).IsCartier := fun j => (hamp j).1
    have hMdec : M = ∑ i, rn i • Divisor.toRDivisor (Ln i) + ∑ i, r i • Divisor.toRDivisor (L i) +
        ∑ i, rh i • Divisor.toRDivisor (Lh i) := by
      rw [← hNeq, ← hD, ← hHeq]
      abel
    obtain ⟨s, N, hA, hsum, hP⟩ := pairing_append₃ (sY := sY) π rn Ln hLn r L hL rh Lh hLh
    have hMeq : M = ∑ i, s i • Divisor.toRDivisor (N i) := hMdec.trans hsum.symm
    have hN0 : ∀ z : RelativeNumericalCurveClasses sY π, pairing π rn Ln hLn z = 0 := by
      refine pairing_eq_zero_of_forall π rn Ln hLn fun C0 hC0 => ?_
      have h1 := (isRIntersectionNumber_iff π (M - D - H) rn Ln C0 hC0
        (pairing π rn Ln hLn (C0.relativeClass π hC0))).2
        ⟨hLn, hNeq, pairing_apply π rn Ln hLn _⟩
      have h2 : IsRIntersectionNumber k sY (0 : RDivisor Y) (Fin.elim0 : Fin 0 → ℝ)
          (Fin.elim0 : Fin 0 → Divisor Y) C0 0 :=
        (isRIntersectionNumber_iff π 0 Fin.elim0 Fin.elim0 C0 hC0 0).2
          ⟨fun i => i.elim0, by simp, by simp⟩
      exact hnum C0 hC0 n rn Ln _ 0 Fin.elim0 Fin.elim0 0 h1 h2
    have hhull : ∀ w ∈ PointedCone.hull ℝ
        (Set.range fun j => (C j).relativeClass π (hC j)), 0 ≤ pairing π s N hA w := by
      intro w hw
      refine nonneg_of_mem_hull (pairing π s N hA) ?_ hw
      rintro _ ⟨j, rfl⟩
      exact hcurves j _ s N _ ((isRIntersectionNumber_iff π M s N (C j) (hC j) _).2
        ⟨hA, hMeq, pairing_apply π s N hA _⟩)
    refine ⟨n + m + h, s, N, hA, hMeq, fun C0 hC0 x hx => ?_⟩
    obtain ⟨hN', -, hxeq⟩ := (isRIntersectionNumber_iff π M s N C0 hC0 x).1 hx
    rw [hxeq, ← pairing_apply π s N hN']
    have hcl : C0.relativeClass π hC0 ∈
        (relativeClosedConeOfCurves sY π : Set (RelativeNumericalCurveClasses sY π)) := by
      rw [coe_relativeClosedConeOfCurves]
      exact subset_closure (relativeClass_mem_relativeConeOfCurves hC0)
    rw [hcone] at hcl
    obtain ⟨z0, ⟨hz0, hD0⟩, w, hw, hsum⟩ := Set.mem_add.1 hcl
    rw [← hsum, map_add]
    refine add_nonneg ?_ (hhull w hw)
    rw [hP, hN0, zero_add]
    exact add_nonneg (by rw [pairing_apply]; exact hD0)
      (pairing_nonneg_of_isRelativelyAmpleCartier π rh Lh hLh hrh hamp hz0)

end MMP.Flips
