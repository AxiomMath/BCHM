module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Models
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.Relative
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeRayAbsolute
public import MMP.AlgebraicGeometry.MMP.Flip.SmallAmpleModel
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.RayLength
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Basic
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms
public import MMP.AlgebraicGeometry.Singularities.LcKltInterpolation
public import MMP.AlgebraicGeometry.Singularities.RealKltRationalSimplex
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.NegativeRayRationalVertex

/-!
# Lengths of negative extremal rays for real log canonical boundaries

Let `π : X ⟶ U` be a morphism of projective varieties over an algebraically closed field of
characteristic zero, with `X` normal of dimension `n` and canonical divisor `K`. Let `(X, Δ)` be
a log canonical pair and `(X, Δ₀)` a Kawamata log terminal pair, both with real boundaries, and
let `R` be a `(K + Δ)`-negative extremal ray of the relative closed cone of curves `NE̅(X/U)`.
Then `R` contains the class `[Σ] ≠ 0` of a rational curve `Σ ⊆ X` with `π(Σ)` a point and
`0 < -(K + Δ) · Σ ≤ 2n`.

Among the rational curves whose classes span the image of `R` in `NE̅(X)`, one of minimal degree
against a fixed ample divisor satisfies the bound `-(K + Θ) · Σ ≤ 2n` for every rational klt
boundary `Θ`, by the length of extremal rays for klt pairs with `ℚ`-boundaries,
`Fourfold.exists_isRationalCurve_eq_ray_of_isNegativeExtremalRayOf_of_isAlgClosed`. Writing
the klt boundaries `(1 - t) Δ + t Δ₀` as convex combinations of rational klt boundaries and
letting `t → 0` gives the bound for `Δ`.

## Main results

* `Flips.IsLogCanonical.exists_isRationalCurve_relativeClass_mem_of_isExtremalRay`: a
  `(K + Δ)`-negative extremal ray of `NE̅(X/U)` for a real lc boundary `Δ` contains the class of
  a rational curve `Σ` contracted by `π` with `0 < -(K + Δ) · Σ ≤ 2n`.

## Implementation notes

The value `(K + Δ) · u` of the `ℝ`-Cartier divisor `K + Δ` on a class `u ∈ N₁(X/U)` is computed
from a presentation `K + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors `Lⱼ`, as `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ)`. It
does not depend on the presentation: the hypothesis asks for one presentation on which it is
negative along `R`, and the conclusion bounds its value on `[Σ]` for every presentation.

A morphism of projective varieties is `Mori.IsProjectiveSetting`, which includes that the
base field is algebraically closed of characteristic zero, in place of the field `ℂ` of
[KollarMori].

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Theorem 3.7
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

open MMP.Mori

section Aux

variable {k : Type} [Field k] {X U : Scheme.{0}} {sX : X ⟶ Spec (.of k)}

private theorem degree_relativeToAbsolute (π : X ⟶ U) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (z : RelativeNumericalCurveClasses sX π) :
    NumericalCurveClasses.degree sX L (relativeToAbsolute sX π z) =
      RelativeNumericalCurveClasses.degree sX π L z := by
  obtain ⟨Z, rfl⟩ := relativeNumericalClass_surjective sX π z
  rfl

private theorem relativeCurveForm_eq_curveForm [CompactSpace X] [IsLocallyNoetherian X]
    [IsNormal X] (π : X ⟶ U) (D : QDivisor X) (h : D.IsQCartier)
    (z : RelativeNumericalCurveClasses sX π) :
    MMP.Fourfold.QDivisor.relativeCurveForm sX π D h z =
      MMP.Fourfold.QDivisor.curveForm sX D h (relativeToAbsolute sX π z) := by
  simp only [MMP.Fourfold.QDivisor.relativeCurveForm, MMP.Fourfold.QDivisor.curveForm,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, degree_relativeToAbsolute]

private theorem degree_pullback_relativeToAbsolute_eq_zero {sU : U ⟶ Spec (.of k)}
    [IsSeparated sU] [LocallyOfFiniteType sU] (π : X ⟶ U) (hπ : π ≫ sU = sX) (L : U.Modules)
    [SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.2 L]
    (z : RelativeNumericalCurveClasses sX π) :
    NumericalCurveClasses.degree sX ((Scheme.Modules.pullback π).obj L)
      (relativeToAbsolute sX π z) = 0 := by
  obtain ⟨Z, rfl⟩ := relativeNumericalClass_surjective sX π z
  show OneCycle.degree ℝ sX _ (Z : OneCycle ℝ sX) = 0
  rw [OneCycle.degree_apply]
  refine Finset.sum_eq_zero fun C hC => ?_
  beta_reduce
  rw [ProperCurve.degree_pullback_eq_zero_of_isContractedBy π hπ C (Z.2 hC) L]
  simp

/-- A negative extremal ray of `NE̅(X/U)` for a klt `ℚ`-boundary is, in `N₁(X)`, spanned by a
rational curve of length at most `2n`. -/
private theorem exists_isRationalCurve_eq_ray_of_isNegativeRelativeExtremalRayOf
    [IsAlgClosed k] [CharZero k] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] [AlgebraicGeometry.IsProjectiveVariety k sX]
    {sU : U ⟶ Spec (.of k)} [AlgebraicGeometry.IsProjectiveVariety k sU] {π : X ⟶ U}
    (hcomp : π ≫ sU = sX) {n : ℕ} {K : Divisor X} {Θ : QDivisor X}
    (hΘ : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Θ))
    (hΘeff : Θ.IsEffective) (hKΘ : (Divisor.toQDivisor K + Θ).IsQCartier)
    {R : Set (RelativeNumericalCurveClasses sX π)}
    (hR : IsExtremalRay ℝ (relativeClosedConeOfCurves sX π : Set _) R)
    (hneg : ∀ u ∈ R, u ≠ 0 →
      MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Θ) hKΘ u < 0) :
    ∃ T : ProperCurve sX,
      IsRationalCurve sX
          (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({T.point} : Set X))) ∧
        relativeToAbsolute sX π '' R =
          {w | ∃ c : ℝ, 0 ≤ c ∧ c • OneCycle.numericalClass sX (T.cycle ℝ) = w} ∧
        -MMP.Fourfold.QDivisor.curveForm sX (Divisor.toQDivisor K + Θ) hKΘ
          (OneCycle.numericalClass sX (T.cycle ℝ)) ≤ 2 * n := by
  have hKP : MMP.Mori.IsKltPair sX n K Θ :=
    (MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair sX n K Θ hΘ.1.isNormalVariety hΘ.2.1
      hΘ.1.isBoundary hKΘ).mp hΘ
  have hRneg : MMP.Fourfold.IsNegativeExtremalRayOf sX (Divisor.toQDivisor K + Θ)
      (relativeToAbsolute sX π '' R) := by
    refine ⟨hKΘ, isExtremalRay_image_relativeToAbsolute sX sU π hcomp hR, ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hw0
    rw [← relativeCurveForm_eq_curveForm]
    exact hneg w hw fun h0 => hw0 (by rw [h0, map_zero])
  obtain ⟨T, hT, hRT, -, hle⟩ :=
    MMP.Fourfold.exists_isRationalCurve_eq_ray_of_isNegativeExtremalRayOf_of_isAlgClosed sX hKP
      hΘeff hRneg
  exact ⟨T, hT, hRT, hle⟩

open RelativeNumericalCurveClasses in
/-- For `0 < t ≤ 1`, the klt boundary `(1 - t) Δ + t Δ₀` is a convex combination of rational klt
boundaries, so the bound on `-(K + Θ) · w` for rational klt boundaries `Θ` passes to it. -/
private theorem neg_interpolation_le [CharZero k] [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (π : X ⟶ U) {n : ℕ} {K : Divisor X}
    {Δ Δ₀ : RDivisor X} (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    (w : RelativeNumericalCurveClasses sX π)
    (hQ : ∀ (Θ : QDivisor X) (hΘ : (Divisor.toQDivisor K + Θ).IsQCartier), Θ.IsEffective →
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Θ) →
        -MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Θ) hΘ w ≤ 2 * n)
    {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hKΔ : Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j))
    {m₀ : ℕ} (s : Fin m₀ → ℝ) (M : Fin m₀ → Divisor X) (hM : ∀ j, (M j).IsCartier)
    (hKΔ₀ : Divisor.toRDivisor K + Δ₀ = ∑ j, s j • Divisor.toRDivisor (M j))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    -((1 - t) * ∑ j, r j * cartierDegree π w (L j) (hL j) +
      t * ∑ j, s j * cartierDegree π w (M j) (hM j)) ≤ 2 * n := by
  classical
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  set a : ℝ := ∑ j, r j * cartierDegree π w (L j) (hL j)
  set b : ℝ := ∑ j, s j * cartierDegree π w (M j) (hM j)
  have hklt := hΔ.isKawamataLogTerminal_one_sub_smul_add_smul hΔ₀ ht0 ht1
  have hΔnn : ∀ P, 0 ≤ Δ.coeff P := fun P => (hΔ.1.isBoundary P).1
  have hΔ₀nn : ∀ P, 0 ≤ Δ₀.coeff P := fun P => (hΔ₀.1.isBoundary P).1
  have hcoeff : ∀ P, ((1 - t) • Δ + t • Δ₀).coeff P = (1 - t) * Δ.coeff P + t * Δ₀.coeff P :=
    fun P => by
      simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
  have hG : QDivisor.toRDivisor (0 : QDivisor X) ≤ (1 - t) • Δ + t • Δ₀ := by
    rw [map_zero]
    intro P
    have := hcoeff P
    have h1 := hΔnn P
    have h2 := hΔ₀nn P
    show (0 : ℝ) ≤ ((1 - t) • Δ + t • Δ₀).coeff P
    rw [this]
    have : 0 ≤ 1 - t := by linarith
    positivity
  obtain ⟨N, Δ', c, hc0, hc1, hΔt, hΔj⟩ :=
    IsKawamataLogTerminal.exists_rat_klt_convexCombination sX hklt (G := 0)
      (fun P => le_rfl) hG
  choose hΔeff _ _ _ hΔQ hΔklt using hΔj
  set m' : Fin N → ℕ := fun j => (Divisor.toQDivisor K + Δ' j).cartierIndex (hΔQ j) with hm'
  set Nd : Fin N → Divisor.cartierSubgroup (X := X) :=
    fun j => (Divisor.toQDivisor K + Δ' j).cartierIndexSMul (hΔQ j) with hNd
  have hKj : ∀ j, Divisor.toRDivisor K + QDivisor.toRDivisor (Δ' j) =
      (1 / (m' j : ℝ)) • Divisor.toRDivisor (Nd j : Divisor X) := fun j => by
    rw [← QDivisor.toRDivisor_eq_smul_cartierIndexSMul, map_add, QDivisor.toRDivisor_toQDivisor]
  have hR1 : ∑ j, (c j * (1 / (m' j : ℝ))) • Divisor.toRDivisor (Nd j : Divisor X) =
      Divisor.toRDivisor K + ((1 - t) • Δ + t • Δ₀) :=
    calc _ = ∑ j, c j • (Divisor.toRDivisor K + QDivisor.toRDivisor (Δ' j)) := by
          simp only [mul_smul, ← hKj]
      _ = Divisor.toRDivisor K + ∑ j, c j • QDivisor.toRDivisor (Δ' j) :=
          (Finset.add_sum_smul_of_sum_eq_one hc1 _ _).symm
      _ = _ := by rw [← hΔt]
  have hcomb : ∑ i : Fin m ⊕ Fin m₀, Sum.elim (fun j => (1 - t) * r j) (fun i => t * s i) i •
      Divisor.toRDivisor (Sum.elim L M i) =
      ∑ j, (c j * (1 / (m' j : ℝ))) • Divisor.toRDivisor (Nd j : Divisor X) := by
    rw [hR1, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_smul, ← Finset.smul_sum, ← hKΔ, ← hKΔ₀]
    module
  have hdeg := sum_mul_cartierDegree_eq_of_sum_smul_eq π w
    (Sum.elim (fun j => (1 - t) * r j) (fun i => t * s i)) (Sum.elim L M)
    (fun i => Sum.rec hL hM i) (fun j => c j * (1 / (m' j : ℝ))) (fun j => (Nd j : Divisor X))
    (fun j => Divisor.mem_cartierSubgroup.mp (Nd j).2) hcomb
  rw [Fintype.sum_sum_type] at hdeg
  simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum] at hdeg
  have hform : ∀ j, -MMP.Fourfold.QDivisor.relativeCurveForm sX π
      (Divisor.toQDivisor K + Δ' j) (hΔQ j) w =
      -(1 / (m' j : ℝ) *
        cartierDegree π w (Nd j : Divisor X) (Divisor.mem_cartierSubgroup.mp (Nd j).2)) :=
    fun j => congrArg Neg.neg (MMP.Fourfold.QDivisor.relativeCurveForm_apply π _ _ w)
  have hbound : ∀ j, -(1 / (m' j : ℝ) *
      cartierDegree π w (Nd j : Divisor X) (Divisor.mem_cartierSubgroup.mp (Nd j).2)) ≤ 2 * n :=
    fun j => by rw [← hform]; exact hQ _ (hΔQ j) (hΔeff j) (hΔklt j)
  calc -((1 - t) * a + t * b)
      = ∑ j, c j * -(1 / (m' j : ℝ) *
          cartierDegree π w (Nd j : Divisor X) (Divisor.mem_cartierSubgroup.mp (Nd j).2)) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        rw [hdeg.symm.trans rfl]
    _ ≤ ∑ j, c j * (2 * n) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbound j) (hc0 j).le
    _ = 2 * n := by rw [← Finset.sum_mul, hc1, one_mul]

open RelativeNumericalCurveClasses in
/-- If `-(K + Θ) · w ≤ 2n` for every klt `ℚ`-boundary `Θ` with `K + Θ` `ℚ`-Cartier, then
`-(K + Δ) · w ≤ 2n` for every lc `ℝ`-boundary `Δ` such that some klt `ℝ`-boundary `Δ₀` exists:
the klt boundaries `(1 - t) Δ + t Δ₀` are convex combinations of rational klt boundaries. -/
private theorem neg_sum_mul_degreeOf_le [CharZero k] [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (π : X ⟶ U) {n : ℕ} {K : Divisor X}
    {Δ Δ₀ : RDivisor X} (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    (w : RelativeNumericalCurveClasses sX π)
    (hQ : ∀ (Θ : QDivisor X) (hΘ : (Divisor.toQDivisor K + Θ).IsQCartier), Θ.IsEffective →
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Θ) →
        -MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Θ) hΘ w ≤ 2 * n)
    {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hKΔ : Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j)) :
    -∑ j, r j * cartierDegree π w (L j) (hL j) ≤ 2 * n := by
  obtain ⟨m₀, s, M, hM, hKΔ₀⟩ := hΔ₀.2.2.1
  set a : ℝ := ∑ j, r j * cartierDegree π w (L j) (hL j)
  set b : ℝ := ∑ j, s j * cartierDegree π w (M j) (hM j)
  have hlim : Filter.Tendsto (fun t : ℝ => -((1 - t) * a + t * b))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (-a)) := by
    have hc : Continuous (fun t : ℝ => -((1 - t) * a + t * b)) := by fun_prop
    have h := hc.tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using
    neg_interpolation_le π hΔ hΔ₀ w hQ r L hL hKΔ s M hM hKΔ₀ ht.1 ht.2.le

private theorem forall_apply_neg_of_ray {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] ℝ)
    {R : Set V} {v s : V} (hR : ∀ u ∈ R, ∃ c : ℝ, 0 ≤ c ∧ c • v = u) (hs : s ∈ R) (hs₀ : s ≠ 0)
    (hfs : f s < 0) : ∀ u ∈ R, u ≠ 0 → f u < 0 := by
  have key : ∀ u ∈ R, u ≠ 0 → ∃ c : ℝ, 0 < c ∧ c • v = u := fun u hu hu₀ => by
    obtain ⟨c, hc, rfl⟩ := hR u hu
    exact ⟨c, hc.lt_of_ne (by rintro rfl; exact hu₀ (zero_smul _ _)), rfl⟩
  obtain ⟨c₀, hc₀, rfl⟩ := key s hs hs₀
  have hv : f v < 0 := by
    rw [map_smul, smul_eq_mul] at hfs
    exact neg_of_mul_neg_right hfs hc₀.le
  intro u hu hu₀
  obtain ⟨c, hc, rfl⟩ := key u hu hu₀
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc hv

private theorem exists_min_of_pos {α : Type*} (S : Set α) (hS : S.Nonempty) (d : α → ℤ)
    (hd : ∀ a, 0 < d a) : ∃ a ∈ S, ∀ b ∈ S, d a ≤ d b := by
  obtain ⟨a, ha, hmin⟩ := (InvImage.wf (fun a => (d a).toNat) wellFounded_lt).has_min S hS
  refine ⟨a, ha, fun b hb => ?_⟩
  have h₁ := hmin b hb
  have h₂ := hd a
  have h₃ := hd b
  simp only [InvImage] at h₁
  omega

section Ray

variable [IsAlgClosed k] [CharZero k] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [CompactSpace X] [LocallyOfFiniteType sX] [QuasiCompact sX]
  [AlgebraicGeometry.IsProjectiveVariety k sX]

private theorem degree_numericalClass_cycle_eq (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (T : ProperCurve sX) :
    NumericalCurveClasses.degree sX L (OneCycle.numericalClass sX (T.cycle ℝ)) =
      ((T.degree k L : ℤ) : ℝ) := by
  rw [NumericalCurveClasses.degree_numericalClass, OneCycle.degree_cycle]

private theorem exists_isContractedBy_relativeClass_mem {sU : U ⟶ Spec (.of k)}
    [AlgebraicGeometry.IsProjectiveVariety k sU] {π : X ⟶ U} (hcomp : π ≫ sU = sX)
    {R : Set (RelativeNumericalCurveClasses sX π)} (S : ProperCurve sX)
    (h : OneCycle.numericalClass sX (S.cycle ℝ) ∈ relativeToAbsolute sX π '' R) :
    ∃ hS : S.IsContractedBy π, S.relativeClass π hS ∈ R := by
  have hinj : Function.Injective (relativeToAbsolute sX π) :=
    (existsUnique_isNaturalRelativeMap_and_injective sX π).2 _
      (isNaturalRelativeMap_relativeToAbsolute sX π)
  obtain ⟨AU, hAU⟩ := MMP.Mori.IsProjectiveVariety.exists_isAmple_cartierDivisorSheaf
    (sX := sU)
  obtain ⟨w₀, hw₀R, hw₀⟩ := h
  have hSc : S.IsContractedBy π := by
    refine MMP.ProgramBaseChange.isContractedBy_of_degree_pullback_eq_zero π hcomp
      (MMP.CartierDivisor.sheaf AU)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple U _).mpr hAU) S ?_
    have h0 := degree_pullback_relativeToAbsolute_eq_zero π hcomp
      (MMP.CartierDivisor.sheaf AU) w₀
    rw [hw₀, NumericalCurveClasses.degree_numericalClass, OneCycle.degree_cycle] at h0
    exact_mod_cast h0
  refine ⟨hSc, ?_⟩
  have hιS : relativeToAbsolute sX π (S.relativeClass π hSc) =
      OneCycle.numericalClass sX (S.cycle ℝ) :=
    isNaturalRelativeMap_relativeToAbsolute sX π ⟨S.cycle ℝ, S.cycle_mem_relativeOneCycles hSc⟩
  have : w₀ = S.relativeClass π hSc := hinj (hw₀.trans hιS.symm)
  exact this ▸ hw₀R

/-- Among the rational curves whose classes span the image of `R` in `N₁(X)`, one of minimal
degree against `L` is contracted by `π` and gives a nonzero class of `R`. -/
private theorem exists_minimal_degree_relativeClass_mem {sU : U ⟶ Spec (.of k)}
    [AlgebraicGeometry.IsProjectiveVariety k sU] {π : X ⟶ U} (hcomp : π ≫ sU = sX)
    {R : Set (RelativeNumericalCurveClasses sX π)} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hpos : ∀ T : ProperCurve sX, 0 < T.degree k L) {T₀ : ProperCurve sX}
    (hT₀rat : IsRationalCurve sX
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({T₀.point} : Set X))))
    (hT₀ray : relativeToAbsolute sX π '' R =
      {w | ∃ c : ℝ, 0 ≤ c ∧ c • OneCycle.numericalClass sX (T₀.cycle ℝ) = w}) :
    ∃ (Sg : ProperCurve sX) (hSc : Sg.IsContractedBy π),
      IsRationalCurve sX
          (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({Sg.point} : Set X))) ∧
        Sg.relativeClass π hSc ∈ R ∧ Sg.relativeClass π hSc ≠ 0 ∧
        relativeToAbsolute sX π (Sg.relativeClass π hSc) =
          OneCycle.numericalClass sX (Sg.cycle ℝ) ∧
        ∀ T : ProperCurve sX,
          IsRationalCurve sX
              (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({T.point} : Set X))) →
            OneCycle.numericalClass sX (T.cycle ℝ) ∈ relativeToAbsolute sX π '' R →
              Sg.degree k L ≤ T.degree k L := by
  let 𝒯 : Set (ProperCurve sX) := {T | IsRationalCurve sX
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({T.point} : Set X))) ∧
    OneCycle.numericalClass sX (T.cycle ℝ) ∈ relativeToAbsolute sX π '' R}
  have h𝒯 : 𝒯.Nonempty := ⟨T₀, hT₀rat, by
    rw [hT₀ray]
    exact ⟨1, zero_le_one, one_smul _ _⟩⟩
  obtain ⟨Sg, hSg𝒯, hSgmin⟩ := exists_min_of_pos 𝒯 h𝒯 (fun T => T.degree k L) hpos
  obtain ⟨hSc, hSR⟩ := exists_isContractedBy_relativeClass_mem hcomp Sg hSg𝒯.2
  have hιS : relativeToAbsolute sX π (Sg.relativeClass π hSc) =
      OneCycle.numericalClass sX (Sg.cycle ℝ) :=
    isNaturalRelativeMap_relativeToAbsolute sX π ⟨Sg.cycle ℝ, Sg.cycle_mem_relativeOneCycles hSc⟩
  refine ⟨Sg, hSc, hSg𝒯.1, hSR, fun h0 => ?_, hιS, fun T hT hT' => hSgmin T ⟨hT, hT'⟩⟩
  have h₁ := degree_numericalClass_cycle_eq L Sg
  rw [← hιS, h0, map_zero, map_zero] at h₁
  exact (hpos Sg).ne' (by exact_mod_cast h₁.symm)

/-- If `Sg` has minimal degree among the rational curves spanning the image of the extremal ray
`R`, then `-(K + Θ) · Sg ≤ 2n` for every klt `ℚ`-boundary `Θ` with `K + Θ` `ℚ`-Cartier. -/
private theorem neg_relativeCurveForm_le_of_minimal {sU : U ⟶ Spec (.of k)}
    [AlgebraicGeometry.IsProjectiveVariety k sU] {π : X ⟶ U} (hcomp : π ≫ sU = sX) {n : ℕ}
    {K : Divisor X} {R : Set (RelativeNumericalCurveClasses sX π)}
    (hR : IsExtremalRay ℝ (relativeClosedConeOfCurves sX π : Set _) R) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hpos : ∀ T : ProperCurve sX, 0 < T.degree k L) {Sg : ProperCurve sX}
    (hSc : Sg.IsContractedBy π) (hSR : Sg.relativeClass π hSc ∈ R)
    (hS₀ : Sg.relativeClass π hSc ≠ 0)
    (hιS : relativeToAbsolute sX π (Sg.relativeClass π hSc) =
      OneCycle.numericalClass sX (Sg.cycle ℝ))
    (hmin : ∀ T : ProperCurve sX,
      IsRationalCurve sX
          (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({T.point} : Set X))) →
        OneCycle.numericalClass sX (T.cycle ℝ) ∈ relativeToAbsolute sX π '' R →
          Sg.degree k L ≤ T.degree k L) :
    ∀ (Θ : QDivisor X) (hΘ : (Divisor.toQDivisor K + Θ).IsQCartier), Θ.IsEffective →
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Θ) →
        -MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Θ) hΘ
          (Sg.relativeClass π hSc) ≤ 2 * n := by
  intro Θ hΘ hΘeff hΘklt
  by_cases hnn : 0 ≤ MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Θ) hΘ
      (Sg.relativeClass π hSc)
  · have : (0 : ℝ) ≤ 2 * n := by positivity
    linarith
  rw [not_le] at hnn
  obtain ⟨-, v, -, hRv⟩ := id hR
  have hmemR : ∀ u ∈ R, ∃ c : ℝ, 0 ≤ c ∧ c • v = u := fun u hu => by
    rw [hRv] at hu
    exact hu
  obtain ⟨T', hT'rat, hT'ray, hT'le⟩ :=
    exists_isRationalCurve_eq_ray_of_isNegativeRelativeExtremalRayOf hcomp hΘklt hΘeff hΘ hR
      (forall_apply_neg_of_ray
        (MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Θ) hΘ) hmemR hSR hS₀
        hnn)
  have hle := hmin T' hT'rat (by
    rw [hT'ray]
    exact ⟨1, zero_le_one, one_smul _ _⟩)
  have hSgray : OneCycle.numericalClass sX (Sg.cycle ℝ) ∈ relativeToAbsolute sX π '' R :=
    ⟨_, hSR, hιS⟩
  rw [hT'ray] at hSgray
  obtain ⟨c, hc, hcSg⟩ := hSgray
  have h₁ := degree_numericalClass_cycle_eq L Sg
  rw [← hcSg, map_smul, degree_numericalClass_cycle_eq L T', smul_eq_mul] at h₁
  have hT'pos : (0 : ℝ) < ((T'.degree k L : ℤ) : ℝ) := by exact_mod_cast hpos T'
  have hle' : ((Sg.degree k L : ℤ) : ℝ) ≤ ((T'.degree k L : ℤ) : ℝ) := by exact_mod_cast hle
  have hc₁ : c ≤ 1 := by nlinarith
  rw [relativeCurveForm_eq_curveForm, hιS, ← hcSg, map_smul, smul_eq_mul]
  nlinarith

end Ray

end Aux

/-- **Length of negative extremal rays, real lc boundaries.** Let `π : X ⟶ U` be a morphism of
projective varieties, `(X, Δ)` log canonical and `(X, Δ₀)` Kawamata log terminal (with the same
canonical divisor `K` of dimension `n`), and let `R` be an extremal ray of `NE̅(X/U)` on which
`K + Δ` is negative: for a presentation `K + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors,
`∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ) < 0` for every `0 ≠ u ∈ R`. Then there is a rational curve `Σ ⊆ X` with
`π(Σ)` a point and `0 ≠ [Σ] ∈ R` such that `0 < -(K + Δ) · Σ ≤ 2n`, computed with any
presentation of `K + Δ`. -/
@[mmp "thm_bfd_real_lc_ray_length"]
public theorem IsLogCanonical.exists_isRationalCurve_relativeClass_mem_of_isExtremalRay
    {k : Type} [Field k] {X U : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : IsProjectiveSetting k sX sU π)
    {n : ℕ} {K : Divisor X} {Δ Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    {R : Set (RelativeNumericalCurveClasses sX π)}
    (hR : IsExtremalRay ℝ
      (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) R)
    (hneg : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R, u ≠ 0 →
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) < 0) :
    ∃ (S : ProperCurve sX) (hS : S.IsContractedBy π),
      IsRationalCurve sX
          (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({S.point} : Set X))) ∧
        S.relativeClass π hS ∈ R ∧ S.relativeClass π hS ≠ 0 ∧
        ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
          Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) →
            0 < -∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
                RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf
                  (S.relativeClass π hS)) ∧
            -∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
                RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf
                  (S.relativeClass π hS)) ≤ 2 * n := by
  classical
  haveI := hπ.isAlgClosed
  haveI := hπ.charZero
  haveI hXp : AlgebraicGeometry.IsProjectiveVariety k sX := hπ.isProjectiveVariety_source
  haveI hUp : AlgebraicGeometry.IsProjectiveVariety k sU := hπ.isProjectiveVariety_target
  have hcomp : π ≫ sU = sX := hπ.comp_eq
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  obtain ⟨Δ', hΔ'eff, -, hΔ'Q, hΔ'klt, hq, -, hΔ'neg⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_isNegativeRelativeExtremalRayOf π hΔ hΔ₀ hR hneg
  obtain ⟨T₀, hT₀rat, hT₀ray, -⟩ :=
    exists_isRationalCurve_eq_ray_of_isNegativeRelativeExtremalRayOf hcomp hΔ'klt hΔ'eff hΔ'Q hR
      hΔ'neg
  obtain ⟨A, hA⟩ := MMP.Mori.IsProjectiveVariety.exists_isAmple_cartierDivisorSheaf
    (sX := sX)
  have hdegpos : ∀ T : ProperCurve sX, 0 < T.degree k (MMP.CartierDivisor.sheaf A) := fun T =>
    MMP.ProgramBaseChange.degree_pos_of_isAmple T _
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).mpr hA)
  obtain ⟨Sg, hSc, hSrat, hSR, hS0, hιS, hmin⟩ :=
    exists_minimal_degree_relativeClass_mem hcomp (MMP.CartierDivisor.sheaf A) hdegpos hT₀rat
      hT₀ray
  have hQ := neg_relativeCurveForm_le_of_minimal (n := n) (K := K) hcomp hR
    (MMP.CartierDivisor.sheaf A) hdegpos hSc hSR hS0 hιS hmin
  refine ⟨Sg, hSc, hSrat, hSR, hS0, fun m r L hL hP => ?_⟩
  obtain ⟨m₀, r₀, L₀, hL₀, hP₀, hneg₀⟩ := hneg
  have hval := RelativeNumericalCurveClasses.sum_mul_cartierDegree_eq_of_sum_smul_eq π
    (Sg.relativeClass π hSc) r L hL r₀ L₀ hL₀ (hP.symm.trans hP₀)
  refine ⟨?_, ?_⟩
  · have := hneg₀ _ hSR hS0
    have h2 : ∑ j, r j * RelativeNumericalCurveClasses.cartierDegree π (Sg.relativeClass π hSc)
        (L j) (hL j) < 0 := by rw [hval]; exact this
    exact neg_pos.mpr h2
  · exact neg_sum_mul_degreeOf_le π hΔ hΔ₀ (Sg.relativeClass π hSc) hQ r L hL hP

end MMP.Flips
