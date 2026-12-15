module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.NefPlusAmple
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
# Nef plus ample is relatively ample

Let `k` be an algebraically closed field of characteristic zero and let `πY : Y ⟶ U` be a
projective morphism of normal varieties over `k`. If `N` is an `ℝ`-Cartier divisor on `Y` nef over
`U` and `A` is an `ℝ`-Cartier divisor on `Y` ample over `U`, then `N + A` is ample over `U`.

Let `N₁(Y/U)` be the real vector space of numerical classes of curves contracted by `πY`, and let
`NE̅(Y/U)` be the closure of the cone in `N₁(Y/U)` spanned by these classes
(`Mori.relativeClosedConeOfCurves`). An `ℝ`-Cartier divisor on `Y` is ample over `U` exactly when
it is positive on `NE̅(Y/U) ∖ {0}`. The divisor `A` is positive on `NE̅(Y/U) ∖ {0}`, while `N`,
being nonnegative on every contracted curve, is nonnegative on `NE̅(Y/U)`; hence `N + A` is
positive on `NE̅(Y/U) ∖ {0}`, so it is ample over `U`.

## Main results

* `Flips.IsRelativelyNef.isRelativelyAmple_add_of_isGrothendieckProjective`: an `ℝ`-divisor nef
  over `U` plus an `ℝ`-divisor ample over `U` is ample over `U`.

## Implementation notes

The varieties `Y` and `U` are objects of `Scheme.{0}` with structure morphisms `sY : Y ⟶ Spec k`
and `sU : U ⟶ Spec k`, and `πY` is a morphism over `k`. The base field `k` is any algebraically
closed field of characteristic zero; [BCHM] takes `k = ℂ`. Nefness over `U` is
`Flips.IsRelativelyNef` and ampleness over `U` is `Flips.IsRelativelyAmple`, both relative to `πY`;
both predicates include a presentation of the divisor as a real combination of Cartier divisors, so
`N` and `A` are `ℝ`-Cartier by assumption. Projectivity is `IsGrothendieckProjective`.

For a Cartier divisor, ampleness over `U` is equivalent to positivity on `NE̅(Y/U) ∖ {0}`, by
`Mori.isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos`. Write
`A = ∑ⱼ rⱼ Aⱼ` with `rⱼ > 0` and each `Aⱼ` ample Cartier, and let `H = A₀`. Rounding the
coefficients of `N + (r₀/2) H` to integers writes it as a positive combination of a Cartier
divisor, which is positive on `NE̅(Y/U) ∖ {0}` and hence ample, and a small ample perturbation of
`H`. The remainder `A - (r₀/2) H` is a positive combination of the `Aⱼ`, hence ample.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM]
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13, 2.15
-/

open CategoryTheory AlgebraicGeometry

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Flips

open MMP.Mori

namespace NefPlusAmpleOver

section Classes

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X)

/-- Linear forms on `N₁(Y/X)` which agree on the classes of the contracted curves are equal. -/
private theorem linearMap_ext_relativeClass
    {φ ψ : RelativeNumericalCurveClasses sY f →ₗ[ℝ] ℝ}
    (h : ∀ (C : ProperCurve sY) (hC : C.IsContractedBy f),
      φ (C.relativeClass f hC) = ψ (C.relativeClass f hC)) : φ = ψ := by
  have hsp : relativeOneCycles sY f = Submodule.span ℝ
      ((fun C => Finsupp.single C (1 : ℝ)) '' {C : ProperCurve sY | C.IsContractedBy f}) := by
    rw [relativeOneCycles, Finsupp.supported_eq_span_single]
  have key : ∀ (x : OneCycle ℝ sY) (hx : x ∈ Submodule.span ℝ
      ((fun C => Finsupp.single C (1 : ℝ)) '' {C : ProperCurve sY | C.IsContractedBy f})),
      φ (relativeNumericalClass sY f ⟨x, hsp ▸ hx⟩) =
        ψ (relativeNumericalClass sY f ⟨x, hsp ▸ hx⟩) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C, hC, rfl⟩ := hx
      exact h C hC
    | zero =>
      have : (⟨0, hsp ▸ Submodule.zero_mem _⟩ : relativeOneCycles sY f) = 0 := rfl
      rw [this, map_zero, map_zero, map_zero]
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hsp ▸ Submodule.add_mem _ hx hy⟩ : relativeOneCycles sY f) =
          ⟨x, hsp ▸ hx⟩ + ⟨y, hsp ▸ hy⟩ := rfl
      rw [this, map_add, map_add, map_add, ihx, ihy]
    | smul c x hx ih =>
      have : (⟨c • x, hsp ▸ Submodule.smul_mem _ c hx⟩ : relativeOneCycles sY f) =
          c • ⟨x, hsp ▸ hx⟩ := rfl
      rw [this, map_smul, map_smul, map_smul, ih]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun Z => ?_)
  obtain ⟨Z, hZ⟩ := Z
  exact key Z (hsp ▸ hZ)

variable [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y]

/-- The linear form `z ↦ (z · M)` on `N₁(Y/X)` of a Cartier divisor `M`, through `𝒪_Y(M)`. -/
private noncomputable def degFun (M : Divisor Y) (hM : M.IsCartier) :
    RelativeNumericalCurveClasses sY f →ₗ[ℝ] ℝ :=
  haveI := QuasiCompact.compactSpace_of_compactSpace sY
  haveI := hM.isInvertibleModule_divisorialSheaf
  RelativeNumericalCurveClasses.degree sY f M.divisorialSheaf

/-- On the class of a contracted curve `C`, the form of `M` is `deg_C 𝒪_Y(M)`. -/
private theorem degFun_relativeClass (M : Divisor Y) (hM : M.IsCartier) (C : ProperCurve sY)
    (hC : C.IsContractedBy f) :
    degFun sY f M hM (C.relativeClass f hC) = (M.degreeOn k sY C.ι C.dim_le hM : ℝ) := by
  have := QuasiCompact.compactSpace_of_compactSpace sY
  have := hM.isInvertibleModule_divisorialSheaf
  exact OneCycle.degree_cycle ℝ _ C

/-- The linear form `z ↦ (z · ∑ⱼ rⱼ Lⱼ)` of a presentation. -/
private noncomputable def presFun {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) : RelativeNumericalCurveClasses sY f →ₗ[ℝ] ℝ :=
  ∑ j, r j • degFun sY f (L j) (hL j)

/-- For a presentation `D = ∑ⱼ rⱼ Lⱼ`, the number `∑ⱼ rⱼ deg_C 𝒪_Y(Lⱼ)` is a value of `D · C`. -/
private theorem isRIntersectionNumber_sum_degreeOn (D : RDivisor Y) {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sY) :
    IsRIntersectionNumber k sY D r L C (∑ j, r j * (L j).degreeOn k sY C.ι C.dim_le (hL j)) :=
  ⟨hL, fun j => (L j).degreeOn k sY C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- On the class of a contracted curve `C`, the form of `∑ⱼ rⱼ Lⱼ` is `∑ⱼ rⱼ deg_C 𝒪_Y(Lⱼ)`. -/
private theorem presFun_relativeClass {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) (C : ProperCurve sY) (hC : C.IsContractedBy f) :
    presFun sY f r L hL (C.relativeClass f hC) =
      ∑ j, r j * ((L j).degreeOn k sY C.ι C.dim_le (hL j) : ℝ) := by
  simp [presFun, degFun_relativeClass]

/-- Two presentations of the same `ℝ`-divisor give the same linear form on `N₁(Y/X)`. -/
private theorem presFun_eq_of_eq {m m' : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) (r' : Fin m' → ℝ) (L' : Fin m' → Divisor Y)
    (hL' : ∀ j, (L' j).IsCartier)
    (h : ∑ j, r j • Divisor.toRDivisor (L j) = ∑ j, r' j • Divisor.toRDivisor (L' j)) :
    presFun sY f r L hL = presFun sY f r' L' hL' := by
  refine linearMap_ext_relativeClass sY f fun C hC => ?_
  rw [presFun_relativeClass, presFun_relativeClass]
  exact (IsRIntersectionNumber.eq_and_linear k sY C).1 _ r L r' L' _ _
    (isRIntersectionNumber_sum_degreeOn sY _ r L hL rfl C)
    (isRIntersectionNumber_sum_degreeOn sY _ r' L' hL' h C)

end Classes

section Ample

variable {X Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- If `𝒪_Y(W) ≅ 𝒪_Y(E)` and `W` is `f`-ample, then `𝒪_Y(E)` is `f`-ample. -/
private theorem isRelativelyAmple_sheaf_of_iso {f : Y ⟶ X} {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier f W) {E : Y.CartierDivisor}
    (e : W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) :
    MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E) := by
  have h := hW.isRelativelyAmple
  have := hW.1.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso e)).mp
      hamp⟩

/-- If `𝒪_Y(W) ≅ 𝒪_Y(E)` and `𝒪_Y(E)` is `f`-ample, the Cartier divisor `W` is `f`-ample. -/
private theorem isRelativelyAmpleCartier_of_iso {f : Y ⟶ X} [QuasiCompact f] {D : Divisor Y}
    (hD : D.IsCartier) {E : Y.CartierDivisor}
    (e : D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E)
    (h : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E)) :
    IsRelativelyAmpleCartier f D := by
  have := hD.isInvertibleModule_divisorialSheaf
  refine isRelativelyAmpleCartier_of_isRelativelyAmple hD fun y => ?_
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso
      e.symm)).mp hamp⟩

end Ample

section Kleiman

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X)
  [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y]

/-- A Cartier divisor `W` on an integral `Y` has `𝒪_Y(W) ≅ 𝒪_Y(E)` for a Cartier divisor `E`,
whose linear form on `N₁(Y/X)` is that of `W`. -/
private theorem exists_cartierDivisor_degFun [IsIntegral Y] (W : Divisor Y) (hW : W.IsCartier) :
    ∃ E : Y.CartierDivisor,
      Nonempty (W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) ∧
      RelativeNumericalCurveClasses.intersectionNumber (KCartierDivisor.ofCartier ℝ E) =
        degFun sY f W hW := by
  have := QuasiCompact.compactSpace_of_compactSpace sY
  have := hW.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf W.divisorialSheaf
  refine ⟨E, ⟨e⟩, linearMap_ext_relativeClass sY f fun C hC => ?_⟩
  rw [degFun_relativeClass]
  change (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ E) = _
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast (degreeOn_eq_of_iso k sY C.ι C.dim_le e).symm

variable [CompactSpace Y] [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sY]
  (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- An `f`-ample Cartier divisor is positive on `NE̅(Y/X) ∖ 0`. -/
private theorem degFun_pos_of_isRelativelyAmpleCartier {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier f W) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < degFun sY f W hW.1 z := by
  have : IsIntegral Y := (inferInstance : AlgebraicGeometry.IsVariety k sY).toIsIntegral
  obtain ⟨E, ⟨e⟩, hE⟩ := exists_cartierDivisor_degFun sY f W hW.1
  have h := (isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos sX sY f
    hfp hfs E).mp (isRelativelyAmple_sheaf_of_iso hW e)
  intro z hz hz0
  rw [← hE]
  exact h z hz hz0

include hfp hfs in
/-- A Cartier divisor positive on `NE̅(Y/X) ∖ 0` is `f`-ample. -/
private theorem isRelativelyAmpleCartier_of_degFun_pos {W : Divisor Y} (hW : W.IsCartier)
    (h : ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < degFun sY f W hW z) :
    IsRelativelyAmpleCartier f W := by
  have : IsIntegral Y := (inferInstance : AlgebraicGeometry.IsVariety k sY).toIsIntegral
  have : IsProper f := hfp.isProper
  obtain ⟨E, ⟨e⟩, hE⟩ := exists_cartierDivisor_degFun sY f W hW
  refine isRelativelyAmpleCartier_of_iso hW e
    ((isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos sX sY f
      hfp hfs E).mpr fun z hz hz0 => ?_)
  rw [hE]
  exact h z hz hz0

end Kleiman

section RealClauses

variable {X Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- A sum of two `f`-ample `ℝ`-divisors is `f`-ample. -/
private theorem isRelativelyAmple_add' {f : Y ⟶ X} {A A' : RDivisor Y}
    (hA : IsRelativelyAmple f A) (hA' : IsRelativelyAmple f A') :
    IsRelativelyAmple f (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', -, hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hr j
    · simpa using hr' j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]; simp

/-- A positive multiple of an `f`-ample `ℝ`-divisor is `f`-ample. -/
private theorem isRelativelyAmple_smul' {f : Y ⟶ X} {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, by
    rw [Finset.smul_sum]; simp [smul_smul]⟩

/-- An `f`-ample Cartier divisor is `f`-ample as an `ℝ`-divisor. -/
private theorem isRelativelyAmple_toRDivisor' {f : Y ⟶ X} {H : Divisor Y}
    (hH : IsRelativelyAmpleCartier f H) :
    IsRelativelyAmple f (Divisor.toRDivisor H) :=
  ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩

variable {k : Type} [Field k] (sY : Y ⟶ Spec (.of k)) [QuasiCompact sY] (f : Y ⟶ X)
  [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX]
  [AlgebraicGeometry.IsVariety k sY] (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- Every presentation of an `f`-ample `ℝ`-divisor is positive on `NE̅(Y/X) ∖ 0`. -/
private theorem presFun_pos_of_isRelativelyAmple {A : RDivisor Y} (hA : IsRelativelyAmple f A)
    {m : ℕ} (a : Fin m → ℝ) (M : Fin m → Divisor Y) (hM : ∀ j, (M j).IsCartier)
    (hAeq : A = ∑ j, a j • Divisor.toRDivisor (M j)) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < presFun sY f a M hM z := by
  obtain ⟨n, r, L, hn, hr, hL, rfl⟩ := hA
  rw [presFun_eq_of_eq sY f a M hM r L (fun j => (hL j).1) hAeq.symm]
  intro z hz hz0
  simp only [presFun, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hr j)
    (degFun_pos_of_isRelativelyAmpleCartier sY f sX hfp hfs (hL j) z hz hz0))
    Finset.univ_nonempty

include hfp hfs in
/-- Every presentation of an `f`-ample `ℝ`-divisor is nonnegative on `NE̅(Y/X)`. -/
private theorem presFun_nonneg_of_isRelativelyAmple {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) {m : ℕ} (a : Fin m → ℝ) (M : Fin m → Divisor Y)
    (hM : ∀ j, (M j).IsCartier) (hAeq : A = ∑ j, a j • Divisor.toRDivisor (M j)) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, 0 ≤ presFun sY f a M hM z := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · exact (presFun_pos_of_isRelativelyAmple sY f sX hfp hfs hA a M hM hAeq z hz hz0).le

end RealClauses

section Arithmetic

/-- If `h ± (δ/2) m ≥ 0` then `|m| ≤ (2/δ) h`. -/
private theorem abs_le_of_nonneg_add_half_smul {δ h m : ℝ} (hδ : 0 < δ)
    (h₁ : 0 ≤ h + δ / 2 * m) (h₂ : 0 ≤ h + -(δ / 2) * m) : |m| ≤ 2 / δ * h := by
  have e : 2 / δ * (δ / 2) = 1 := by field_simp
  have hδ' : 0 ≤ 2 / δ := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hδ' h₁, mul_nonneg hδ' h₂]

/-- Every real number is an integer plus a remainder in `(0, 1]`. -/
private theorem exists_int_sub_mem_Ioc (x : ℝ) : ∃ c : ℤ, 0 < x - c ∧ x - c ≤ 1 :=
  ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x], by push_cast; linarith [Int.le_ceil x]⟩

/-- The rearrangement `N ∑ sᵢ vᵢ = (∑ cᵢ vᵢ - κ h) + κ (h + ∑ (tᵢ/κ) vᵢ)` when
`cᵢ = N sᵢ - tᵢ`. -/
private theorem sum_smul_eq_smul_add_smul {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] {s c t : ι → ℝ} (v : ι → V) (h : V) {N κ : ℝ} (hN : N ≠ 0) (hκ : κ ≠ 0)
    (hct : ∀ i, c i = N * s i - t i) :
    ∑ i, s i • v i =
      (1 / N) • (∑ i, c i • v i - κ • h) + (κ / N) • (h + ∑ i, (t i / κ) • v i) := by
  have hs : ∀ i, s i = 1 / N * c i + κ / N * (t i / κ) := fun i => by
    rw [hct]; field_simp; ring
  simp only [smul_sub, smul_add, Finset.smul_sum, smul_smul]
  rw [show 1 / N * κ = κ / N by ring]
  conv_lhs => simp only [hs, add_smul, Finset.sum_add_distrib]
  abel

/-- If `r h ≤ φ`, `|mᵢ| ≤ B h`, `0 < tᵢ ≤ 1` and `κ + p B < N r`, then `N φ - ∑ tᵢ mᵢ - κ h > 0`
for `h > 0`. -/
private theorem sub_sum_mul_sub_pos {p : ℕ} {N r κ B φ h : ℝ} {t m : Fin p → ℝ} (hN : 0 ≤ N)
    (hNr : κ + p * B < N * r) (hh : 0 < h) (hlow : r * h ≤ φ) (hm : ∀ i, |m i| ≤ B * h)
    (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1) : 0 < N * φ - ∑ i, t i * m i - κ * h := by
  have hb : ∑ i, t i * m i ≤ p * (B * h) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      show t i * m i ≤ B * h by
        nlinarith [le_abs_self (m i), hm i, abs_nonneg (m i), ht0 i, ht1 i]
  nlinarith [mul_le_mul_of_nonneg_left hlow hN, mul_pos (sub_pos.2 hNr) hh]

end Arithmetic

section NumericalInvariance

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) [QuasiCompact sY]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- `M ↦ deg_C 𝒪_Y(M)` as an additive map on Cartier divisors. -/
private noncomputable def degreeHom (C : ProperCurve sY) :
    Divisor.cartierSubgroup (X := Y) →+ ℤ where
  toFun L := (L : Divisor Y).degreeOn k sY C.ι C.dim_le L.2
  map_zero' := Divisor.degreeOn_zero' k sY C.ι C.dim_le
  map_add' L₁ L₂ := Divisor.degreeOn_add k sY C.ι C.dim_le L₁.1 L₂.1 L₁.2 L₂.2

/-- The Cartier divisor `∑ cᵢ Mᵢ - κ H` as an element of the Cartier subgroup. -/
private noncomputable def cartierComb {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    Divisor.cartierSubgroup (X := Y) :=
  ∑ i, c i • (⟨M i, hM i⟩ : Divisor.cartierSubgroup (X := Y)) - κ • ⟨H, hH⟩

omit [CompactSpace Y] in
private theorem coe_cartierComb {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    (cartierComb c M hM κ H hH : Divisor Y) = ∑ i, c i • M i - κ • H := by
  simp [cartierComb]

variable (f : Y ⟶ X)

omit [CompactSpace Y] in
/-- The linear form of `∑ cᵢ Mᵢ - κ H` is `∑ cᵢ (· Mᵢ) - κ (· H)`. -/
private theorem degFun_cartierComb {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    degFun sY f _ (cartierComb c M hM κ H hH).2 =
      ∑ i, (c i : ℝ) • degFun sY f (M i) (hM i) - (κ : ℝ) • degFun sY f H hH :=
  linearMap_ext_relativeClass sY f fun C hC => by
    have e : (cartierComb c M hM κ H hH : Divisor Y).degreeOn k sY C.ι C.dim_le
        (cartierComb c M hM κ H hH).2 = degreeHom sY C (cartierComb c M hM κ H hH) := rfl
    refine (degFun_relativeClass sY f _ (cartierComb c M hM κ H hH).2 C hC).trans ?_
    rw [e]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      degFun_relativeClass, cartierComb, map_sub, map_sum, map_zsmul]
    push_cast
    rfl

variable [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sY]
  (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- If `H + ∑ tᵢ Mᵢ` is `f`-ample whenever all `|tᵢ| < δ`, then on `NE̅(Y/X)` every `Mᵢ` is
bounded by `H`: `|(z · Mᵢ)| ≤ (2/δ) (z · H)`. -/
private theorem abs_degFun_le_of_isRelativelyAmple_add {p : ℕ} {H : Divisor Y}
    (hH : H.IsCartier) {M : Fin p → Divisor Y} (hM : ∀ i, (M i).IsCartier) {δ : ℝ} (hδ : 0 < δ)
    (hpert : ∀ t : Fin p → ℝ, (∀ i, |t i| < δ) →
      IsRelativelyAmple f (Divisor.toRDivisor H + ∑ i, t i • Divisor.toRDivisor (M i)))
    (i : Fin p) : ∀ z ∈ relativeClosedConeOfCurves sY f,
      |degFun sY f (M i) (hM i) z| ≤ 2 / δ * degFun sY f H hH z := by
  have hside : ∀ σ : ℝ, |σ| < δ → ∀ z ∈ relativeClosedConeOfCurves sY f,
      0 ≤ degFun sY f H hH z + σ * degFun sY f (M i) (hM i) z := by
    intro σ hσ z hz
    have h := hpert (Pi.single i σ) fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hσ
      · simpa [Pi.single_apply, hj] using hδ
    have := presFun_nonneg_of_isRelativelyAmple sY f sX hfp hfs h ![1, σ] ![H, M i]
      (fun j => by fin_cases j; exacts [hH, hM i])
      (by simp [Fin.sum_univ_two, Pi.single_apply]) z hz
    simpa [presFun, Fin.sum_univ_two] using this
  intro z hz
  exact abs_le_of_nonneg_add_half_smul hδ
    (hside _ (by rw [abs_of_pos (by positivity)]; linarith) z hz)
    (hside _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z hz)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsVariety k sX]
  [AlgebraicGeometry.IsVariety k sY] in
/-- A presentation of an `f`-nef `ℝ`-divisor is nonnegative on `NE̅(Y/X)`. -/
private theorem presFun_nonneg_of_isRelativelyNef {p : ℕ} (s : Fin p → ℝ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier)
    (hnef : ∀ C : ProperCurve sY, C.IsContractedBy f →
      ∀ x : ℝ, IsRIntersectionNumber k sY (∑ i, s i • Divisor.toRDivisor (M i)) s M C x → 0 ≤ x) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, 0 ≤ presFun sY f s M hM z := by
  have hcont : Continuous (presFun sY f s M hM) := by
    have := QuasiCompact.compactSpace_of_compactSpace sY
    have e : ⇑(presFun sY f s M hM) = fun z => ∑ i, s i * degFun sY f (M i) (hM i) z := by
      funext z
      simp [presFun]
    rw [e]
    refine continuous_finset_sum _ fun i _ => continuous_const.mul ?_
    haveI := (hM i).isInvertibleModule_divisorialSheaf
    exact RelativeNumericalCurveClasses.continuous_degree sY f _
  have hcl : IsClosed {z : RelativeNumericalCurveClasses sY f | 0 ≤ presFun sY f s M hM z} :=
    isClosed_le continuous_const hcont
  have hsub : (relativeConeOfCurves sY f : Set (RelativeNumericalCurveClasses sY f)) ⊆
      {z | 0 ≤ presFun sY f s M hM z} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨C, hC⟩, rfl⟩ := hx
      change 0 ≤ presFun sY f s M hM (C.relativeClass f hC)
      rw [presFun_relativeClass]
      exact hnef C hC _ (isRIntersectionNumber_sum_degreeOn sY _ s M hM rfl C)
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
      exact add_nonneg hx hy
    | smul c x _ hx =>
      simp only [Set.mem_setOf_eq, LinearMap.map_smul_of_tower] at hx ⊢
      exact smul_nonneg c.2 hx
  intro z hz
  rw [← SetLike.mem_coe, coe_relativeClosedConeOfCurves] at hz
  exact closure_minimal hsub hcl hz

include hfp hfs in
/-- **Nef plus a small multiple of an ample Cartier divisor is ample.** Let `f : Y ⟶ X` be
projective, `N` an `f`-nef `ℝ`-Cartier divisor and `H` an `f`-ample Cartier divisor such that
`H + ∑ tᵢ Mᵢ` is `f`-ample for small real `tᵢ`, for every finite family of Cartier divisors `Mᵢ`.
Then `N + c H` is `f`-ample for every `c > 0`. -/
private theorem isRelativelyAmple_add_smul_of_isRelativelyNef {N : RDivisor Y}
    (hN : IsRelativelyNef k sY f N) {H : Divisor Y} (hHa : IsRelativelyAmpleCartier f H)
    (hpert : ∀ (p : ℕ) (M : Fin p → Divisor Y), (∀ i, (M i).IsCartier) → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : Fin p → ℝ, (∀ i, |t i| < δ) →
        IsRelativelyAmple f (Divisor.toRDivisor H + ∑ i, t i • Divisor.toRDivisor (M i)))
    {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (N + c • Divisor.toRDivisor H) := by
  obtain ⟨p₀, s₀, M₀, hM₀, hN₀, hnef⟩ := hN
  set s : Fin (p₀ + 1) → ℝ := Fin.cons c s₀
  set M : Fin (p₀ + 1) → Divisor Y := Fin.cons H M₀
  have hM : ∀ i, (M i).IsCartier := Fin.cases hHa.1 hM₀
  have hD : N + c • Divisor.toRDivisor H = ∑ i, s i • Divisor.toRDivisor (M i) := by
    rw [Fin.sum_univ_succ, hN₀]
    simp only [s, M, Fin.cons_zero, Fin.cons_succ]
    abel
  have hφ : presFun sY f s M hM = c • degFun sY f H hHa.1 + presFun sY f s₀ M₀ hM₀ := by
    simp only [presFun, s, M]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hlow : ∀ z ∈ relativeClosedConeOfCurves sY f,
      c * degFun sY f H hHa.1 z ≤ presFun sY f s M hM z := fun z hz => by
    rw [hφ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, le_add_iff_nonneg_right]
    exact presFun_nonneg_of_isRelativelyNef sY f s₀ M₀ hM₀ (hN₀ ▸ hnef) z hz
  obtain ⟨δ, hδ, hpert⟩ := hpert (p₀ + 1) M hM
  obtain ⟨κ, hκ⟩ := exists_nat_gt (1 / δ)
  have hκpos : (0 : ℝ) < κ := lt_trans (by positivity) hκ
  have hκδ : 1 < κ * δ := by rwa [div_lt_iff₀ hδ] at hκ
  obtain ⟨K, hK⟩ := exists_nat_gt ((κ + ((p₀ + 1 : ℕ) : ℝ) * (2 / δ)) / c)
  have hKr : κ + ((p₀ + 1 : ℕ) : ℝ) * (2 / δ) < K * c := by rwa [div_lt_iff₀ hc] at hK
  have hKpos : (0 : ℝ) < K :=
    pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hKr) hc.le
  choose c' ht0 ht1 using fun i => exists_int_sub_mem_Ioc ((K : ℝ) * s i)
  set G := cartierComb c' M hM κ H hHa.1
  have hGa : IsRelativelyAmpleCartier f G :=
    isRelativelyAmpleCartier_of_degFun_pos sY f sX hfp hfs G.2 fun z hz hz0 => by
      have hsum : ∑ i, (c' i : ℝ) * degFun sY f (M i) (hM i) z = K * presFun sY f s M hM z -
          ∑ i, (K * s i - c' i) * degFun sY f (M i) (hM i) z := by
        simp [sub_mul, presFun, Finset.mul_sum, mul_assoc]
      simp only [G, degFun_cartierComb, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, hsum, Int.cast_natCast]
      exact sub_sum_mul_sub_pos hKpos.le hKr
        (degFun_pos_of_isRelativelyAmpleCartier sY f sX hfp hfs hHa z hz hz0) (hlow z hz)
        (fun i => abs_degFun_le_of_isRelativelyAmple_add sY f sX hfp hfs hHa.1 hM hδ hpert i z hz)
        ht0 ht1
  have hA'a := hpert (fun i => (K * s i - c' i) / κ) fun i => by
    rw [abs_of_pos (div_pos (ht0 i) hκpos), div_lt_iff₀ hκpos]
    linarith [ht1 i]
  have hGR : Divisor.toRDivisor (G : Divisor Y) =
      ∑ i, (c' i : ℝ) • Divisor.toRDivisor (M i) - (κ : ℝ) • Divisor.toRDivisor H := by
    rw [coe_cartierComb, map_sub, map_sum, map_zsmul]
    simp only [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  rw [hD, sum_smul_eq_smul_add_smul _ (Divisor.toRDivisor H) hKpos.ne' hκpos.ne'
    (c := fun i => (c' i : ℝ)) (t := fun i => K * s i - c' i) (fun i => by ring), ← hGR]
  exact isRelativelyAmple_add' (isRelativelyAmple_smul' (isRelativelyAmple_toRDivisor' hGa)
    (by positivity)) (isRelativelyAmple_smul' hA'a (by positivity))

end NumericalInvariance

end NefPlusAmpleOver

/-- **Nef plus ample is ample, over a base.** Let `πY : Y ⟶ U` be a projective morphism of normal
varieties over an algebraically closed field `k` of characteristic zero, `N` an `ℝ`-Cartier divisor
on `Y` nef over `U` and `A` an `ℝ`-Cartier divisor on `Y` ample over `U`. Then `N + A` is ample
over `U`. -/
@[mmp "lem_bcv_model_nef_plus_ample"]
public theorem IsRelativelyNef.isRelativelyAmple_add_of_isGrothendieckProjective
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {Y U : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} [AlgebraicGeometry.IsVariety k sY]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] (hU : Mori.IsNormalVariety k sU)
    {πY : Y ⟶ U} (hπ : IsGrothendieckProjective πY) (hπs : πY ≫ sU = sY)
    {N A : Mori.RDivisor Y} (hN : Flips.IsRelativelyNef k sY πY N)
    (hA : Flips.IsRelativelyAmple πY A) :
    Flips.IsRelativelyAmple πY (N + A) := by
  have hY : IsNormalVariety k sY := ⟨inferInstance, inferInstance⟩
  haveI : AlgebraicGeometry.IsVariety k sU := hU.1
  haveI : IsProper πY := hπ.isProper
  obtain ⟨m, r, Ls, hm, hr, hLs, rfl⟩ := hA
  set i₀ : Fin m := ⟨0, hm⟩
  set H := Ls i₀
  set c : ℝ := r i₀ / 2 with hc
  have hc0 : 0 < c := by have := hr i₀; positivity
  have hHa : IsRelativelyAmpleCartier πY H := hLs i₀
  set r' : Fin m → ℝ := fun j => if j = i₀ then c else r j with hr'
  have hsplit : ∑ j, r j • Divisor.toRDivisor (Ls j) =
      c • Divisor.toRDivisor H + ∑ j, r' j • Divisor.toRDivisor (Ls j) := by
    have h1 : ∀ j, r j • Divisor.toRDivisor (Ls j) =
        r' j • Divisor.toRDivisor (Ls j) +
          (if j = i₀ then c • Divisor.toRDivisor H else 0) := by
      intro j
      by_cases h : j = i₀
      · have h2 : r' i₀ = c := by simp [hr']
        rw [h, h2, if_pos rfl]
        show r i₀ • Divisor.toRDivisor (Ls i₀) =
          c • Divisor.toRDivisor (Ls i₀) + c • Divisor.toRDivisor (Ls i₀)
        rw [← add_smul]
        congr 1
        rw [hc]; ring
      · simp [hr', h]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib]
    simp [add_comm]
  have hrest : IsRelativelyAmple πY (∑ j, r' j • Divisor.toRDivisor (Ls j)) :=
    ⟨m, r', Ls, hm, fun j => by
      by_cases h : j = i₀
      · simp [hr', h, hc0]
      · simp [hr', h, hr j], hLs, rfl⟩
  have hperp := fun (p : ℕ) (M : Fin p → Divisor Y) (hM : ∀ i, (M i).IsCartier) =>
    exists_pos_isRelativelyAmple_add_sum_smul k sY sU hY hU πY hπs
      (NefPlusAmpleOver.isRelativelyAmple_toRDivisor' hHa) (fun i => Divisor.toRDivisor (M i))
      (fun i => ⟨1, fun _ => 1, fun _ => M i, fun _ => hM i, by simp; rfl⟩)
  rw [hsplit, ← add_assoc]
  exact NefPlusAmpleOver.isRelativelyAmple_add'
    (NefPlusAmpleOver.isRelativelyAmple_add_smul_of_isRelativelyNef sY πY sU
      hπ hπs hN hHa (fun p M hM => hperp p M hM) hc0) hrest

end MMP.Flips
