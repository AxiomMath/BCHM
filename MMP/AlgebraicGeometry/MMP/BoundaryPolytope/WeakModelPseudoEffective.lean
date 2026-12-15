module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Positivity.BigPullbackBirational
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeDivisorDegree
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Positivity.Kleiman.RelativeReal
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.MMP.Contraction.ProjectiveBirationalContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# A pair with a weak log canonical model has pseudo-effective adjoint divisor

Let `π : X ⟶ U` be a dominant morphism of normal projective complex varieties, `(X, Δ)` a log
canonical pair with canonical divisor `K`, and `φ : X ⤏ Y` a weak log canonical model of
`K + Δ` over `U`. Then `K + Δ` is pseudo-effective over `U`.

Write `D = K + Δ` and `D' = φ_* D`, which is `ℝ`-Cartier and nef over `U`. A common resolution
`p : W ⟶ X`, `q : W ⟶ Y` of `φ` gives `p^* D = q^* D' + E` with `E ≥ 0`. For a `π`-ample
`ℝ`-Cartier divisor `H` and `ε > 0`, the divisor `p^* (ε H)` is big over `U`, hence
`p^* (ε H) ∼_{ℝ,U} A_W + B_W` with `A_W` ample over `U` and `B_W ≥ 0`. The divisor `q^* D'` is
nef over `U`, so `q^* D' + A_W` is ample over `U` by Kleiman's criterion, and
`p^* (D + ε H) ∼_{ℝ,U} (q^* D' + A_W) + (B_W + E)` is big over `U`. Pushing forward along the
birational contraction `p` shows that `D + ε H` is big over `U`.

## Main results

* `IsWeakLogCanonicalModel.isPseudoEffectiveOver`: if `φ` is a weak log canonical model of
  `K + Δ` over `U`, then `K + Δ` is pseudo-effective over `U`.

## Implementation notes

The varieties are complex, as in [BCHM], so the schemes live in `Scheme.{0}`. The base `U` is a
projective variety `IsProjectiveVariety ℂ sU` and `π` is a morphism over `ℂ`. The remaining
hypotheses of [BCHM] are consequences of these and of `IsWeakLogCanonicalModel`, and are not
repeated: projectivity of `π` and of `π_Y : Y ⟶ U` is part of the birational contraction over
`U`, the quasi-projectivity of `Y` is a field of the weak log canonical model, `X` is a projective
variety since it is integral and projective over the projective variety `U`, and `π_Y` is a
morphism over `ℂ` because `π_Y ∘ q` and `π ∘ p` agree for a common resolution `(W, p, q)`. The
normality of `U`, assumed in [BCHM], is not used and is dropped. The dominance of `π` is
necessary, since pseudo-effectivity over `U` forces it.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori

section NefPlusAmpleAux

open MMP.Flips
open RelativeNumericalCurveClasses (linearMap_ext divisorDegree divisorDegree_relativeClass
  presentationDegree presentationDegree_relativeClass
  exists_cartierDivisor_intersectionNumber_eq_divisorDegree
  divisorDegree_pos_of_isRelativelyAmpleCartier)

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

section Presentation

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X)
  [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y]

/-- For a presentation `D = ∑ⱼ rⱼ Lⱼ`, the number `∑ⱼ rⱼ deg_C 𝒪_Y(Lⱼ)` is a value of `D · C`. -/
private theorem isRIntersectionNumber_sum_degreeOn' (D : RDivisor Y) {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sY) :
    IsRIntersectionNumber k sY D r L C (∑ j, r j * (L j).degreeOn k sY C.ι C.dim_le (hL j)) :=
  ⟨hL, fun j => (L j).degreeOn k sY C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- Two presentations of the same `ℝ`-divisor give the same linear form on `N₁(Y/X)`. -/
private theorem presentationDegree_eq_of_eq' {m m' : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) (r' : Fin m' → ℝ) (L' : Fin m' → Divisor Y)
    (hL' : ∀ j, (L' j).IsCartier)
    (h : ∑ j, r j • Divisor.toRDivisor (L j) = ∑ j, r' j • Divisor.toRDivisor (L' j)) :
    presentationDegree sY f r L hL = presentationDegree sY f r' L' hL' := by
  refine linearMap_ext fun C hC => ?_
  rw [presentationDegree_relativeClass, presentationDegree_relativeClass]
  exact (IsRIntersectionNumber.eq_and_linear k sY C).1 _ r L r' L' _ _
    (isRIntersectionNumber_sum_degreeOn' sY _ r L hL rfl C)
    (isRIntersectionNumber_sum_degreeOn' sY _ r' L' hL' h C)

end Presentation

section Ample

variable {X Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- If `𝒪_Y(W) ≅ 𝒪_Y(E)` and `𝒪_Y(E)` is `f`-ample, the Cartier divisor `W` is `f`-ample. -/
private theorem isRelativelyAmpleCartier_of_iso' {f : Y ⟶ X} [QuasiCompact f] {D : Divisor Y}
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

/-- Adding finitely many `f`-ample `ℝ`-divisors to an `f`-ample one keeps it `f`-ample. -/
private theorem isRelativelyAmple_add_sum' {f : Y ⟶ X} {ι : Type*} (s : Finset ι)
    {A : RDivisor Y} {Z : ι → RDivisor Y} (hA : IsRelativelyAmple f A)
    (hZ : ∀ i ∈ s, IsRelativelyAmple f (Z i)) :
    IsRelativelyAmple f (A + ∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, add_left_comm]
    exact isRelativelyAmple_add' (hZ j (Finset.mem_insert_self j s))
      (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))

/-- A positive multiple of an `f`-ample Cartier divisor is `f`-ample. -/
private theorem isRelativelyAmple_smul_toRDivisor' {f : Y ⟶ X} {r : ℝ} (hr : 0 < r)
    {L : Divisor Y} (hL : IsRelativelyAmpleCartier f L) :
    IsRelativelyAmple f (r • Divisor.toRDivisor L) :=
  ⟨1, fun _ => r, fun _ => L, le_rfl, fun _ => hr, fun _ => hL, by simp⟩

/-- If `mH + F` and `mH - F` are `f`-ample Cartier divisors and `|u| < 2K`, then
`(2Km)H + uF = (K + u/2)(mH + F) + (K - u/2)(mH - F)` is `f`-ample. -/
private theorem isRelativelyAmple_smul_add_smul' {f : Y ⟶ X} {H F : Divisor Y} {m : ℕ}
    (hp : IsRelativelyAmpleCartier f (m • H + F))
    (hn : IsRelativelyAmpleCartier f (m • H + -F)) {K u : ℝ} (hu : |u| < 2 * K) :
    IsRelativelyAmple f ((2 * K * m) • Divisor.toRDivisor H + u • Divisor.toRDivisor F) := by
  have h : (2 * K * m) • Divisor.toRDivisor H + u • Divisor.toRDivisor F =
      (K + u / 2) • Divisor.toRDivisor (m • H + F) +
        (K - u / 2) • Divisor.toRDivisor (m • H + -F) := by
    simp only [map_add, map_neg, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  rw [h]
  exact isRelativelyAmple_add'
    (isRelativelyAmple_smul_toRDivisor' (by linarith [neg_abs_le u]) hp)
    (isRelativelyAmple_smul_toRDivisor' (by linarith [le_abs_self u]) hn)

/-- Relative ampleness of `ℝ`-Cartier divisors is open in every finite set of `ℝ`-Cartier
directions, for a proper morphism to a quasi-compact base (normality of the base is not needed). -/
private theorem exists_pos_isRelativelyAmple_add_sum_smul' {k : Type} [Field k]
    {sZ : X ⟶ Spec (.of k)} [QuasiCompact sZ] (g : Y ⟶ X) [IsProper g]
    {A : RDivisor Y} (hA : IsRelativelyAmple g A)
    {ι : Type*} [Fintype ι] (B : ι → RDivisor Y) (hB : ∀ i, IsCartierCombination (B i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ι → ℝ, (∀ i, |t i| < δ) →
      IsRelativelyAmple g (A + ∑ i, t i • B i) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sZ
  obtain ⟨M, a, H, hM, ha, hH, rfl⟩ := hA
  choose n b F hFc hBeq using hB
  let i₀ : Fin M := ⟨0, hM⟩
  let Λ := Σ i, Fin (n i)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 0 < m ∧ ∀ l : Λ,
      IsRelativelyAmpleCartier g (m • H i₀ + F l.1 l.2) ∧
        IsRelativelyAmpleCartier g (m • H i₀ + -F l.1 l.2) :=
    (Filter.eventually_gt_atTop 0).and <| Filter.eventually_all.2 fun l =>
      (Internal.RelativeRealAmplePerturbation.eventually_isRelativelyAmpleCartier_nsmul_add g
        (hH i₀) (hFc l.1 l.2)).and
        (Internal.RelativeRealAmplePerturbation.eventually_isRelativelyAmpleCartier_nsmul_add g
          (hH i₀) (hFc l.1 l.2).neg)
  obtain ⟨m, hm0, hmF⟩ := hev.exists
  set C : ℝ := ∑ l : Λ, (|b l.1 l.2| + 1) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun l _ => by positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  set δ : ℝ := a i₀ / (m * (C + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (ha i₀) (by positivity)
  refine ⟨δ, hδ0, fun t ht => ?_⟩
  set u : Λ → ℝ := fun l => t l.1 * b l.1 l.2
  set K : Λ → ℝ := fun l => δ * (|b l.1 l.2| + 1) / 2
  have hu : ∀ l, |u l| < 2 * K l := fun l => by
    simp only [u, K, abs_mul]
    nlinarith [ht l.1, abs_nonneg (b l.1 l.2), abs_nonneg (t l.1)]
  set c : ℝ := ∑ l, 2 * K l * m
  have hcδ : c = δ * m * C := by
    simp only [c, K, hC, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hca : c < a i₀ := by
    have h1 : δ * m * (C + 1) = a i₀ := by
      rw [hδ]; field_simp
    rw [hcδ]; nlinarith [mul_pos hδ0 hm]
  set a' : Fin M → ℝ := fun j => a j - if j = i₀ then c else 0
  have ha' : ∀ j, 0 < a' j := fun j => by
    simp only [a']; split_ifs with h
    · subst h; linarith
    · simpa using ha j
  let F' : Λ → RDivisor Y := fun l => Divisor.toRDivisor (F l.1 l.2)
  let H' : RDivisor Y := Divisor.toRDivisor (H i₀)
  have hBsum : ∑ i, t i • B i = ∑ l : Λ, u l • F' l := by
    simp only [hBeq, Finset.smul_sum, smul_smul, u, F', Λ]
    rw [Fintype.sum_sigma]
    rfl
  have hA' : ∑ j, a' j • Divisor.toRDivisor (H j) =
      ∑ j, a j • Divisor.toRDivisor (H j) - c • H' := by
    simp only [a', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, H']
  have heq : ∑ j, a j • Divisor.toRDivisor (H j) + ∑ i, t i • B i =
      ∑ j, a' j • Divisor.toRDivisor (H j) + ∑ l : Λ, ((2 * K l * m) • H' + u l • F' l) := by
    rw [hA', hBsum, Finset.sum_add_distrib, ← Finset.sum_smul]
    abel
  rw [heq]
  exact isRelativelyAmple_add_sum' _ ⟨M, a', H, hM, ha', hH, rfl⟩ fun l _ =>
    isRelativelyAmple_smul_add_smul' (hmF l).1 (hmF l).2 (hu l)

end Ample

section Kleiman

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X)
  [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
  [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sY]
  (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- The relative Kleiman criterion for a Cartier divisor of `Y`. -/
private theorem isRelativelyAmpleCartier_of_divisorDegree_pos' {W : Divisor Y} (hW : W.IsCartier)
    (h : ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < divisorDegree sY f W hW z) :
    IsRelativelyAmpleCartier f W := by
  have : IsIntegral Y := (inferInstance : AlgebraicGeometry.IsVariety k sY).toIsIntegral
  have : IsProper f := hfp.isProper
  obtain ⟨E, ⟨e⟩, hE⟩ := exists_cartierDivisor_intersectionNumber_eq_divisorDegree sY f W hW
  refine isRelativelyAmpleCartier_of_iso' hW e
    ((isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos sX sY f
      hfp hfs E).mpr fun z hz hz0 => ?_)
  rw [hE]
  exact h z hz hz0

include hfp hfs in
/-- Every presentation of an `f`-ample `ℝ`-divisor is positive on `NE̅(Y/X) ∖ 0`. -/
private theorem presentationDegree_pos_of_isRelativelyAmple' {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) {m : ℕ} (a : Fin m → ℝ) (M : Fin m → Divisor Y) (hM : ∀ j, (M j).IsCartier)
    (hAeq : A = ∑ j, a j • Divisor.toRDivisor (M j)) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < presentationDegree sY f a M hM z := by
  obtain ⟨n, r, L, hn, hr, hL, rfl⟩ := hA
  rw [presentationDegree_eq_of_eq' sY f a M hM r L (fun j => (hL j).1) hAeq.symm]
  intro z hz hz0
  simp only [presentationDegree, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hr j)
    (divisorDegree_pos_of_isRelativelyAmpleCartier sY f sX hfp hfs (hL j) z hz hz0))
    Finset.univ_nonempty

include hfp hfs in
/-- Every presentation of an `f`-ample `ℝ`-divisor is nonnegative on `NE̅(Y/X)`. -/
private theorem presentationDegree_nonneg_of_isRelativelyAmple' {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) {m : ℕ} (a : Fin m → ℝ) (M : Fin m → Divisor Y)
    (hM : ∀ j, (M j).IsCartier) (hAeq : A = ∑ j, a j • Divisor.toRDivisor (M j)) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, 0 ≤ presentationDegree sY f a M hM z := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · exact (presentationDegree_pos_of_isRelativelyAmple' sY f sX hfp hfs hA a M hM hAeq z hz hz0).le

end Kleiman

section Arithmetic

/-- If `h ± (δ/2) m ≥ 0` then `|m| ≤ (2/δ) h`. -/
private theorem abs_le_of_nonneg_add_half_smul' {δ h m : ℝ} (hδ : 0 < δ)
    (h₁ : 0 ≤ h + δ / 2 * m) (h₂ : 0 ≤ h + -(δ / 2) * m) : |m| ≤ 2 / δ * h := by
  have e : 2 / δ * (δ / 2) = 1 := by field_simp
  have hδ' : 0 ≤ 2 / δ := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hδ' h₁, mul_nonneg hδ' h₂]

/-- Every real number is an integer plus a remainder in `(0, 1]`. -/
private theorem exists_int_sub_mem_Ioc' (x : ℝ) : ∃ c : ℤ, 0 < x - c ∧ x - c ≤ 1 :=
  ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x], by push_cast; linarith [Int.le_ceil x]⟩

/-- The rearrangement `N ∑ sᵢ vᵢ = (∑ cᵢ vᵢ - κ h) + κ (h + ∑ (tᵢ/κ) vᵢ)` when
`cᵢ = N sᵢ - tᵢ`. -/
private theorem sum_smul_eq_smul_add_smul' {V ι : Type*} [AddCommGroup V] [Module ℝ V]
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
private theorem sub_sum_mul_sub_pos' {p : ℕ} {N r κ B φ h : ℝ} {t m : Fin p → ℝ} (hN : 0 ≤ N)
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
private noncomputable def degreeHom' (C : ProperCurve sY) :
    Divisor.cartierSubgroup (X := Y) →+ ℤ where
  toFun L := (L : Divisor Y).degreeOn k sY C.ι C.dim_le L.2
  map_zero' := Divisor.degreeOn_zero' k sY C.ι C.dim_le
  map_add' L₁ L₂ := Divisor.degreeOn_add k sY C.ι C.dim_le L₁.1 L₂.1 L₁.2 L₂.2

/-- The Cartier divisor `∑ cᵢ Mᵢ - κ H` as an element of the Cartier subgroup. -/
private noncomputable def cartierComb' {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    Divisor.cartierSubgroup (X := Y) :=
  ∑ i, c i • (⟨M i, hM i⟩ : Divisor.cartierSubgroup (X := Y)) - κ • ⟨H, hH⟩

omit [CompactSpace Y] in
private theorem coe_cartierComb' {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    (cartierComb' c M hM κ H hH : Divisor Y) = ∑ i, c i • M i - κ • H := by
  simp [cartierComb']

variable (f : Y ⟶ X)

omit [CompactSpace Y] in
/-- The linear form of `∑ cᵢ Mᵢ - κ H` is `∑ cᵢ (· Mᵢ) - κ (· H)`. -/
private theorem divisorDegree_cartierComb' {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    divisorDegree sY f _ (cartierComb' c M hM κ H hH).2 =
      ∑ i, (c i : ℝ) • divisorDegree sY f (M i) (hM i) - (κ : ℝ) • divisorDegree sY f H hH :=
  linearMap_ext fun C hC => by
    have e : (cartierComb' c M hM κ H hH : Divisor Y).degreeOn k sY C.ι C.dim_le
        (cartierComb' c M hM κ H hH).2 = degreeHom' sY C (cartierComb' c M hM κ H hH) := rfl
    refine (divisorDegree_relativeClass sY f _ (cartierComb' c M hM κ H hH).2 C hC).trans ?_
    rw [e]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      divisorDegree_relativeClass, cartierComb', map_sub, map_sum, map_zsmul]
    push_cast
    rfl

variable [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sY]
  (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- If `H + ∑ tᵢ Mᵢ` is `f`-ample whenever all `|tᵢ| < δ`, then on `NE̅(Y/X)` every `Mᵢ` is
bounded by `H`: `|(z · Mᵢ)| ≤ (2/δ) (z · H)`. -/
private theorem abs_divisorDegree_le_of_isRelativelyAmple_add' {p : ℕ} {H : Divisor Y}
    (hH : H.IsCartier) {M : Fin p → Divisor Y} (hM : ∀ i, (M i).IsCartier) {δ : ℝ} (hδ : 0 < δ)
    (hpert : ∀ t : Fin p → ℝ, (∀ i, |t i| < δ) →
      IsRelativelyAmple f (Divisor.toRDivisor H + ∑ i, t i • Divisor.toRDivisor (M i)))
    (i : Fin p) : ∀ z ∈ relativeClosedConeOfCurves sY f,
      |divisorDegree sY f (M i) (hM i) z| ≤ 2 / δ * divisorDegree sY f H hH z := by
  have hside : ∀ σ : ℝ, |σ| < δ → ∀ z ∈ relativeClosedConeOfCurves sY f,
      0 ≤ divisorDegree sY f H hH z + σ * divisorDegree sY f (M i) (hM i) z := by
    intro σ hσ z hz
    have h := hpert (Pi.single i σ) fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hσ
      · simpa [Pi.single_apply, hj] using hδ
    have := presentationDegree_nonneg_of_isRelativelyAmple' sY f sX hfp hfs h ![1, σ] ![H, M i]
      (fun j => by fin_cases j; exacts [hH, hM i])
      (by simp [Fin.sum_univ_two, Pi.single_apply]) z hz
    simpa [presentationDegree, Fin.sum_univ_two] using this
  intro z hz
  exact abs_le_of_nonneg_add_half_smul' hδ
    (hside _ (by rw [abs_of_pos (by positivity)]; linarith) z hz)
    (hside _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z hz)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsVariety k sX]
  [AlgebraicGeometry.IsVariety k sY] in
/-- A presentation of an `f`-nef `ℝ`-divisor is nonnegative on `NE̅(Y/X)`: it is nonnegative on
the classes of the contracted curves, hence on the cone they span, and by continuity on its
closure. -/
private theorem presentationDegree_nonneg_of_isRelativelyNef' {p : ℕ} (s : Fin p → ℝ)
    (M : Fin p → Divisor Y) (hM : ∀ i, (M i).IsCartier)
    (hnef : ∀ C : ProperCurve sY, C.IsContractedBy f →
      ∀ x : ℝ, IsRIntersectionNumber k sY (∑ i, s i • Divisor.toRDivisor (M i)) s M C x → 0 ≤ x) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, 0 ≤ presentationDegree sY f s M hM z := by
  have hcl : IsClosed
      {z : RelativeNumericalCurveClasses sY f | 0 ≤ presentationDegree sY f s M hM z} :=
    isClosed_le continuous_const
      (RelativeNumericalCurveClasses.continuous_presentationDegree sY f s M hM)
  have hsub : (relativeConeOfCurves sY f : Set (RelativeNumericalCurveClasses sY f)) ⊆
      {z | 0 ≤ presentationDegree sY f s M hM z} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨C, hC⟩, rfl⟩ := hx
      change 0 ≤ presentationDegree sY f s M hM (C.relativeClass f hC)
      rw [presentationDegree_relativeClass]
      exact hnef C hC _ (isRIntersectionNumber_sum_degreeOn' sY _ s M hM rfl C)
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
private theorem isRelativelyAmple_add_smul_of_isRelativelyNef' {N : RDivisor Y}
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
  have hφ : presentationDegree sY f s M hM =
      c • divisorDegree sY f H hHa.1 + presentationDegree sY f s₀ M₀ hM₀ := by
    simp only [presentationDegree, s, M]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hlow : ∀ z ∈ relativeClosedConeOfCurves sY f,
      c * divisorDegree sY f H hHa.1 z ≤ presentationDegree sY f s M hM z := fun z hz => by
    rw [hφ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, le_add_iff_nonneg_right]
    exact presentationDegree_nonneg_of_isRelativelyNef' sY f s₀ M₀ hM₀ (hN₀ ▸ hnef) z hz
  obtain ⟨δ, hδ, hpert⟩ := hpert (p₀ + 1) M hM
  obtain ⟨κ, hκ⟩ := exists_nat_gt (1 / δ)
  have hκpos : (0 : ℝ) < κ := lt_trans (by positivity) hκ
  have hκδ : 1 < κ * δ := by rwa [div_lt_iff₀ hδ] at hκ
  obtain ⟨K, hK⟩ := exists_nat_gt ((κ + ((p₀ + 1 : ℕ) : ℝ) * (2 / δ)) / c)
  have hKr : κ + ((p₀ + 1 : ℕ) : ℝ) * (2 / δ) < K * c := by rwa [div_lt_iff₀ hc] at hK
  have hKpos : (0 : ℝ) < K :=
    pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hKr) hc.le
  choose c' ht0 ht1 using fun i => exists_int_sub_mem_Ioc' ((K : ℝ) * s i)
  set G := cartierComb' c' M hM κ H hHa.1
  have hGa : IsRelativelyAmpleCartier f G :=
    isRelativelyAmpleCartier_of_divisorDegree_pos' sY f sX hfp hfs G.2 fun z hz hz0 => by
      have hsum : ∑ i, (c' i : ℝ) * divisorDegree sY f (M i) (hM i) z =
          K * presentationDegree sY f s M hM z -
          ∑ i, (K * s i - c' i) * divisorDegree sY f (M i) (hM i) z := by
        simp [sub_mul, presentationDegree, Finset.mul_sum, mul_assoc]
      simp only [G, divisorDegree_cartierComb', LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, hsum, Int.cast_natCast]
      exact sub_sum_mul_sub_pos' hKpos.le hKr
        (divisorDegree_pos_of_isRelativelyAmpleCartier sY f sX hfp hfs hHa z hz hz0) (hlow z hz)
        (fun i => abs_divisorDegree_le_of_isRelativelyAmple_add' sY f sX hfp hfs hHa.1 hM hδ hpert
          i z hz)
        ht0 ht1
  have hA'a := hpert (fun i => (K * s i - c' i) / κ) fun i => by
    rw [abs_of_pos (div_pos (ht0 i) hκpos), div_lt_iff₀ hκpos]
    linarith [ht1 i]
  have hGR : Divisor.toRDivisor (G : Divisor Y) =
      ∑ i, (c' i : ℝ) • Divisor.toRDivisor (M i) - (κ : ℝ) • Divisor.toRDivisor H := by
    rw [coe_cartierComb', map_sub, map_sum, map_zsmul]
    simp only [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  rw [hD, sum_smul_eq_smul_add_smul' _ (Divisor.toRDivisor H) hKpos.ne' hκpos.ne'
    (c := fun i => (c' i : ℝ)) (t := fun i => K * s i - c' i) (fun i => by ring), ← hGR]
  exact isRelativelyAmple_add' (isRelativelyAmple_smul' (isRelativelyAmple_toRDivisor' hGa)
    (by positivity)) (isRelativelyAmple_smul' hA'a (by positivity))

end NumericalInvariance

/-- **Nef plus ample is ample, over a base** (the base is only a variety, not necessarily
normal). -/
private theorem isRelativelyAmple_add_of_isRelativelyNef_aux
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {Y U : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} [AlgebraicGeometry.IsVariety k sY]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] (hU : AlgebraicGeometry.IsVariety k sU)
    {πY : Y ⟶ U} (hπ : IsGrothendieckProjective πY) (hπs : πY ≫ sU = sY)
    {N A : RDivisor Y} (hN : MMP.Flips.IsRelativelyNef k sY πY N)
    (hA : MMP.Flips.IsRelativelyAmple πY A) : MMP.Flips.IsRelativelyAmple πY (N + A) := by
  haveI : AlgebraicGeometry.IsVariety k sU := hU
  haveI : IsProper πY := hπ.isProper
  haveI : QuasiCompact sY := inferInstance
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
    exists_pos_isRelativelyAmple_add_sum_smul' (sZ := sU) πY (isRelativelyAmple_toRDivisor' hHa)
      (fun i => Divisor.toRDivisor (M i))
      (fun i => ⟨1, fun _ => 1, fun _ => M i, fun _ => hM i, by simp; rfl⟩)
  rw [hsplit, ← add_assoc]
  exact isRelativelyAmple_add'
    (isRelativelyAmple_add_smul_of_isRelativelyNef' sY πY sU hπ hπs hN hHa
      (fun p M hM => hperp p M hM) hc0) hrest

end NefPlusAmpleAux

private theorem rLinearlyEquivalentOver_add_right {X U : Scheme.{0}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {D D' : RDivisor X} (C : RDivisor X)
    (h : RDivisor.RLinearlyEquivalentOver π D D') :
    RDivisor.RLinearlyEquivalentOver π (D + C) (D' + C) := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [add_sub_add_right_eq_sub]; exact h⟩

/-- **The adjoint divisor of a pair with a weak log canonical model is pseudo-effective.** Let
`π : X ⟶ U` be a dominant morphism over `ℂ` from a normal complex variety `X` to a projective
complex variety `U`, and let `φ : X ⤏ Y` be a weak log canonical model over `U` of `K + Δ`, for a
log canonical pair `(X, Δ)` with canonical divisor `K`. Then `K + Δ` is pseudo-effective over
`U`. -/
@[mmp "lem_bcv_poly_weak_model_pseff"]
public theorem IsWeakLogCanonicalModel.isPseudoEffectiveOver {X Y U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (hU : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U} [IsDominant π] (hπ : π ≫ sU = sX)
    {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) :
    (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π := by
  classical
  have hNP := hφ.isNonPositive
  have hBC := hNP.isBirationalContractionOver
  have hπp : IsGrothendieckProjective π := hBC.isGrothendieckProjective
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hU.toIsVariety
  have hXp : Mori.IsProjectiveVariety ℂ sX := Mori.IsProjectiveVariety.of_isProjective hU hπp hπ
  have hXn : IsNormalVariety ℂ sX := ⟨hXp.toIsVariety, inferInstance⟩
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := Scheme.IsSeparated.of_isSeparated sU
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : QuasiSeparatedSpace U := inferInstance
  refine ⟨hπp, fun A hA ε hε => ?_⟩
  obtain ⟨W, p, q, hres, hLN, hNW, pD, qD', hpD, hqD, hE, -⟩ := hNP.exists_commonResolution
  have hWn : IsNormalVariety ℂ (p ≫ sX) := hres.isNormalVariety
  haveI hWv : AlgebraicGeometry.IsVariety ℂ (p ≫ sX) := hWn.1
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  have hpq : p ≫ π = q ≫ πY := hres.comp_eq_comp_of_isOver hBC.isOver
  have hπW : IsGrothendieckProjective (p ≫ π) :=
    AlgebraicGeometry.IsProjective.comp hres.isGrothendieckProjective_fst hπp
  have hsW : (p ≫ π) ≫ sU = p ≫ sX := by rw [Category.assoc, hπ]
  have hεA : MMP.Flips.IsRelativelyAmple π (ε • A) := by
    obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
    exact ⟨m, fun j => ε * r j, L, hm, fun j => mul_pos hε (hr j), hL,
      by simp [Finset.smul_sum, mul_smul]⟩
  have hεAc : MMP.Flips.IsCartierCombination (ε • A) := by
    obtain ⟨m, r, L, hm, hr, hL, h⟩ := hεA
    exact ⟨m, r, L, fun j => (hL j).1, h⟩
  obtain ⟨pε, hpε, -⟩ := MMP.Flips.existsUnique_isRCartierPullback p hεAc
  have hbigεA : RDivisor.IsBigOver π (ε • A) :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hπp hεA (le_refl 0)
      ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  have hbigW : RDivisor.IsBigOver (p ≫ π) pε :=
    RDivisor.IsBigOver.comp_of_isRCartierPullback (sX := sX) hres.isGrothendieckProjective_fst
      hres.isBirationalMorphism_fst hbigεA hpε
  obtain ⟨AW, -, hAW, BW, hBW, hlin⟩ :=
    RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg (sX := p ≫ sX) (sU := sU) hWv
      hU.isQuasiProjectiveVariety hsW hbigW
  obtain ⟨hYv, -⟩ := (isQuasiProjectiveVariety_iff ℂ sY).1 hφ.isQuasiProjectiveVariety_target
  haveI : IsSeparated sY := hYv.toIsSeparated
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact (p ≫ sX) := hWv.toQuasiCompact
  have hnefY := hφ.isRelativelyNef
  have hnefW : MMP.Flips.IsRelativelyNef ℂ (p ≫ sX) (p ≫ π) qD' :=
    MMP.Flips.IsRCartierPullback.isRelativelyNef_of_isRelativelyNef hres.comp_eq_comp
      hpq.symm hqD hnefY
  have hamp : MMP.Flips.IsRelativelyAmple (p ≫ π) (qD' + QDivisor.toRDivisor AW) :=
    isRelativelyAmple_add_of_isRelativelyNef_aux hUv hπW hsW hnefW hAW
  have hbig' : RDivisor.IsBigOver (p ≫ π) (pD + pε) := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv (p ≫ π) hπW hamp
      (B := BW + (pD - qD')) (add_nonneg hBW hE) ?_
    have h1 := rLinearlyEquivalentOver_add_right pD hlin
    have e1 : pD + pε = pε + pD := add_comm _ _
    have e2 : qD' + QDivisor.toRDivisor AW + (BW + (pD - qD')) =
        QDivisor.toRDivisor AW + BW + pD := by abel
    rw [e1, e2]
    exact h1
  have hpDε : MMP.Flips.IsRCartierPullback p (Divisor.toRDivisor K + Δ + ε • A) (pD + pε) := by
    have := MMP.Flips.IsRCartierPullback.smul_add_smul hpD hpε 1 1
    simpa using this
  have hBCp : IsBirationalContractionOver (p ≫ π) π p.toRationalMap :=
    isBirationalContractionOver_comp_toRationalMap hWv hXn rfl
      hres.isGrothendieckProjective_fst hres.isBirationalMorphism_fst hπp
  have h2 := hBCp.isBigOver_transformDivisor hWn hXn hbig'
  rwa [MMP.Flips.transformDivisor_of_isRCartierPullback hXn hWn
    hres.isBirationalMorphism_fst hpDε] at h2

end MMP.BCHM.RationalMap
