module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalSetComponents
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Singularities.KltOneResolution
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Positivity.Ample.PullbackMinusExceptional
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.AntiAmpleExceptional
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
public import MMP.AlgebraicGeometry.Singularities.Snc.SupportSubset
public import MMP.AlgebraicGeometry.Positivity.RelativelyAmpleSmul
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# A klt big boundary on a log resolution

Let `π : X ⟶ U` be a projective morphism of quasi-projective complex varieties, `(X, Δ)` a klt
pair with `Δ ≥ 0` big over `U`, and `f : Z ⟶ X` a projective log resolution of `(X, Δ)`. Let
`Φ₀ ≥ 0` and `E ≥ 0` be `ℝ`-divisors on `Z` without common components such that
`K_Z + Φ₀ = f^*(K_X + Δ) + E`, `f_* Φ₀ = Δ` and every component of `E` is exceptional over `X`,
and let `F ≥ 0` be an `ℝ`-divisor with `Supp F = Ex(f)`. Then for all sufficiently small `η > 0`
the pair `(Z, Φ₀ + η F)` is klt and `Φ₀ + η F` is big over `U` along `π ∘ f`.

## Main results

* `BCHM.IsLogResolution.exists_forall_isKawamataLogTerminal_isBigOver_add_smul`: for all
  sufficiently small `η > 0` the pair `(Z, Φ₀ + η F)` is klt and `Φ₀ + η F` is big over `U`.

## Implementation notes

Varieties are over `ℂ`, so the schemes live in `Scheme.{0}`. The pull-back `f^*(K_X + Δ)` is an
`ℝ`-divisor `G` with `Flips.IsRCartierPullback f (K_X + Δ) G` (unique when it exists), and the
relation `K_Z + Φ₀ = f^*(K_X + Δ) + E` is the equation `K_Z + Φ₀ = G + E` of `ℝ`-divisors. The
push-forward `f_*` is the birational transform `Mori.RationalMap.transformDivisor` of `f` viewed
as a rational map, and `Supp F = Ex(f)` is an equality of subsets of `Z` between the support
`Mori.DivisorWithCoeffs.supp` and the exceptional set `Flips.exceptionalSet f`. "Without common
components" says that at each prime divisor of `Z` one of the coefficients of `Φ₀` and `E`
vanishes. The projectivity of `π` is built into `Mori.RDivisor.IsBigOver`, and no normality of
`U` is assumed. The canonical divisors `K_X` and `K_Z` are Weil divisors passed as arguments to
`BCHM.IsLogResolution.exists_forall_isKawamataLogTerminal_isBigOver_add_smul`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.6.11][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori hiding IsLogResolution
open MMP.Flips

section Helpers

/-- Derive the standard instances from a normal variety. -/
local macro "var_inst " hX:ident sX:term:max : tactic =>
  `(tactic| (
    haveI := ($hX).1.toIsIntegral
    haveI := ($hX).2
    haveI := ($hX).1.toLocallyOfFiniteType
    haveI := ($hX).1.toQuasiCompact
    haveI := LocallyOfFiniteType.isLocallyNoetherian $sX
    haveI := QuasiCompact.compactSpace_of_compactSpace $sX
    haveI := ($hX).1.toIsSeparated
    haveI := ($hX).isSeparated))

/-- A prime divisor `Q` of `Z` over the prime divisor `P` of `X` under a proper birational
morphism: the push-forward of `D` has at `P` the coefficient of `D` at `Q`. -/
private theorem coeff_transformDivisor_of_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R Z) :
    (RationalMap.transformDivisor f.toRationalMap D) P = D Q := by
  var_inst hX sX
  var_inst hZ (f ≫ sX)
  haveI : IsSeparated f := IsSeparated.of_comp f sX
  haveI : IsDominant f := hf.isDominant
  have hbij := hf.functionFieldMap_bijective
  have := P.isDiscreteValuationRing_localRing
  haveI : ValuationRing (X.presheaf.stalk (f Q.genericPoint)) := by
    rw [h]; infer_instance
  haveI : IsIso (f.stalkMap Q.genericPoint) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hbij _
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f Q P).2 h)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f E' P).1 hE'
  haveI : ValuationRing (X.presheaf.stalk (f E'.genericPoint)) := by
    rw [h']; infer_instance
  haveI : IsIso (f.stalkMap E'.genericPoint) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hbij _
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (MMP.Positivity.eq_of_isIso_stalkMap f hbij (h.trans h'.symm))

/-- A prime divisor that is not exceptional lies over a prime divisor. -/
private theorem exists_map_eq_of_not_isExceptional {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor Z}
    (hQ : ¬ IsExceptionalPrimeDivisor sX f Q) :
    ∃ P : Mori.PrimeDivisor X, f Q.genericPoint = P.genericPoint := by
  var_inst hX sX
  obtain ⟨n, hn⟩ := Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim sX
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hZ hf hQ
  exact ⟨P, hP⟩

/-- A prime divisor over a prime divisor is not exceptional. -/
private theorem not_isExceptional_of_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) : ¬ IsExceptionalPrimeDivisor sX f Q := by
  var_inst hX sX
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hZ
    hf Q, h, P.coheight_genericPoint]
  norm_num

/-- Every prime divisor of the target has a prime divisor lying over it. -/
private theorem exists_map_eq {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) (P : Mori.PrimeDivisor X) :
    ∃ Q : Mori.PrimeDivisor Z, f Q.genericPoint = P.genericPoint := by
  var_inst hX sX
  var_inst hZ (f ≫ sX)
  obtain ⟨E, hE, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hZ hf P
  exact ⟨E, hE⟩

/-- A prime divisor lying over a prime divisor is a strict transform. -/
private theorem coeff_birationalInverseTransform_of_map_eq {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X}
    (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) :
    (birationalInverseTransform f hf D) Q = D P := by
  var_inst hX sX
  haveI := hZ.1.toIsIntegral
  haveI := hZ.1.toIsSeparated
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := hZ.isSeparated.1
  have h1 := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hZ.1 hf h
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq h1 (fun Q' hQ' => ?_) D
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
      (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf h1))

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- On a smooth scheme every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothScheme' {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [IsNormal Y] (hsm : IsSmoothScheme sY)
    (D : RDivisor Y) : IsCartierCombination D := by
  classical
  have hc := MMP.Fourfold.isCartier_of_isSmoothScheme hsm
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : Mori.PrimeDivisor Y) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : Mori.PrimeDivisor Y) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

/-- A boundary with coefficients `< 1` supported in an snc divisor of a smooth variety is klt. -/
private theorem isKawamataLogTerminal_of_isSNCDivisor {Y : Scheme.{0}} {s : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType s]
    (hY : IsNormalVariety ℂ s) (hsm : IsSmoothScheme s) {n : ℕ} {K : Divisor Y}
    (hK : K.IsCanonicalDivisor s n) {Γ : RDivisor Y} {G0 : Divisor Y}
    (hG0 : IsSNCDivisor s G0) (hG0supp : ∀ P, Γ.coeff P ≠ 0 → G0.coeff P = 1)
    (hbd : ∀ P, 0 ≤ Γ.coeff P ∧ Γ.coeff P < 1) : IsKawamataLogTerminal s n K Γ := by
  classical
  have hY1 : IsNormalVariety ℂ (𝟙 Y ≫ s) := by rw [Category.id_comp]; exact hY
  have hsm1 : IsSmoothScheme (𝟙 Y ≫ s) := by rw [Category.id_comp]; exact hsm
  have hb : IsBirationalMorphism (𝟙 Y) := isBirationalMorphism_of_isIso (𝟙 Y)
  have hcart : IsCartierCombination (Divisor.toRDivisor K + Γ) :=
    isCartierCombination_of_isSmoothScheme' hsm _
  let G' : Divisor Y := Finsupp.onFinset G0.support (fun P => if Γ.coeff P ≠ 0 then 1 else 0)
    (fun P hP => by
      rw [Finsupp.mem_support_iff]
      by_cases h : Γ.coeff P ≠ 0
      · have h1 : G0.coeff P = 1 := hG0supp P h
        rw [DivisorWithCoeffs.coeff_apply] at h1
        rw [h1]; exact one_ne_zero
      · simp [h] at hP)
  have hG'coeff : ∀ P, G'.coeff P = if Γ.coeff P ≠ 0 then 1 else 0 := fun P => rfl
  have hlog : Flips.IsLogResolution s Γ (𝟙 Y) := by
    refine ⟨⟨hY, fun P => ⟨(hbd P).1, (hbd P).2.le⟩⟩, ?_, hsm1, inferInstance, hb, G', ?_, ?_, ?_⟩
    · rw [Category.id_comp]; exact hY.1
    · intro P; rw [hG'coeff]; by_cases h : Γ.coeff P ≠ 0 <;> simp [h]
    · intro P
      have hs : (birationalInverseTransform (𝟙 Y) hb Γ).coeff P = Γ.coeff P :=
        coeff_birationalInverseTransform_of_map_eq hY hY1 hb (P := P) rfl Γ
      have hne : ¬ IsExceptionalPrimeDivisor s (𝟙 Y) P :=
        not_isExceptional_of_map_eq hY hY1 hb (P := P) rfl
      rw [hG'coeff, hs]
      by_cases h : Γ.coeff P ≠ 0 <;> simp [h, hne]
    · refine hG0.of_support_subset ?_ ?_
      · intro P; rw [hG'coeff]; by_cases h : Γ.coeff P ≠ 0 <;> simp [h]
      · exact Finsupp.support_onFinset_subset
  have hK1 : K.IsCanonicalDivisor (𝟙 Y ≫ s) n := by rw [Category.id_comp]; exact hK
  have hpush : Mori.RationalMap.transformDivisor (Scheme.Hom.toRationalMap (𝟙 Y)) K = K :=
    Finsupp.ext fun P =>
      coeff_transformDivisor_of_map_eq hY hY1 hb (P := P) (Q := P) rfl K
  have hpb : IsRCartierPullback (𝟙 Y) (Divisor.toRDivisor K + Γ) (Divisor.toRDivisor K + Γ) := by
    obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (𝟙 Y) hcart
    have : G = Divisor.toRDivisor K + Γ := Finsupp.ext fun E =>
      MMP.Fourfold.coeff_eq_of_isRCartierPullback E E rfl hG
    rwa [this] at hG
  exact IsLogResolution.isKawamataLogTerminal_of_forall_coeff_lt_one hlog hK hcart hK1 hpush hpb
    fun P => (hbd P).2

/-- A multiple of a divisor `ℝ`-linearly equivalent to zero over `U` is `ℝ`-linearly equivalent to
zero over `U`. -/
private theorem rLinearlyEquivalentOver_smul_zero {X U : Scheme.{0}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {D : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D 0) (t : ℝ) :
    RDivisor.RLinearlyEquivalentOver π (t • D) 0 := by
  obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := h
  refine ⟨k, l, t • r, φ, t • s, L, hL, ?_⟩
  rw [sub_zero] at heq ⊢
  rw [heq]
  simp [Finset.smul_sum, smul_smul, smul_add]

/-- The pull-back along a dominant morphism of a divisor which is a difference of `ℝ`-linearly
equivalent divisors exists. -/
private theorem exists_isRCartierPullback_of_rLinearlyEquivalentOver {X T U : Scheme.{0}}
    [IsIntegral X] [CompactSpace X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral T]
    [CompactSpace T] [IsLocallyNoetherian T] [IsNormal T] {π : X ⟶ U} (f : T ⟶ X) [IsDominant f]
    {D D' : RDivisor X} (h : RDivisor.RLinearlyEquivalentOver π D D') :
    ∃ G : RDivisor T, IsRCartierPullback f (D - D') G := by
  obtain ⟨k₀, l, r, φ, s, L, hL, e⟩ := h
  have hgen : ∀ j, ∀ Z : irreducibleComponents T,
      f (componentGenericPoint T Z) ∉ (L j).supp := fun j =>
    MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant f _
  have hpb : IsRCartierPullback f (∑ j, s j • Divisor.toRDivisor (L j))
      (∑ j, s j • Divisor.toRDivisor ((L j).pullback (hL j).1 (hgen j))) :=
    MMP.Fourfold.isRCartierPullback_sum _ _ _ fun j _ =>
      MMP.Fourfold.isRCartierPullback_smul _ (MMP.Fourfold.isRCartierPullback_toRDivisor
        (hL j).1 (hgen j) (Divisor.isPullback_pullback (hL j).1 (hgen j)))
  rw [e, add_comm]
  exact ⟨_, MMP.Fourfold.isRCartierPullback_add_sum_principal f hpb r φ⟩

/-- **Bigness of `Φ₀ + η F`.** Let `f : Z ⟶ X` be a projective birational morphism of normal
varieties with `X` quasi-projective over the quasi-projective `U`, `Δ` big over `U`, `Φ₀ ≥ 0` with
`f_* Φ₀ = Δ` and `F ≥ 0` supported on the exceptional prime divisors. Then `Φ₀ + η F` is big over
`U` along `f ≫ π` for every `η > 0`. -/
private theorem isBigOver_add_smul {X U Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) {Δ : RDivisor X} (hbig : Δ.IsBigOver π)
    {f : Z ⟶ X} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [LocallyOfFiniteType (f ≫ sX)] [IsProper f]
    (hX : IsNormalVariety ℂ sX) (hZ : IsNormalVariety ℂ (f ≫ sX))
    (hfb : IsBirationalMorphism f) (hfp : IsGrothendieckProjective f)
    {Φ₀ : RDivisor Z} (hΦ₀ : 0 ≤ Φ₀)
    (hpush : RationalMap.transformDivisor (X := Z) f.toRationalMap Φ₀ = Δ)
    {F : RDivisor Z} (hF : 0 ≤ F)
    (hexc : ∀ P : Mori.PrimeDivisor Z, F.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor sX f P)
    {η : ℝ} (hη : 0 < η) : (Φ₀ + η • F).IsBigOver (f ≫ π) := by
  classical
  var_inst hX sX
  var_inst hZ (f ≫ sX)
  haveI : IsDominant f := hfb.isDominant
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.1
  have hUv : AlgebraicGeometry.IsVariety ℂ sU := ((isQuasiProjectiveVariety_iff ℂ sU).1 hUq).1
  haveI : Mori.IsVariety ℂ sU := hUv
  haveI : Mori.IsVariety ℂ sX := hXv
  haveI : Mori.IsVariety ℂ (f ≫ sX) := hZ.1
  have hπproj : IsGrothendieckProjective π := hbig.1
  obtain ⟨A, -, hAamp, B, hB, hlin⟩ :=
    RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg hXv hUq hπ hbig
  have hAcart : IsCartierCombination (QDivisor.toRDivisor A) := by
    obtain ⟨m, r, L, hm, hr, hL, hrepr⟩ := hAamp
    exact ⟨m, r, L, fun j => (hL j).1, by
      simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using hrepr⟩
  obtain ⟨A', hA'⟩ := (existsUnique_isRCartierPullback f hAcart).exists
  obtain ⟨P₀', hP₀'⟩ := exists_isRCartierPullback_of_rLinearlyEquivalentOver (π := π) f hlin
  have hP₀ : RDivisor.RLinearlyEquivalentOver π (Δ - (QDivisor.toRDivisor A + B)) 0 := by
    obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := hlin
    exact ⟨k, l, r, φ, s, L, hL, by rw [sub_zero]; exact heq⟩
  have hP₀'lin : RDivisor.RLinearlyEquivalentOver (f ≫ π) P₀' 0 :=
    RDivisor.RLinearlyEquivalentOver.pullback hP₀ hP₀' (MMP.Fourfold.isRCartierPullback_zero f)
  have hH : IsRCartierPullback f (Δ - B) (A' + P₀') := by
    have := MMP.Fourfold.isRCartierPullback_add hA' hP₀'
    have heq : QDivisor.toRDivisor A + (Δ - (QDivisor.toRDivisor A + B)) = Δ - B := by abel
    rwa [heq] at this
  have hcoeffle : ∀ P : Mori.PrimeDivisor Z, ¬ IsExceptionalPrimeDivisor sX f P →
      (A' + P₀') P ≤ Φ₀ P := by
    intro P hP
    obtain ⟨Q, hQ⟩ := exists_map_eq_of_not_isExceptional hX hZ hfb hP
    have htr : RationalMap.transformPrimeDivisor (X := Z) f.toRationalMap P = some Q :=
      (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f P Q).2 hQ
    have h1 := IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hX hZ hfb hH htr
    have h2 : Φ₀ P = Δ Q := by
      rw [← hpush, coeff_transformDivisor_of_map_eq hX hZ hfb hQ]
    simp only [DivisorWithCoeffs.coeff_apply] at h1
    rw [h1, Finsupp.sub_apply, h2]
    have : 0 ≤ B Q := hB Q
    linarith
  have hFnn : ∀ P, 0 ≤ F P := fun P => hF P
  obtain ⟨t, ht0, ht1, htle⟩ := (A' + P₀').exists_pos_le_one_forall_mul_le F hη
  have hFpos : ∀ P : Mori.PrimeDivisor Z, IsExceptionalPrimeDivisor sX f P → 0 < F P := by
    intro P hP
    have h := (hexc P).2 hP
    rw [DivisorWithCoeffs.coeff_apply] at h
    exact lt_of_le_of_ne (hFnn P) (Ne.symm h)
  have hF0 : ∀ P : Mori.PrimeDivisor Z, ¬ IsExceptionalPrimeDivisor sX f P → F P = 0 := by
    intro P hP
    by_contra h
    exact hP ((hexc P).1 (by rwa [DivisorWithCoeffs.coeff_apply]))
  set B₁ : RDivisor Z := Φ₀ + η • F - t • (A' + P₀') with hB₁
  have hB₁nn : 0 ≤ B₁ := by
    intro P
    have h0 : 0 ≤ Φ₀ P := hΦ₀ P
    have h1 : B₁ P = Φ₀ P + η * F P - t * (A' + P₀') P := by
      simp [hB₁]
      ring
    show 0 ≤ B₁ P
    rw [h1]
    by_cases hP : IsExceptionalPrimeDivisor sX f P
    · have := htle P (hFpos P hP)
      linarith
    · have h2 := hcoeffle P hP
      rw [hF0 P hP]
      have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
      have h4 := mul_nonneg (sub_nonneg.2 ht1) h0
      nlinarith
  have hqp := ((isQuasiProjectiveVariety_iff ℂ sX).1 hXq).2
  have hHq : Stacks.HProjective.IsHQuasiProjective sX :=
    Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_exists_isAmple sX
      (Stacks.HProjective.exists_isAmple_of_isAffine _) hqp
  have hAmple : HasAmpleInvertibleSheaf X :=
    (hasAmpleInvertibleSheaf_iff X).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sX hqp)
  have hfpm : IsProjectiveMorphism f :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf f hAmple).1 hfp
  obtain ⟨W, hW0, hWc, hWamp⟩ :=
    MMP.Threefold.Resolution.exists_isCartier_isRelativelyAmple_neg_of_isProjectiveMorphism
      hZ.1 hX.1 hHq hfpm
      (MMP.Threefold.Resolution.exists_isFinite_morphismRestrict_of_isBirationalMorphism hfb)
  have hWample : MMP.Flips.IsRelativelyAmpleCartier f (-W) :=
    isRelativelyAmpleCartier_of_isRelativelyAmple hWc.neg hWamp
  obtain ⟨ε, hε, hamp⟩ := IsRCartierPullback.exists_isRelativelyAmple_sub_smul (k := ℂ) sU sX
    (f ≫ sX) hπ rfl hπproj hfp hAamp hA' (F := Divisor.toQDivisor W) (e := 1) le_rfl (D := W)
    (one_nsmul _).symm hWample
  have hamp2 := hamp.smul ht0
  have hWR : 0 ≤ Divisor.toRDivisor W := by
    intro P
    have h0 : 0 ≤ W P := hW0 P
    show 0 ≤ (Divisor.toRDivisor W) P
    rw [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
    exact_mod_cast h0
  have hEff : 0 ≤ (t * ε) • Divisor.toRDivisor W + B₁ := by
    intro P
    have h1 : 0 ≤ (Divisor.toRDivisor W) P := hWR P
    have h2 : 0 ≤ B₁ P := hB₁nn P
    show 0 ≤ ((t * ε) • Divisor.toRDivisor W + B₁) P
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have := mul_nonneg (mul_pos ht0 hε).le h1
    linarith
  have hmain : Φ₀ + η • F - (t • (A' - ε • QDivisor.toRDivisor (Divisor.toQDivisor W)) +
      ((t * ε) • Divisor.toRDivisor W + B₁)) = t • P₀' := by
    rw [QDivisor.toRDivisor_toQDivisor, hB₁]
    module
  have hrle : RDivisor.RLinearlyEquivalentOver (f ≫ π) (Φ₀ + η • F)
      (t • (A' - ε • QDivisor.toRDivisor (Divisor.toQDivisor W)) +
        ((t * ε) • Divisor.toRDivisor W + B₁)) := by
    obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := rLinearlyEquivalentOver_smul_zero hP₀'lin t
    exact ⟨k, l, r, φ, s, L, hL, by rw [hmain]; rw [sub_zero] at heq; exact heq⟩
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  have hproj : IsGrothendieckProjective (f ≫ π) := MMP.isProjective_comp hfp hπproj
  haveI : IsDominant π := hbig.2.1
  exact RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv (f ≫ π) hproj hamp2 hEff hrle

end Helpers

/-- **A klt big boundary on a log resolution.** Let `π : X ⟶ U` be a morphism of
quasi-projective complex varieties, `(X, Δ)` a klt pair (canonical divisor `K_X` of dimension
`n`) with `Δ ≥ 0` big over `U`, and `f : Z ⟶ X` a projective log resolution of `(X, Δ)` with
canonical divisor `K_Z`. Let `Φ₀ ≥ 0`, `E ≥ 0` be `ℝ`-divisors on `Z` without common components
with `K_Z + Φ₀ = f^*(K_X + Δ) + E`, `f_* Φ₀ = Δ` and every component of `E` exceptional over `X`,
and let `F ≥ 0` have `Supp F = Ex(f)`. Then there is `η₀ > 0` such that for every
`0 < η ≤ η₀` the pair `(Z, Φ₀ + η F)` is klt and `Φ₀ + η F` is big over `U` along `π ∘ f`. -/
@[mmp "lem_bcv_high_i"]
public theorem IsLogResolution.exists_forall_isKawamataLogTerminal_isBigOver_add_smul
    {X U Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K_X : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K_X Δ)
    (hΔ : 0 ≤ Δ) (hbig : Δ.IsBigOver π)
    {f : Z ⟶ X} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [LocallyOfFiniteType (f ≫ sX)]
    (hf : IsLogResolution sX Δ f) (hfp : IsGrothendieckProjective f)
    {K_Z : Divisor Z} (hK_Z : K_Z.IsCanonicalDivisor (f ≫ sX) n)
    {Φ₀ E G : RDivisor Z} (hΦ₀ : 0 ≤ Φ₀) (hE : 0 ≤ E)
    (hΦ₀E : ∀ P : Mori.PrimeDivisor Z, Φ₀.coeff P = 0 ∨ E.coeff P = 0)
    (hG : IsRCartierPullback f (Divisor.toRDivisor K_X + Δ) G)
    (hKΦ₀ : Divisor.toRDivisor K_Z + Φ₀ = G + E)
    (hpush : RationalMap.transformDivisor (X := Z) f.toRationalMap Φ₀ = Δ)
    (hEexc : ∀ P : Mori.PrimeDivisor Z, E.coeff P ≠ 0 → IsExceptionalPrimeDivisor sX f P)
    {F : RDivisor Z} (hF : 0 ≤ F) (hFsupp : (F.supp : Set Z) = Flips.exceptionalSet f) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      IsKawamataLogTerminal (f ≫ sX) n K_Z (Φ₀ + η • F) ∧ (Φ₀ + η • F).IsBigOver (f ≫ π) := by
  classical
  obtain ⟨hlv, hZvar, hZsm, hfproper, hfb, G0, hG0cc, hG0iff, hG0snc⟩ := id hf
  haveI := hfproper
  have hX : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hZ : IsNormalVariety ℂ (f ≫ sX) := ⟨hZvar, inferInstance⟩
  haveI : IsDominant f := hfb.isDominant
  have hexc : ∀ P : Mori.PrimeDivisor Z, F.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor sX f P :=
    coeff_ne_zero_iff_isExceptionalPrimeDivisor_of_supp_eq hX hZ hfb hFsupp
  have hpushE : RationalMap.transformDivisor (X := Z) f.toRationalMap E = 0 := by
    refine Finsupp.ext fun Q => ?_
    obtain ⟨P, hP⟩ := exists_map_eq hX hZ hfb Q
    have hPne : ¬ IsExceptionalPrimeDivisor sX f P := not_isExceptional_of_map_eq hX hZ hfb hP
    rw [coeff_transformDivisor_of_map_eq hX hZ hfb hP, Finsupp.coe_zero, Pi.zero_apply]
    by_contra h
    exact hPne (hEexc P (by rwa [DivisorWithCoeffs.coeff_apply]))
  have hpushK : RationalMap.transformDivisor (X := Z) f.toRationalMap K_Z = K_X := by
    have hGpush := transformDivisor_of_isRCartierPullback hX hZ hfb hG
    have h1 := congrArg (RationalMap.transformDivisor (X := Z) f.toRationalMap) hKΦ₀
    rw [map_add, map_add, hpush, hGpush, hpushE, add_zero, transformDivisor_toRDivisor_aux] at h1
    have h2 := add_right_cancel h1
    refine Finsupp.ext fun P => ?_
    have h3 := DFunLike.congr_fun h2 P
    rw [← DivisorWithCoeffs.coeff_apply, ← DivisorWithCoeffs.coeff_apply,
      Divisor.coeff_toRDivisor, Divisor.coeff_toRDivisor] at h3
    simp only [DivisorWithCoeffs.coeff_apply] at h3
    exact_mod_cast h3
  have hΓ : IsRCartierPullback f (Divisor.toRDivisor K_X + Δ)
      (Divisor.toRDivisor K_Z + (Φ₀ - E)) := by
    have : Divisor.toRDivisor K_Z + (Φ₀ - E) = G := by
      rw [← add_sub_assoc, hKΦ₀, add_sub_cancel_right]
    rw [this]; exact hG
  have hlt : ∀ P : Mori.PrimeDivisor Z, (Φ₀ - E).coeff P < 1 := fun P =>
    IsKawamataLogTerminal.coeff_lt_one_of_isRCartierPullback hklt f hZ hfb hK_Z hpushK hΓ P
  have hΦ₀lt : ∀ P : Mori.PrimeDivisor Z, Φ₀ P < 1 := fun P => by
    rcases hΦ₀E P with h | h
    · rw [DivisorWithCoeffs.coeff_apply] at h; rw [h]; exact one_pos
    · have := hlt P
      rw [DivisorWithCoeffs.coeff_apply] at h this
      rw [Finsupp.sub_apply, h, sub_zero] at this
      exact this
  obtain ⟨c, hc0, hc1, hcle⟩ := Φ₀.exists_nonneg_lt_one_forall_le hΦ₀lt
  obtain ⟨M, hM0, hMle⟩ := F.exists_pos_forall_le
  have hη₀ : 0 < (1 - c) / (2 * M) := div_pos (by linarith) (by positivity)
  have hkltpart : ∀ η : ℝ, 0 < η → η ≤ (1 - c) / (2 * M) →
      IsKawamataLogTerminal (f ≫ sX) n K_Z (Φ₀ + η • F) := by
    intro η hη hηle
    refine isKawamataLogTerminal_of_isSNCDivisor hZ hZsm hK_Z hG0snc ?_ ?_
    · intro P hP
      refine (hG0iff P).mpr ?_
      by_cases hex : IsExceptionalPrimeDivisor sX f P
      · exact Or.inr hex
      · left
        have hF0 : F P = 0 := by
          by_contra h
          exact hex ((hexc P).mp (by rwa [DivisorWithCoeffs.coeff_apply]))
        have hΦP : Φ₀ P ≠ 0 := by
          intro h
          apply hP
          rw [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.smul_apply, hF0, h]
          simp
        obtain ⟨Q, hQ⟩ := exists_map_eq_of_not_isExceptional hX hZ hfb hex
        rw [DivisorWithCoeffs.coeff_apply,
          coeff_birationalInverseTransform_of_map_eq hX hZ hfb hQ Δ, ← hpush,
          coeff_transformDivisor_of_map_eq hX hZ hfb hQ]
        exact hΦP
    · intro P
      have h0 : 0 ≤ Φ₀ P := hΦ₀ P
      have h1 : 0 ≤ F P := hF P
      have h2 : Φ₀ P ≤ c := hcle P
      have h3 : F P ≤ M := hMle P
      rw [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have h4 : η * F P ≤ (1 - c) / 2 := by
        calc η * F P ≤ η * M := mul_le_mul_of_nonneg_left h3 hη.le
          _ ≤ (1 - c) / (2 * M) * M := mul_le_mul_of_nonneg_right hηle hM0.le
          _ = (1 - c) / 2 := by field_simp
      constructor
      · positivity
      · linarith
  have hbigpart : ∀ η : ℝ, 0 < η → (Φ₀ + η • F).IsBigOver (f ≫ π) := fun η hη =>
    isBigOver_add_smul hXq hUq hπ hbig hX hZ hfb hfp hΦ₀ hpush hF hexc hη
  exact ⟨(1 - c) / (2 * M), hη₀, fun η hη hηle => ⟨hkltpart η hη hηle, hbigpart η hη⟩⟩

end MMP.BCHM
