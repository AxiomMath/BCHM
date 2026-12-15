module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Divisor.Arithmetic
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleKlt
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleRoundDown
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelNumericalEquivalence
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Singularities.Snc.KltOfCoeffLtOne
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.MMP.Fourfold.MinimalModel.LowerDimDltModel

/-!
# Replacing the ample part of the boundary by a general ample divisor

Let `U` be a normal projective complex variety, `π_Y : Y ⟶ U` a projective morphism from a
smooth variety `Y`, `𝒮` a reduced snc divisor on `Y`, `(Y, Φ)` a klt pair with `Supp Φ ⊆ 𝒮`,
and `H` a `π_Y`-ample `ℚ`-divisor with `Φ - H ≥ 0` and `Supp H ⊆ 𝒮`. Then there are an
effective `π_Y`-ample `ℚ`-divisor `A_Y` and an `ℝ`-divisor `B' ≥ 0` such that no component of
`A_Y` is a component of `𝒮`, the reduced divisor with support `𝒮 ∪ Supp A_Y` is snc,
`Supp B' ⊆ 𝒮`, `(Y, A_Y + B')` is klt with `⌊A_Y + B'⌋ = 0`, `K_Y + A_Y + B' ∼_{ℝ,U} K_Y + Φ`,
and a log terminal model of `K_Y + A_Y + B'` over `U` yields one of `K_Y + Φ`.

One takes `B' = Φ - sH` for a small rational `s > 0`, so that all coefficients of `B'` lie in
`[0, 1)`, and `A_Y` a general member of the `ℚ`-linear system of `sH` over `U`, meeting `𝒮`
transversally. The two log canonical divisors are numerically equivalent over `U`, so they have
the same log terminal models.

## Main results

* `Flips.IsKawamataLogTerminal.exists_isRelativelyAmple_disjoint_isSNCDivisor`

## Implementation notes

Varieties are schemes over `ℂ` in universe `0`, `π_Y` is a morphism over `ℂ`, and an explicit
canonical divisor `K` of `Y` of dimension `n` is shared by the pairs `(Y, Φ)` and `(Y, A_Y + B')`.
Normality of `Y` is part of `Flips.IsKawamataLogTerminal`; smoothness is `Mori.IsSmoothScheme`.
The snc divisor `𝒮` is an integral divisor satisfying `Flips.IsSNCDivisor`, which contains
reducedness. Supports are the finite sets of components (`Finsupp.support`); "no component of
`A_Y` is a component of `𝒮`" is the disjointness of these sets, and the reduced divisor with
support `𝒮 ∪ Supp A_Y` is `Intersection.reducedDivisorOf` of their union. "Has a log terminal
model over `U`" is the existence of a normal variety `W`, a morphism `π_W : W ⟶ U` over `ℂ` and a
rational map `φ : Y ⤏ W` with `BCHM.RationalMap.IsLogTerminalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 4.3.1, sixth step
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsKawamataLogTerminal

open MMP.Mori MMP.BCHM

section Aux

/-- The coefficients of a klt boundary are `< 1`. -/
private theorem klt_coeff_lt_one_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (h : MMP.Flips.IsKawamataLogTerminal sX n K Δ)
    (P : Mori.PrimeDivisor X) : Δ.coeff P < 1 := by
  have hX : IsNormalVariety ℂ sX := h.1.isNormalVariety
  refine lt_of_le_of_ne (h.1.isBoundary P).2 fun h1 => ?_
  let DP : ProperDivisorOver ℂ sX :=
    ⟨DivisorOver.ofPrimeDivisor ℂ hX P, (inferInstance : IsProper (𝟙 X))⟩
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX h.2.1 h.2.2.1 DP
  have hval : DP.valuation = P.divisorialValuation :=
    Valuation.ext fun φ => by
      change P.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
      rw [functionFieldMap_id_apply]
  have ha' : a = -1 := by
    have := IsDiscrepancy.eq_neg_coeff (hval ▸ ha)
    rw [this, h1]
  have hlog : IsLogDiscrepancy sX n K Δ DP.valuation (1 + a) := ⟨a, ha, rfl⟩
  have := h.2.2.2 DP.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter DP) _ hlog
  rw [ha'] at this
  norm_num at this

/-- A prime divisor is not exceptional over the identity. -/
private theorem not_isExceptionalPrimeDivisor_id {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) (P : Mori.PrimeDivisor X) :
    ¬ IsExceptionalPrimeDivisor sX (𝟙 X) P := by
  have hY1 : IsNormalVariety ℂ (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hX
  have hb : IsBirationalMorphism (𝟙 X) := isBirationalMorphism_of_isIso (𝟙 X)
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hY1
    hb P]
  change ¬ 2 ≤ Order.coheight P.genericPoint
  rw [P.coheight_genericPoint]
  norm_num

/-- The identity of a smooth variety is a log resolution of a reduced snc divisor. -/
private theorem isLogResolution_id {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) (hsm : IsSmoothScheme sX) {S : Divisor X}
    (hS : MMP.Flips.IsSNCDivisor sX S) :
    MMP.Flips.IsLogResolution sX (Divisor.toRDivisor S) (𝟙 X) := by
  classical
  have hbd : IsBoundary (Divisor.toRDivisor S) := fun P => by
    rcases hS.1 P with h | h <;> simp [Divisor.coeff_toRDivisor, h]
  have hY1 : IsNormalVariety ℂ (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hX
  have hsm1 : IsSmoothScheme (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hsm
  have hb : IsBirationalMorphism (𝟙 X) := isBirationalMorphism_of_isIso (𝟙 X)
  refine ⟨⟨hX, hbd⟩, ?_, hsm1, inferInstance, hb, S, hS.1, ?_, ?_⟩
  · rw [Category.id_comp]; exact hX.1
  · intro P
    have hs : (birationalInverseTransform (𝟙 X) hb (Divisor.toRDivisor S)).coeff P =
        (Divisor.toRDivisor S).coeff P :=
      birationalInverseTransform_apply_of_genericPoint_eq hX (𝟙 X) hY1.1 hb _ (P := P) rfl
    rw [hs, Divisor.coeff_toRDivisor]
    constructor
    · intro h
      left
      rw [h]; norm_num
    · rintro (h | h)
      · rcases hS.1 P with h0 | h1
        · rw [h0] at h; simp at h
        · exact h1
      · exact absurd h (not_isExceptionalPrimeDivisor_id hX P)
  · rw [Category.id_comp]; exact hS

private theorem coeff_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y)
    (Q : Mori.PrimeDivisor Y) :
    ((c : ℚ)⁻¹ • Divisor.toQDivisor D).coeff Q = (c : ℚ)⁻¹ * (D.coeff Q : ℚ) := by
  change ((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q = _
  simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff]

private theorem toRDivisor_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y) :
    QDivisor.toRDivisor ((c : ℚ)⁻¹ • Divisor.toQDivisor D) =
      (c : ℝ)⁻¹ • Divisor.toRDivisor D := by
  ext Q
  have h' : (((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q) = (c : ℚ)⁻¹ * (D Q : ℚ) :=
    coeff_inv_smul_toQDivisor_aux c D Q
  change ((((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q : ℚ) : ℝ) = (c : ℝ)⁻¹ * ((D Q : ℤ) : ℝ)
  rw [h']; push_cast; ring

/-- A positive rational multiple of a relatively ample `ℝ`-divisor is relatively ample. -/
private theorem isRelativelyAmple_ratCast_smul_aux {Y U : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ U} {A : RDivisor Y}
    (hA : MMP.Flips.IsRelativelyAmple f A) {c : ℝ} (hc : 0 < c) :
    MMP.Flips.IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
  simp [Finset.smul_sum, mul_smul]

/-- The `ℝ`-divisor of a rational multiple of a `ℚ`-divisor. -/
private theorem toRDivisor_ratCast_smul_aux {Y : Scheme.{0}} (s : ℚ) (H : QDivisor Y) :
    QDivisor.toRDivisor (s • H) = (s : ℝ) • QDivisor.toRDivisor H := by
  refine Finsupp.ext fun P => ?_
  have h1 : (QDivisor.toRDivisor (s • H)) P = (((s • H) P : ℚ) : ℝ) :=
    QDivisor.coeff_toRDivisor _ _
  have h2 : (QDivisor.toRDivisor H) P = ((H P : ℚ) : ℝ) := QDivisor.coeff_toRDivisor _ _
  have h3 : ((s : ℝ) • QDivisor.toRDivisor H) P = (s : ℝ) * (QDivisor.toRDivisor H) P := rfl
  rw [h1, h3, h2]
  simp

end Aux

open scoped Classical in
/-- **Replacing the ample part of the boundary by a general ample divisor.** Let `π_Y : Y ⟶ U`
be a projective morphism over `ℂ` from a smooth variety to a normal projective variety, `K` a
canonical divisor of `Y` of dimension `n`, `𝒮` a reduced snc divisor on `Y`, `(Y, Φ)` a klt pair
with `Supp Φ ⊆ 𝒮`, and `H` a `π_Y`-ample `ℚ`-divisor with `H ≤ Φ` and `Supp H ⊆ 𝒮`. Then there
are an effective `π_Y`-ample `ℚ`-divisor `A` with no component in `𝒮` such that the reduced
divisor with support `𝒮 ∪ Supp A` is snc, and an `ℝ`-divisor `B' ≥ 0` with `Supp B' ⊆ 𝒮`, such
that `(Y, A + B')` is klt, `⌊A + B'⌋ = 0`, `K + A + B' ∼_{ℝ,U} K + Φ`, and if `K + A + B'` has a
log terminal model over `U`, then so does `K + Φ`. -/
@[mmp "lem_bsl_b_to_c_general_ample"]
public theorem exists_isRelativelyAmple_disjoint_isSNCDivisor
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY] (hYsm : IsSmoothScheme sY)
    {πY : Y ⟶ U} (hπ : πY ≫ sU = sY) (hπp : IsGrothendieckProjective πY)
    {S : Divisor Y} (hS : MMP.Flips.IsSNCDivisor sY S)
    {n : ℕ} {K : Divisor Y} {Φ : RDivisor Y} (hΦ : MMP.Flips.IsKawamataLogTerminal sY n K Φ)
    (hΦS : Φ.support ⊆ S.support) {H : QDivisor Y}
    (hH : MMP.Flips.IsRelativelyAmple πY (QDivisor.toRDivisor H))
    (hHΦ : QDivisor.toRDivisor H ≤ Φ) (hHS : H.support ⊆ S.support) :
    ∃ (A : QDivisor Y) (B : RDivisor Y), A.IsEffective ∧
      MMP.Flips.IsRelativelyAmple πY (QDivisor.toRDivisor A) ∧ Disjoint A.support S.support ∧
      MMP.Flips.IsSNCDivisor sY (MMP.Intersection.reducedDivisorOf (S.support ∪ A.support)) ∧
      0 ≤ B ∧ B.support ⊆ S.support ∧
      MMP.Flips.IsKawamataLogTerminal sY n K (QDivisor.toRDivisor A + B) ∧
      DivisorWithCoeffs.roundDown (QDivisor.toRDivisor A + B) = 0 ∧
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).RLinearlyEquivalentOver πY
        (Divisor.toRDivisor K + Φ) ∧
      ((∃ (W : Scheme.{0}) (_ : IsLocallyNoetherian W) (_ : IsNormal W) (sW : W ⟶ Spec (.of ℂ))
          (πW : W ⟶ U) (φ : Y.RationalMap W),
          πW ≫ sU = sW ∧
            RationalMap.IsLogTerminalModel sY sW πY πW n K (QDivisor.toRDivisor A + B) φ) →
        ∃ (W : Scheme.{0}) (_ : IsLocallyNoetherian W) (_ : IsNormal W) (sW : W ⟶ Spec (.of ℂ))
          (πW : W ⟶ U) (φ : Y.RationalMap W),
          πW ≫ sU = sW ∧ RationalMap.IsLogTerminalModel sY sW πY πW n K Φ φ) := by
  classical
  have hYproj : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hπp hπ
  haveI hYvar : AlgebraicGeometry.IsVariety ℂ sY := hYproj.toIsVariety
  have hYn : IsNormalVariety ℂ sY := hΦ.1.isNormalVariety
  have hK := hΦ.2.1
  have hlt : ∀ P : Mori.PrimeDivisor Y, Φ.coeff P < 1 := klt_coeff_lt_one_aux hΦ
  have hΦ0 : ∀ P : Mori.PrimeDivisor Y, 0 ≤ Φ.coeff P := fun P => (hΦ.1.isBoundary P).1
  set Hr : RDivisor Y := QDivisor.toRDivisor H with hHr
  have hHrle : ∀ P : Mori.PrimeDivisor Y, Hr.coeff P ≤ Φ.coeff P := fun P => hHΦ P
  have hHrS : ∀ P : Mori.PrimeDivisor Y, Hr.coeff P ≠ 0 → P ∈ S.support := by
    intro P hP
    apply hHS
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    have h2 : (QDivisor.toRDivisor H) P = ((H P : ℚ) : ℝ) := QDivisor.coeff_toRDivisor _ _
    change (QDivisor.toRDivisor H) P = 0
    rw [h2, h0]; simp
  obtain ⟨s, hs0, hs1, hsB⟩ : ∃ s : ℚ, 0 < s ∧ s ≤ 1 ∧
      ∀ P : Mori.PrimeDivisor Y, Φ.coeff P - (s : ℝ) * Hr.coeff P < 1 := by
    have hev : ∀ᶠ x : ℝ in nhds 0, ∀ P ∈ Φ.support ∪ Hr.support,
        Φ.coeff P - x * Hr.coeff P < 1 := by
      refine (Filter.eventually_all_finset _).2 fun P _ => ?_
      have hc : Continuous fun x : ℝ => Φ.coeff P - x * Hr.coeff P := by fun_prop
      exact Filter.Tendsto.eventually_lt_const (by simpa using hlt P) (hc.tendsto 0)
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨s, hs0, hs1⟩ := exists_rat_btwn (lt_min hε one_pos)
    have hsε : (s : ℝ) < ε := hs1.trans_le (min_le_left _ _)
    have hs1' : (s : ℝ) < 1 := hs1.trans_le (min_le_right _ _)
    refine ⟨s, by exact_mod_cast hs0, by exact_mod_cast hs1'.le, fun P => ?_⟩
    by_cases hP : P ∈ Φ.support ∪ Hr.support
    · exact hεs (y := (s : ℝ)) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsε) P hP
    · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hP
      have h1 : Φ.coeff P = 0 := hP.1
      have h2 : Hr.coeff P = 0 := hP.2
      rw [h1, h2]; norm_num
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  set A₀ : QDivisor Y := s • H with hA₀
  set B : RDivisor Y := Φ - (s : ℝ) • Hr with hBdef
  have hA₀R : QDivisor.toRDivisor A₀ = (s : ℝ) • Hr := toRDivisor_ratCast_smul_aux s H
  have hBc : ∀ P : Mori.PrimeDivisor Y, B.coeff P = Φ.coeff P - (s : ℝ) * Hr.coeff P := fun P => by
    simp only [hBdef, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
  have hB0 : 0 ≤ B := fun P => by
    change 0 ≤ B.coeff P
    rw [hBc]
    nlinarith [hΦ0 P, hHrle P]
  have hBS : B.support ⊆ S.support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP
    have hP' : B.coeff P ≠ 0 := hP
    rw [hBc] at hP'
    by_cases h1 : Φ.coeff P = 0
    · by_cases h2 : Hr.coeff P = 0
      · rw [h1, h2] at hP'; simp at hP'
      · exact hHrS P h2
    · exact hΦS (Finsupp.mem_support_iff.2 h1)
  have hB1 : ∀ P : Mori.PrimeDivisor Y, B.coeff P < 1 := fun P => by rw [hBc]; exact hsB P
  have hA₀amp : MMP.Flips.IsRelativelyAmple πY (QDivisor.toRDivisor A₀) := by
    rw [hA₀R]; exact isRelativelyAmple_ratCast_smul_aux hH hs0'
  have hA₀c : A₀.IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme hYsm A₀
  have hYn' : IsNormalVariety ℂ sY := hYn
  let T : Unit → MMP.BCHM.LogResolutionTriple sY := fun _ =>
    { Y := Y, f := 𝟙 Y, sigma := S, G := S, isReducedEffective_G := hS.1,
      isLogResolution := isLogResolution_id hYn hYsm hS,
      isSNCDivisor_sigma := by rw [Category.id_comp]; exact hS,
      coeff_sigma_eq_one_of_isExceptional := fun P hP =>
        absurd hP (not_isExceptionalPrimeDivisor_id hYn P),
      coeff_sigma_eq_one_of_birationalInverseTransform := fun hf' P hP => by
        have hY1 : Mori.IsVariety ℂ (𝟙 Y ≫ sY) := by rw [Category.id_comp]; exact hYvar
        have hs : (birationalInverseTransform (𝟙 Y) hf' S).coeff P = S.coeff P :=
          birationalInverseTransform_apply_of_genericPoint_eq hYn (𝟙 Y) hY1 hf' S
            (P := P) rfl
        rw [hs] at hP
        rcases hS.1 P with h | h
        · exact absurd h hP
        · exact h }
  obtain ⟨Afam, hfam, hlin⟩ := MMP.BCHM.exists_isGeneralAmpleFamily_qLinearlyEquivalentOver
    hYproj hU hπ (J := Unit) T (ι := Unit) (fun _ => A₀) (fun _ => hA₀c)
    (fun _ => hA₀amp)
  have hfam0 := hfam
  obtain ⟨nn, H₀, hn2, hHeff, hHamp, hAH, hj⟩ := hfam
  obtain ⟨hdisj, H', hpb, -, hsnc⟩ := hj ()
  obtain ⟨hB', hpb'⟩ := hpb ()
  have hH' : H' () = H₀ () :=
    Divisor.IsPullback.eq (hHamp ()).1 hpb'
      (Divisor.isPullback_id (H₀ ()) hB')
  have hsnc' : MMP.Flips.IsSNCDivisor sY (H₀ () + S) := by
    have h := hsnc
    simp only [T, Category.id_comp, Finset.univ_unique, Finset.sum_singleton, hH'] at h
    exact h
  have hn0 : (0 : ℚ) < nn () := by
    have := hn2 (); exact_mod_cast (by omega : 0 < nn ())
  have hAcoeff : ∀ P : Mori.PrimeDivisor Y,
      (Afam ()).coeff P = ((nn () : ℚ))⁻¹ * ((H₀ ()).coeff P : ℚ) := fun P => by
    rw [hAH (), coeff_inv_smul_toQDivisor_aux]
  have hmemA : ∀ P : Mori.PrimeDivisor Y, P ∈ (Afam ()).support ↔ (H₀ ()).coeff P ≠ 0 := by
    intro P
    rw [Finsupp.mem_support_iff]
    change (Afam ()).coeff P ≠ 0 ↔ _
    rw [hAcoeff]
    constructor
    · intro h h0
      apply h
      rw [h0]; simp
    · intro h h0
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact (inv_ne_zero hn0.ne') h0
      · exact h (by exact_mod_cast h0)
  have hred : MMP.Intersection.reducedDivisorOf (S.support ∪ (Afam ()).support) =
      H₀ () + S := by
    refine Finsupp.ext fun P => ?_
    change (MMP.Intersection.reducedDivisorOf _).coeff P = (H₀ () + S).coeff P
    rw [MMP.Intersection.coeff_reducedDivisorOf, DivisorWithCoeffs.coeff_add]
    have h1 := hsnc'.1 P
    rw [DivisorWithCoeffs.coeff_add] at h1
    have h2 := hS.1 P
    have h3 := hHeff () P
    have h4 := hdisj () P
    have key : (P ∈ S.support ∪ (Afam ()).support) ↔
        (S.coeff P ≠ 0 ∨ (H₀ ()).coeff P ≠ 0) := by
      rw [Finset.mem_union, hmemA, Finsupp.mem_support_iff]
      rfl
    by_cases hc : S.coeff P ≠ 0 ∨ (H₀ ()).coeff P ≠ 0
    · rw [if_pos (key.2 hc)]
      omega
    · rw [if_neg (fun h => hc (key.1 h))]
      push Not at hc
      omega
  have hklt0 : MMP.Flips.IsKawamataLogTerminal sY n K B :=
    MMP.Flips.isKawamataLogTerminal_of_isSNCDivisor sY hYvar hYsm hS
      (DivisorWithCoeffs.isEffective_iff_nonneg.2 hB0)
      (fun P hP => hBS (Finsupp.mem_support_iff.2 hP)) hB1 hK
  have hAB : MMP.Flips.IsKawamataLogTerminal sY n K (QDivisor.toRDivisor (Afam ()) + B) := by
    have h := MMP.BCHM.IsKawamataLogTerminal.add_sum_smul_of_isGeneralAmpleFamily hklt0
      (π := πY) (T := T) () hBS hfam0 (s := fun _ => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩)
    have hEq : B + ∑ i : Unit, (1 : ℝ) • QDivisor.toRDivisor (Afam i) =
        QDivisor.toRDivisor (Afam ()) + B := by
      simp [add_comm]
    rw [hEq] at h
    exact h
  have hrdB : DivisorWithCoeffs.roundDown B = 0 := by
    refine Finsupp.ext fun P => ?_
    have h1 : (DivisorWithCoeffs.roundDown B) P = ⌊B.coeff P⌋ :=
      DivisorWithCoeffs.coeff_roundDown _ _
    rw [h1, Finsupp.zero_apply]
    exact Int.floor_eq_zero_iff.2 ⟨hB0 P, hB1 P⟩
  have hrd : DivisorWithCoeffs.roundDown (QDivisor.toRDivisor (Afam ()) + B) = 0 := by
    have h := MMP.BCHM.IsGeneralAmpleFamily.roundDown_add_sum_smul hfam0 () (Θ := B)
      (fun P hP => Finsupp.mem_support_iff.1 (hBS (Finsupp.mem_support_iff.2 hP)))
      (s := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)
    have hEq : B + ∑ i : Unit, (1 : ℝ) • QDivisor.toRDivisor (Afam i) =
        QDivisor.toRDivisor (Afam ()) + B := by
      simp [add_comm]
    rw [hEq, hrdB] at h
    exact h
  have hRL : (Divisor.toRDivisor K + (QDivisor.toRDivisor (Afam ()) + B)).RLinearlyEquivalentOver
      πY (Divisor.toRDivisor K + Φ) := by
    obtain ⟨k, l, r, φ, s', L, hL, e⟩ := hlin ()
    refine ⟨k, l, fun i => (r i : ℝ), φ, fun j => (s' j : ℝ), L, hL, ?_⟩
    have h : (Divisor.toRDivisor K + (QDivisor.toRDivisor (Afam ()) + B)) -
        (Divisor.toRDivisor K + Φ) = QDivisor.toRDivisor (Afam ()) - QDivisor.toRDivisor A₀ := by
      rw [hA₀R, hBdef]; abel
    rw [h]
    exact e
  refine ⟨Afam (), B, ?_, ?_, ?_, ?_, hB0, hBS, hAB, hrd, hRL, ?_⟩
  · exact DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => by
      change 0 ≤ (Afam ()).coeff P
      rw [hAcoeff]
      exact mul_nonneg (inv_nonneg.2 hn0.le) (by exact_mod_cast hHeff () P)
  · refine ⟨1, fun _ => ((nn () : ℝ))⁻¹, fun _ => H₀ (), le_rfl,
      fun _ => inv_pos.2 (by exact_mod_cast hn0), fun _ => hHamp (), ?_⟩
    rw [hAH (), toRDivisor_inv_smul_toQDivisor_aux]
    simp
  · refine Finset.disjoint_left.2 fun P hPA hPS => ?_
    have hH0 : (H₀ ()).coeff P ≠ 0 := (hmemA P).1 hPA
    exact (Finsupp.mem_support_iff.1 hPS) (hdisj () P hH0)
  · rw [hred]; exact hsnc'
  · rintro ⟨W, hW1, hW2, sW, πW, φ, hc, hm⟩
    haveI := hW1
    haveI := hW2
    have hN : MMP.Flips.IsWeilNumericallyEquivalentOver ℂ sY πY
        (Divisor.toRDivisor K + (QDivisor.toRDivisor (Afam ()) + B))
        ((1 : ℝ) • (Divisor.toRDivisor K + Φ)) := by
      rw [one_smul]
      exact MMP.Mori.RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver hRL
    exact ⟨W, hW1, hW2, sW, πW, φ, hc,
      (MMP.BCHM.RationalMap.isLogTerminalModel_iff_of_isWeilNumericallyEquivalentOver
        (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sY)
        (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU) hπ hc hAB hΦ
        one_pos hN φ).1 hm⟩

end MMP.Flips.IsKawamataLogTerminal
