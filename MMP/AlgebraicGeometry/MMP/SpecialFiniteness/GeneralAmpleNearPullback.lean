module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Positivity.Ample.PullbackMinusExceptional
public import MMP.AlgebraicGeometry.Positivity.RelativeNefPlusAmple
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.MMP.Fourfold.MinimalModel.LowerDimDltModel
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# A general ample divisor close to a pulled-back ample divisor

Let `U` be a normal projective variety, `π : X ⟶ U` a projective morphism of normal varieties,
`f : X' ⟶ X` a projective birational morphism from a smooth variety, `A` a `π`-ample `ℚ`-Cartier
`ℚ`-divisor on `X`, `F` a `ℚ`-divisor on `X'` such that `eF` is Cartier and `-eF` is `f`-ample for
an integer `e ≥ 1`, `𝒮` a reduced snc divisor on `X'` and `c > 0`. Then there are rationals
`t > 0` and `0 < a < c` with `t · coeff_P F < c` for every prime divisor `P` of `X'`, and an
effective `(π ∘ f)`-ample Cartier divisor `H'` on `X'` without common component with `𝒮`, such
that `H' + 𝒮` is a reduced snc divisor and `a H' ∼_{ℚ,U} f^*A - tF`.

For small `t > 0` the divisor `f^*A - tF` is ample over `U`, and `H'` is a general member of the
linear system of a multiple of `(1 / a)(f^*A - tF)`.

## Main results

* `IsRCartierPullback.exists_qLinearlyEquivalentOver_smul_sub_smul`: there are `t`, `a` and a
  general `(π ∘ f)`-ample `H'` with `H' + 𝒮` reduced snc and `a H' ∼_{ℚ,U} f^*A - tF`.

## Implementation notes

The varieties are schemes over an algebraically closed field `k` of characteristic zero, in
universe `0`; [BCHM] works over `ℂ`. The structure morphisms `sU`, `sX`, `sX'` satisfy
`π ≫ sU = sX` and `f ≫ sX = sX'`; that `X` is a variety follows from the projectivity of `π` over
the variety `U`. The pull-back `f^*A` is an `ℝ`-divisor `G` with `IsRCartierPullback f A G`. The
hypothesis on `F` is a natural number `e ≥ 1` and a divisor `D` on `X'` with `D = e • F` as
`ℚ`-divisors and `-D` an `f`-ample Cartier divisor. A component of `H'` is a prime divisor with
nonzero coefficient, so "no component in common with `𝒮`" says that `𝒮` has coefficient `0` along
every such prime divisor.

[BCHM] also assumes `A ≥ 0` and `F ≥ 0`; neither is needed, and they are not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsRCartierPullback

open MMP.Mori

section Aux

/-- An ample `ℝ`-divisor is nef. -/
private theorem isRelativelyNef_of_isRelativelyAmple_aux {k : Type} [Field k] [IsAlgClosed k]
    [CharZero k] {Y U : Scheme.{0}} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [QuasiCompact sY]
    [IsLocallyNoetherian U] [IsNormal U]
    (hY : IsNormalVariety k sY) (hU : IsNormalVariety k sU)
    {f : Y ⟶ U} [IsProper f] (hf : f ≫ sU = sY) {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) : IsRelativelyNef k sY f A := by
  obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hA
  have hpos := (relativelyAmple_basics sY sU hY hU f hf).2.2.1
  refine ⟨m, r, L, fun j => (hL j).1, hAeq, fun C hC x hx => ?_⟩
  obtain ⟨hLc, d, -, hdc, rfl⟩ := hx
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hr j).le
    (by exact_mod_cast (hpos (L j) (hL j) (hLc j) C hC (d j) (hdc j)).le)

/-- A nonnegative multiple of a nef `ℝ`-divisor is nef. -/
private theorem isRelativelyNef_smul_aux {k : Type} [Field k] {Y U : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ U} {D : RDivisor Y} (hD : IsRelativelyNef k sY f D) {c : ℝ} (hc : 0 ≤ c) :
    IsRelativelyNef k sY f (c • D) := by
  obtain ⟨m, r, L, hL, hDe, hn⟩ := hD
  refine ⟨m, c • r, L, hL, by rw [hDe, Finset.smul_sum]; simp [smul_smul], fun C hC x hx => ?_⟩
  obtain ⟨hLc, d, -, hdc, rfl⟩ := hx
  have h0 : IsRIntersectionNumber k sY D r L C (∑ j, r j * d j) := ⟨hL, d, hDe, hdc, rfl⟩
  have := hn C hC _ h0
  calc (0 : ℝ) ≤ c * ∑ j, r j * d j := mul_nonneg hc this
    _ = ∑ j, (c • r) j * d j := by simp [Finset.mul_sum, mul_assoc]

/-- A positive multiple of an ample `ℝ`-divisor is ample. -/
private theorem isRelativelyAmple_smul_aux {Y U : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ U} {A : RDivisor Y} (hA : IsRelativelyAmple f A)
    {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
  simp [Finset.smul_sum, mul_smul]

/-- `∼_{ℚ,U}` is stable under multiplication by a rational number. -/
private theorem qLinearlyEquivalentOver_smul {X U : Scheme.{0}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.QLinearlyEquivalentOver π D D') (q : ℚ) :
    RDivisor.QLinearlyEquivalentOver π ((q : ℝ) • D) ((q : ℝ) • D') := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨k, l, fun i => q * r i, φ, fun j => q * s j, L, hL, ?_⟩
  rw [← smul_sub, e, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [smul_smul]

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

/-- A prime divisor is not exceptional over the identity. -/
private theorem not_isExceptionalPrimeDivisor_id {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) (P : Mori.PrimeDivisor X) :
    ¬ IsExceptionalPrimeDivisor sX (𝟙 X) P := by
  have hY1 : IsNormalVariety k (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hX
  have hb : IsBirationalMorphism (𝟙 X) := isBirationalMorphism_of_isIso (𝟙 X)
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hY1
    hb P]
  change ¬ 2 ≤ Order.coheight P.genericPoint
  rw [P.coheight_genericPoint]
  norm_num

/-- The identity of a smooth variety is a log resolution of a reduced snc divisor. -/
private theorem isLogResolution_id {k : Type} [Field k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hsm : IsSmoothScheme sX) {S : Divisor X}
    (hS : IsSNCDivisor sX S) : IsLogResolution sX (Divisor.toRDivisor S) (𝟙 X) := by
  classical
  have hbd : IsBoundary (Divisor.toRDivisor S) := fun P => by
    rcases hS.1 P with h | h <;> simp [Divisor.coeff_toRDivisor, h]
  have hY1 : IsNormalVariety k (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hX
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

/-- On a smooth scheme every `ℚ`-divisor is `ℚ`-Cartier. -/
private theorem isQCartier_of_isSmoothScheme {k : Type} [Field k] {Y : Scheme.{0}}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {sY : Y ⟶ Spec (.of k)}
    (hsm : IsSmoothScheme sY) (D : QDivisor Y) : D.IsQCartier := by
  classical
  set m : ℕ := ∏ E ∈ D.support, (D E).den
  have hint : ∀ E, ∃ n : ℤ, ((m : ℤ) • D).coeff E = n := by
    intro E
    by_cases hE : E ∈ D.support
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun E => (D E).den) hE
      refine ⟨(c : ℤ) * (D E).num, ?_⟩
      rw [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, DivisorWithCoeffs.coeff_apply]
      have h1 : ((D E).den : ℚ) * D E = (D E).num := Rat.den_mul_eq_num _
      have h2 : (m : ℚ) = ((D E).den : ℚ) * c := by exact_mod_cast hc
      push_cast
      rw [h2, ← h1]
      ring
    · refine ⟨0, ?_⟩
      rw [Finsupp.notMem_support_iff] at hE
      simp [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_apply, hE]
  have hmpos : 0 < m := Finset.prod_pos fun E _ => (D E).den_pos
  obtain ⟨D', hD'⟩ := (QDivisor.mem_range_toQDivisor_iff _).2 hint
  exact ⟨m, by exact_mod_cast hmpos.ne',
    ⟨D', hD', MMP.Fourfold.isCartier_of_isSmoothScheme hsm D'⟩⟩

end Aux

/-- **A general ample divisor close to a pulled-back ample divisor.** Let `π : X ⟶ U` be a
projective morphism to a normal projective variety `U` over an algebraically closed field `k` of
characteristic zero, with `X` normal, `f : X' ⟶ X` a projective birational morphism from a smooth
variety `X'`, `A` a `π`-ample `ℚ`-Cartier `ℚ`-divisor on `X` with pull-back `G = f^*A`, `F` a
`ℚ`-divisor on `X'` such that `D = eF` is a Cartier divisor with `-D` `f`-ample for an integer
`e ≥ 1`, `𝒮` a reduced snc divisor on `X'` and `c > 0`. Then there are rationals `t > 0` and
`0 < a < c` with `t · coeff_P F < c` for every prime divisor `P`, and an effective
`(π ∘ f)`-ample Cartier divisor `H'` with no component in common with `𝒮` such that `H' + 𝒮` is a
reduced snc divisor and `a H' ∼_{ℚ,U} G - tF`. -/
@[mmp "lem_bsl_bad_terminal_ample"]
public theorem exists_qLinearlyEquivalentOver_smul_sub_smul
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X X' U : Scheme.{0}}
    {sU : U ⟶ Spec (.of k)} {sX : X ⟶ Spec (.of k)} {sX' : X' ⟶ Spec (.of k)}
    (hU : Mori.IsProjectiveVariety k sU) [IsNormal U]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {π : X ⟶ U} (hπs : π ≫ sU = sX) (hπ : IsGrothendieckProjective π)
    {f : X' ⟶ X} (hfs : f ≫ sX = sX') (hf : IsGrothendieckProjective f)
    (hfb : IsBirationalMorphism f) (hX' : Mori.IsVariety k sX') (hsm : IsSmoothScheme sX')
    {A : QDivisor X} (hAc : A.IsQCartier) (hA : IsRelativelyAmple π A.toRDivisor)
    {G : RDivisor X'} (hG : IsRCartierPullback f A.toRDivisor G)
    {F : QDivisor X'} {e : ℕ} (he : 1 ≤ e) {D : Divisor X'}
    (hD : Divisor.toQDivisor D = e • F) (hDf : IsRelativelyAmpleCartier f (-D))
    {S : Divisor X'} (hS : IsSNCDivisor sX' S) {c : ℝ} (hc : 0 < c) :
    ∃ (t a : ℚ) (H : Divisor X'), 0 < t ∧ 0 < a ∧ (a : ℝ) < c ∧
      (∀ P, (t : ℝ) * (F.coeff P : ℝ) < c) ∧
      H.IsEffective ∧ IsRelativelyAmpleCartier (f ≫ π) H ∧
      (∀ P, H.coeff P ≠ 0 → S.coeff P = 0) ∧ IsSNCDivisor sX' (H + S) ∧
      RDivisor.QLinearlyEquivalentOver (f ≫ π) ((a : ℝ) • Divisor.toRDivisor H)
        (G - (t : ℝ) • QDivisor.toRDivisor F) := by
  classical
  haveI := hX'
  haveI hUv : AlgebraicGeometry.IsVariety k sU := hU.toIsVariety
  haveI : LocallyOfFiniteType sU := hUv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  have hUn : IsNormalVariety k sU := ⟨hUv, inferInstance⟩
  have hXproj : Mori.IsProjectiveVariety k sX :=
    IsProjectiveVariety.of_isProjective hU hπ hπs
  haveI hXv : AlgebraicGeometry.IsVariety k sX := hXproj.toIsVariety
  have hXn : IsNormalVariety k sX := ⟨hXv, inferInstance⟩
  haveI : IsProper π := hπ.isProper
  haveI : IsProper f := hf.isProper
  haveI : IsDominant f := hfb.isDominant
  have hcomp : IsGrothendieckProjective (f ≫ π) := MMP.isProjective_comp hf hπ
  have hcomps : (f ≫ π) ≫ sU = sX' := by rw [Category.assoc, hπs, hfs]
  have hX'proj : Mori.IsProjectiveVariety k sX' :=
    IsProjectiveVariety.of_isProjective hU hcomp hcomps
  have hX'n : IsNormalVariety k sX' := ⟨hX', inferInstance⟩
  have hnefA : IsRelativelyNef k sX π A.toRDivisor :=
    isRelativelyNef_of_isRelativelyAmple_aux hXn hUn hπs hA
  have hnefG : IsRelativelyNef k sX' (f ≫ π) G :=
    IsRCartierPullback.isRelativelyNef_of_isRelativelyNef hfs rfl hG hnefA
  obtain ⟨ε₀, hε₀, hamp0⟩ := IsRCartierPullback.exists_isRelativelyAmple_sub_smul
    sU sX sX' hπs hfs hπ hf hA hG he hD hDf
  set M : ℝ := ∑ P ∈ F.support, |(F.coeff P : ℝ)| with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun P _ => abs_nonneg _
  have hM : ∀ P, (F.coeff P : ℝ) ≤ M := by
    intro P
    by_cases hP : P ∈ F.support
    · exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun P => |(F.coeff P : ℝ)|) (fun _ _ => abs_nonneg _) hP)
    · have : F.coeff P = 0 := Finsupp.notMem_support_iff.1 hP
      rw [this]; simpa using hM0
  obtain ⟨t, ht0, htlt⟩ := exists_rat_btwn
    (lt_min hε₀ (div_pos hc (by positivity : (0 : ℝ) < M + 1)))
  have htε : (t : ℝ) < ε₀ := htlt.trans_le (min_le_left _ _)
  have htc : (t : ℝ) * (M + 1) < c := by
    have := htlt.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have htF : ∀ P, (t : ℝ) * (F.coeff P : ℝ) < c := fun P => by
    nlinarith [hM P]
  obtain ⟨a₀, ha0, ha0lt⟩ := exists_rat_btwn (lt_min one_pos hc)
  have ha0' : (0 : ℝ) < a₀ := by exact_mod_cast ha0
  have ha01 : (a₀ : ℝ) < 1 := ha0lt.trans_le (min_le_left _ _)
  have ha0c : (a₀ : ℝ) < c := ha0lt.trans_le (min_le_right _ _)
  set s : ℝ := (t : ℝ) / ε₀ with hsdef
  have hs0 : 0 < s := div_pos ht0' hε₀
  have hs1 : s < 1 := (div_lt_one hε₀).2 htε
  have hampT : IsRelativelyAmple (f ≫ π) (G - (t : ℝ) • QDivisor.toRDivisor F) := by
    have hsum := IsRelativelyNef.isRelativelyAmple_add_of_isGrothendieckProjective hUn hcomp
      hcomps (isRelativelyNef_smul_aux hnefG (sub_pos.2 hs1).le)
      (isRelativelyAmple_smul_aux hamp0 hs0)
    convert hsum using 1
    refine Finsupp.ext fun Q => ?_
    simp only [hsdef, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp
    ring
  obtain ⟨m, hm, L, hLeq, hLc⟩ := hAc.exists_pos
  have hgen : ∀ Z : irreducibleComponents X', f (componentGenericPoint X' Z) ∉ L.supp :=
    map_componentGenericPoint_notMem_supp_of_isDominant f L
  obtain ⟨L', hL'⟩ := hLc.exists_isPullback (f := f) hgen
  have hg : IsRCartierPullback f A.toRDivisor ((1 / (m : ℝ)) • Divisor.toRDivisor L') :=
    isRCartierPullback_of_zsmul_eq f hm hLc hLeq.symm ⟨hgen, hL'⟩
  have hGeq : G = (1 / (m : ℝ)) • Divisor.toRDivisor L' := IsRCartierPullback.eq f hG hg
  let gQ : QDivisor X' := ((m : ℚ)⁻¹) • Divisor.toQDivisor L'
  let A0 : QDivisor X' := ((a₀ : ℚ)⁻¹) • (gQ - (t : ℚ) • F)
  have hA0R : QDivisor.toRDivisor A0 =
      (a₀ : ℝ)⁻¹ • (G - (t : ℝ) • QDivisor.toRDivisor F) := by
    refine Finsupp.ext fun Q => ?_
    have h1 : gQ Q = (m : ℚ)⁻¹ * (L' Q : ℚ) := coeff_inv_smul_toQDivisor_aux m L' Q
    have h2 : A0 Q = (a₀ : ℚ)⁻¹ * ((m : ℚ)⁻¹ * (L' Q : ℚ) - (t : ℚ) * F Q) := by
      change (a₀ : ℚ)⁻¹ * (gQ Q - (t : ℚ) * F Q) = _
      rw [h1]
    change ((A0 Q : ℚ) : ℝ) = _
    rw [h2, hGeq]
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    have h3 : (Divisor.toRDivisor L') Q = ((L' Q : ℤ) : ℝ) := rfl
    have h4 : (QDivisor.toRDivisor F) Q = ((F Q : ℚ) : ℝ) := rfl
    rw [h3, h4]
    push_cast
    ring
  have hA0amp : IsRelativelyAmple (f ≫ π) (QDivisor.toRDivisor A0) := by
    rw [hA0R]
    exact isRelativelyAmple_smul_aux hampT (inv_pos.2 ha0')
  have hA0c : A0.IsQCartier := isQCartier_of_isSmoothScheme hsm A0
  let T : Unit → MMP.BCHM.LogResolutionTriple sX' := fun _ =>
    { Y := X', f := 𝟙 X', sigma := S, G := S, isReducedEffective_G := hS.1,
      isLogResolution := isLogResolution_id hX'n hsm hS,
      isSNCDivisor_sigma := by rw [Category.id_comp]; exact hS,
      coeff_sigma_eq_one_of_isExceptional := fun P hP =>
        absurd hP (not_isExceptionalPrimeDivisor_id hX'n P),
      coeff_sigma_eq_one_of_birationalInverseTransform := fun hf' P hP => by
        have hY1 : Mori.IsVariety k (𝟙 X' ≫ sX') := by rw [Category.id_comp]; exact hX'
        have hs : (birationalInverseTransform (𝟙 X') hf' S).coeff P = S.coeff P :=
          birationalInverseTransform_apply_of_genericPoint_eq hX'n (𝟙 X') hY1 hf' S
            (P := P) rfl
        rw [hs] at hP
        rcases hS.1 P with h | h
        · exact absurd h hP
        · exact h }
  obtain ⟨Afam, hfam, hlin⟩ := MMP.BCHM.exists_isGeneralAmpleFamily_qLinearlyEquivalentOver
    hX'proj hU hcomps (J := Unit) T (ι := Unit) (fun _ => A0) (fun _ => hA0c)
    (fun _ => hA0amp)
  obtain ⟨n, H, hn2, hHeff, hHamp, hAH, hj⟩ := hfam
  obtain ⟨hdisj, H', hpb, -, hsnc⟩ := hj ()
  obtain ⟨hB, hpb'⟩ := hpb ()
  have hH' : H' () = H () :=
    Divisor.IsPullback.eq (hHamp ()).1 hpb'
      (Divisor.isPullback_id (H ()) hB)
  have hsnc' : IsSNCDivisor sX' (H () + S) := by
    have h := hsnc
    simp only [T, Category.id_comp, Finset.univ_unique, Finset.sum_singleton, hH'] at h
    exact h
  have hn0 : (0 : ℝ) < n () := by
    have := hn2 (); exact_mod_cast (by omega : 0 < n ())
  have hn1 : (1 : ℝ) ≤ n () := by
    have := hn2 (); exact_mod_cast (by omega : 1 ≤ n ())
  have hapos : (0 : ℚ) < a₀ / n () := by
    have : (0 : ℚ) < n () := by exact_mod_cast (by have := hn2 (); omega : 0 < n ())
    exact div_pos (by exact_mod_cast ha0) this
  refine ⟨t, a₀ / n (), H (), (by exact_mod_cast ht0 : (0 : ℚ) < t), hapos, ?_, htF, hHeff (), hHamp (),
    fun P hP => hdisj () P hP, hsnc', ?_⟩
  · push_cast
    calc (a₀ : ℝ) / n () ≤ a₀ := div_le_self ha0'.le hn1
      _ < c := ha0c
  · have e1 : (a₀ : ℝ) • QDivisor.toRDivisor (Afam ()) =
        ((a₀ / n () : ℚ) : ℝ) • Divisor.toRDivisor (H ()) := by
      rw [hAH (), toRDivisor_inv_smul_toQDivisor_aux, smul_smul]
      push_cast
      congr 1
    have e2 : (a₀ : ℝ) • QDivisor.toRDivisor A0 =
        G - (t : ℝ) • QDivisor.toRDivisor F := by
      rw [hA0R, smul_smul, mul_inv_cancel₀ ha0'.ne', one_smul]
    have := qLinearlyEquivalentOver_smul (hlin ()) a₀
    rwa [e1, e2] at this

end MMP.Flips.IsRCartierPullback

end
