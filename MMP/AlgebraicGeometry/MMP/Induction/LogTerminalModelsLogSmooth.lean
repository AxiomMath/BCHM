module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfPlFlips
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.NeutralModelLogSmooth
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.NeutralModelLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Dlt.KltDlt
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Positivity.BoundaryLinearity
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion

/-!
# Log terminal models in the log smooth case

Suppose that the existence of pl flips (`BCHM.ExistenceOfPlFlips`) and special finiteness
(`BCHM.SpecialFiniteness`) hold in dimension `n ≥ 1`. Let `U` be a normal projective variety,
`πY : Y ⟶ U` a dominant projective morphism from a smooth variety `Y` of dimension `n` with
canonical divisor `K`, and `S` a reduced snc divisor on `Y`. Let `A` be an effective `πY`-ample
`ℚ`-divisor without components in common with `S` such that the reduced divisor with support
`Supp S ∪ Supp A` is snc, `B' ≥ 0` an `ℝ`-divisor supported in `Supp S` such that `(Y, A + B')`
is klt and `⌊A + B'⌋ = 0`, and `D ≥ 0` an `ℝ`-divisor supported in `Supp S` with
`K + A + B' ∼_{ℝ,U} D`, every component of which is nef over `U` or contained in the stable base
locus `𝐁(D/U)`. Then `K + A + B'` has a log terminal model over `U`.

## Main results

* `BCHM.ExistenceOfPlFlips.exists_isLogTerminalModel_of_isSNCDivisor`: given pl flips and special
  finiteness in dimension `n`, if `(Y, A + B')` is a log smooth klt pair over `U` with `A` ample
  over `U`, and `K + A + B' ∼_{ℝ,U} D` with every component of `D` nef over `U` or contained in
  `𝐁(D/U)`, then `K + A + B'` has a log terminal model over `U`.

## Implementation notes

Varieties are schemes over `ℂ` in `Scheme.{0}`, and `πY` is a morphism over `ℂ`. The canonical
divisor `K` of `Y` is explicit, and the klt condition `Flips.IsKawamataLogTerminal` is taken with
respect to it; that predicate contains that `Y` is a normal variety, that `K` is a canonical
divisor for dimension `n` (so `Y` has dimension `n`) and that `K + A + B'` is `ℝ`-Cartier, so
smoothness of `Y` is the single further hypothesis `Mori.IsSmoothScheme`.

The snc divisor `S` is an integral divisor with `Flips.IsSNCDivisor`, which contains that it is
reduced; its components are the prime divisors in its support. The reduced divisor with support
`Supp S ∪ Supp A` is `Intersection.reducedDivisorOf` of the union of the supports. A component of
`D` is a prime divisor `P` with nonzero coefficient; it is nef over `U` when `Finsupp.single P 1`
is, and it lies in `𝐁(D/U)` when the support of its ideal sheaf is contained in
`Mori.RDivisor.stableBaseLocusOver πY D`.

"Has a log terminal model over `U`" is the existence of a normal variety `W`, a morphism
`πW : W ⟶ U` over `ℂ` and a rational map `φ : Y ⤏ W` with `BCHM.RationalMap.IsLogTerminalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

private theorem support_toRDivisor_eq {Y : Scheme.{0}} (A : QDivisor Y) :
    A.toRDivisor.support = A.support := by
  ext P
  simp only [Finsupp.mem_support_iff]
  rw [show A.toRDivisor P = ((A P : ℚ) : ℝ) from QDivisor.coeff_toRDivisor _ _]
  exact_mod_cast Iff.rfl

private theorem toRDivisor_nonneg {Y : Scheme.{0}} {A : QDivisor Y} (hA : 0 ≤ A) :
    0 ≤ A.toRDivisor := fun P => by
  change (0 : ℝ) ≤ A.toRDivisor P
  rw [show A.toRDivisor P = ((A P : ℚ) : ℝ) from QDivisor.coeff_toRDivisor _ _]
  exact_mod_cast hA P

open Classical in
/-- **Log terminal models in the log smooth case.** Suppose that `ExistenceOfPlFlips n` and
`SpecialFiniteness n` hold, where `n ≥ 1`. Let `U` be a normal projective variety over `ℂ`,
`πY : Y ⟶ U` a dominant projective morphism over `ℂ` from a smooth variety `Y` with canonical
divisor `K` of dimension `n`, and `S` a reduced snc divisor on `Y`. Let `A` be an effective
`πY`-ample `ℚ`-divisor without components in common with `S` such that the reduced divisor with
support `Supp S ∪ Supp A` is snc, `B' ≥ 0` an `ℝ`-divisor with `Supp B' ⊆ Supp S` such that
`(Y, A + B')` is klt and `⌊A + B'⌋ = 0`, and `D ≥ 0` an `ℝ`-divisor with `Supp D ⊆ Supp S` and
`K + A + B' ∼_{ℝ,U} D`, every component of which is nef over `U` or contained in `𝐁(D/U)`. Then
`K + A + B'` has a log terminal model over `U`. -/
@[mmp "lem_bsl_b_to_c_log_smooth_case"]
public theorem ExistenceOfPlFlips.exists_isLogTerminalModel_of_isSNCDivisor {n : ℕ} (hn : 1 ≤ n)
    (hA_n : ExistenceOfPlFlips n) (hB_n : SpecialFiniteness n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY] (hYs : IsSmoothScheme sY)
    {πY : Y ⟶ U} (hπ : πY ≫ sU = sY) (hπp : IsGrothendieckProjective πY) [IsDominant πY]
    {S : Divisor Y} (hS : IsSNCDivisor sY S)
    {K : Divisor Y} {A : QDivisor Y} {B' : RDivisor Y} (hA : 0 ≤ A)
    (hAamp : IsRelativelyAmple πY A.toRDivisor) (hAS : Disjoint A.support S.support)
    (hSA : IsSNCDivisor sY (MMP.Intersection.reducedDivisorOf (S.support ∪ A.support)))
    (hB' : 0 ≤ B') (hB'S : B'.support ⊆ S.support)
    (hklt : IsKawamataLogTerminal sY n K (A.toRDivisor + B'))
    (hfloor : DivisorWithCoeffs.roundDown (A.toRDivisor + B') = 0)
    {D : RDivisor Y} (hD : 0 ≤ D) (hDS : D.support ⊆ S.support)
    (hKD : (Divisor.toRDivisor K + (A.toRDivisor + B')).RLinearlyEquivalentOver πY D)
    (hcomp : ∀ P : Mori.PrimeDivisor Y, D.coeff P ≠ 0 →
      IsRelativelyNef ℂ sY πY (Finsupp.single P 1) ∨
        P.idealSheaf.support ≤ RDivisor.stableBaseLocusOver πY D) :
    ∃ (W : Scheme.{0}) (_ : IsLocallyNoetherian W) (_ : IsNormal W) (sW : W ⟶ Spec (.of ℂ))
      (πW : W ⟶ U) (φ : Y.RationalMap W),
      πW ≫ sU = sW ∧ RationalMap.IsLogTerminalModel sY sW πY πW n K (A.toRDivisor + B') φ := by
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  have hUn : Mori.IsNormalVariety ℂ sU := ⟨hUv, inferInstance⟩
  have hYn : Mori.IsNormalVariety ℂ sY := hklt.1.isNormalVariety
  have hK : K.IsCanonicalDivisor sY n := hklt.2.1
  have hdlt : IsDivisoriallyLogTerminal sY (A.toRDivisor + B') :=
    hklt.isDivisoriallyLogTerminal
  have hA0 : 0 ≤ A.toRDivisor := toRDivisor_nonneg hA
  have hAbig : (A.toRDivisor).IsBigOver πY := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv πY hπp hAamp (le_refl (0 : RDivisor Y)) ?_
    rw [add_zero]
    exact ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  have hYq : Fourfold.IsQFactorial sY :=
    ⟨hYn, fun D => ⟨1, one_pos, by simpa using Fourfold.isCartier_of_isSmoothScheme hYs D⟩⟩
  have hAsupp : A.toRDivisor.support = A.support := support_toRDivisor_eq A
  set G : Divisor Y := MMP.Intersection.reducedDivisor (A.toRDivisor + B' + D) with hGdef
  have hGcoeff : ∀ P, G.coeff P = 0 ∨ G.coeff P = 1 := fun P => by
    rw [hGdef, MMP.Intersection.reducedDivisor, MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp
  have hGsupp : G.support ⊆ S.support ∪ A.support := by
    intro P hP
    have hP' : P ∈ (A.toRDivisor + B' + D).support := by
      by_contra h
      have : G.coeff P = 0 := by
        rw [hGdef, MMP.Intersection.reducedDivisor, MMP.Intersection.coeff_reducedDivisorOf,
          if_neg h]
      exact (Finsupp.mem_support_iff.mp hP) this
    have := Finsupp.support_add hP'
    rcases Finset.mem_union.mp this with h | h
    · rcases Finset.mem_union.mp (Finsupp.support_add h) with h | h
      · exact Finset.mem_union_right _ (hAsupp ▸ h)
      · exact Finset.mem_union_left _ (hB'S h)
    · exact Finset.mem_union_left _ (hDS h)
  have hGsnc : IsSNCDivisor sY G :=
    hSA.of_support_subset hGcoeff (by rw [MMP.Intersection.support_reducedDivisorOf]; exact hGsupp)
  have hGlog : IsLogSmooth sY (Divisor.toRDivisor G) := by
    refine ⟨⟨hYn, fun P => ?_, n, K, hK, hYq.isCartierCombination _⟩, hYs, ?_⟩
    · rcases hGcoeff P with h | h <;> simp [Divisor.coeff_toRDivisor, h]
    · refine hGsnc.of_support_subset (fun P => ?_) ?_
      · rw [MMP.Intersection.reducedDivisor, MMP.Intersection.coeff_reducedDivisorOf]
        split_ifs <;> simp
      · rw [MMP.Intersection.reducedDivisor, MMP.Intersection.support_reducedDivisorOf]
        intro P hP
        have h1 : (Divisor.toRDivisor G) P ≠ 0 := Finsupp.mem_support_iff.mp hP
        rw [Finsupp.mem_support_iff]
        intro h0
        apply h1
        have : (Divisor.toRDivisor G).coeff P = ((G.coeff P : ℤ) : ℝ) := Divisor.coeff_toRDivisor G P
        change (Divisor.toRDivisor G).coeff P = 0
        rw [this, show G.coeff P = 0 from h0]
        simp
  have hAS' : Disjoint A.toRDivisor.support (DivisorWithCoeffs.roundDown (A.toRDivisor + B')).support := by
    rw [hfloor]
    simp
  have hAD : Disjoint A.toRDivisor.support D.support := by
    rw [hAsupp]
    exact Finset.disjoint_of_subset_right hDS hAS
  have hcentre : ∀ Z : Set Y, IsNonKltCentre sY (Divisor.toRDivisor G) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver πY A.toRDivisor : Set Y) := by
    intro Z hZ hsub
    obtain ⟨-, F, -, -, -, hF, -, -⟩ := hZ
    have hne : Z.Nonempty := hF ▸ F.center.isIrreducible.nonempty
    have hhalf : IsRelativelyAmple πY ((1 / 2 : ℝ) • A.toRDivisor) := hAamp.smul (by norm_num)
    obtain ⟨C, hC, hCZ⟩ := hhalf.exists_mem_realLinearSystemOver_forall_not_subset_supp hYn
      (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU) hπ
      (ι := Unit) (fun _ => Z) (fun _ => hne)
    have hle : RDivisor.augmentedBaseLocusOver πY A.toRDivisor ≤
        RDivisor.stableBaseLocusOver πY ((1 / 2 : ℝ) • A.toRDivisor) := by
      refine (iInf₂_le ((1 / 2 : ℝ) • A.toRDivisor) hhalf).trans ?_
      rw [show A.toRDivisor - (1 / 2 : ℝ) • A.toRDivisor = (1 / 2 : ℝ) • A.toRDivisor by module]
    have hle2 : RDivisor.stableBaseLocusOver πY ((1 / 2 : ℝ) • A.toRDivisor) ≤
        DivisorWithCoeffs.supp C := iInf₂_le C hC
    exact hCZ () (hsub.trans (fun y hy => hle2 (hle hy)))
  obtain ⟨W, sW, hWl, hWn, πW, f, hπW, hf⟩ :=
    ExistenceOfPlFlips.exists_isNeutralModel_of_isLogSmooth hA_n hB_n hn hU hUn hK hπp hπ hdlt
      hA0 hAbig hB' hD hKD hGlog hcentre hAS' hAD
  exact ⟨W, hWl, hWn, sW, πW, f, hπW,
    RationalMap.IsNeutralModel.isLogTerminalModel hU hπ hπW hf hAbig hKD hcomp⟩

end MMP.BCHM
