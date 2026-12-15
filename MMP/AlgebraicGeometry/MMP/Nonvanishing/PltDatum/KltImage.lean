module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.LogSmoothPlt
public import MMP.AlgebraicGeometry.Divisor.Negativity.NefPerturbation
public import MMP.AlgebraicGeometry.Singularities.PltNegativeContractionImage
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.DivisorOverBirationalModel

/-!
# Images of perturbed plt pairs without their reduced part are klt

Let `X` be a normal complex variety with canonical divisor `K` of dimension `n`, let `Δ` be an
`ℝ`-divisor on `X` and `ψ : X ⤏ Z` a log terminal model of `K + Δ` over a base `U`. Let `N` be a
nef `ℝ`-Cartier divisor on `X`, `S` a prime divisor of `X` and `L`, `B'` two `ℝ`-divisors such
that `(X, S + L + B')` is a log smooth log pair, `S + L + B'` is a boundary with
`⌊S + L + B'⌋ = S`, and `K + S + L + B' ∼_ℝ K + Δ - N`. Then `(Z, ψ_* L + ψ_* B')` is Kawamata
log terminal, with canonical divisor `K_Z = ψ_* K`.

The pair `(X, S + L + B')` is plt, being log smooth with round-down a prime divisor, and `ψ` is
`(K + S + L + B')`-negative because it is `(K + Δ)`-negative and `N` is nef; so
`(Z, ψ_* S + ψ_* L + ψ_* B')` is plt. Since `⌊S + L + B'⌋ = S`, the coefficient of `S` in
`L + B'` is `0` and all other coefficients of `L + B'` lie in `[0, 1)`; hence the coefficients of
`ψ_* L + ψ_* B'` lie in `[0, 1)`. Removing `ψ_* S` from the boundary `ψ_* S + ψ_* L + ψ_* B'` only
raises the log discrepancies of exceptional divisors, while the log discrepancy of a prime divisor
`P` of `Z` is `1 - coeff_P (ψ_* L + ψ_* B') > 0`.

## Main results

* `IsLogTerminalModel.isKawamataLogTerminal_transformDivisor_add`: `(Z, ψ_* L + ψ_* B')` is klt.

## Implementation notes

In [BCHM] the pair `(X, Δ)` belongs to a `BCHM.NonvanishingPltDatum`, the base is `U = Spec ℂ`, and
`L ≥ 0`. `isKawamataLogTerminal_transformDivisor_add` assumes no `BCHM.NonvanishingPltDatum`: the
canonical divisor and the log canonicity of `(X, Δ)` are part of `RationalMap.IsLogTerminalModel`,
smoothness of `X` is part of `BCHM.IsLogSmooth`, and the base `U` is arbitrary. The hypotheses
`coeff_S B' = 0` and `L ≥ 0` of [BCHM] serve only to show that `L + B'` has coefficient `0` along
`S`, which already follows from `S + L + B'` being a boundary with round-down `S`;
`isKawamataLogTerminal_transformDivisor_add` omits `coeff_S B' = 0` and `L ≥ 0`. The divisors `L`
and `B'` are kept separate to match the klt pair `(Z, ψ_* L + ψ_* B')` of [BCHM].

Varieties are complex varieties in `Scheme.{0}`, as in
`RationalMap.IsNegative.isPurelyLogTerminal_transformDivisor`. Nefness of `N` is absolute,
`Flips.IsRelativelyNef ℂ sX sX N`, which contains the `ℝ`-Cartier condition. The prime divisor `S`
is the divisor `Finsupp.single S 1`, and the canonical divisor of `Z` is the push-forward `ψ_* K`.
The instances on `Z` needed to speak of a klt pair on `Z` are read off the quasi-projectivity of
`Z`, as in `RationalMap.IsLogTerminalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_klt {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_klt {X Y W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ) {p : W ⟶ X} {q : W ⟶ Y}
    (hpq : IsCommonResolution sX sY φ p q) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdW
  obtain ⟨KY₀, hKY₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  obtain ⟨KW, hKW, hpKW⟩ := MMP.Fourfold.Oai4C1.Main.exists_isCanonicalDivisor_transformDivisor_eq
    hX hWp hpq.isBirationalMorphism_fst hK hK₀
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rw [hss]; exact hKW
  have hcan := MMP.Fourfold.Oai4C1.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply Divisor.toRDivisor_injective
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_klt, transformDivisor_toRDivisor_klt, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_klt]
  rw [heq]
  exact hcan

/-- A divisor over a normal variety which is not exceptional has the valuation of a prime divisor
of the variety. -/
private theorem exists_valuation_eq_of_not_isExceptional_klt {k : Type} [Field k]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    (F : ProperDivisorOver k sX) (hF : ¬ F.IsExceptional) :
    ∃ P : Mori.PrimeDivisor X, F.valuation = P.divisorialValuation := by
  obtain ⟨m, hm⟩ := Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim sX
  have hF' : ¬ F.toDivisorOver.IsExceptional := fun h =>
    hF ((Helpers_lem_bqp_exceptional_contracted.isExceptional_iff_two_le_coheight' hm F).mpr
      ((MMP.Mori.DivisorOver.isExceptional_iff_two_le_coheight hX _).mp h))
  exact DivisorOver.exists_valuation_eq_divisorialValuation_of_not_isExceptional hX _ hF'

open scoped Classical in
/-- The coefficient of `single S 1 + L + B'` along `P`. -/
private theorem coeff_single_add_klt {X : Scheme.{0}} (S P : Mori.PrimeDivisor X)
    (L B' : RDivisor X) :
    DivisorWithCoeffs.coeff (Finsupp.single S (1 : ℝ) + L + B' : RDivisor X) P =
      (if S = P then 1 else 0) + DivisorWithCoeffs.coeff (L + B') P := by
  classical
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.single_apply, add_assoc]

open scoped Classical in
/-- The coefficient of `single S 1` along `P`. -/
private theorem coeff_single_klt {X : Scheme.{0}} (S P : Mori.PrimeDivisor X) :
    DivisorWithCoeffs.coeff (Finsupp.single S (1 : ℤ) : Divisor X) P =
      if S = P then 1 else 0 := by
  classical
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]

open scoped Classical in
/-- If `S + L + B'` is a boundary with round-down `S`, then all coefficients of `L + B'` lie in
`[0, 1)`. -/
private theorem coeff_add_mem_Ico_klt {X : Scheme.{0}} {S : Mori.PrimeDivisor X}
    {L B' : RDivisor X} (hbd : IsBoundary (Finsupp.single S 1 + L + B'))
    (hrd : DivisorWithCoeffs.roundDown (Finsupp.single S 1 + L + B') = Finsupp.single S 1)
    (P : Mori.PrimeDivisor X) :
    0 ≤ DivisorWithCoeffs.coeff (L + B') P ∧ DivisorWithCoeffs.coeff (L + B') P < 1 := by
  classical
  have h4 := congrArg (fun E : Divisor X => DivisorWithCoeffs.coeff E P) hrd
  simp only [DivisorWithCoeffs.coeff_roundDown, coeff_single_klt] at h4
  have hb := hbd P
  rw [coeff_single_add_klt] at hb h4
  by_cases hP : S = P
  · simp only [if_pos hP] at hb h4
    rw [Int.floor_eq_iff] at h4
    push_cast at h4
    constructor <;> linarith [hb.1, hb.2, h4.1, h4.2]
  · simp only [if_neg hP] at hb h4
    rw [Int.floor_eq_iff] at h4
    push_cast at h4
    constructor <;> linarith [hb.1, hb.2, h4.1, h4.2]

end Aux

/-- **Images of perturbed plt pairs without their reduced part are klt.** Let `ψ : X ⤏ Z` be a
log terminal model over `U` of `K + Δ`, where `X` is a normal complex variety with canonical
divisor `K` of dimension `n`. Let `N` be a nef `ℝ`-Cartier divisor on `X`, `S` a prime divisor and
`L`, `B'` `ℝ`-divisors such that `(X, S + L + B')` is log smooth, `S + L + B'` is a boundary with
`⌊S + L + B'⌋ = S` and `K + S + L + B' ∼_ℝ K + Δ - N`. Then `(Z, ψ_* L + ψ_* B')` is klt, with
canonical divisor `ψ_* K`. -/
@[mmp "lem_bnv_plt_section_klt_image"]
public theorem IsLogTerminalModel.isKawamataLogTerminal_transformDivisor_add
    {X Z U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Z] [IsNormal Z]
    {sZ : Z ⟶ Spec (.of ℂ)} {π : X ⟶ U} {πZ : Z ⟶ U} {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} {ψ : X.RationalMap Z} (hψ : IsLogTerminalModel sX sZ π πZ n K Δ ψ)
    {N : RDivisor X} (hN : IsRelativelyNef ℂ sX sX N) {S : Mori.PrimeDivisor X}
    {L B' : RDivisor X} (hls : IsLogSmooth sX (Finsupp.single S 1 + L + B'))
    (hbd : IsBoundary (Finsupp.single S 1 + L + B'))
    (hrd : DivisorWithCoeffs.roundDown (Finsupp.single S 1 + L + B') = Finsupp.single S 1)
    (hlin : (Divisor.toRDivisor K + Finsupp.single S 1 + L + B').RLinearlyEquivalent
      (Divisor.toRDivisor K + Δ - N)) :
    haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
    haveI := QuasiCompact.compactSpace_of_compactSpace sZ
    IsKawamataLogTerminal sZ n (Mori.RationalMap.transformDivisor ψ K)
      (Mori.RationalMap.transformDivisor ψ L + Mori.RationalMap.transformDivisor ψ B') := by
  classical
  haveI hZv := hψ.isQuasiProjectiveVariety_target.toIsVariety
  haveI := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  have hYn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  have hXn : IsNormalVariety ℂ sX := hψ.isLogCanonical.1.isNormalVariety
  have hK : K.IsCanonicalDivisor sX n := hψ.isLogCanonical.2.1
  have hplt : IsPurelyLogTerminal sX (Finsupp.single S 1 + L + B') :=
    IsLogSmooth.isPurelyLogTerminal hls hbd (Or.inr ⟨S, hrd⟩)
  have hneg := IsNegative.of_rLinearlyEquivalent_sub hXn hψ.isQFactorial_target hψ.isNegative hN
    hlin
  have hneg' : IsNegative sX sZ π πZ ψ
      (Divisor.toRDivisor K + (Finsupp.single S 1 + L + B')) := by
    simpa only [add_assoc] using hneg
  have hpltZ : IsPurelyLogTerminal sZ
      (Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1 + L + B')) :=
    hneg'.isPurelyLogTerminal_transformDivisor hYn hK hplt
  have hφbc := hneg'.isBirationalContractionOver
  have hXv : Mori.IsVariety ℂ sX := hXn.1
  have hex : ∀ Q : Mori.PrimeDivisor Z, ∃ P, Mori.RationalMap.transformPrimeDivisor ψ P = some Q :=
    fun Q => by
      by_contra hcon
      exact hφbc.not_isInverseExceptional Q fun P hP => hcon ⟨P, hP⟩
  have hcoeff : ∀ (Q : Mori.PrimeDivisor Z) (P : Mori.PrimeDivisor X),
      Mori.RationalMap.transformPrimeDivisor ψ P = some Q → ∀ D : RDivisor X,
      (Mori.RationalMap.transformDivisor ψ D).coeff Q = D.coeff P := fun Q P hPQ D =>
    RationalMap.IsBirationalContractionOver.coeff_transformDivisor hXv hYn hφbc hPQ D
  have hΓ' : Mori.RationalMap.transformDivisor ψ L + Mori.RationalMap.transformDivisor ψ B' =
      Mori.RationalMap.transformDivisor ψ (L + B') := (map_add _ _ _).symm
  have hΓ : Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1 + L + B') =
      Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1) +
        Mori.RationalMap.transformDivisor ψ (L + B') := by
    rw [add_assoc, map_add]
  have hlt : ∀ Q : Mori.PrimeDivisor Z,
      0 ≤ (Mori.RationalMap.transformDivisor ψ (L + B')).coeff Q ∧
        (Mori.RationalMap.transformDivisor ψ (L + B')).coeff Q < 1 := fun Q => by
    obtain ⟨P, hP⟩ := hex Q
    rw [hcoeff Q P hP]
    exact coeff_add_mem_Ico_klt hbd hrd P
  have hle : Mori.RationalMap.transformDivisor ψ (L + B') ≤
      Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1 + L + B') := fun Q => by
    obtain ⟨P, hP⟩ := hex Q
    have h1 := hcoeff Q P hP (L + B')
    have h2 := hcoeff Q P hP (Finsupp.single S 1 + L + B')
    rw [coeff_single_add_klt] at h2
    have h4 : (0 : ℝ) ≤ if S = P then 1 else 0 := by split_ifs <;> norm_num
    change DivisorWithCoeffs.coeff (Mori.RationalMap.transformDivisor ψ (L + B')) Q ≤
      DivisorWithCoeffs.coeff (Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1 + L + B')) Q
    rw [h1, h2]
    linarith
  obtain ⟨W, p, q, hpq, hWlN, hWN, -⟩ := hψ.isNegative.exists_commonResolution
  have hKZ : Divisor.IsCanonicalDivisor sZ n (Mori.RationalMap.transformDivisor ψ K) := by
    haveI := hWlN
    haveI := hWN
    have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
    haveI : IsIntegral W := hWp.1.toIsIntegral
    haveI : CompactSpace W := by
      haveI := hWp.1.toQuasiCompact
      exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
    exact isCanonicalDivisor_transformDivisor_klt hXn hYn hφbc hpq hK
  have hCart : IsCartierCombination (Divisor.toRDivisor (Mori.RationalMap.transformDivisor ψ K) +
      (Mori.RationalMap.transformDivisor ψ L + Mori.RationalMap.transformDivisor ψ B')) :=
    MMP.Fourfold.IsQFactorial.isCartierCombination hψ.isQFactorial_target _
  have hCart2 : IsCartierCombination (Divisor.toRDivisor (Mori.RationalMap.transformDivisor ψ K) +
      Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1 + L + B')) :=
    MMP.Fourfold.IsQFactorial.isCartierCombination hψ.isQFactorial_target _
  rw [hΓ'] at hCart ⊢
  refine ⟨⟨hYn, fun Q => ⟨(hlt Q).1, (hlt Q).2.le⟩⟩, hKZ, hCart, ?_⟩
  intro F hF b hb
  obtain ⟨a', ha', rfl⟩ := hb
  obtain ⟨-, -, -, E, -, -, -, -, hEF, -⟩ := id ha'
  by_cases hE : E.IsExceptional
  · obtain ⟨a, ha⟩ := Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hYn hKZ hCart2 E
    rw [hEF] at ha
    have h1 := hpltZ.logDiscrepancy_pos n _ E hE (1 + a) (by
      rw [hEF]; exact ⟨a, ha, rfl⟩)
    have h2 := IsDiscrepancy.le_of_le ha ha' hle
    linarith
  · obtain ⟨P, hP⟩ := exists_valuation_eq_of_not_isExceptional_klt hYn E hE
    rw [← hEF, hP] at ha'
    have h1 := ha'.eq_neg_coeff
    have h2 := (hlt P).2
    linarith

end MMP.BCHM.RationalMap
