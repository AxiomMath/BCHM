module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic
public import MMP.AlgebraicGeometry.Singularities.SncStrata.ZeroPlaceExtraction
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyBirationalTransform
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres

/-!
# No extra boundary component through an snc stratum of an lc pair

Let `(X, Θ)` be a log canonical pair and `W ⊆ X`. Suppose there are a smooth open subset
`X' ⊆ X` and distinct prime divisors `S₁, …, S_c` of `X`, each of coefficient `1` in `Θ`, such
that `∑ᵢ (Sᵢ ∩ X')` is an snc divisor on `X'` and `W ∩ X'` is an irreducible component of
`⋂ᵢ (Sᵢ ∩ X')`. Then every prime divisor `P` of `X` containing `W` other than the `Sᵢ` has
coefficient `0` in `Θ`.

Indeed, if `P` had coefficient `θ_P > 0`, then on `X'` the divisor
`B = ∑ᵢ (Sᵢ ∩ X') + p' (P ∩ X')`, `0 < p' ≤ θ_P`, satisfies `B ≤ Θ|_{X'}`, and the exceptional
divisor `E_W` of the blow-up of `X'` along the stratum `W ∩ X'` (of codimension `c`, with regular
local ring at its generic point) has discrepancy `a(E_W; X', B) = c - 1 - mult_W B ≤ -1 - p'`.
Since discrepancies are local and decrease as the boundary grows, `a(E_W; X, Θ) < -1`,
contradicting log canonicity.

## Main results

* `Flips.IsLogCanonical.coeff_eq_zero_of_subset_of_maximal_inter_iInter`: a prime divisor
  through the stratum `W`, other than the `Sᵢ`, is not a component of `Θ`.

## Implementation notes

The lc pair is `Flips.IsLogCanonical sX n K Θ`, which contains that `(X, Θ)` is a log pair with
canonical divisor `K`. The open subset `X'` is `U : X.Opens`, smooth when
`Mori.IsSmoothScheme (U.ι ≫ sX)`. The prime divisors `Sᵢ` form a finite set
`S : Finset (Mori.PrimeDivisor X)`, so they are distinct, and `∑ᵢ (Sᵢ ∩ X')` is the restriction
`Mori.DivisorWithCoeffs.restrictOpen` of the reduced divisor `Intersection.reducedDivisorOf S`.
An irreducible component of a subset `C` of `X` is a maximal irreducible subset of `C`.

The subset `W` need not be irreducible, closed, or of codimension `c = #S ≥ 2`, and `X'` need not
be a neighbourhood of the generic point of `W`: `W ∩ X'` being irreducible already makes `X'` meet
`W`; the codimension of a component of `⋂ᵢ (Sᵢ ∩ X')` is forced to be `#S` by the snc condition;
for `#S = 1` a prime divisor containing `W ∩ X' = S₁ ∩ X'` is `S₁`, and for `S = ∅` no prime
divisor contains `W ∩ X' = X'`; and replacing `W` by its closure does not change `W ∩ X'`, which is
closed in `X'`. The base field is any perfect field rather than `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori TopologicalSpace
open scoped WithZero

section Part1

variable {k : Type u} [Field k] [PerfectField k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

private theorem isClosed_support' (P : Mori.PrimeDivisor Y) : IsClosed (P.support : Set Y) := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact isClosed_closure

private theorem toQDivisor_single (c : Mori.PrimeDivisor Y) :
    Divisor.toQDivisor (Finsupp.single c (1 : ℤ)) = Finsupp.single c (1 : ℚ) := by
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  rw [Divisor.coeff_toQDivisor]
  by_cases h : Γ = c
  · subst h; simp [DivisorWithCoeffs.coeff_apply]
  · simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm h]

/-- On a smooth variety every divisor is Cartier, so `K + ∑_{G ∈ T} G` is `ℚ`-Cartier. -/
private theorem isQCartier_add_sum (hY : IsNormalVariety k sY) (hsm : IsSmoothScheme sY)
    (K : Divisor Y) (T : Finset (Mori.PrimeDivisor Y)) :
    (Divisor.toQDivisor K + ∑ G ∈ T, Finsupp.single G (1 : ℚ)).IsQCartier := by
  have : Smooth sY := MMP.Mori.IsSmoothScheme.smooth hsm
  have : AlgebraicGeometry.IsVariety k sY := hY.1
  have : IsSmoothVariety k sY := ⟨⟩
  obtain ⟨hcart, -, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sY
  have := QDivisor.isQCartier_toQDivisor (hcart (K + ∑ G ∈ T, Finsupp.single G (1 : ℤ)))
  have heq : Divisor.toQDivisor (K + ∑ G ∈ T, Finsupp.single G (1 : ℤ)) =
      Divisor.toQDivisor K + ∑ G ∈ T, Finsupp.single G (1 : ℚ) := by
    simp [map_add, map_sum, toQDivisor_single]
  rwa [heq] at this

private theorem coe_center_eq_closure' (E : ProperDivisorOver k sY) :
    (E.center : Set Y) = closure {E.f E.E.genericPoint} := by
  rw [E.center_eq_toDivisorOver_center]
  exact E.toDivisorOver.center_eq_closure_genericPoint

open Classical in
private theorem exists_isDiscrepancy_neg_one_blowUp_mori
    (hY : IsNormalVariety k sY) (hsm : IsSmoothScheme sY) {n : ℕ} {K : Divisor Y}
    (hK : K.IsCanonicalDivisor sY n)
    {T : Finset (Mori.PrimeDivisor Y)}
    (hT : DivisorWithCoeffs.IsSNC sY (∑ G ∈ T, Finsupp.single G (1 : ℤ)))
    {s : Y} (hsT : ∀ G ∈ T, s ∈ G.support) (hs : Order.coheight s = T.card)
    (hc2 : 2 ≤ T.card) :
    ∃ (D : DivisorOver k sY), IsProper D.f ∧ D.f D.E.genericPoint = s ∧
      MMP.Mori.IsDiscrepancy sY n K (∑ G ∈ T, Finsupp.single G (1 : ℚ)) D (-1) := by
  set ΔY : QDivisor Y := ∑ G ∈ T, Finsupp.single G (1 : ℚ) with hΔdef
  have hΔ : ∀ Γ : Mori.PrimeDivisor Y, ΔY.coeff Γ = if Γ ∈ T then 1 else 0 := by
    intro Γ
    simp [hΔdef, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hPY : Mori.IsPair sY ΔY := ⟨hY, n, K, hK, isQCartier_add_sum hY hsm K T⟩
  have hyT : ∀ G ∈ T, s ∈ G.support := hsT
  obtain ⟨-, hZsm, hZst⟩ := MMP.Fourfold.closure_singleton_mem_componentsOf_of_isSNC sY
    hT hyT hs
  set Z := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({s} : Set Y)) with hZdef
  have hZsupp : (Z.support : Set Y) = closure {s} := by
    rw [hZdef, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_closure]
  have hZst' : ∀ x ∈ Z.support, IdealSheafData.stalk Z x =
      ⨆ G ∈ T, IdealSheafData.stalk G.idealSheaf x := fun x hx => by
    rw [← SetLike.mem_coe, hZsupp] at hx
    exact hZst x hx
  have hZT : ∀ G ∈ T, (Z.support : Set Y) ⊆ G.support := fun G hG => by
    rw [hZsupp]
    exact closure_minimal (Set.singleton_subset_iff.mpr (hyT G hG)) (isClosed_support' G)
  have hirr : IsIrreducible (Z.support : Set Y) := hZsupp ▸ isIrreducible_singleton.closure
  have hcodim : codimension (⟨Z.support, hirr, Z.support.isClosed⟩ :
      IrreducibleCloseds Y) = T.card := by
    have heq : (⟨Z.support, hirr, Z.support.isClosed⟩ : IrreducibleCloseds Y) =
        IrreducibleCloseds.closureSingleton s := by
      ext1; exact hZsupp
    rw [heq, Stacks.Divisors.PrimeDivisor.codimension_closureSingleton, hs]
  have hc1' : 1 ≤ codimension (⟨Z.support, hirr, Z.support.isClosed⟩ :
      IrreducibleCloseds Y) := by
    rw [hcodim]; exact_mod_cast (by omega : 1 ≤ T.card)
  have hsb : MMP.Resolution.IsSmoothBlowup sY Z := ⟨hsm, hZsm⟩
  have hdW : topologicalKrullDim Y = n := hK.topologicalKrullDim_eq
  obtain ⟨hvar, hsmB, hprojB, hbir, -, -, -⟩ :=
    MMP.Threefold.Resolution.isVariety_smooth_blowUpToBase_divisorOfForm_pullbackRationalPluriForms
      sY hY.1 hdW Z hsb hirr hcodim.symm hc2
  set π := blowUpToBase Z with hπ
  haveI := MMP.Threefold.Resolution.isIntegral_blowUp_of_one_le_codimension Z hirr hc1'
  haveI : Smooth (π ≫ sY) := hsmB
  haveI : IsLocallyNoetherian (AlgebraicGeometry.blowUp Z) :=
    MMP.Resolution.isLocallyNoetherian_of_smooth (π ≫ sY)
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed _
  haveI : IsNormal (AlgebraicGeometry.blowUp Z) :=
    AlgebraicGeometry.isNormal_of_smooth (π ≫ sY)
  have hNπ : IsNormalVariety k (π ≫ sY) := ⟨hvar, inferInstance⟩
  haveI : IsProper π := by
    haveI := hprojB
    infer_instance
  set Eb := MMP.Fourfold.SNCWeight.StratumBlowup.excE sY hsb hirr hc1' with hEb
  have hEgen : π Eb.genericPoint = s := by
    have h1 := MMP.Fourfold.SNCWeight.BlowupCrepancy.closure_map_genericPoint_excE sY
      hsb hirr hc1'
    rw [hZsupp] at h1
    exact (inseparable_iff_closure_eq.2 h1).eq
  have hDU := MMP.Fourfold.isDiscrepancy_excE_neg_one sY hK hPY hsb hirr
    hcodim.symm (by omega) hT hZT hZst'
    (fun Γ hΓ => hΔ Γ) hNπ hc1' hbir
  exact ⟨⟨_, π, hNπ, hbir, Eb⟩, inferInstance, hEgen, hDU⟩

/-- Over a normal variety with canonical divisor `K` and `K + D` `ℚ`-Cartier, every proper
divisor `E` over `X` has a discrepancy `a(E, X, D)`, computed from a top form `ω` with
`div(ω) = K`. -/
private theorem exists_isQDiscrepancyWith
    (hX : IsNormalVariety k sY) {n : ℕ} {K : Divisor Y} {D : QDivisor Y}
    (hK : K.IsCanonicalDivisor sY n) (hKD : (Divisor.toQDivisor K + D).IsQCartier)
    (E : ProperDivisorOver k sY) :
    ∃ (ω : RationalPluriForms sY n 1) (a : ℚ), IsQDiscrepancyWith sY n D ω E a := by
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hdiv : divisorOfForm ω = K := DivisorWithCoeffs.ext' hω
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  have hKD' : (Divisor.toQDivisor (divisorOfForm ω) + D).IsQCartier := hdiv ▸ hKD
  have hB := MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' E.f
    (Divisor.toQDivisor (divisorOfForm ω) + D)
  obtain ⟨G, hG, -⟩ := hKD'.existsUnique_isPullback hB
  exact ⟨ω, _, hX, hK.1, hω0, hKD', hB, G, hG, rfl⟩

/-- A discrepancy `a(F, X, D)` of a divisor `F` of `k(X)` is computed on a proper divisor over
`X` with valuation `F`, on which `1 + a` is a log discrepancy. -/
private theorem exists_isLogDiscrepancy_of_isDiscrepancy {n : ℕ} {K : Divisor Y}
    {D_X : RDivisor Y} {F : Valuation Y.functionField ℤᵐ⁰} {a : ℝ}
    (h : MMP.Flips.IsDiscrepancy sY n K D_X F a) :
    ∃ E : ProperDivisorOver k sY, E.valuation = F ∧
      MMP.Intersection.IsLogDiscrepancy sY n D_X E.toDivisorOver (1 + a) := by
  obtain ⟨hK, -, -, E, ω, m, r, L, hEF, rfl, hX, -, hω0, hLc, hL, L', hLpb, rfl⟩ := h
  refine ⟨E, hEF, hX, E.isProper, ω, hω0, ⟨_, hK, fun Γ => coeff_divisorOfForm ω Γ⟩, m, r, L,
    L', hLc, fun Γ => ?_, hLpb, by ring⟩
  have := congrArg (fun G : RDivisor Y => G.coeff Γ) hL
  simp only [coeff_sum_smul_toRDivisor] at this
  rw [← this, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm]

/-- A Kollár–Mori discrepancy of a proper divisor over `Y` is a Flips discrepancy of its
valuation. -/
private theorem isDiscrepancy_of_mori
    (hY : IsNormalVariety k sY) {n : ℕ} {K : Divisor Y} {Δ : QDivisor Y}
    (hK : K.IsCanonicalDivisor sY n) (hKΔ : (Divisor.toQDivisor K + Δ).IsQCartier)
    (ν : ProperDivisorOver k sY) (hν : ν.IsExceptional) {a : ℚ}
    (hD : MMP.Mori.IsDiscrepancy sY n K Δ ν.toDivisorOver a) :
    MMP.Flips.IsDiscrepancy sY n K (QDivisor.toRDivisor Δ) ν.valuation a := by
  obtain ⟨ω, a', hq⟩ := exists_isQDiscrepancyWith hY hK hKΔ ν
  have hdisc := hq.isDiscrepancy hK hKΔ hν
  obtain ⟨E', hE'v, hlog'⟩ := exists_isLogDiscrepancy_of_isDiscrepancy hdisc
  have hlog := MMP.Threefold.Bridges.isLogDiscrepancy_one_add_of_isDiscrepancy hD ν.isProper
  have ha' : ((a' : ℚ) : ℝ) = a := by
    have := MMP.Threefold.Bridges.IsLogDiscrepancy.eq_of_valuation_eq hlog' hlog hE'v
    push_cast at this
    linarith
  rw [← ha']
  exact hdisc

/-- **The blow-up of a stratum is a zero place.** Let `∑_{G ∈ T} G` be an snc divisor on a smooth
variety `Y` and `s` a point of codimension `|T| ≥ 2` lying on every `G ∈ T`. Then there is an
exceptional proper divisor `ν` over `Y`, with `f(η_E) = s`, whose discrepancy over
`(Y, ∑_{G ∈ T} G)` is `-1`. -/
private theorem exists_properDivisorOver_isDiscrepancy_neg_one
    (hY : IsNormalVariety k sY) (hsm : IsSmoothScheme sY) {n : ℕ} {K : Divisor Y}
    (hK : K.IsCanonicalDivisor sY n)
    {T : Finset (Mori.PrimeDivisor Y)}
    (hT : DivisorWithCoeffs.IsSNC sY (∑ G ∈ T, Finsupp.single G (1 : ℤ)))
    {s : Y} (hsT : ∀ G ∈ T, s ∈ G.support) (hs : Order.coheight s = T.card)
    (hc2 : 2 ≤ T.card) :
    ∃ ν : ProperDivisorOver k sY, ν.IsExceptional ∧ ν.f ν.E.genericPoint = s ∧
      IsDiscrepancy sY n K (∑ G ∈ T, Finsupp.single G (1 : ℝ)) ν.valuation (-1) := by
  classical
  obtain ⟨D, hp, hDs, hD⟩ := exists_isDiscrepancy_neg_one_blowUp_mori hY hsm hK hT hsT hs hc2
  set ν : ProperDivisorOver k sY := ⟨D, hp⟩ with hν
  have hνc : (ν.center : Set Y) = closure {s} := by
    rw [coe_center_eq_closure']
    change closure {D.f D.E.genericPoint} = _
    rw [hDs]
  have hexc : ν.IsExceptional := by
    have hd := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sY s
    rw [hs] at hd
    change topologicalKrullDim (ν.center : Set Y) + 2 ≤ topologicalKrullDim Y
    rw [hνc, ← hd]
    gcongr
    exact WithBot.coe_le_coe.2 (by exact_mod_cast hc2)
  have hΔR : QDivisor.toRDivisor (∑ G ∈ T, Finsupp.single G (1 : ℚ)) =
      ∑ G ∈ T, Finsupp.single G (1 : ℝ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    simp [QDivisor.toRDivisor, DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single]
  refine ⟨ν, hexc, hDs, ?_⟩
  rw [← hΔR]
  have h := isDiscrepancy_of_mori hY hK (isQCartier_add_sum hY hsm K T) ν hexc (a := -1)
    (by simpa using hD)
  simpa using h

/-- Along a prime divisor `F` with uniformizer `ϖ`, the order of `u ϖ^m`, `u` a unit, is `m`. -/
private theorem ord_unit_mul_pow' {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (F : MMP.Mori.PrimeDivisor Z) [IsDiscreteValuationRing F.localRing]
    {ϖ : F.localRing} (hϖ : Irreducible ϖ) (v : F.localRingˣ) (m : ℕ) :
    Z.ord (algebraMap F.localRing Z.functionField (v * ϖ ^ m)) F.genericPoint = m := by
  have hϖK : algebraMap F.localRing Z.functionField ϖ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
      hϖ.ne_zero)
  have hord1 : Z.ord (algebraMap F.localRing Z.functionField ϖ) F.genericPoint = 1 := by
    rw [Scheme.ord_eq_iff F.coheight_genericPoint hϖK]
    have : Ring.KrullDimLE 1 F.localRing := krullDimLE_of_coheight_le F.coheight_genericPoint.le
    exact Ring.ordFrac_irreducible hϖ
  have hvK : algebraMap F.localRing Z.functionField v ≠ 0 := (v.isUnit.map _).ne_zero
  rw [map_mul, Scheme.ord_mul hvK (by rw [map_pow]; exact pow_ne_zero _ hϖK),
    F.ord_algebraMap_of_isUnit v.isUnit, map_pow, ← zpow_natCast,
    MMP.Mori.ord_zpow _ hϖK, hord1]
  simp

/-- Along a prime divisor `F` with uniformizer `ϖ`, a nonzero element of `𝔪_F^N` has order at
least `N`. -/
private theorem le_ord_of_mem_pow' {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (F : MMP.Mori.PrimeDivisor Z)
    [IsDiscreteValuationRing F.localRing]
    {h : F.localRing} (hh : h ≠ 0) {N : ℕ}
    (hN : h ∈ IsLocalRing.maximalIdeal F.localRing ^ N) :
    (N : ℤ) ≤ Z.ord (algebraMap F.localRing Z.functionField h) F.genericPoint := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible F.localRing
  obtain ⟨M, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hh hϖ
  rw [ord_unit_mul_pow' F hϖ v M, Nat.cast_le]
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    Units.dvd_mul_left] at hN
  exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp hN

/-- The coefficient along `E` of the pull-back of a prime divisor `P` through the centre of `E`
is at least one, when the local ring at the centre is regular. -/
private theorem one_le_coeff_isPullback_single {D : DivisorOver k sY} {P : Mori.PrimeDivisor Y}
    (hreg : IsRegularLocalRing (Y.presheaf.stalk (D.f D.E.genericPoint)))
    (hP : D.f D.E.genericPoint ∈ P.support)
    (hCc : Divisor.IsCartier (Finsupp.single P (1 : ℤ) : Divisor Y))
    {hC : ∀ Z : irreducibleComponents D.Y,
      D.f (componentGenericPoint D.Y Z) ∉
        DivisorWithCoeffs.supp (Finsupp.single P (1 : ℤ) : Divisor Y)}
    {C' : Divisor D.Y} (h : haveI := D.isLocallyNoetherian; haveI := D.isNormal
      haveI := D.isDominant; Divisor.IsPullback D.f (Finsupp.single P (1 : ℤ) : Divisor Y) hC C') :
    1 ≤ C'.coeff D.E := by
  have := D.isIntegral
  have := D.isLocallyNoetherian
  have := D.isNormal
  have := D.isDominant
  have := D.E.isDiscreteValuationRing_localRing
  set x := D.f D.E.genericPoint with hx
  obtain ⟨π, hπ0, -, hπord⟩ :=
    PrimeDivisor.exists_localEquation_of_isRegularLocalRing x hreg P hP
  obtain ⟨V, hV, φ, hφ⟩ := hCc x
  set Z0 := MMP.Mori.pointComponent x with hZ0
  set g := MMP.Threefold.Mori.Helpers.evalFF Z0 (φ : MMP.Mori.RationalFunctions Y) with hgdef
  have hg : g ≠ 0 := (φ.isUnit.map _).ne_zero
  have hπK : algebraMap (Y.presheaf.stalk x) Y.functionField π ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ0)
  rw [MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF h hφ D.E hV Z0]
  have key := MMP.Threefold.Bridges.sum_ord_functionFieldMap_eq_zero (f := D.f) D.E
    (fun b : Bool => if b then g else algebraMap _ Y.functionField π)
    (by rintro (_ | _) <;> simp [hg, hπK]) (fun b => if b then 1 else -1) fun Γ hΓ => by
      have hZ : Γ.component = Z0 := Subsingleton.elim
        (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := Y)) _ _
      have e := hφ Γ ⟨x, hΓ, hV⟩
      rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ] at e
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
      rw [← e, hπord Γ hΓ]
      by_cases hΓP : Γ = P
      · subst hΓP
        simp [DivisorWithCoeffs.coeff_single_self]
      · simp [DivisorWithCoeffs.coeff_single_of_ne (Ne.symm hΓP), hΓP]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at key
  have hgπ : D.Y.ord (functionFieldMap D.f g) D.E.genericPoint =
      D.Y.ord (functionFieldMap D.f (algebraMap _ Y.functionField π)) D.E.genericPoint := by
    have : ((D.Y.ord (functionFieldMap D.f g) D.E.genericPoint : ℤ) : ℝ) =
        ((D.Y.ord (functionFieldMap D.f (algebraMap _ Y.functionField π)) D.E.genericPoint :
          ℤ) : ℝ) := by linarith
    exact_mod_cast this
  rw [hgπ, MMP.Mori.functionFieldMap_algebraMap_stalk]
  have hπm : π ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk x) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hsp := MMP.Resolution.Aux.genericPoint_specializes_of_mem_support P hP
    have e := hπord P hP
    rw [if_pos rfl, ← MMP.Mori.algebraMap_stalkSpecializes hsp π,
      P.ord_algebraMap_of_isUnit (hu.map _)] at e
    exact absurd e (by decide)
  have hmE : (D.f.stalkMap D.E.genericPoint).hom π ∈ IsLocalRing.maximalIdeal D.E.localRing :=
    (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      (IsLocalRing.mem_maximalIdeal _).mp hπm (isUnit_of_map_unit _ _ hu)
  have hne : (D.f.stalkMap D.E.genericPoint).hom π ≠ 0 := by
    intro h0
    have e := MMP.Mori.functionFieldMap_algebraMap_stalk D.f D.E.genericPoint π
    rw [h0, map_zero] at e
    exact (map_ne_zero _).mpr hπK e
  exact_mod_cast le_ord_of_mem_pow' D.E hne (N := 1) (by rwa [pow_one])

private theorem one_le_coeff_isPullback_of_eq {D : DivisorOver k sY} {P : Mori.PrimeDivisor Y}
    (hreg : IsRegularLocalRing (Y.presheaf.stalk (D.f D.E.genericPoint)))
    (hP : D.f D.E.genericPoint ∈ P.support)
    {C : Divisor Y} (hCP : C = Finsupp.single P (1 : ℤ)) (hCc : C.IsCartier)
    {hC : ∀ Z : irreducibleComponents D.Y, D.f (componentGenericPoint D.Y Z) ∉ C.supp}
    {C' : Divisor D.Y} (h : haveI := D.isLocallyNoetherian; haveI := D.isNormal
      haveI := D.isDominant; Divisor.IsPullback D.f C hC C') :
    1 ≤ C'.coeff D.E := by
  subst hCP
  exact one_le_coeff_isPullback_single hreg hP hCc h

/-- A finitely supported `ℝ`-divisor is the combination of its prime components. -/
private theorem eq_sum_smul_toRDivisor (G : RDivisor Y) (F : Finset (Mori.PrimeDivisor Y))
    (hF : G.support ⊆ F) {m : ℕ} (e : F ≃ Fin m) :
    G = ∑ j, G.coeff (e.symm j : Mori.PrimeDivisor Y) •
      Divisor.toRDivisor (Finsupp.single (e.symm j : Mori.PrimeDivisor Y) (1 : ℤ)) := by
  classical
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  rw [MMP.Flips.coeff_sum_smul_toRDivisor,
    Equiv.sum_comp e.symm (fun x : F => G.coeff (x : Mori.PrimeDivisor Y) *
      ((DivisorWithCoeffs.coeff (Finsupp.single (x : Mori.PrimeDivisor Y) (1 : ℤ)) Γ : ℤ) : ℝ)),
    Finset.sum_coe_sort F (fun x => G.coeff x *
      ((DivisorWithCoeffs.coeff (Finsupp.single x (1 : ℤ)) Γ : ℤ) : ℝ))]
  by_cases hΓ : Γ ∈ F
  · rw [Finset.sum_eq_single Γ (fun P _ hP => by
      rw [DivisorWithCoeffs.coeff_single_of_ne hP]; simp) (absurd hΓ),
      DivisorWithCoeffs.coeff_single_self]
    simp
  · rw [Finset.sum_eq_zero (fun P hP => by
      rw [DivisorWithCoeffs.coeff_single_of_ne (by rintro rfl; exact hΓ hP)]; simp)]
    rw [DivisorWithCoeffs.coeff_apply]
    exact Finsupp.notMem_support_iff.mp fun h => hΓ (hF h)

/-- **The discrepancy of the blow-up of a stratum over a larger boundary.** In the situation of
`exists_properDivisorOver_isDiscrepancy_neg_one`, let `Θ ≥ 0` have coefficient `1` along every
`G ∈ T`, and `P ∉ T` a prime divisor through `s`. Then `ν` has a discrepancy
`a ≤ -1 - coeff_P Θ` over `(Y, Θ)`. -/
private theorem exists_isDiscrepancy_le_neg_one_sub
    (hY : IsNormalVariety k sY) (hsm : IsSmoothScheme sY) {n : ℕ} {K : Divisor Y}
    (hK : K.IsCanonicalDivisor sY n)
    {T : Finset (Mori.PrimeDivisor Y)}
    (hT : DivisorWithCoeffs.IsSNC sY (∑ G ∈ T, Finsupp.single G (1 : ℤ)))
    {s : Y} (hsT : ∀ G ∈ T, s ∈ G.support) (hs : Order.coheight s = T.card)
    (hc2 : 2 ≤ T.card) {Θ : RDivisor Y} (hΘ0 : ∀ Γ, 0 ≤ Θ.coeff Γ)
    (hΘT : ∀ G ∈ T, Θ.coeff G = 1) {P : Mori.PrimeDivisor Y} (hPT : P ∉ T)
    (hsP : s ∈ P.support) :
    ∃ (ν : ProperDivisorOver k sY) (a : ℝ), a ≤ -1 - Θ.coeff P ∧
      IsDiscrepancy sY n K Θ ν.valuation a := by
  classical
  obtain ⟨ν, hexc, hνs, hdisc⟩ := exists_properDivisorOver_isDiscrepancy_neg_one hY hsm hK hT hsT
    hs hc2
  have : Smooth sY := MMP.Mori.IsSmoothScheme.smooth hsm
  have : AlgebraicGeometry.IsVariety k sY := hY.1
  have : IsSmoothVariety k sY := ⟨⟩
  obtain ⟨hcart, -, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sY
  have := ν.isLocallyNoetherian
  have := ν.isNormal
  have := ν.isIntegral
  have := ν.isDominant
  have : IsProper ν.f := ν.isProper
  have : CompactSpace ν.Y := QuasiCompact.compactSpace_of_compactSpace ν.f
  set D₀ : RDivisor Y := ∑ G ∈ T, Finsupp.single G (1 : ℝ) with hD₀
  have hD₀c : ∀ Γ, D₀.coeff Γ = if Γ ∈ T then 1 else 0 := by
    intro Γ
    simp [hD₀, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  set G : RDivisor Y := Θ - D₀ with hG
  have hGc : ∀ Γ, G.coeff Γ = Θ.coeff Γ - D₀.coeff Γ := fun Γ => by
    simp [hG, DivisorWithCoeffs.coeff_apply]
  have hG0 : ∀ Γ, 0 ≤ G.coeff Γ := fun Γ => by
    rw [hGc, hD₀c]
    split_ifs with h
    · rw [hΘT Γ h]; simp
    · simpa using hΘ0 Γ
  set F : Finset (Mori.PrimeDivisor Y) := insert P G.support with hF
  let e := F.equivFin
  let r : Fin F.card → ℝ := fun j => G.coeff (e.symm j : Mori.PrimeDivisor Y)
  let L : Fin F.card → Divisor Y := fun j =>
    Finsupp.single (e.symm j : Mori.PrimeDivisor Y) (1 : ℤ)
  have hsum : G = ∑ j, r j • Divisor.toRDivisor (L j) :=
    eq_sum_smul_toRDivisor G F (Finset.subset_insert _ _) e
  choose M hM using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant ν.f
    (hcart (L j))
  have hμ : IsMultiplicityAlong sY (Θ - D₀) r L ν.valuation ν (∑ j, r j * (M j).coeff ν.E) :=
    ⟨hY, Helpers_lem_bcv_model_dlt_lc.hasNonemptyCenter_valuation ν, rfl, fun j => hcart _, hsum,
      M, fun j => ⟨_, hM j⟩, rfl⟩
  refine ⟨ν, _, ?_, hdisc.sub_of_isMultiplicityAlong hμ⟩
  -- every coefficient is nonnegative
  have hnn : ∀ j, (0 : ℝ) ≤ ((M j).coeff ν.E : ℤ) := fun j => by
    have h1 : IsMultiplicityAlong sY (Divisor.toRDivisor (L j)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ => L j) ν.valuation ν (∑ _i : Fin 1, (1 : ℝ) * (M j).coeff ν.E) :=
      ⟨hY, Helpers_lem_bcv_model_dlt_lc.hasNonemptyCenter_valuation ν, rfl, fun _ => hcart _,
        by simp, fun _ => M j, fun _ => ⟨_, hM j⟩, rfl⟩
    have := h1.nonneg (Finsupp.le_def.2 fun Γ => by
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      change (0 : ℝ) ≤ ((DivisorWithCoeffs.coeff (L j) Γ : ℤ) : ℝ)
      by_cases h : (e.symm j : Mori.PrimeDivisor Y) = Γ
      · simp [L, h, DivisorWithCoeffs.coeff_single_self]
      · simp [L, DivisorWithCoeffs.coeff_single_of_ne h])
    simpa using this
  have hPF : P ∈ F := Finset.mem_insert_self _ _
  have hj₀ := (e.symm_apply_apply ⟨P, hPF⟩)
  have h1 : (1 : ℝ) ≤ ((M (e ⟨P, hPF⟩)).coeff ν.E : ℤ) := by
    have hLj : L (e ⟨P, hPF⟩) = Finsupp.single P (1 : ℤ) := by simp [L]
    have := one_le_coeff_isPullback_of_eq (D := ν.toDivisorOver) (P := P)
      (by
        have := hνs ▸ (isRegularLocalRing_stalk_of_smooth_over_field sY s)
        exact this) (by rw [hνs]; exact hsP) hLj (hcart _) (hM (e ⟨P, hPF⟩))
    exact_mod_cast this
  have hrP : r (e ⟨P, hPF⟩) = Θ.coeff P := by
    simp only [r, e.symm_apply_apply, hGc, hD₀c, if_neg hPT, sub_zero]
  have hle : r (e ⟨P, hPF⟩) * ((M (e ⟨P, hPF⟩)).coeff ν.E : ℤ) ≤
      ∑ j, r j * (M j).coeff ν.E :=
    Finset.single_le_sum (f := fun j => r j * ((M j).coeff ν.E : ℝ))
      (fun j _ => mul_nonneg (hG0 _) (hnn j)) (Finset.mem_univ _)
  have hrP0 : 0 ≤ Θ.coeff P := hΘ0 P
  nlinarith

end Part1

section Transfer

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap' {Y V : Scheme.{u}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : Mori.PrimeDivisor V) :
    Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

/-- `E` and `E ∩ f⁻¹(U)` have the same valuation. -/
private theorem valuation_eq_comap' (D : DivisorOver k sX) (U : X.Opens) [Nonempty U]
    [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    D.valuation =
      (DivisorOver.valuation (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))).comap
        (functionFieldMap U.ι) := by
  have := D.isIntegral
  have := D.isNormal
  have := D.isLocallyNoetherian
  have := D.isDominant
  have := hY.isIntegral
  have := hY.isNormal
  have := hY.isLocallyNoetherian
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  have := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap']
  rfl

/-- **A log discrepancy over an open subscheme is one over `X`.** A proper divisor `ν` over an open
subscheme `U` of `X` with log discrepancy `b` over `(U, Θ|_U)` is, up to its valuation, a proper
divisor over `X` with log discrepancy `b` over `(X, Θ)`. -/
private theorem exists_properDivisorOver_isLogDiscrepancy_of_open
    (hX : IsNormalVariety k sX) {n : ℕ} {K : Divisor X} {Θ : RDivisor X}
    (hK : K.IsCanonicalDivisor sX n) (hKΘ : IsCartierCombination (Divisor.toRDivisor K + Θ))
    (U : X.Opens) [Nonempty U] [CompactSpace U] (ν : ProperDivisorOver k (U.ι ≫ sX)) {b : ℝ}
    (hb : IsLogDiscrepancy (U.ι ≫ sX) n (K.restrictOpen U) (Θ.restrictOpen U) ν.valuation b) :
    ∃ E : ProperDivisorOver k sX, IsLogDiscrepancy sX n K Θ E.valuation b := by
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  have := ν.isIntegral
  have := ν.isNormal
  have := ν.isLocallyNoetherian
  have := ν.isDominant
  have hι : IsBirationalMorphism U.ι :=
    MMP.Spreading.isBirationalMorphism_of_isOpenImmersion_ι_comp' U.ι ⊤ (by
      obtain ⟨x⟩ := ‹Nonempty U›
      exact ⟨x, trivial⟩)
  let D₀ : DivisorOver k sX := ⟨ν.Y, ν.f ≫ U.ι, by
    rw [Category.assoc]; exact ν.isNormalVariety,
    MMP.Mori.isBirationalMorphism_comp ν.isBirationalMorphism hι, ν.E⟩
  have hval0 : D₀.valuation = ν.valuation.comap (functionFieldMap U.ι) := by
    ext g
    change ν.E.divisorialValuation (functionFieldMap (ν.f ≫ U.ι) g) =
      ν.E.divisorialValuation (functionFieldMap ν.f (functionFieldMap U.ι g))
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply]
  obtain ⟨E, hEv⟩ := MMP.Threefold.Bridges.exists_properDivisorOver_valuation_eq hX D₀
  have hEgen : E.f E.E.genericPoint = D₀.f D₀.E.genericPoint :=
    MMP.Positivity.DivisorOver.map_genericPoint_eq_of_valuation_eq hX.1 hEv
  have hUc : ((E.center : Set X) ∩ U).Nonempty :=
    ⟨E.f E.E.genericPoint, by rw [coe_center_eq_closure']; exact subset_closure rfl, by
      rw [hEgen]; exact (ν.f ν.E.genericPoint).2⟩
  obtain ⟨hY, hf, hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen E U hUc
  have h1 := valuation_eq_comap' E.toDivisorOver U hY hf E' hE'
  have hbij := Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective U
  have hν' : (ProperDivisorOver.mk ⟨_, E.f ∣_ U, hY, hf, E'⟩ hp).valuation = ν.valuation := by
    ext x
    obtain ⟨y, rfl⟩ := hbij.2 x
    exact Valuation.ext_iff.1 (h1.symm.trans (hEv.trans hval0)) y
  exact ⟨E, (ProperDivisorOver.isLogDiscrepancy_restrict_iff hX hK hKΘ E U hUc hY hf E' hE' b).1
    (by rw [hν']; exact hb)⟩

/-- **The core of the argument.** Let `(X, Θ)` be log canonical, `U ⊆ X` a smooth open subset and
`∑_{G ∈ T} G` an snc divisor on `U`, every `G ∈ T` having coefficient one in `Θ|_U`. Let `s ∈ U` be
a point of codimension `|T| ≥ 2` lying on every `G ∈ T`. Then every prime divisor `P'` of `U`
through `s` other than the members of `T` has coefficient `0` in `Θ|_U`. -/
private theorem coeff_eq_zero_of_stratum {n : ℕ} {K : Divisor X} {Θ : RDivisor X}
    (hlc : IsLogCanonical sX n K Θ) (U : X.Opens) [Nonempty U] [CompactSpace U]
    (hU : IsSmoothScheme (U.ι ≫ sX)) {T : Finset (Mori.PrimeDivisor U)}
    (hT : DivisorWithCoeffs.IsSNC (U.ι ≫ sX) (∑ G ∈ T, Finsupp.single G (1 : ℤ)))
    (hΘT : ∀ G ∈ T, (Θ.restrictOpen U).coeff G = 1) {s : U.toScheme}
    (hsT : ∀ G ∈ T, s ∈ G.support) (hs : Order.coheight s = T.card) (hc2 : 2 ≤ T.card)
    {P : Mori.PrimeDivisor U} (hPT : P ∉ T) (hsP : s ∈ P.support) :
    (Θ.restrictOpen U).coeff P = 0 := by
  have hlcv := hlc.1
  have hK := hlc.2.1
  have hX := hlcv.isNormalVariety
  have hΘb := hlcv.isBoundary
  have hΘ0 : ∀ Γ, 0 ≤ (Θ.restrictOpen U).coeff Γ := fun Γ => by
    rw [DivisorWithCoeffs.coeff_restrictOpen]; exact (hΘb _).1
  by_contra hne
  have hpos : 0 < (Θ.restrictOpen U).coeff P := lt_of_le_of_ne (hΘ0 P) (Ne.symm hne)
  have hXU : IsNormalVariety k (U.ι ≫ sX) := hX.restrictOpen U
  have : IsIntegral U := hXU.1.toIsIntegral
  have : IsLocallyNoetherian U := hXU.1.toLocallyOfFiniteType.isLocallyNoetherian
  have : IsNormal U := hXU.2
  have : LocallyOfFiniteType (U.ι ≫ sX) := hXU.1.toLocallyOfFiniteType
  obtain ⟨ν, a, ha, hdisc⟩ := exists_isDiscrepancy_le_neg_one_sub hXU hU
    (hK.restrictOpen hX U) hT hsT hs hc2 hΘ0 hΘT hPT hsP
  obtain ⟨E, hE⟩ := exists_properDivisorOver_isLogDiscrepancy_of_open hX hK hlc.2.2.1 U ν
    (b := 1 + a) ⟨a, hdisc, rfl⟩
  have h0 := ((isLogCanonical_iff_logDiscrepancy sX n K Θ).1 hlc).2.2.2 _
    (Helpers_lem_bcv_model_dlt_lc.hasNonemptyCenter_valuation E) _ hE
  linarith

end Transfer

section Stratum

open MMP.Resolution

/-- **The codimension of a component of a stratum.** Let `∑_{G ∈ T} G` be an snc divisor on a
scheme `Y` and `s ∈ ⋂_{G ∈ T} G` a point such that `closure {s}` is maximal among the irreducible
subsets of `⋂_{G ∈ T} G`. Then `s` has codimension `|T|`. -/
private theorem coheight_eq_card_of_maximal {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y]
    {sY : Y ⟶ Spec (.of k)} {T : Finset (Mori.PrimeDivisor Y)}
    (hT : DivisorWithCoeffs.IsSNC sY (∑ G ∈ T, Finsupp.single G (1 : ℤ)))
    {s : Y} (hsT : ∀ G ∈ T, s ∈ G.support)
    (hmax : ∀ V : Set Y, IsIrreducible V → V ⊆ ⋂ G ∈ T, (G.support : Set Y) →
      closure {s} ⊆ V → V ⊆ closure {s}) :
    Order.coheight s = T.card := by
  classical
  obtain ⟨N, z, j, hz, hj, hI⟩ := exists_at_of_isSNC hT s
  let jT : T → Fin N := fun G => j ⟨G.1, G.2, hsT G.1 G.2⟩
  have hjT : Function.Injective jT := fun G G' h => Subtype.ext (congrArg Subtype.val (hj h) :)
  set J : Finset (Fin N) := Finset.univ.image jT with hJ
  have hJcard : J.card = T.card := by
    rw [hJ, Finset.card_image_of_injective _ hjT, Finset.card_univ, Fintype.card_coe]
  have hq : (Ideal.span (z '' (J : Set (Fin N)))).IsPrime :=
    span_image_isPrime_of_isRegularSystemOfParameters hz J
  let q : PrimeSpectrum (Y.presheaf.stalk s) := ⟨Ideal.span (z '' (J : Set (Fin N))), hq⟩
  set t := Y.fromSpecStalk s q with ht
  have htG : ∀ G ∈ T, t ∈ G.support := fun G hG => by
    refine (fromSpecStalk_mem_support_iff_stalk_le G.idealSheaf s q).2 ?_
    rw [hI ⟨G, hG, hsT G hG⟩, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨jT ⟨G, hG⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
  have hts : t ⤳ s := by
    have h1 : q ⤳ IsLocalRing.closedPoint (Y.presheaf.stalk s) :=
      (PrimeSpectrum.le_iff_specializes _ _).1 (IsLocalRing.le_maximalIdeal hq.ne_top)
    have := h1.map (Y.fromSpecStalk s).continuous
    rwa [Scheme.fromSpecStalk_closedPoint] at this
  have hirr : IsIrreducible (closure ({t} : Set Y)) := isIrreducible_singleton.closure
  have hsub : closure ({t} : Set Y) ⊆ ⋂ G ∈ T, (G.support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.2 (Set.mem_iInter₂.2 htG))
      (isClosed_biInter fun G _ => by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure)
  have hst : closure ({s} : Set Y) ⊆ closure {t} :=
    closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hts))
      isClosed_closure
  have hts' : t ∈ closure ({s} : Set Y) :=
    hmax _ hirr hsub hst (subset_closure rfl)
  have hteq : t = s := (hts.antisymm (specializes_iff_mem_closure.2 hts')).eq
  have hqm : q = IsLocalRing.closedPoint (Y.presheaf.stalk s) := by
    apply (Y.fromSpecStalk s).isEmbedding.injective
    rw [← ht, hteq, Scheme.fromSpecStalk_closedPoint]
  have hmaxI : Ideal.span (z '' (J : Set (Fin N))) = IsLocalRing.maximalIdeal _ :=
    congrArg PrimeSpectrum.asIdeal hqm
  have := MMP.Mori.isRegularLocalRing_of_isRegularSystemOfParameters hz
  obtain ⟨-, hd, -⟩ := MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_quotient_image hz J
  rw [hmaxI, ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance)] at hd
  have hJN : J.card ≤ N := by simpa using Finset.card_le_univ J
  have hN : N = J.card := by
    have := (Nat.cast_eq_zero (R := WithBot ℕ∞)).1 hd.symm
    omega
  rw [coheight_eq_of_isRegularSystemOfParameters hz, hN, hJcard]

/-- A point of a prime divisor is its generic point or has codimension at least two. -/
private theorem eq_genericPoint_or_two_le_coheight {Z : Scheme.{u}} {G : Mori.PrimeDivisor Z}
    {s : Z} (hs : s ∈ G.support) : s = G.genericPoint ∨ 2 ≤ Order.coheight s := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hs
  have hsG : G.genericPoint ⤳ s := specializes_iff_mem_closure.mpr hs
  by_cases h2 : s ⤳ G.genericPoint
  · exact Or.inl (hsG.antisymm h2).eq.symm
  · right
    have hlt : s < G.genericPoint := lt_of_le_not_ge hsG h2
    have h3 := Order.coheight_add_one_le hlt
    rw [MMP.Mori.PrimeDivisor.coheight_genericPoint] at h3
    simpa [one_add_one_eq_two] using h3

end Stratum

/-- **No extra component through an snc stratum of an lc pair.** Let `(X, Θ)` be a log
canonical pair over a perfect field, `U ⊆ X` a smooth open subset and `S` a finite set of prime
divisors of `X`, each of coefficient `1` in `Θ`, whose sum restricts to an snc divisor on `U`.
If `W ∩ U` is an irreducible component of `U ∩ ⋂_{P ∈ S} P`, then every prime divisor `P ∉ S`
containing `W` has coefficient `0` in `Θ`. -/
@[mmp "lem_bcv_stratum_extra_component"]
public theorem IsLogCanonical.coeff_eq_zero_of_subset_of_maximal_inter_iInter {k : Type u}
    [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ}
    {K : Divisor X} {Θ : RDivisor X} (hlc : IsLogCanonical sX n K Θ) (U : X.Opens)
    (hU : IsSmoothScheme (U.ι ≫ sX)) {S : Finset (Mori.PrimeDivisor X)}
    (hS1 : ∀ P ∈ S, Θ.coeff P = 1)
    (hS : IsSNCDivisor (U.ι ≫ sX) ((Intersection.reducedDivisorOf S).restrictOpen U))
    {W : Set X}
    (hW : Maximal (fun T : Set X => IsIrreducible T ∧
        T ⊆ (U : Set X) ∩ ⋂ P ∈ S, (P.support : Set X)) (W ∩ U))
    {P : Mori.PrimeDivisor X} (hPS : P ∉ S) (hWP : W ⊆ P.support) :
    Θ.coeff P = 0 := by
  classical
  obtain ⟨w, hwW, hwU⟩ := hW.1.1.nonempty
  haveI hNe : Nonempty U := ⟨⟨w, hwU⟩⟩
  have hX := hlc.1.isNormalVariety
  haveI : IsNoetherian X := {}
  haveI : CompactSpace U :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hXU : IsNormalVariety k (U.ι ≫ sX) := hX.restrictOpen U
  have : IsIntegral U := hXU.1.toIsIntegral
  have : IsLocallyNoetherian U := hXU.1.toLocallyOfFiniteType.isLocallyNoetherian
  have : IsNormal U := hXU.2
  have : LocallyOfFiniteType (U.ι ≫ sX) := hXU.1.toLocallyOfFiniteType
  set φ := OpenWeilRestriction.primeDivisorMap U.ι with hφ
  set DU : Divisor U.toScheme := (Intersection.reducedDivisorOf S).restrictOpen U with hDU
  have hDUc : ∀ G, DU.coeff G = if φ G ∈ S then 1 else 0 := fun G => by
    rw [hDU, DivisorWithCoeffs.coeff_restrictOpen, Intersection.coeff_reducedDivisorOf]
  set T : Finset (Mori.PrimeDivisor U.toScheme) := DU.support with hTdef
  have hTmem : ∀ G, G ∈ T ↔ φ G ∈ S := fun G => by
    rw [hTdef, Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, hDUc]
    split_ifs with h <;> simp [h]
  have hDUsum : ∑ G ∈ T, Finsupp.single G (1 : ℤ) = DU := by
    conv_rhs => rw [← Finsupp.sum_single DU]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun G hG => ?_
    have h1 := hDUc G
    rw [if_pos ((hTmem G).1 hG)] at h1
    rw [← DivisorWithCoeffs.coeff_apply, h1]
  have hT : DivisorWithCoeffs.IsSNC (U.ι ≫ sX) (∑ G ∈ T, Finsupp.single G (1 : ℤ)) := by
    rw [hDUsum]
    exact hS.isSNC hXU.1 hU
  have hΘT : ∀ G ∈ T, (Θ.restrictOpen U).coeff G = 1 := fun G hG => by
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hS1 _ ((hTmem G).1 hG)
  have hsupp : ∀ G : Mori.PrimeDivisor U.toScheme,
      (G.support : Set U.toScheme) = U.ι ⁻¹' (φ G).support := fun G => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.support_eq_closure, hφ,
      OpenWeilRestriction.genericPoint_primeDivisorMap,
      U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
  have hwQ : ∀ Q ∈ S, w ∈ Q.support := fun Q hQ =>
    Set.mem_iInter₂.1 (hW.1.2 (show w ∈ W ∩ (U : Set X) from ⟨hwW, hwU⟩)).2 Q hQ
  have hlift : ∀ (Q : Mori.PrimeDivisor X) (y : X), y ∈ U → y ∈ Q.support → ∃ G, φ G = Q := by
    intro Q y hyU hyQ
    refine (OpenWeilRestriction.mem_range_primeDivisorMap_iff U.ι Q).2 ?_
    rw [Scheme.Opens.range_ι]
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hyQ
    exact (specializes_iff_mem_closure.mpr hyQ).mem_open U.isOpen hyU
  have hclosedC : IsClosed (⋂ G ∈ T, (G.support : Set U.toScheme)) :=
    isClosed_biInter fun G _ => by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  have hCU : ∀ x : U.toScheme, x ∈ (⋂ G ∈ T, (G.support : Set U.toScheme)) ↔
      ∀ Q ∈ S, U.ι x ∈ Q.support := fun x => by
    rw [Set.mem_iInter₂]
    refine ⟨fun h Q hQ => ?_, fun h G hG => ?_⟩
    · obtain ⟨G, hG⟩ := hlift Q w hwU (hwQ Q hQ)
      have := h G ((hTmem G).2 (hG ▸ hQ))
      rw [hsupp, hG] at this
      exact this
    · rw [hsupp]
      exact h _ ((hTmem G).1 hG)
  set W' : Set U.toScheme := U.ι ⁻¹' W with hW'
  have hW'irr : IsIrreducible W' := by
    refine ⟨⟨⟨w, hwU⟩, hwW⟩, ?_⟩
    have := hW.1.1.2.preimage U.ι.isOpenEmbedding
    have heq : W' = U.ι ⁻¹' (W ∩ (U : Set X)) := by
      ext x; exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
    rw [heq]; exact this
  have hW'C : W' ⊆ ⋂ G ∈ T, (G.support : Set U.toScheme) := fun x hx =>
    (hCU x).2 fun Q hQ => Set.mem_iInter₂.1 (hW.1.2 (show U.ι x ∈ W ∩ (U : Set X) from
      ⟨hx, x.2⟩)).2 Q hQ
  have hmax' : ∀ V : Set U.toScheme, IsIrreducible V →
      V ⊆ ⋂ G ∈ T, (G.support : Set U.toScheme) → W' ⊆ V → V ⊆ W' := by
    intro V hVirr hVC hWV x hxV
    have himg : IsIrreducible (U.ι '' V) := hVirr.image _ U.ι.continuous.continuousOn
    have hsub : U.ι '' V ⊆ (U : Set X) ∩ ⋂ P ∈ S, (P.support : Set X) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, Set.mem_iInter₂.2 fun Q hQ => (hCU y).1 (hVC hy) Q hQ⟩
    have hle : W ∩ (U : Set X) ⊆ U.ι '' V := by
      rintro y ⟨hyW, hyU⟩
      exact ⟨⟨y, hyU⟩, hWV (show U.ι ⟨y, hyU⟩ ∈ W from hyW), rfl⟩
    exact (hW.2 ⟨himg, hsub⟩ hle ⟨x, hxV, rfl⟩).1
  have hcl : closure W' ⊆ W' := hmax' _ hW'irr.closure
    (closure_minimal hW'C hclosedC) subset_closure
  have hW'closed : IsClosed W' := closure_subset_iff_isClosed.1 hcl
  set s : U.toScheme := hW'irr.genericPoint with hsdef
  have hW'eq : closure ({s} : Set U.toScheme) = W' := by
    rw [hW'irr.isGenericPoint_genericPoint_closure.def, hW'closed.closure_eq]
  have hs_mem : s ∈ W' := hW'eq ▸ subset_closure rfl
  have hsT : ∀ G ∈ T, s ∈ G.support := fun G hG =>
    Set.mem_iInter₂.1 (hW'C hs_mem) G hG
  have hcoh : Order.coheight s = T.card := by
    refine coheight_eq_card_of_maximal hT hsT ?_
    intro V h1 h2 h3
    rw [hW'eq] at h3 ⊢
    exact hmax' V h1 h2 h3
  obtain ⟨P', hP'⟩ := hlift P w hwU (hWP hwW)
  have hsP' : s ∈ P'.support := by
    rw [hsupp, hP']
    exact hWP hs_mem
  have hP'T : P' ∉ T := fun h => hPS (hP' ▸ (hTmem P').1 h)
  by_cases hc2 : 2 ≤ T.card
  · have := coeff_eq_zero_of_stratum hlc U hU hT hΘT hsT hcoh hc2 hP'T hsP'
    rw [DivisorWithCoeffs.coeff_restrictOpen] at this
    have h2 : Θ.coeff (φ P') = 0 := this
    rwa [hP'] at h2
  · exfalso
    rcases eq_genericPoint_or_two_le_coheight hsP' with h | h
    · have h1 : Order.coheight s = 1 := by
        rw [h, MMP.Mori.PrimeDivisor.coheight_genericPoint]
      have hc1 : T.card = 1 := by
        rw [hcoh] at h1
        exact_mod_cast h1
      obtain ⟨G₀, hG₀⟩ := Finset.card_eq_one.1 hc1
      have hG₀T : G₀ ∈ T := by rw [hG₀]; exact Finset.mem_singleton_self G₀
      rcases eq_genericPoint_or_two_le_coheight (hsT G₀ hG₀T) with h' | h'
      · apply hP'T
        have : P' = G₀ := AlgebraicGeometry.PrimeDivisor.genericPoint_injective (h.symm.trans h')
        rw [this]; exact hG₀T
      · rw [h1] at h'
        exact absurd h' (by decide)
    · rw [hcoh] at h
      have : (2 : ℕ∞) ≤ (T.card : ℕ∞) := h
      exact hc2 (by exact_mod_cast this)

end MMP.Flips
