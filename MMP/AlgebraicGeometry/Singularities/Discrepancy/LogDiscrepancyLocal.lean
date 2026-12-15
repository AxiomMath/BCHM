module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen

/-!
# Log discrepancies are local

Let `X` be a normal variety over a field `k` with a canonical divisor `K_X` of dimension `n`, and
let `Θ` be an `ℝ`-divisor on `X` with `K_X + Θ` `ℝ`-Cartier (for instance `(X, Θ)` a log pair,
`BCHM.IsLogPair`). Let `X' ⊆ X` be open and `(Y, f, E)` a divisor over `X` whose centre `f(E)`
meets `X'`. Put `Y' = f⁻¹(X')` and `E' = E ∩ Y'`, and suppose that `(Y', f|_{Y'}, E')` is a divisor
over `X'`. Then `a_ℓ(E', X', Θ|_{X'}) = a_ℓ(E, X, Θ)`, the log discrepancy over `X'` being computed
with the canonical divisor `K_X|_{X'}`.

## Main results

* `Flips.ProperDivisorOver.isLogDiscrepancy_restrict_iff`: `b = a_ℓ(E', X', Θ|_{X'})` if and only
  if `b = a_ℓ(E, X, Θ)`.

## Implementation notes

The log discrepancy is the relation `Flips.IsLogDiscrepancy` between a valuation and a real number,
so the equality of the two log discrepancies is stated as: a real number is one exactly when it is
the other. The log discrepancy is a single number over a perfect field (`Flips.IsDiscrepancy.eq`);
[BCHM] works over `ℂ`, and here `k` is any perfect field.

[BCHM] fixes the canonical divisor `K_X` of the log pair; here it is an explicit `K` with `K + Θ`
`ℝ`-Cartier, and the effectivity of `Θ` in a log pair plays no role. The open subset is
`U : X.Opens`, with `k`-structure `U.ι ≫ s_X`, the restrictions of divisors are
`Mori.DivisorWithCoeffs.restrictOpen`, and `Y' = f⁻¹(U)` maps to `U` by `f ∣_ U`. The prime divisor
`E' = E ∩ Y'` of `Y'` is described by its closure in `Y`, which is `E`
(`AlgebraicGeometry.OpenWeilRestriction.primeDivisorMap`). The hypothesis that `(Y', f|_{Y'}, E')`
is a divisor over `X'` consists of the normality of `Y'` and the birationality of `f ∣_ U`;
properness is inherited from `f`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.ProperDivisorOver

open MMP.Mori MMP.Flips Helpers_lem_bcv_model_dlt_lc

/-- A discrepancy computed on a model `(Y, f, E)` over `X` is a discrepancy of the restriction
`(f⁻¹ U, f ∣_ U, E')` over `U`, for the restricted canonical divisor and boundary. -/
private theorem isDiscrepancy_restrict_of_with {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) (U : X.Opens)
    [Nonempty U] [CompactSpace U] {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hK : K.IsCanonicalDivisor sX n) (E : ProperDivisorOver k sX)
    (hY : IsNormalVariety k ((E.f ∣_ U) ≫ U.ι ≫ sX)) (hf : IsBirationalMorphism (E.f ∣_ U))
    (hp : IsProper (E.f ∣_ U)) (E' : Mori.PrimeDivisor (E.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (E.f ⁻¹ᵁ U).ι E' = E.E)
    {ω : RationalPluriForms sX n 1} (hωK : divisorOfForm ω = K) {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} {a : ℝ} (hw : IsDiscrepancyWith sX n Δ ω r L E a) :
    MMP.Flips.IsDiscrepancy (U.ι ≫ sX) n (K.restrictOpen U) (Δ.restrictOpen U)
      (ProperDivisorOver.mk ⟨_, E.f ∣_ U, hY, hf, E'⟩ hp).valuation a := by
  haveI := isDominant_ι_of_nonempty U
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  haveI : Nonempty (E.f ⁻¹ᵁ U) := ⟨E'.genericPoint⟩
  haveI : CompactSpace (E.f ⁻¹ᵁ U) := by
    haveI : IsNoetherian E.Y := {}
    infer_instance
  let Eᵤ : ProperDivisorOver k (U.ι ≫ sX) := ⟨⟨_, E.f ∣_ U, hY, hf, E'⟩, hp⟩
  obtain ⟨-, hn, hω0, hLc, hsum, L', hpb, rfl⟩ := hw
  have hnU : topologicalKrullDim U = n := (topologicalKrullDim_opens_eq hX U).trans hn
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hω0U : pullbackRationalPluriForms sX U.ι ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero U.ι (functionFieldMap_ι_bijective U) hd hω0
  have hωU : divisorOfForm (pullbackRationalPluriForms sX U.ι ω) = K.restrictOpen U :=
    hωK ▸ divisorOfForm_pullback_ι U hn ω
  have hLcU : ∀ j, Divisor.IsCartier ((L j).restrictOpen U) := fun j =>
    isCartier_restrictOpen (hLc j) U
  have hsumU : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX U.ι ω)) +
      Δ.restrictOpen U = ∑ j, r j • Divisor.toRDivisor ((L j).restrictOpen U) := by
    ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at key
    rw [hωU]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_sum_smul_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen]
    rw [← hωK]
    exact key
  haveI : IsDominant (E.f ∣_ U) := hf.isDominant
  haveI := isDominant_ι_of_nonempty (E.f ⁻¹ᵁ U)
  choose Q hQ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant (E.f ∣_ U)
    (hLcU j)
  have hQeq : ∀ j, Q j = (L' j).restrictOpen (E.f ⁻¹ᵁ U) := fun j => by
    obtain ⟨hB, hA⟩ := hpb j
    have h1 := Divisor.IsPullback.comp (hLc j) (isPullback_ι_restrictOpen U (hLc j)) (hQ j)
      (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp ((E.f ∣_ U) ≫ U.ι) (L j))
    have h2 := Divisor.IsPullback.comp (hLc j) hA
      (isPullback_ι_restrictOpen (E.f ⁻¹ᵁ U) (hA.isCartier (hLc j)))
      (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp ((E.f ⁻¹ᵁ U).ι ≫ E.f) (L j))
    exact h1.eq (hLc j)
      (isPullback_of_eq_hom (morphismRestrict_ι E.f U).symm h2)
  have hordU : Eᵤ.toDivisorOver.ordPullback (pullbackRationalPluriForms sX U.ι ω) =
      E.toDivisorOver.ordPullback ω :=
    ordPullback_pullback_ι hX hn E.toDivisorOver U hY hf E' hE' ω
  refine ⟨hK.restrictOpen hX U, ⟨m, r, fun j => (L j).restrictOpen U, hLcU, ?_⟩,
    hasNonemptyCenter_valuation Eᵤ, Eᵤ, pullbackRationalPluriForms sX U.ι ω, m, r,
    fun j => (L j).restrictOpen U, rfl, hωU,
    hX.restrictOpen U, hnU, hω0U, hLcU, hsumU, Q, fun j => ⟨_, hQ j⟩, ?_⟩
  · rw [← hωU]
    exact hsumU
  · rw [hordU]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hQeq j, DivisorWithCoeffs.coeff_restrictOpen, hE']

/-- **Log discrepancies are local.** Let `X` be a normal variety over a perfect field `k`, `K` a
canonical divisor of dimension `n` and `Θ` an `ℝ`-divisor with `K + Θ` `ℝ`-Cartier. Let `U ⊆ X`
be open and `(Y, f, E)` a divisor over `X` whose centre meets `U`, and let `E'` be the prime
divisor `E ∩ f⁻¹(U)` of `f⁻¹(U)`. If `(f⁻¹(U), f ∣_ U, E')` is a divisor over `U`, then `b` is
its log discrepancy with respect to `(U, Θ|_U)`, computed with `K|_U`, if and only if `b` is the
log discrepancy of `E` with respect to `(X, Θ)`. -/
@[mmp "lem_bcv_log_discrepancy_open"]
public theorem isLogDiscrepancy_restrict_iff {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {K : Divisor X} {Θ : RDivisor X} (hK : K.IsCanonicalDivisor sX n)
    (hKΘ : IsCartierCombination (Divisor.toRDivisor K + Θ)) (D : ProperDivisorOver k sX)
    (U : X.Opens) (hU : ((D.center : Set X) ∩ U).Nonempty)
    (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX)) (hf : IsBirationalMorphism (D.f ∣_ U))
    (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) (b : ℝ) :
    haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec.2⟩⟩
    haveI : IsNoetherian X := {}
    haveI : CompactSpace U :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    haveI := D.isProper
    IsLogDiscrepancy (U.ι ≫ sX) n (K.restrictOpen U) (Θ.restrictOpen U)
        (ProperDivisorOver.mk ⟨_, D.f ∣_ U, hY, hf, E'⟩ inferInstance).valuation b ↔
      IsLogDiscrepancy sX n K Θ D.valuation b := by
  haveI hNe : Nonempty U := ⟨⟨hU.choose, hU.choose_spec.2⟩⟩
  haveI : IsNoetherian X := {}
  haveI hCU : CompactSpace U :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI hP := D.isProper
  have := D.isIntegral
  have := D.isLocallyNoetherian
  have := D.isNormal
  have := D.isDominant
  have : CompactSpace D.Y := QuasiCompact.compactSpace_of_compactSpace D.f
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' fun Γ => by
    rw [coeff_divisorOfForm, hω]
  have hKΘ' := hKΘ
  obtain ⟨m, r, L, hLc, hsum⟩ := hKΘ
  have hsum' : Divisor.toRDivisor (divisorOfForm ω) + Θ = ∑ j, r j • Divisor.toRDivisor (L j) :=
    hsum
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant D.f (hLc j)
  have hw : IsDiscrepancyWith sX n Θ ω r L D
      ((D.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * ((L' j).coeff D.E : ℝ)) :=
    ⟨hX, hK.topologicalKrullDim_eq, hω0, hLc, hsum', L', fun j => ⟨_, hL' j⟩, rfl⟩
  have hX0 : MMP.Flips.IsDiscrepancy sX n (divisorOfForm ω) Θ D.valuation _ :=
    ⟨hK, hKΘ', hasNonemptyCenter_valuation D, D, ω, m, r, L, rfl, rfl, hw⟩
  have hU0 := isDiscrepancy_restrict_of_with hX U hK D hY hf inferInstance E' hE' rfl hw
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨_, hX0, hb.trans (by rw [MMP.Flips.IsDiscrepancy.eq ha hU0])⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, MMP.Flips.IsDiscrepancy.eq hX0 ha ▸ hU0, hb⟩

end MMP.Flips.ProperDivisorOver
