module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyCrepantPullback
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreTransport

/-!
# Discrepancies agree on a common open isomorphism

Let `φ : X ⤏ Y` be a birational map of normal varieties over a perfect field `k`, identify the
function fields through `φ`, and let `O ⊆ X`, `O' ⊆ Y` be open subsets such that `φ` is defined on
`O` and restricts to an isomorphism `ι : O ≅ O'` over `k`. Let `Δ` and `Γ` be `ℝ`-divisors on `X`
and `Y`, and `K_X`, `K_Y` canonical divisors, with `K_X + Δ` and `K_Y + Γ` `ℝ`-Cartier,
`ι_*(K_X|_O) = K_Y|_{O'}` and `ι_*(Δ|_O) = Γ|_{O'}`. If `ν` is a divisor of `k(X)` with nonempty
centre on `X` and on `Y`, and the generic point of `Center_X(ν)` lies in `O`, then
`a(ν, X, Δ) = a(ν, Y, Γ)`.

Indeed the generic point of `Center_X(ν)` is carried by `ι` to that of `Center_Y(ν)`; both
discrepancies are computed at these points, hence on `O` and on `O'`, where `ι` identifies all the
data.

## Main results

* `Flips.ProperDivisorOver.isDiscrepancy_iff_of_restrict_eq_iso`: `a` is the discrepancy
  `a(ν, X, Δ)` if and only if it is the discrepancy `a(ν, Y, Γ)`.

## Implementation notes

The discrepancy is the predicate `Flips.IsDiscrepancy` on its value, so the equality of the two
discrepancies is stated as: a real number is one exactly when it is the other.

As in `Flips.ProperDivisorOver.isGenericPoint_center_of_restrict_eq_iso`, the identification of
function fields is a ring map `θ : k(Y) → k(X)` with `Spec θ` followed by the generic point of `Y`
equal to the restriction of `φ` to the generic point of `X`; that `φ` is defined on `O` and
restricts to `ι` is the existence of a representative of `φ` whose domain contains `O` and whose
restriction to `O` is `ι` followed by the inclusion of `O'`. The divisor `ν` is given by divisors
`D` over `X` and `E` over `Y` with `ord_D = ν` and `ord_E = ν ∘ θ`. The map `φ` of varieties is a
map over `k`; only its restriction `ι` being over `k` is used.

[BCHM] fixes one nonzero rational top form `ω` and takes `K_X = div_X(ω)`, `K_Y = div_Y(ω)`. This
implies `ι_*(K_X|_O) = K_Y|_{O'}`, which is all the argument uses (two forms with the same divisor
on the normal `O'` differ by a unit, whose order along `ν` is `0`), so the statement assumes this
weaker condition. The push-forward along `ι` of the restriction to `O` is expressed through
coefficients: the coefficient of a prime divisor `P` of `O` in `K_X|_O` (the coefficient of `K_X`
at the closure of `P` in `X`) equals the coefficient of `K_Y` at the closure of `ι(P)` in `Y`;
likewise for `Δ` and `Γ`.

The discrepancy is a single number over a perfect field; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.ProperDivisorOver

open MMP.Mori

section Restriction

open Helpers_lem_bcv_model_dlt_lc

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
private theorem valuation_eq_comap_restrict {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (D : DivisorOver k sX) (U : X.Opens) [Nonempty U]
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
  have := isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap']
  rfl

section Local

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A discrepancy computed on a model `(Y, f, E)` over `X` is a discrepancy of the restriction
`(f⁻¹ U, f ∣_ U, E')` over `U`, for the restricted canonical divisor and boundary. -/
private theorem isDiscrepancy_restrict_of_with' (hX : IsNormalVariety k sX) (U : X.Opens)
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

/-- Every presentation of `div(ω) + B` by Cartier divisors computes a discrepancy on every
proper model. -/
private theorem exists_isDiscrepancyWith' (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {B : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω0 : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + B = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX) : ∃ a, IsDiscrepancyWith sX n B ω r L E a := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : CompactSpace E.Y := by
    have := E.isNormalVariety.1
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨(E.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * ((L' j).coeff E.E : ℝ), hX, hn, hω0,
    hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- **Restriction of a discrepancy to an open set.** If `a` is the discrepancy of `D` over
`(X, Δ)` and `f(η_E)` lies in `U`, then `a` is the discrepancy over `(U, Δ|_U)` of a divisor
`E'` over `U` with the same valuation, through `k(X) ≅ k(U)`. -/
private theorem exists_restrict_of_isDiscrepancy (hX : IsNormalVariety k sX) (U : X.Opens)
    [Nonempty U] [CompactSpace U] {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hK : K.IsCanonicalDivisor sX n) (D : ProperDivisorOver k sX)
    (hDU : D.f D.E.genericPoint ∈ U) {a : ℝ} (ha : IsDiscrepancy sX n K Δ D.valuation a) :
    ∃ E' : ProperDivisorOver k (U.ι ≫ sX),
      D.valuation = E'.valuation.comap (functionFieldMap U.ι) ∧
      IsDiscrepancy (U.ι ≫ sX) n (K.restrictOpen U) (Δ.restrictOpen U) E'.valuation a := by
  haveI := isDominant_ι_of_nonempty U
  obtain ⟨-, -, -, E0, ω, m, r, L, hE0, hωK, hw0⟩ := ha
  obtain ⟨-, hn, hω0, hLc, hsum, -⟩ := id hw0
  obtain ⟨c, hc⟩ := exists_isDiscrepancyWith' hX hn hω0 hLc hsum D
  obtain rfl : a = c := hw0.eq hc hE0
  have := D.isIntegral
  have := D.isLocallyNoetherian
  have := D.isNormal
  have := D.isDominant
  have := D.isProper
  have : CompactSpace D.Y := QuasiCompact.compactSpace_of_compactSpace D.f
  haveI : Nonempty (D.f ⁻¹ᵁ U) := ⟨⟨D.E.genericPoint, hDU⟩⟩
  have hYnv : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact D.isNormalVariety.restrictOpen _
  have hf := MMP.Mori.isBirationalMorphism_morphismRestrict D.isBirationalMorphism U
  obtain ⟨E', hE'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (D.f ⁻¹ᵁ U).ι D.E).2
    (by rwa [Scheme.Opens.range_ι])
  have hp : IsProper (D.f ∣_ U) := inferInstance
  exact ⟨⟨⟨_, D.f ∣_ U, hYnv, hf, E'⟩, hp⟩,
    valuation_eq_comap_restrict D.toDivisorOver U hYnv hf E' hE',
    isDiscrepancy_restrict_of_with' hX U hK D hYnv hf hp E' hE' hωK hc⟩

/-- A divisor over `X` has a discrepancy, for a canonical divisor `K` with `K + Δ` `ℝ`-Cartier. -/
private theorem exists_isDiscrepancy' (hX : IsNormalVariety k sX) {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} (hK : K.IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ)) (D : ProperDivisorOver k sX) :
    ∃ a, IsDiscrepancy sX n K Δ D.valuation a := by
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' fun Γ => by
    rw [coeff_divisorOfForm, hω]
  obtain ⟨m, r, L, hLc, hsum⟩ := hKΔ
  obtain ⟨a, ha⟩ := exists_isDiscrepancyWith' hX hK.topologicalKrullDim_eq hω0 hLc hsum D
  exact ⟨a, hK, ⟨m, r, L, hLc, hsum⟩, hasNonemptyCenter_valuation D, D, ω, m, r, L, rfl, rfl, ha⟩

end Local

section Transport

variable {k : Type u} [Field k] [PerfectField k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sY : Y ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

/-- Transport of a discrepancy along an isomorphism `ι : O ≅ O'` of open subsets, compatible with
the identification of the canonical divisors and boundaries. -/
private theorem transport_isDiscrepancy (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {O : X.Opens} {O' : Y.Opens} [Nonempty O] [Nonempty O'] [CompactSpace O] [CompactSpace O']
    (ι : O.toScheme ≅ O'.toScheme) (hιk : ι.hom ≫ O'.ι ≫ sY = O.ι ≫ sX)
    {n : ℕ} {KX : Divisor X} {KY : Divisor Y} {Δ : RDivisor X} {Γ : RDivisor Y}
    (hKX : KX.IsCanonicalDivisor sX n) (hKY : KY.IsCanonicalDivisor sY n)
    (hKΓ : IsCartierCombination (Divisor.toRDivisor KY + Γ))
    (hK : ∀ P : Mori.PrimeDivisor O.toScheme,
      KY.coeff (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) =
        KX.coeff (OpenWeilRestriction.primeDivisorMap O.ι P))
    (hΔ : ∀ P : Mori.PrimeDivisor O.toScheme,
      Γ.coeff (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) =
        Δ.coeff (OpenWeilRestriction.primeDivisorMap O.ι P))
    (E : ProperDivisorOver k (O.ι ≫ sX)) (a : ℝ)
    (h : IsDiscrepancy (O.ι ≫ sX) n (KX.restrictOpen O) (Δ.restrictOpen O) E.valuation a) :
    haveI : IsDominant ι.hom := inferInstance
    IsDiscrepancy (O'.ι ≫ sY) n (KY.restrictOpen O') (Γ.restrictOpen O')
      (E.valuation.comap (functionFieldMap ι.hom)) a := by
  haveI := isDominant_ι_of_nonempty O
  haveI := isDominant_ι_of_nonempty O'
  haveI : IsDominant ι.hom := inferInstance
  obtain ⟨ωY, hωY0, hωY⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hY hKY
  obtain rfl : divisorOfForm ωY = KY := DivisorWithCoeffs.ext' fun Q => by
    rw [coeff_divisorOfForm, hωY]
  have hnY := hKY.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sY) hnY
  obtain ⟨m, r, L, hLc, hsum₀⟩ := hKΓ
  have hsum : Divisor.toRDivisor (divisorOfForm ωY) + Γ = ∑ j, r j • Divisor.toRDivisor (L j) :=
    hsum₀
  have hω'0 : pullbackRationalPluriForms sY O'.ι ωY ≠ 0 :=
    pullbackRationalPluriForms_ne_zero O'.ι (functionFieldMap_ι_bijective O') hd hωY0
  have hω'K : divisorOfForm (pullbackRationalPluriForms sY O'.ι ωY) =
      (divisorOfForm ωY).restrictOpen O' := divisorOfForm_pullback_ι O' hnY ωY
  have hLcO' : ∀ j, Divisor.IsCartier ((L j).restrictOpen O') := fun j =>
    isCartier_restrictOpen (hLc j) O'
  have hsumO' : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sY O'.ι ωY)) +
      Γ.restrictOpen O' = ∑ j, r j • Divisor.toRDivisor ((L j).restrictOpen O') := by
    ext P
    have key := congrArg (fun D : RDivisor Y =>
      D.coeff (OpenWeilRestriction.primeDivisorMap O'.ι P)) hsum
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at key
    rw [hω'K]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_sum_smul_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen]
    exact key
  have hbij_ι : Function.Bijective (functionFieldMap ι.hom) :=
    (isBirationalMorphism_of_isIso ι.hom).functionFieldMap_bijective
  have hbij_g : Function.Bijective (functionFieldMap (ι.hom ≫ O'.ι)) :=
    functionFieldMap_bijective_of_isOpenImmersion (ι.hom ≫ O'.ι) ⊤
      ⟨(Classical.arbitrary O), trivial⟩
  have hcoeffK : ∀ P : Mori.PrimeDivisor O.toScheme,
      (divisorOfForm (pullbackRationalPluriForms (O'.ι ≫ sY) ι.hom
        (pullbackRationalPluriForms sY O'.ι ωY))).coeff P =
        (divisorOfForm ωY).coeff (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) := by
    intro P
    rw [coeff_divisorOfForm, coeff_divisorOfForm,
      pullbackRationalPluriForms_comp O'.ι ι.hom (functionFieldMap_ι_bijective O') hbij_ι hd ωY]
    exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso (ι.hom ≫ O'.ι) hbij_g hd P _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm ωY
  have hKO : divisorOfForm (pullbackRationalPluriForms (O'.ι ≫ sY) ι.hom
      (pullbackRationalPluriForms sY O'.ι ωY)) = KX.restrictOpen O :=
    DivisorWithCoeffs.ext' fun P => by
      rw [hcoeffK, DivisorWithCoeffs.coeff_restrictOpen, hK P]
  choose Q hQ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant ι.hom (hLcO' j)
  have hQcoeff : ∀ j (P : Mori.PrimeDivisor O.toScheme), (Q j).coeff P =
      (L j).coeff (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) := fun j P => by
    have h1 := Divisor.IsPullback.comp (hLc j) (isPullback_ι_restrictOpen O' (hLc j)) (hQ j)
      (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp (ι.hom ≫ O'.ι) (L j))
    exact MMP.Positivity.coeff_eq_of_isPullback P _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm (hLc j) h1
  have hsumO : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (O'.ι ≫ sY) ι.hom
      (pullbackRationalPluriForms sY O'.ι ωY))) + Δ.restrictOpen O =
        ∑ j, r j • Divisor.toRDivisor (Q j) := by
    ext P
    have key := congrArg (fun D : RDivisor Y =>
      D.coeff (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P)) hsum
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at key
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_sum_smul_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen, hcoeffK, hQcoeff]
    rw [← hΔ P]
    exact key
  have hDY : IsRCartierPullback ι.hom
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sY O'.ι ωY)) +
        Γ.restrictOpen O')
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (O'.ι ≫ sY) ι.hom
        (pullbackRationalPluriForms sY O'.ι ωY))) + Δ.restrictOpen O) :=
    ⟨m, r, fun j => (L j).restrictOpen O', Q, hLcO', hsumO', fun j => ⟨_, hQ j⟩, hsumO⟩
  have hKYO : (divisorOfForm (pullbackRationalPluriForms (O'.ι ≫ sY) ι.hom
      (pullbackRationalPluriForms sY O'.ι ωY))).IsCanonicalDivisor (O.ι ≫ sX) n := by
    rw [hKO]
    exact hKX.restrictOpen hX O
  rw [← hKO] at h
  rw [← hω'K]
  exact (isDiscrepancy_comap_functionFieldMap_iff_of_comp_eq (hY.restrictOpen O') hω'0
    (hω'K ▸ hKY.restrictOpen hY O') ⟨m, r, fun j => (L j).restrictOpen O', hLcO', hsumO'⟩
    ι.hom hιk (hX.restrictOpen O) (isBirationalMorphism_of_isIso ι.hom) hDY hKYO E a).mpr h

end Transport

/-- If a rational map `φ : X ⤏ Y` with function-field map `θ` is represented on an open `O` by an
isomorphism `ι : O ≅ O'` onto an open of `Y`, the function-field maps of `ι` and the inclusions
are compatible with `θ`. -/
public theorem functionFieldMap_comp_eq_of_restrict_eq_iso {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] {φ : X.RationalMap Y} (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {O : X.Opens} {O' : Y.Opens} [Nonempty O] [Nonempty O'] [IsDominant O.ι] [IsDominant O'.ι]
    (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    (hηO : genericPoint X ∈ O) (s : Y.functionField) :
    functionFieldMap ι.hom (functionFieldMap O'.ι s) = functionFieldMap O.ι (θ s) := by
  obtain ⟨g, hg, hO, hgO⟩ := hι
  haveI : IsDominant (ι.hom ≫ O'.ι) := inferInstance
  have hηg : genericPoint X ∈ g.domain := hO hηO
  have hθf : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      O.fromSpecStalkOfMem (genericPoint X) hηO ≫ (ι.hom ≫ O'.ι) := by
    rw [hθ, ← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
    have h1 : O.fromSpecStalkOfMem (genericPoint X) hηO ≫ X.homOfLE hO =
        g.domain.fromSpecStalkOfMem (genericPoint X) hηg := by
      rw [← cancel_mono g.domain.ι]
      simp
    rw [← hgO, ← Category.assoc, h1]
    rfl
  have hbW := functionFieldMap_ι_comp_eq θ O hηO (ι.hom ≫ O'.ι) hθf
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply ι.hom O'.ι s]
  exact (congrArg (fun φ => φ s) hbW).symm

end Restriction

/-- **Discrepancies agree on a common open isomorphism.** Let `φ : X ⤏ Y` be a rational map of
normal varieties over a perfect field `k`, with `θ : k(Y) → k(X)` the induced map of function
fields, and suppose a representative of `φ` is defined on an open `O ⊆ X` and restricts there to
an isomorphism `ι : O ≅ O'` over `k` onto an open `O' ⊆ Y`. Let `K_X`, `K_Y` be canonical
divisors and `Δ`, `Γ` `ℝ`-divisors with `K_X + Δ`, `K_Y + Γ` `ℝ`-Cartier, `ι_*(K_X|_O) = K_Y|_{O'}`
and `ι_*(Δ|_O) = Γ|_{O'}`. Let `D` over `X` and `E` over `Y` realize the same divisor
`ν = ord_D` of the function field, `ord_E = ν ∘ θ`, and suppose the generic point of `Center_X(ν)`
lies in `O`. Then `a` is the discrepancy `a(ν, X, Δ)` if and only if it is `a(ν, Y, Γ)`. -/
@[mmp "lem_bcv_scaling_discrepancy_local"]
public theorem isDiscrepancy_iff_of_restrict_eq_iso {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {φ : X.RationalMap Y} (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {O : X.Opens} {O' : Y.Opens} (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    (hιk : ι.hom ≫ O'.ι ≫ sY = O.ι ≫ sX)
    {n : ℕ} {KX : Divisor X} {KY : Divisor Y} {Δ : RDivisor X} {Γ : RDivisor Y}
    (hKX : KX.IsCanonicalDivisor sX n) (hKY : KY.IsCanonicalDivisor sY n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor KX + Δ))
    (hKΓ : IsCartierCombination (Divisor.toRDivisor KY + Γ))
    (hK : ∀ P : Mori.PrimeDivisor O.toScheme,
      KY.coeff (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) =
        KX.coeff (OpenWeilRestriction.primeDivisorMap O.ι P))
    (hΔ : ∀ P : Mori.PrimeDivisor O.toScheme,
      Γ.coeff (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) =
        Δ.coeff (OpenWeilRestriction.primeDivisorMap O.ι P))
    (D : ProperDivisorOver k sX) (E : ProperDivisorOver k sY)
    (hDE : E.valuation = D.valuation.comap θ)
    {x : X} (hx : IsGenericPoint x (D.center : Set X)) (hxO : x ∈ O) (a : ℝ) :
    IsDiscrepancy sX n KX Δ D.valuation a ↔ IsDiscrepancy sY n KY Γ E.valuation a := by
  haveI : Nonempty O := ⟨⟨x, hxO⟩⟩
  haveI : Nonempty O' := ⟨ι.hom ⟨x, hxO⟩⟩
  haveI : IsNoetherian X := {}
  haveI : IsNoetherian Y := {}
  haveI : CompactSpace O :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace O' :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : IsDominant O.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty O
  haveI : IsDominant O'.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty O'
  haveI : IsSeparated sY := hY.1.toIsSeparated
  have hD : (D.center : Set X) = closure {D.f D.E.genericPoint} := by
    rw [center_eq_toDivisorOver_center]
    exact D.toDivisorOver.center_eq_closure_genericPoint
  have hE : (E.center : Set Y) = closure {E.f E.E.genericPoint} := by
    rw [center_eq_toDivisorOver_center]
    exact E.toDivisorOver.center_eq_closure_genericPoint
  have hxD : x = D.f D.E.genericPoint := hx.eq (by rw [hD]; exact isGenericPoint_closure)
  have hy : O'.ι (ι.hom ⟨x, hxO⟩) = E.f E.E.genericPoint :=
    (isGenericPoint_center_of_restrict_eq_iso θ hθ ι hι D E hDE hx hxO).eq
      (by rw [hE]; exact isGenericPoint_closure)
  have hDO : D.f D.E.genericPoint ∈ O := hxD ▸ hxO
  have hEO' : E.f E.E.genericPoint ∈ O' := by
    rw [← hy]
    exact (ι.hom ⟨x, hxO⟩).2
  have hcomm := functionFieldMap_comp_eq_of_restrict_eq_iso θ hθ ι hι
    ((genericPoint_specializes x).mem_open O.2 hxO)
  have core : ∀ a b : ℝ, IsDiscrepancy sX n KX Δ D.valuation a →
      IsDiscrepancy sY n KY Γ E.valuation b → a = b := by
    intro a b ha hb
    obtain ⟨EO, hvO, haO⟩ := exists_restrict_of_isDiscrepancy hX O hKX D hDO ha
    obtain ⟨EO', hvO', hbO'⟩ := exists_restrict_of_isDiscrepancy hY O' hKY E hEO' hb
    have hT := transport_isDiscrepancy hX hY ι hιk hKX hKY hKΓ hK hΔ EO a haO
    have hval : EO.valuation.comap (functionFieldMap ι.hom) = EO'.valuation := by
      refine Valuation.ext fun t => ?_
      obtain ⟨s, rfl⟩ := (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective O').2 t
      have h1 : EO'.valuation (functionFieldMap O'.ι s) = E.valuation s := by
        rw [hvO']
        rfl
      rw [h1, hDE, Valuation.comap_apply, Valuation.comap_apply, hvO, Valuation.comap_apply,
        hcomm]
    rw [hval] at hT
    exact IsDiscrepancy.eq hT hbO'
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · obtain ⟨b, hb⟩ := exists_isDiscrepancy' hY hKY hKΓ E
    obtain rfl := core a b ha hb
    exact hb
  · obtain ⟨a', ha'⟩ := exists_isDiscrepancy' hX hKX hKΔ D
    obtain rfl := core a' a ha' hb
    exact ha'

end MMP.Flips.ProperDivisorOver
