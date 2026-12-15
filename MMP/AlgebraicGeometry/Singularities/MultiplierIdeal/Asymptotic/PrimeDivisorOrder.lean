module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.Defs
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.AsymptoticOrder
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.SmoothProperDivisorOver
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.IdealSheafOrder
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.ValuativeBound
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.GenericPrimeOrder
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderNonneg
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.RegularWeilCartier
public import MMP.AlgebraicGeometry.Divisor.PullbackOrder
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.WellDefined
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Restriction

/-!
# The order of an asymptotic multiplier ideal along a prime divisor

Let `X` be a smooth variety over a field `k` of characteristic zero, `L` an `ℝ`-divisor on `X`
with `𝔈(L) ≠ ∅`, and `Γ ⊆ X` a prime divisor, regarded as the divisor `(X, id_X, Γ)` over `X`.
Then the order of the asymptotic multiplier ideal along `Γ` is the round-down of the asymptotic
order of `L` along `Γ`:
`ord_Γ(𝒥(‖L‖)) = ⌊ord_Γ ‖L‖⌋`.

## Main results

* `Flips.SmoothProperDivisorOver.ordIdealSheaf_eq_floor_asymptoticOrder_of_isIso`:
  `ord_E(𝒥(‖L‖)) = ⌊ord_E ‖L‖⌋` for a divisor `E = (Y, φ, E)` over `X` whose model map `φ` is an
  isomorphism.

## Implementation notes

* A prime divisor `Γ` of `X` regarded as `(X, id_X, Γ)` is a divisor over `X` whose model map is an
  isomorphism; conversely a divisor `(Y, φ, E)` over `X` with `φ` an isomorphism is
  `(X, id_X, φ(E))` up to the isomorphism `φ`, with the same order function. The result is stated
  for every `E : Flips.SmoothProperDivisorOver k sX` with `IsIso E.f`.
* `𝒥(‖L‖)` is `Mori.RDivisor.asymptoticMultiplierIdeal sX L`, given by its sections as subsets of
  `K(X)`, while the order `Mori.DivisorOver.ordIdealSheaf` is defined for an ideal sheaf
  `I : X.IdealSheafData`. The ideal sheaf is an argument `I` together with the hypothesis that on
  every non-empty affine open `U` the sections of `𝒥(‖L‖)` over `U` are the images in `K(X)` of the
  elements of `I(U)`; such an `I` exists, and it is unique.
* The asymptotic order `Flips.SmoothProperDivisorOver.asymptoticOrder` takes values in `[0, +∞]`;
  under `𝔈(L) ≠ ∅` it is finite, and its round-down is taken of its real part.
* The proof computes the order of each multiplier ideal `𝒥(X, D)`, `D ∈ 𝔈(L)`, along `E`
  as `⌊ord_E D⌋`. A section of `𝒥(‖L‖)` is locally a finite sum of sections of such
  multiplier ideals, which gives `ord_E 𝒥(‖L‖) ≥ ⌊ord_E ‖L‖⌋`. Conversely `𝒥(X, D) ⊆ 𝒥(‖L‖)`
  for a `D ∈ 𝔈(L)` with `ord_E D < ⌊ord_E ‖L‖⌋ + 1` gives the other inequality. Neither the
  valuative bound for `𝒥(‖L‖)` nor the fact that `𝒥(‖L‖)` is a single multiplier ideal is
  used, so no algebraic closedness of `k` is needed.
* [Lazarsfeld2004] works over `ℂ`; here `k` is any field of characteristic zero, where log
  resolutions, hence multiplier ideals, exist.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapters 9 and 11
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.SmoothProperDivisorOver

open MMP.Intersection (RCartierDivisor IsWeilRDivisorOf IsMultiplierIdeal)

private theorem pbCond_pp {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : MMP.Intersection.PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' MMP.Intersection.cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((MMP.Intersection.isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ MMP.Intersection.cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (MMP.Intersection.isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact MMP.Intersection.notMem_cartierSupport_of_isArtinianRing A (genericPoint X)
    (hdense (Set.mem_univ _))

/-- The order of an `ℝ`-divisor along a divisor over `X` is the coefficient of its pull-back. -/
private theorem ord_eq_coeff_of_isRCartierPullback_pp {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] (E : MMP.Mori.DivisorOver k sX)
    [IsLocallyNoetherian E.Y] [IsNormal E.Y]
    {D : MMP.Mori.RDivisor X} {G : MMP.Mori.RDivisor E.Y}
    (hG : MMP.Flips.IsRCartierPullback E.f D G) :
    E.ord D = G.coeff E.E := by
  classical
  haveI := E.isIntegral
  haveI := E.isDominant
  haveI : CompactSpace E.Y := by
    haveI := E.isNormalVariety.1.toLocallyOfFiniteType
    haveI := E.isNormalVariety.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  have h : ∃ G : MMP.Mori.RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G := ⟨G, hG⟩
  unfold MMP.Mori.DivisorOver.ord
  rw [dif_pos h, MMP.Flips.IsRCartierPullback.eq E.f h.choose_spec hG]

/-- **The order along a divisor over `X` whose model map is an isomorphism** is the coefficient
of the corresponding prime divisor of `X`. -/
private theorem ord_eq_coeff_of_isIso_pp {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (E : SmoothProperDivisorOver k sX) [IsIso E.f]
    {Dc : RCartierDivisor X} {D : MMP.Mori.RDivisor X} (hDc : IsWeilRDivisorOf Dc D)
    (Γ : MMP.Mori.PrimeDivisor X) (hΓ : Γ.genericPoint = E.f E.E.genericPoint) :
    E.ord D = D.coeff Γ := by
  classical
  haveI hEsv : IsSmoothVariety k (E.f ≫ sX) := E.isSmoothVariety
  haveI : IsIntegral E.Y := AlgebraicGeometry.IsVariety.toIsIntegral (E.f ≫ sX)
  haveI : LocallyOfFiniteType (E.f ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian E.Y := LocallyOfFiniteType.isLocallyNoetherian (E.f ≫ sX)
  haveI : IsNormal E.Y := isNormal_of_smooth_over_field (E.f ≫ sX)
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  haveI : IsNoetherian E.Y := ⟨⟩
  haveI : IsDominant E.f := E.isBirationalMorphism.isDominant
  obtain ⟨m, c, A, wA, hrep, hwA, hDeq⟩ := id hDc
  choose B hB using fun i =>
    MMP.Intersection.exists_isPullback (pbCond_pp E.f (A i))
  choose wB hwB using fun i => MMP.Intersection.exists_isWeilDivisorOfCartier (B i)
  obtain ⟨FY, hFY⟩ : ∃ FY : MMP.Mori.RDivisor E.Y,
      FY = ∑ i, c i • MMP.Mori.Divisor.toRDivisor (wB i) := ⟨_, rfl⟩
  have hFYw : IsWeilRDivisorOf (∑ i, B i ⊗ₜ[ℤ] c i) FY := ⟨m, c, B, wB, rfl, hwB, hFY⟩
  have hordFY : E.ord D = FY.coeff E.E := by
    refine ord_eq_coeff_of_isRCartierPullback_pp E.toDivisorOver ?_
    refine ⟨m, c, wA, wB, fun i =>
      (MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 (wA i), hDeq,
      fun i => ?_, hFY⟩
    have hbd := MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp E.f (wA i)
    exact ⟨hbd, MMP.Fourfold.isPullback_of_isWeilDivisorOfCartier E.f (hwA i) (hB i) (hwB i) hbd⟩
  have hFYpb : MMP.Intersection.IsWeilPullback E.f Dc FY :=
    ⟨m, c, A, ∑ i, B i ⊗ₜ[ℤ] c i, ⟨hrep, fun i => pbCond_pp E.f (A i), B, rfl, hB⟩, hFYw⟩
  rw [hordFY]
  exact hFYpb.coeff_eq_of_genericPoint_eq hDc hΓ

private theorem ordIdealSheaf_congr_pp {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} (D D' : MMP.Mori.DivisorOver k sX) (I : X.IdealSheafData)
    (h : D.f D.E.genericPoint = D'.f D'.E.genericPoint)
    (hord : ∀ g, D.orderFunction g = D'.orderFunction g) :
    D.ordIdealSheaf I = D'.ordIdealSheaf I := by
  unfold MMP.Mori.DivisorOver.ordIdealSheaf
  simp_rw [hord]
  rw [h]

open scoped Classical in
private theorem orderFunction_eq_pp {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)}
    (D : MMP.Mori.DivisorOver k sX) (Γ : MMP.Mori.PrimeDivisor X)
    (hΓ : Γ.genericPoint = D.f D.E.genericPoint) [IsIso (D.f.stalkMap D.E.genericPoint)]
    (g : X.functionField) :
    D.orderFunction g = if g = 0 then ⊤ else ((X.ord g Γ.genericPoint : ℤ) : WithTop ℤ) := by
  classical
  haveI := D.isIntegral
  haveI := D.isLocallyNoetherian
  haveI := D.isNormal
  haveI := D.isDominant
  unfold MMP.Mori.DivisorOver.orderFunction
  by_cases hg : g = 0
  · simp [hg]
  · simp only [hg, if_false]
    rw [MMP.Positivity.ord_functionFieldMap_of_isIso D.f D.E Γ hΓ.symm g]

/-- **The order of the multiplier ideal of a divisor along a divisor over `X` whose model map is an
isomorphism.** -/
private theorem ordIdealSheaf_eq_floor_ord_pp {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (E : SmoothProperDivisorOver k sX) [IsIso E.f]
    {Dc : RCartierDivisor X} {D : MMP.Mori.RDivisor X} (hw : IsWeilRDivisorOf Dc D)
    (hD : MMP.Intersection.WeilRDivisor.IsEffective D)
    {J : X.Opens → Set X.functionField} (hJ : IsMultiplierIdeal sX Dc J) {I : X.IdealSheafData}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      J U = X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U))) :
    E.toDivisorOver.ordIdealSheaf I = ((⌊E.ord D⌋ : ℤ) : WithTop ℤ) := by
  classical
  have hcoh : Order.coheight (E.f E.E.genericPoint) = 1 := by
    have h1 := coheight_eq_of_isOpenImmersion (x := E.E.genericPoint) E.f
    change Order.coheight (E.f E.E.genericPoint) = _ at h1
    rw [h1]
    exact E.E.coheight_genericPoint
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : MMP.Mori.PrimeDivisor X, Γ.genericPoint = E.f E.E.genericPoint :=
    ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (E.f E.E.genericPoint) hcoh,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hcoh⟩
  have h1 := MMP.Intersection.IsMultiplierIdeal.ordIdealSheaf_self_eq_floor_coeff hw hD hJ hI Γ
  rw [ord_eq_coeff_of_isIso_pp E hw Γ hΓ]
  refine Eq.trans ?_ h1
  refine ordIdealSheaf_congr_pp _ _ I ?_ fun g => ?_
  · exact hΓ.symm
  · haveI : IsIso (E.f.stalkMap E.E.genericPoint) :=
      IsOpenImmersion.instIsIsoCommRingCatStalkMap E.f _
    rw [orderFunction_eq_pp E.toDivisorOver Γ hΓ g]
    exact (orderFunction_eq_pp _ Γ rfl g).symm

/-- Every multiplier ideal of a member of `𝔈(L)` is contained in `𝒥(‖L‖)`. -/
private theorem subset_asymptoticMultiplierIdeal_pp {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {L D : MMP.Mori.RDivisor X}
    (hD : D ∈ L.rationalLinearSystemOver sX) {Dc : RCartierDivisor X}
    (hw : IsWeilRDivisorOf Dc D) {J : X.Opens → Set X.functionField}
    (hJ : IsMultiplierIdeal sX Dc J) (U : X.Opens) :
    J U ⊆ L.asymptoticMultiplierIdeal sX U := by
  intro g hg
  refine ⟨fun hU => ?_, fun x hx => ⟨U, hx, le_rfl, AddSubmonoid.subset_closure
    ⟨D, hD, Dc, hw, J, hJ, hg⟩⟩⟩
  subst hU
  exact hJ.eq_zero_of_mem_bot hg

/-! ### Orders along a divisor over `X` -/

private theorem ordIdealSheaf_le_orderFunction_pp {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] {sX : X ⟶ Spec (.of k)}
    (D : MMP.Mori.DivisorOver k sX)
    (I : X.IdealSheafData) {s : X.presheaf.stalk (D.f D.E.genericPoint)}
    (hs : s ∈ IdealSheafData.stalk I (D.f D.E.genericPoint)) :
    D.ordIdealSheaf I ≤ D.orderFunction
      (algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField s) := by
  classical
  haveI := D.isIntegral
  haveI := D.isLocallyNoetherian
  haveI := D.isNormal
  haveI := D.isDominant
  unfold MMP.Mori.DivisorOver.ordIdealSheaf
  refine ciInf_le ⟨0, ?_⟩ (⟨s, hs⟩ : IdealSheafData.stalk I (D.f D.E.genericPoint))
  rintro _ ⟨⟨s', hs'⟩, rfl⟩
  show (0 : WithTop ℤ) ≤ D.orderFunction
    (algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField s')
  by_cases h0 : s' = 0
  · simp [MMP.Mori.DivisorOver.orderFunction, h0]
  · have hne : algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField s' ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h0)
    simp only [MMP.Mori.DivisorOver.orderFunction, hne, if_false]
    exact_mod_cast D.E.ord_functionFieldMap_algebraMap_nonneg D.f h0

private theorem le_orderFunction_add_pp {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} (D : MMP.Mori.DivisorOver k sX) {a : WithTop ℤ}
    {x y : X.functionField} (hx : a ≤ D.orderFunction x) (hy : a ≤ D.orderFunction y) :
    a ≤ D.orderFunction (x + y) := by
  classical
  haveI := D.isIntegral
  haveI := D.isLocallyNoetherian
  haveI := D.isNormal
  haveI := D.isDominant
  haveI := D.E.isDiscreteValuationRing_localRing
  by_cases hxy : x + y = 0
  · simp [MMP.Mori.DivisorOver.orderFunction, hxy]
  by_cases hx0 : x = 0
  · subst hx0; simpa using hy
  by_cases hy0 : y = 0
  · subst hy0; simpa using hx
  have hfne : functionFieldMap D.f x + functionFieldMap D.f y ≠ 0 := by
    rw [← map_add, Ne, map_eq_zero_iff _ (functionFieldMap D.f).injective]
    exact hxy
  have hadd := Scheme.ord_add (x := D.E.genericPoint) hfne
  rw [← map_add] at hadd
  simp only [MMP.Mori.DivisorOver.orderFunction, hxy, hx0, hy0, if_false] at hx hy ⊢
  rcases le_total (D.Y.ord (functionFieldMap D.f x) D.E.genericPoint)
    (D.Y.ord (functionFieldMap D.f y) D.E.genericPoint) with h | h
  · rw [min_eq_left h] at hadd
    exact hx.trans (by exact_mod_cast hadd)
  · rw [min_eq_right h] at hadd
    exact hy.trans (by exact_mod_cast hadd)

private theorem orderFunction_mul_unit_pp {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {sX : X ⟶ Spec (.of k)} (D : MMP.Mori.DivisorOver k sX)
    (g : X.functionField) (w : (X.presheaf.stalk (D.f D.E.genericPoint))ˣ) :
    D.orderFunction (g * algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField
      (w : X.presheaf.stalk (D.f D.E.genericPoint))) = D.orderFunction g := by
  classical
  haveI := D.isIntegral
  haveI := D.isLocallyNoetherian
  haveI := D.isNormal
  haveI := D.isDominant
  by_cases hg : g = 0
  · simp [MMP.Mori.DivisorOver.orderFunction, hg]
  have hw0 : algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField
      (w : X.presheaf.stalk (D.f D.E.genericPoint)) ≠ 0 :=
    (w.isUnit.map _).ne_zero
  have hgw : g * algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField
      (w : X.presheaf.stalk (D.f D.E.genericPoint)) ≠ 0 := mul_ne_zero hg hw0
  have hfg : functionFieldMap D.f g ≠ 0 := (map_ne_zero _).2 hg
  have hfw : functionFieldMap D.f (algebraMap (X.presheaf.stalk (D.f D.E.genericPoint))
      X.functionField (w : X.presheaf.stalk (D.f D.E.genericPoint))) ≠ 0 := (map_ne_zero _).2 hw0
  simp only [MMP.Mori.DivisorOver.orderFunction, hg, hgw, if_false]
  rw [map_mul, Scheme.ord_mul hfg hfw, D.E.ord_functionFieldMap_algebraMap_unit D.f w, add_zero]

/-- On a smooth variety every `ℝ`-divisor is the Weil `ℝ`-divisor of an `ℝ`-Cartier divisor. -/
private theorem exists_isWeilRDivisorOf_pp {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] {sX : X ⟶ Spec (.of k)} (hXs : MMP.Mori.IsSmoothScheme sX)
    (E : MMP.Mori.RDivisor X) : ∃ D : RCartierDivisor X, IsWeilRDivisorOf D E := by
  classical
  have hreg := MMP.Resolution.Bridges.isRegular_of_isSmoothScheme sX hXs
  choose A hA using fun P : MMP.Mori.PrimeDivisor X =>
    (MMP.Resolution.Bridges.uniqueFactorization_and_exists_isWeilDivisorOfCartier).2 X hreg
      (Finsupp.single P 1)
  let e := E.support.equivFin
  let P : Fin E.support.card → MMP.Mori.PrimeDivisor X := fun i => (e.symm i).1
  refine ⟨∑ i, A (P i) ⊗ₜ E (P i), E.support.card, fun i => E (P i), fun i => A (P i),
    fun i => Finsupp.single (P i) 1, rfl, fun i => hA _, ?_⟩
  have h1 : ∀ i, E (P i) • MMP.Mori.Divisor.toRDivisor
      (Finsupp.single (P i) 1 : MMP.Mori.Divisor X) =
      Finsupp.single (P i) (E (P i)) := by
    intro i
    ext Q
    simp only [MMP.Mori.DivisorWithCoeffs.coeff_apply] at *
    simp only [MMP.Mori.Divisor.toRDivisor, Finsupp.smul_apply, smul_eq_mul]
    change E (P i) * ((Finsupp.single (P i) (1 : ℤ) Q : ℤ) : ℝ) = Finsupp.single (P i) (E (P i)) Q
    by_cases hQ : P i = Q
    · subst hQ; simp
    · simp [Finsupp.single_apply, hQ]
  simp_rw [h1]
  rw [Equiv.sum_comp e.symm (fun x : E.support => Finsupp.single x.1 (E x.1)),
    Finset.sum_coe_sort E.support (fun x => Finsupp.single x (E x))]
  exact (Finsupp.sum_single E).symm

/-- Every `ℝ`-divisor on a smooth variety has a multiplier ideal. -/
private theorem exists_multiplierIdeal_pp {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] (D : MMP.Mori.RDivisor X) :
    ∃ Dc : RCartierDivisor X, IsWeilRDivisorOf Dc D ∧
      ∃ J : X.Opens → Set X.functionField, IsMultiplierIdeal sX Dc J := by
  haveI : MMP.Mori.IsVariety k sX := inferInstance
  have hXs : MMP.Mori.IsSmoothScheme sX := (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  obtain ⟨Dc, hw⟩ := exists_isWeilRDivisorOf_pp hXs D
  obtain ⟨J, hJ, -⟩ := MMP.Intersection.existsUnique_isMultiplierIdeal sX hXs Dc
  exact ⟨Dc, hw, J, hJ⟩

private theorem ordIdealSheaf_le_of_stalk_pp {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] {sX : X ⟶ Spec (.of k)}
    (D : MMP.Mori.DivisorOver k sX) (I I' : X.IdealSheafData)
    (h : ∀ s ∈ IdealSheafData.stalk I' (D.f D.E.genericPoint),
      s ∈ IdealSheafData.stalk I (D.f D.E.genericPoint)) :
    D.ordIdealSheaf I ≤ D.ordIdealSheaf I' := by
  haveI : Nonempty (IdealSheafData.stalk I' (D.f D.E.genericPoint)) := ⟨⟨0, zero_mem _⟩⟩
  show _ ≤ ⨅ g : IdealSheafData.stalk I' (D.f D.E.genericPoint),
    D.orderFunction (algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField g)
  exact le_ciInf fun ⟨s, hs⟩ => ordIdealSheaf_le_orderFunction_pp D I (h s hs)

private theorem le_orderFunction_of_mem_closure_pp {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] (E : SmoothProperDivisorOver k sX)
    [IsIso E.f] {L : MMP.Mori.RDivisor X} {a : WithTop ℤ}
    (ha : ∀ D ∈ L.rationalLinearSystemOver sX, a ≤ ((⌊E.ord D⌋ : ℤ) : WithTop ℤ))
    (V : X.Opens) (hξV : E.f E.E.genericPoint ∈ V)
    {h : X.functionField}
    (hh : h ∈ AddSubmonoid.closure {h | ∃ D ∈ L.rationalLinearSystemOver sX,
      ∃ Dc : RCartierDivisor X, IsWeilRDivisorOf Dc D ∧
        ∃ J : X.Opens → Set X.functionField, IsMultiplierIdeal sX Dc J ∧ h ∈ J V}) :
    a ≤ E.toDivisorOver.orderFunction h := by
  classical
  refine AddSubmonoid.closure_induction
    (motive := fun h _ => a ≤ E.toDivisorOver.orderFunction h) ?_ ?_ ?_ hh
  · rintro h ⟨D, hD, Dc, hw, J, hJ, hhJ⟩
    obtain ⟨I_D, hI_D⟩ := hJ.exists_idealSheafData hw hD.1
    obtain ⟨V', hV', hξV', hV'le⟩ :=
      exists_isAffineOpen_mem_and_subset (x := E.f E.E.genericPoint) (U := V) hξV
    haveI : Nonempty V' := ⟨⟨_, hξV'⟩⟩
    have hne : V' ≠ ⊥ := fun h => by
      rw [h] at hξV'
      exact hξV'
    have hmem : h ∈ J V' := hJ.subset_of_le_of_ne_bot hV'le hne hhJ
    rw [hI_D ⟨V', hV'⟩] at hmem
    obtain ⟨f', hf', rfl⟩ := hmem
    have hs' : (X.presheaf.germ V' (E.f E.E.genericPoint) hξV').hom f' ∈
        IdealSheafData.stalk I_D (E.f E.E.genericPoint) := by
      rw [IdealSheafData.stalk_eq_map_germ I_D (E.f E.E.genericPoint) ⟨V', hV'⟩ hξV']
      exact Ideal.mem_map_of_mem _ hf'
    have h1 := ordIdealSheaf_le_orderFunction_pp E.toDivisorOver I_D hs'
    rw [Scheme.algebraMap_germ_eq_germToFunctionField X hξV' f'] at h1
    calc a ≤ ((⌊E.ord D⌋ : ℤ) : WithTop ℤ) := ha D hD
      _ = E.toDivisorOver.ordIdealSheaf I_D :=
          (ordIdealSheaf_eq_floor_ord_pp E hw (fun P => hD.1 P) hJ hI_D).symm
      _ ≤ _ := h1
  · simp [MMP.Mori.DivisorOver.orderFunction]
  · intro x y _ _ hx hy
    exact le_orderFunction_add_pp E.toDivisorOver hx hy

private theorem le_ordIdealSheaf_pp {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (E : SmoothProperDivisorOver k sX) [IsIso E.f]
    {L : MMP.Mori.RDivisor X} {I : X.IdealSheafData} {a : WithTop ℤ}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      L.asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)))
    (ha : ∀ D ∈ L.rationalLinearSystemOver sX, a ≤ ((⌊E.ord D⌋ : ℤ) : WithTop ℤ)) :
    a ≤ E.toDivisorOver.ordIdealSheaf I := by
  classical
  unfold MMP.Mori.DivisorOver.ordIdealSheaf
  haveI : Nonempty (IdealSheafData.stalk I
      (E.toDivisorOver.f E.toDivisorOver.E.genericPoint)) := ⟨⟨0, zero_mem _⟩⟩
  refine le_ciInf fun ⟨s, hs⟩ => ?_
  show _ ≤ E.toDivisorOver.orderFunction
    (algebraMap (X.presheaf.stalk (E.f E.E.genericPoint)) X.functionField s)
  obtain ⟨U₁, hU₁, hξU₁, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := E.f E.E.genericPoint) (U := ⊤) trivial
  obtain ⟨f, u, hf, hu, hsu⟩ :=
    IdealSheafData.exists_mul_germ_eq_of_mem_stalk I ⟨U₁, hU₁⟩ hξU₁ hs
  haveI : Nonempty U₁ := ⟨⟨_, hξU₁⟩⟩
  have hJf : X.germToFunctionField U₁ f ∈ L.asymptoticMultiplierIdeal sX U₁ := by
    rw [hI ⟨U₁, hU₁⟩]
    exact ⟨f, hf, rfl⟩
  obtain ⟨-, hloc⟩ := hJf
  obtain ⟨V, hξV, hVU, hmem⟩ := hloc _ hξU₁
  have h1 := le_orderFunction_of_mem_closure_pp E ha V hξV hmem
  have hgf : X.germToFunctionField U₁ f =
      algebraMap (X.presheaf.stalk (E.f E.E.genericPoint)) X.functionField s *
        algebraMap (X.presheaf.stalk (E.f E.E.genericPoint)) X.functionField
          ((X.presheaf.germ U₁ (E.f E.E.genericPoint) hξU₁).hom u) := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hξU₁ f, ← hsu, map_mul]
  have h2 := orderFunction_mul_unit_pp E.toDivisorOver
    (algebraMap (X.presheaf.stalk (E.f E.E.genericPoint)) X.functionField s) hu.unit
  rw [IsUnit.unit_spec] at h2
  rwa [hgf, h2] at h1

private theorem stalk_subset_of_multiplierIdeal_pp {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] (E : SmoothProperDivisorOver k sX)
    {L D : MMP.Mori.RDivisor X} (hD : D ∈ L.rationalLinearSystemOver sX) {Dc : RCartierDivisor X}
    (hw : IsWeilRDivisorOf Dc D) {J : X.Opens → Set X.functionField}
    (hJ : IsMultiplierIdeal sX Dc J) {I I_D : X.IdealSheafData}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      L.asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)))
    (hI_D : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      J U = X.germToFunctionField (U : X.Opens) '' (I_D.ideal U : Set Γ(X, U))) :
    ∀ s ∈ IdealSheafData.stalk I_D (E.toDivisorOver.f E.toDivisorOver.E.genericPoint),
      s ∈ IdealSheafData.stalk I (E.toDivisorOver.f E.toDivisorOver.E.genericPoint) := by
  classical
  intro s hs
  obtain ⟨U₁, hU₁, hξU₁, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := E.f E.E.genericPoint) (U := ⊤) trivial
  obtain ⟨f, u, hf, hu, hsu⟩ :=
    IdealSheafData.exists_mul_germ_eq_of_mem_stalk I_D ⟨U₁, hU₁⟩ hξU₁ hs
  haveI : Nonempty U₁ := ⟨⟨_, hξU₁⟩⟩
  have hJf : X.germToFunctionField U₁ f ∈ J U₁ := by
    rw [hI_D ⟨U₁, hU₁⟩]
    exact ⟨f, hf, rfl⟩
  have hJf' := subset_asymptoticMultiplierIdeal_pp hD hw hJ U₁ hJf
  rw [hI ⟨U₁, hU₁⟩] at hJf'
  obtain ⟨f', hf', hff'⟩ := hJf'
  have hf'f : f' = f := X.germToFunctionField_injective U₁ hff'
  subst hf'f
  rw [IdealSheafData.stalk_eq_map_germ I (E.f E.E.genericPoint) ⟨U₁, hU₁⟩ hξU₁]
  have h1 : (X.presheaf.germ U₁ (E.f E.E.genericPoint) hξU₁).hom f' ∈
      Ideal.map (X.presheaf.germ U₁ (E.f E.E.genericPoint) hξU₁).hom (I.ideal ⟨U₁, hU₁⟩) :=
    Ideal.mem_map_of_mem _ hf'
  rw [← hsu] at h1
  exact (Ideal.mul_unit_mem_iff_mem _ hu).mp h1

private theorem ordIdealSheaf_le_floor_ord_pp {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] (E : SmoothProperDivisorOver k sX)
    [IsIso E.f] {L D : MMP.Mori.RDivisor X} {I : X.IdealSheafData}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      L.asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)))
    (hD : D ∈ L.rationalLinearSystemOver sX) :
    E.toDivisorOver.ordIdealSheaf I ≤ ((⌊E.ord D⌋ : ℤ) : WithTop ℤ) := by
  obtain ⟨Dc, hw, J, hJ⟩ := exists_multiplierIdeal_pp (sX := sX) D
  obtain ⟨I_D, hI_D⟩ := hJ.exists_idealSheafData hw hD.1
  exact (ordIdealSheaf_le_of_stalk_pp E.toDivisorOver I I_D
    (stalk_subset_of_multiplierIdeal_pp E hD hw hJ hI hI_D)).trans
    (ordIdealSheaf_eq_floor_ord_pp E hw (fun P => hD.1 P) hJ hI_D).le

/-- **Order of the asymptotic multiplier ideal along a prime divisor** (Lazarsfeld, Chapter 11).
Let `X` be a smooth variety over a field `k` of characteristic zero, `L` an `ℝ`-divisor on `X`
with `𝔈(L) ≠ ∅`, and `E = (Y, φ, E)` a divisor over `X` with `φ` an isomorphism, i.e. a prime
divisor of `X`. If the ideal sheaf `I` has the sections of `𝒥(‖L‖)` on every non-empty affine
open, then `ord_E(𝒥(‖L‖)) = ⌊ord_E ‖L‖⌋`. -/
@[mmp "lem_ami_asymptotic_prime_order"]
public theorem ordIdealSheaf_eq_floor_asymptoticOrder_of_isIso {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX]
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (E : SmoothProperDivisorOver k sX) [IsIso E.f] {L : MMP.Mori.RDivisor X}
    (hL : (L.rationalLinearSystemOver sX).Nonempty) {I : X.IdealSheafData}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      L.asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U))) :
    E.toDivisorOver.ordIdealSheaf I = ((⌊(E.asymptoticOrder L).toReal⌋ : ℤ) : WithTop ℤ) := by
  classical
  obtain ⟨D₀, hD₀⟩ := hL
  have hfin : E.asymptoticOrder L ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le D₀ hD₀)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (E.asymptoticOrder L).toReal := ⟨_, rfl⟩
  rw [← hσ]
  have hσ0 : 0 ≤ σ := hσ ▸ ENNReal.toReal_nonneg
  have hσle : ∀ D ∈ L.rationalLinearSystemOver sX, σ ≤ E.ord D := by
    intro D hD
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (iInf₂_le D hD : E.asymptoticOrder L ≤ ENNReal.ofReal (E.ord D))
    rw [ENNReal.toReal_ofReal (MMP.Mori.DivisorOver.ord_nonneg E.toDivisorOver hD.1)] at h1
    exact hσ ▸ h1
  refine le_antisymm ?_ (le_ordIdealSheaf_pp E hI fun D hD =>
    WithTop.coe_le_coe.mpr (Int.floor_le_floor (hσle D hD)))
  have hpos : (0 : ℝ) < (⌊σ⌋ : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ (⌊σ⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hσ0
    linarith
  have hlt : E.asymptoticOrder L < ENNReal.ofReal ((⌊σ⌋ : ℝ) + 1) := by
    calc E.asymptoticOrder L = ENNReal.ofReal σ := by
          rw [hσ, ENNReal.ofReal_toReal hfin]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (Int.lt_floor_add_one σ)
  obtain ⟨D, hD, hDlt⟩ : ∃ D ∈ L.rationalLinearSystemOver sX,
      ENNReal.ofReal (E.ord D) < ENNReal.ofReal ((⌊σ⌋ : ℝ) + 1) := by
    unfold MMP.Flips.SmoothProperDivisorOver.asymptoticOrder at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨D, hD, h⟩ := hlt
    exact ⟨D, hD, h⟩
  have hDlt' : E.ord D < (⌊σ⌋ : ℝ) + 1 := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hDlt
  have hfl : ⌊E.ord D⌋ ≤ ⌊σ⌋ :=
    Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast hDlt'))
  exact (ordIdealSheaf_le_floor_ord_pp E hI hD).trans (WithTop.coe_le_coe.mpr hfl)

end MMP.Flips.SmoothProperDivisorOver
