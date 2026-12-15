module
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteSurjectivePrimeImage
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverGenericPoint
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.IndexOneCover
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Singularities.DivisorOverValuationIso
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.PullbackComponentOrd
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.Adjunction.EffectiveResidueAdjunction
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear

/-!
# Local equations of prime divisors under a finite base change

Let `f₁ : X₁ ⟶ Y₁`, `f₂ : X₂ ⟶ Y₂`, `τ : Y₂ ⟶ Y₁` and `ν : X₂ ⟶ X₁` be morphisms with
`ν ≫ f₁ = f₂ ≫ τ`, where `X₁`, `X₂`, `Y₁`, `Y₂` are normal. Let `K_{X₁} = div(Ω)` for a rational
top form `Ω` on `X₁`, `B₁` a `ℚ`-divisor with `K_{X₁} + B₁` `ℚ`-Cartier, `K_{X₂} = div(ν^*Ω)` and
`B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}`. Let `P₂` be a prime divisor of `Y₂`, `P₁ = τ(P₂)` a prime divisor
of `Y₁`, `u ∈ k(Y₁)` with `ord_{P₁}(u) = 1` and `e = ord_{P₂}(τ^*u)`.

Then `e ≥ 1`, and there are opens `U₁ ∋ η_{P₁}` of `Y₁` and `U₂ ⊆ τ⁻¹(U₁)` with `η_{P₂} ∈ U₂`
such that `u` is a local equation of `P₁` on `U₁`, `P₂` is Cartier on `U₂`, and for every open
`U ⊆ U₁` containing `η_{P₁}` and every `s ∈ ℝ`, putting `U'₂ = U₂ ∩ τ⁻¹(U)`, `V₁ = f₁⁻¹(U)` and
`V₂ = f₂⁻¹(U'₂)`, one has `ν(V₂) ⊆ V₁` and
`K_{X₂}|_{V₂} + B₂|_{V₂} + e s f₂^*(P₂|_{U'₂})`
`= (ν^*(K_{X₁}|_{V₁} + B₁|_{V₁} + s f₁^*(P₁|_U)))|_{V₂}`.

## Main results

* `Flips.exists_isRCartierPullback_of_finiteBaseChange`: the local equations and the comparison
  of the boundaries over them.

## Implementation notes

* As in `Flips.lcThresholdOver`, the Cartier divisor `P_U` on an open `U` with Weil divisor `P ∩ U`
  is the restriction `P|_U` of `P` (seen as `Finsupp.single P 1`), required to be Cartier. That
  `P_{U₁} = div(u)|_{U₁}` is the statement that `ord_E(u)` is the coefficient of `P₁` at every
  prime divisor `E` of `Y₁` with generic point in `U₁`, the order being Mathlib's
  `AlgebraicGeometry.Scheme.ord` on the function field.
* The pull-backs `f₁^*(P₁|_U)` along `f₁ ∣_ U` and `f₂^*(P₂|_{U'₂})` along `f₂ ∣_ U'₂` are any
  divisors related to `P₁|_U` and `P₂|_{U'₂}` by `Mori.Divisor.IsPullback`; they exist and are
  unique since `f₁` and `f₂` are dominant.
* `ν(V₂) ⊆ V₁` is the inclusion `V₂ ≤ ν⁻¹(V₁)` of opens, and the pull-back along `ν` followed by
  restriction to `V₂` is the pull-back `Flips.IsRCartierPullback` of `ℝ`-Cartier divisors along
  the restriction `ν.resLE V₁ V₂ _ : V₂ ⟶ V₁`.
* The crepant pull-back `B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}` is the `ℚ`-Cartier pull-back relation
  `div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)` (`Mori.QDivisor.IsPullback`); boundaries are regarded as
  `ℝ`-divisors through `Mori.QDivisor.toRDivisor`.
* `P₁ = τ(P₂)` is the hypothesis `P₁.support = τ '' P₂.support`; for `τ` finite and surjective
  such a `P₁` exists by `Mori.PrimeDivisor.exists_support_eq_image_of_isFinite`.
* [Ambro2004] assumes `f₁`, `f₂` proper surjective, `τ` finite surjective, `ν` generically finite
  and all schemes varieties. Only dominance of `f₁`, `f₂`, `τ`, the properness and surjectivity of
  `ν` and the normality and local noetherianity of the schemes enter; `Y₁` and `Y₂` carry no
  structure over the ground field.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004]
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Aux

/-- `τ` maps the generic point of `P₂` to that of `P₁ = τ(P₂)`. -/
private theorem map_genericPoint_eq_of_support_eq_image {Y₁ Y₂ : Scheme.{u}} (τ : Y₂ ⟶ Y₁)
    (P₂ : Mori.PrimeDivisor Y₂) (P₁ : Mori.PrimeDivisor Y₁)
    (hP : P₁.support = τ '' P₂.support) : τ P₂.genericPoint = P₁.genericPoint := by
  have h1 : P₁.genericPoint ∈ τ '' P₂.support := by
    rw [← hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨x, hx, hxe⟩ := h1
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at hx
  have h2 : τ P₂.genericPoint ⤳ P₁.genericPoint := by
    rw [← hxe]
    exact τ.base.hom.map_specializes hx
  have h3 : τ P₂.genericPoint ∈ P₁.support := by
    rw [hP]
    exact ⟨P₂.genericPoint, by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl, rfl⟩
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at h3
  exact (h3.antisymm h2).eq.symm

/-- A nonzero rational function of positive order along `P₁` pulls back to one of positive order
along `P₂` when `τ` maps the generic point of `P₂` to that of `P₁`. -/
private theorem one_le_ord_functionFieldMap {Y₁ Y₂ : Scheme.{u}} [IsIntegral Y₁]
    [IsLocallyNoetherian Y₁] [IsNormal Y₁] [IsIntegral Y₂] [IsLocallyNoetherian Y₂]
    [IsNormal Y₂] (τ : Y₂ ⟶ Y₁) [IsDominant τ] {P₂ : Mori.PrimeDivisor Y₂}
    {P₁ : Mori.PrimeDivisor Y₁} (hτ : τ P₂.genericPoint = P₁.genericPoint)
    {x : Y₁.functionField} (hx : Y₁.ord x P₁.genericPoint = 1) :
    1 ≤ Y₂.ord (functionFieldMap τ x) P₂.genericPoint := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hx
  have hlt : P₁.divisorialValuation x < 1 := by
    rw [P₁.divisorialValuation_eq_exp_neg_ord hx0, hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  obtain ⟨a, ha⟩ := (P₁.divisorialValuation_le_one_iff x).mp hlt.le
  rw [← ha] at hlt
  have hamax := (P₁.divisorialValuation_algebraMap_lt_one_iff a).mp hlt
  have hsp : τ P₂.genericPoint ⤳ P₁.genericPoint := hτ ▸ specializes_rfl
  have hiso := MMP.Positivity.isIso_stalkSpecializes_of_eq hτ hsp
  have hmax : (τ.stalkMap P₂.genericPoint).hom ((Y₁.presheaf.stalkSpecializes hsp).hom a) ∈
      IsLocalRing.maximalIdeal (Y₂.presheaf.stalk P₂.genericPoint) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := isUnit_of_map_unit (τ.stalkMap P₂.genericPoint).hom _ hu
    have : IsLocalHom (Y₁.presheaf.stalkSpecializes hsp).hom := isLocalHom_of_isIso _
    have h2 := isUnit_of_map_unit (Y₁.presheaf.stalkSpecializes hsp).hom a h1
    exact (IsLocalRing.mem_maximalIdeal a |>.mp hamax) h2
  have key : functionFieldMap τ x = algebraMap _ Y₂.functionField
      ((τ.stalkMap P₂.genericPoint).hom ((Y₁.presheaf.stalkSpecializes hsp).hom a)) := by
    rw [← ha]
    exact MMP.Positivity.functionFieldMap_algebraMap_stalkSpecializes τ hsp a
  have hne : functionFieldMap τ x ≠ 0 := (map_ne_zero _).mpr hx0
  have hlt2 : P₂.divisorialValuation (functionFieldMap τ x) < 1 := by
    rw [key]
    exact (P₂.divisorialValuation_algebraMap_lt_one_iff _).mpr hmax
  rw [P₂.divisorialValuation_eq_exp_neg_ord hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt2
  omega

/-- On an integral normal scheme every prime divisor has a uniformizer: a rational function `t`
of order `1` along it. -/
private theorem exists_ord_genericPoint_eq_one {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (E : Mori.PrimeDivisor X) :
    ∃ t : X.functionField, X.ord t E.genericPoint = 1 := by
  have := E.isDiscreteValuationRing_localRing
  have h1 := E.coheight_genericPoint
  have : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le h1.le
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible E.localRing
  have hne : algebraMap E.localRing X.functionField ϖ ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero))
  refine ⟨algebraMap E.localRing X.functionField ϖ, ?_⟩
  rw [Scheme.ord_eq_iff h1 hne]
  exact Ring.ordFrac_irreducible hϖ

/-- A unit of the ring of rational functions with prescribed image in the function field. -/
private theorem exists_unit_evalFF {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {g : X.functionField} (hg : g ≠ 0) :
    ∃ φ : (RationalFunctions X)ˣ, ∀ Z : irreducibleComponents X,
      MMP.Threefold.Mori.Helpers.evalFF Z (φ : RationalFunctions X) = g :=
  ⟨Units.map (RingHom.pi MMP.Positivity.functionFieldToComponent).toMonoidHom (Units.mk0 g hg),
    fun Z => MMP.Positivity.componentToFunctionField_functionFieldToComponent Z g⟩

/-- If a divisor has the orders of `g` as coefficients along the prime divisors through a point
`x`, then `g` gives a local equation on an open neighbourhood of `x`. -/
private theorem exists_open_forall_coeff_eq_ord {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] {D : Divisor Y} {x : Y} {g : Y.functionField}
    (hg : g ≠ 0)
    (h : ∀ E : Mori.PrimeDivisor Y, x ∈ E.support → D.coeff E = Y.ord g E.genericPoint) :
    ∃ V : Y.Opens, x ∈ V ∧
      ∀ E : Mori.PrimeDivisor Y, E.genericPoint ∈ V → D.coeff E = Y.ord g E.genericPoint := by
  obtain ⟨φ, hφ⟩ := MMP.Positivity.exists_units_of_ne_zero hg
  obtain ⟨V, hxV, hV⟩ := exists_isLocalEquation_of_forall_ord_eq (D := D) (x := x) φ
    (fun E hE => by rw [h E hE, hφ])
  refine ⟨V, hxV, fun E hE => ?_⟩
  rw [hV E ((E.genericPoint_mem_iff V).mp hE), hφ]

/-- If `g` gives the coefficients of `D` along every prime divisor with generic point in `V`, then
the restriction `D|_V` is Cartier. -/
private theorem isCartier_restrictOpen_of_forall_coeff_eq_ord {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] {D : Divisor Y} {V : Y.Opens}
    (hV : (V : Set Y).Nonempty) {g : Y.functionField} (hg : g ≠ 0)
    (h : ∀ E : Mori.PrimeDivisor Y, E.genericPoint ∈ V → D.coeff E = Y.ord g E.genericPoint) :
    Divisor.IsCartier (DivisorWithCoeffs.restrictOpen V D) := by
  have : Nonempty V := hV.to_subtype
  have : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense hV)
  intro y
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap V.ι)).2 hg)
  refine ⟨⊤, trivial, φ', fun W _ => ?_⟩
  have hWV : (OpenWeilRestriction.primeDivisorMap V.ι W).genericPoint ∈ V := by
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
    exact W.genericPoint.2
  rw [DivisorWithCoeffs.coeff_restrictOpen, h _ hWV, hφ',
    MMP.Positivity.ord_functionFieldMap_of_isIso V.ι W _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- The restriction of a dominant morphism to a nonempty open of the source over an open of the
target containing its image is dominant. -/
private theorem isDominant_resLE {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z] (g : Z ⟶ Y)
    [IsDominant g] (U : Y.Opens) (W : Z.Opens) (hW : (W : Set Z).Nonempty)
    (h : W ≤ g ⁻¹ᵁ U) : IsDominant (g.resLE U W h) := by
  have : Nonempty W := hW.to_subtype
  have : IsDominant W.ι := Opens.isDominant_ι (W.isOpen.dense hW)
  have h1 : DenseRange (W.ι ≫ g) := (inferInstance : IsDominant (W.ι ≫ g)).denseRange
  rw [isDominant_iff]
  have hind : Topology.IsInducing U.ι := U.ι.isOpenEmbedding.isInducing
  have h2 : (U.ι : U → Y) ∘ (g.resLE U W h) = (W.ι ≫ g : W → Y) := by
    rw [← Scheme.Hom.resLE_comp_ι g h]
    rfl
  have h3 := h1
  rw [← h2, DenseRange, dense_iff_closure_eq, Set.range_comp] at h3
  rw [DenseRange, dense_iff_closure_eq, hind.closure_eq_preimage_closure_image, h3]
  rfl

/-- Equal dominant morphisms induce the same map of function fields. -/
private theorem functionFieldMap_congr' {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {a b : X ⟶ Y} (h : a = b) [IsDominant a] [IsDominant b] (x : Y.functionField) :
    functionFieldMap a x = functionFieldMap b x := by
  subst h
  rfl

/-- **Pull-back of a divisor with local equation `x` along the restriction of `g`.** Let
`g : Z ⟶ Y` be dominant, `W ⊆ g⁻¹(U)` a nonempty open, `x` a rational function of `Y` whose orders
are the coefficients of `D` along the prime divisors through `U`, and suppose the coefficients of
`D'` along the prime divisors through `W` are the orders of `g^*x`. Then `D'|_W` is the pull-back
of `D|_U` along `g.resLE U W`. -/
private theorem isPullback_resLE_restrictOpen {Y Z : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (g : Z ⟶ Y) [IsDominant g] (U : Y.Opens) (W : Z.Opens) (hW : (W : Set Z).Nonempty)
    (h : W ≤ g ⁻¹ᵁ U) {D : Divisor Y} {D' : Divisor Z} {x : Y.functionField} (hx : x ≠ 0)
    (hD : ∀ E : Mori.PrimeDivisor Y, E.genericPoint ∈ U → D.coeff E = Y.ord x E.genericPoint)
    (hD' : ∀ E : Mori.PrimeDivisor Z, E.genericPoint ∈ W →
      D'.coeff E = Z.ord (functionFieldMap g x) E.genericPoint)
    (hB : ∀ Z' : irreducibleComponents W.toScheme,
      (g.resLE U W h) (componentGenericPoint W.toScheme Z') ∉
        (DivisorWithCoeffs.restrictOpen U D).supp) :
    Divisor.IsPullback (g.resLE U W h) (DivisorWithCoeffs.restrictOpen U D) hB
      (DivisorWithCoeffs.restrictOpen W D') := by
  have hWn : Nonempty W := hW.to_subtype
  have hUne : (U : Set Y).Nonempty := by
    obtain ⟨w, hw⟩ := hW
    exact ⟨g w, h hw⟩
  have : Nonempty U := hUne.to_subtype
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hUne)
  have : IsDominant W.ι := Opens.isDominant_ι (W.isOpen.dense hW)
  have : IsDominant (g.resLE U W h) := isDominant_resLE g U W hW h
  have hx' : functionFieldMap U.ι x ≠ 0 := (map_ne_zero _).mpr hx
  obtain ⟨φ, hφ⟩ := exists_unit_evalFF hx'
  have hφord : ∀ E' : Mori.PrimeDivisor U.toScheme,
      E'.ord φ = U.toScheme.ord (functionFieldMap U.ι x) E'.genericPoint := fun E' => by
    rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hφ]
  have hloc : Divisor.IsLocalEquation (DivisorWithCoeffs.restrictOpen U D) ⊤ φ := by
    intro E' _
    rw [DivisorWithCoeffs.coeff_restrictOpen, hφord]
    have hηU : (OpenWeilRestriction.primeDivisorMap U.ι E').genericPoint ∈ U := by
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact E'.genericPoint.2
    rw [hD _ hηU, MMP.Positivity.ord_functionFieldMap_of_isIso U.ι E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]
  have hcomm : g.resLE U W h ≫ U.ι = W.ι ≫ g := Scheme.Hom.resLE_comp_ι g h
  have hfun : functionFieldMap (g.resLE U W h) (functionFieldMap U.ι x) =
      functionFieldMap W.ι (functionFieldMap g x) := by
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
      MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply]
    exact functionFieldMap_congr' hcomm x
  refine Divisor.IsPullback.of_forall_exists fun E => ?_
  have hE : (E.support ∩ ((g.resLE U W h) ⁻¹ᵁ (⊤ : U.toScheme.Opens) : Set W.toScheme)).Nonempty :=
    ⟨E.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support E, trivial⟩
  refine ⟨⊤, φ, hloc, hE, ?_⟩
  · rw [E.ordUnit_pullbackComponent_eq_ord hB hloc hE (pointComponent (genericPoint U.toScheme)),
      hφ, hfun, DivisorWithCoeffs.coeff_restrictOpen]
    have hηW : (OpenWeilRestriction.primeDivisorMap W.ι E).genericPoint ∈ W := by
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact E.genericPoint.2
    rw [hD' _ hηW, MMP.Positivity.ord_functionFieldMap_of_isIso W.ι E _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- An open subscheme of a compact locally Noetherian scheme is compact. -/
private theorem compactSpace_opens {Z : Scheme.{u}} [IsLocallyNoetherian Z] [CompactSpace Z]
    (V : Z.Opens) : CompactSpace V := by
  haveI : IsNoetherian Z := {}
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

/-- The pull-back relation of `ℝ`-Cartier divisors restricts to opens `V₂ ⊆ p⁻¹(V₁)`. -/
private theorem isRCartierPullback_resLE {X₁ X₂ : Scheme.{u}} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [CompactSpace X₁] [IsIntegral X₂]
    [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂] (p : X₂ ⟶ X₁) [IsDominant p]
    (V₁ : X₁.Opens) (V₂ : X₂.Opens) (hV₂ : (V₂ : Set X₂).Nonempty) (h : V₂ ≤ p ⁻¹ᵁ V₁)
    {G₁ : RDivisor X₁} {G₂ : RDivisor X₂} (hG : IsRCartierPullback p G₁ G₂) :
    IsRCartierPullback (p.resLE V₁ V₂ h) (DivisorWithCoeffs.restrictOpen V₁ G₁)
      (DivisorWithCoeffs.restrictOpen V₂ G₂) := by
  have hV₁ : (V₁ : Set X₁).Nonempty := by
    obtain ⟨w, hw⟩ := hV₂
    exact ⟨p w, h hw⟩
  haveI : Nonempty V₁ := hV₁.to_subtype
  haveI : Nonempty V₂ := hV₂.to_subtype
  haveI : IsDominant V₁.ι := Opens.isDominant_ι (V₁.isOpen.dense hV₁)
  haveI : IsDominant V₂.ι := Opens.isDominant_ι (V₂.isOpen.dense hV₂)
  haveI : IsDominant (p.resLE V₁ V₂ h) := isDominant_resLE p V₁ V₂ hV₂ h
  haveI : CompactSpace V₁ := compactSpace_opens V₁
  haveI : CompactSpace V₂ := compactSpace_opens V₂
  obtain ⟨hc₁, hc₂⟩ :=
    Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hG
  have h3 : IsRCartierPullback (V₂.ι ≫ p) G₁ (DivisorWithCoeffs.restrictOpen V₂ G₂) :=
    (IsRCartierPullback.comp_iff hG).mpr
      (Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen V₂ hc₂)
  have h4 : IsRCartierPullback (p.resLE V₁ V₂ h ≫ V₁.ι) G₁
      (DivisorWithCoeffs.restrictOpen V₂ G₂) := by
    rw [Scheme.Hom.resLE_comp_ι]
    exact h3
  exact (IsRCartierPullback.comp_iff
    (Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen V₁ hc₁)).mp h4

/-- The pull-back of a `ℚ`-Cartier `ℚ`-divisor is its pull-back as an `ℝ`-Cartier divisor. -/
private theorem isRCartierPullback_of_isPullback' {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] (f : Y ⟶ X) {B : QDivisor X}
    (hBq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ B.supp}
    {B' : QDivisor Y} (h : B.IsPullback f hB B') :
    IsRCartierPullback f (QDivisor.toRDivisor B) (QDivisor.toRDivisor B') := by
  obtain ⟨m, hm, D, hD, hDc⟩ := hBq.exists_pos
  obtain ⟨D', hD', hp⟩ := h m hm D hD hDc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1, fun _ => 1 / (m : ℝ), fun _ => D, fun _ => D', fun _ => hDc, ?_, fun _ => ⟨_, hp⟩,
    ?_⟩ <;> rw [Fin.sum_univ_one] <;> ext E
  · have := congrArg (fun G : QDivisor X => G.coeff E) hD
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D.coeff E : ℤ) : ℝ) = ((D.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp
  · have := congrArg (fun G : QDivisor Y => G.coeff E) hD'
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D'.coeff E : ℤ) : ℝ) = ((D'.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp

/-- The restriction of a divisor to an open is compatible with integral multiples. -/
private theorem restrictOpen_zsmul {Y : Scheme.{u}} (e : ℤ) (V : Y.Opens) (D : Divisor Y) :
    DivisorWithCoeffs.restrictOpen V (e • D) = e • DivisorWithCoeffs.restrictOpen V D := by
  ext E
  simp [DivisorWithCoeffs.coeff_restrictOpen]

/-- `ℝ`-divisor of `K + B` for an integral divisor `K` and a `ℚ`-divisor `B`. -/
private theorem toRDivisor_toQDivisor_add {Y : Scheme.{u}} (K : Divisor Y) (B : QDivisor Y) :
    QDivisor.toRDivisor (Divisor.toQDivisor K + B) =
      Divisor.toRDivisor K + QDivisor.toRDivisor B := by
  ext E
  simp [QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor]

/-- The pull-back predicate only depends on the morphism. -/
private theorem isPullback_of_hom_eq {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f g : X ⟶ Y} (h : f = g) {B : Divisor Y}
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    (hB' : ∀ Z : irreducibleComponents X, g (componentGenericPoint X Z) ∉ B.supp)
    {B' : Divisor X} (hp : B.IsPullback f hB B') : B.IsPullback g hB' B' := by
  subst h
  exact hp

/-- **The comparison of the boundaries over the opens.** -/
private theorem exists_isRCartierPullback_resLE_add_smul {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    [IsIntegral X₁] [IsLocallyNoetherian X₁] [IsNormal X₁] [CompactSpace X₁] [IsIntegral X₂]
    [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂] [IsIntegral Y₁]
    [IsLocallyNoetherian Y₁] [IsNormal Y₁] [IsIntegral Y₂] [IsLocallyNoetherian Y₂]
    [IsNormal Y₂] (f₁ : X₁ ⟶ Y₁) [IsDominant f₁] (f₂ : X₂ ⟶ Y₂) [IsDominant f₂]
    (τ : Y₂ ⟶ Y₁) [IsDominant τ] (ν : X₂ ⟶ X₁) [IsDominant ν] (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {D₁ : Divisor Y₁} {D₂ : Divisor Y₂} (e : ℤ) (U : Y₁.Opens) (U' : Y₂.Opens)
    (hU' : (U' : Set Y₂).Nonempty) (hUU : U' ≤ τ ⁻¹ᵁ U)
    (hD₁ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U D₁))
    (hD₂ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U' D₂))
    (hτ : ∀ hB, Divisor.IsPullback (τ.resLE U U' hUU) (DivisorWithCoeffs.restrictOpen U D₁) hB
      (e • DivisorWithCoeffs.restrictOpen U' D₂))
    {G₁ : RDivisor X₁} {G₂ : RDivisor X₂} (hG : IsRCartierPullback ν G₁ G₂) (s : ℝ)
    (hB₁ : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
      (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉
        (DivisorWithCoeffs.restrictOpen U D₁).supp)
    (P₁' : Divisor (f₁ ⁻¹ᵁ U))
    (hP₁ : Divisor.IsPullback (f₁ ∣_ U) (DivisorWithCoeffs.restrictOpen U D₁) hB₁ P₁')
    (hB₂ : ∀ Z : irreducibleComponents (f₂ ⁻¹ᵁ U'),
      (f₂ ∣_ U') (componentGenericPoint (f₂ ⁻¹ᵁ U') Z) ∉
        (DivisorWithCoeffs.restrictOpen U' D₂).supp)
    (P₂' : Divisor (f₂ ⁻¹ᵁ U'))
    (hP₂ : Divisor.IsPullback (f₂ ∣_ U') (DivisorWithCoeffs.restrictOpen U' D₂) hB₂ P₂') :
    ∃ h : f₂ ⁻¹ᵁ U' ≤ ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U),
      IsRCartierPullback (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ U') h)
        (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) G₁ + s • Divisor.toRDivisor P₁')
        (DivisorWithCoeffs.restrictOpen (f₂ ⁻¹ᵁ U') G₂ + ((e : ℝ) * s) • Divisor.toRDivisor P₂') := by
  have hU : (U : Set Y₁).Nonempty := by
    obtain ⟨y, hy⟩ := hU'
    exact ⟨τ y, hUU hy⟩
  haveI : Nonempty U := hU.to_subtype
  haveI : Nonempty U' := hU'.to_subtype
  have hV₂ : ((f₂ ⁻¹ᵁ U' : X₂.Opens) : Set X₂).Nonempty := by
    obtain ⟨y, hy⟩ := hU'
    obtain ⟨z, hz⟩ := (inferInstance : IsDominant f₂).denseRange.exists_mem_open U'.isOpen ⟨y, hy⟩
    exact ⟨z, hz⟩
  have hle : f₂ ⁻¹ᵁ U' ≤ ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U) := by
    intro z hz
    have h1 : f₂ z ∈ U' := hz
    have h2 : τ (f₂ z) ∈ U := hUU h1
    change f₁ (ν z) ∈ U
    have : f₁ (ν z) = τ (f₂ z) := by
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
    rw [this]
    exact h2
  have hV₁ : ((f₁ ⁻¹ᵁ U : X₁.Opens) : Set X₁).Nonempty := by
    obtain ⟨z, hz⟩ := hV₂
    exact ⟨ν z, hle hz⟩
  refine ⟨hle, ?_⟩
  haveI : Nonempty (f₂ ⁻¹ᵁ U') := hV₂.to_subtype
  haveI : Nonempty (f₁ ⁻¹ᵁ U) := hV₁.to_subtype
  haveI : CompactSpace (f₂ ⁻¹ᵁ U') := compactSpace_opens _
  haveI : IsDominant (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ U') hle) := isDominant_resLE ν _ _ hV₂ hle
  haveI : IsDominant (τ.resLE U U' hUU) := isDominant_resLE τ U U' hU' hUU
  haveI : IsDominant (f₁ ∣_ U) := by
    have := isDominant_resLE f₁ U (f₁ ⁻¹ᵁ U) hV₁ le_rfl
    rwa [Scheme.Hom.resLE_eq_morphismRestrict] at this
  haveI : IsDominant (f₂ ∣_ U') := by
    have := isDominant_resLE f₂ U' (f₂ ⁻¹ᵁ U') hV₂ le_rfl
    rwa [Scheme.Hom.resLE_eq_morphismRestrict] at this
  set ι := ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ U') hle with hι
  have hmor : ι ≫ (f₁ ∣_ U) = (f₂ ∣_ U') ≫ τ.resLE U U' hUU := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι]
    rw [← Category.assoc ι ((f₁ ⁻¹ᵁ U).ι) f₁, hι, Scheme.Hom.resLE_comp_ι, Category.assoc, hcomm,
      ← Category.assoc (f₂ ∣_ U') U'.ι τ, morphismRestrict_ι, Category.assoc]
  have hP₁c : Divisor.IsCartier P₁' := Divisor.IsPullback.isCartier hP₁ hD₁
  obtain ⟨N, hN⟩ := Divisor.IsCartier.exists_isPullback (f := ι) hP₁c
    (fun Z => MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant ι P₁' Z)
  have hN2 : N = e • P₂' := by
    have h1 := Divisor.IsPullback.comp hD₁ hP₁ hN (fun Z =>
      MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant (ι ≫ (f₁ ∣_ U)) _ Z)
    have h2a := Divisor.IsPullback.zsmul hD₂ hP₂ e (fun Z =>
      MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant (f₂ ∣_ U') _ Z)
    have h2 := Divisor.IsPullback.comp hD₁ (hτ fun Z =>
      MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant (τ.resLE U U' hUU) _ Z)
      h2a (fun Z =>
        MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant
          ((f₂ ∣_ U') ≫ τ.resLE U U' hUU) _ Z)
    exact Divisor.IsPullback.eq hD₁ h1
      (isPullback_of_hom_eq hmor.symm _ h2)
  have hA := isRCartierPullback_resLE ν (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ U') hV₂ hle hG
  have hPb : IsRCartierPullback ι (Divisor.toRDivisor P₁') (Divisor.toRDivisor N) :=
    ⟨1, fun _ => 1, fun _ => P₁', fun _ => N, fun _ => hP₁c, by simp, fun _ => ⟨_, hN⟩, by simp⟩
  have hC := IsRCartierPullback.smul_add_smul hA hPb 1 s
  have e1 : Divisor.toRDivisor N = (e : ℝ) • Divisor.toRDivisor P₂' := by
    rw [hN2, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  rw [one_smul, one_smul, e1, smul_smul, mul_comm s] at hC
  exact hC

end Aux

/-- **Local equations of prime divisors under a finite base change.** Let `ν ≫ f₁ = f₂ ≫ τ` with
`f₁`, `f₂`, `τ` dominant and `ν` proper surjective, `K_{X₁} = div(Ω)`, `B₁` a `ℚ`-divisor with
`K_{X₁} + B₁` `ℚ`-Cartier and `B₂` with `div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)`. Let `P₂` be a prime
divisor of `Y₂`, `P₁ = τ(P₂)` a prime divisor of `Y₁`, `u ∈ k(Y₁)` with `ord_{P₁}(u) = 1` and
`e = ord_{P₂}(τ^*u)`. Then `e ≥ 1`, and there are opens `U₁ ∋ η_{P₁}` and `U₂ ⊆ τ⁻¹(U₁)`,
`η_{P₂} ∈ U₂`, with `div(u)|_{U₁} = P₁|_{U₁}` Cartier and `P₂|_{U₂}` Cartier, such that for every
open `U ⊆ U₁` with `η_{P₁} ∈ U` and every `s : ℝ`, with `U'₂ = U₂ ∩ τ⁻¹(U)`, `V₁ = f₁⁻¹(U)`,
`V₂ = f₂⁻¹(U'₂)` and pull-backs `P₁'` of `P₁|_U` along `f₁ ∣_ U` and `P₂'` of `P₂|_{U'₂}` along
`f₂ ∣_ U'₂`, one has `V₂ ≤ ν⁻¹(V₁)` and `K_{X₂}|_{V₂} + B₂|_{V₂} + e s P₂'` is the pull-back of the
`ℝ`-Cartier divisor `K_{X₁}|_{V₁} + B₁|_{V₁} + s P₁'` along `ν : V₂ ⟶ V₁`. -/
@[mmp "lem_cbf_finite_base_change_local_equations"]
public theorem exists_isRCartierPullback_of_finiteBaseChange {k : Type u} [Field k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {Y₁ : Scheme.{u}} [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁]
    {Y₂ : Scheme.{u}} [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂]
    (f₁ : X₁ ⟶ Y₁) [IsDominant f₁] (f₂ : X₂ ⟶ Y₂) [IsDominant f₂]
    (τ : Y₂ ⟶ Y₁) [IsDominant τ] (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν]
    (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (B₂ : QDivisor X₂)
    (P₂ : Mori.PrimeDivisor Y₂) (P₁ : Mori.PrimeDivisor Y₁) (hP : P₁.support = τ '' P₂.support)
    (u : Y₁.functionField) (hu : Y₁.ord u P₁.genericPoint = 1)
    {e : ℤ} (he : Y₂.ord (functionFieldMap τ u) P₂.genericPoint = e) :
    haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
    (∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂)) →
    1 ≤ e ∧ ∃ (U₁ : Y₁.Opens) (U₂ : Y₂.Opens), P₁.genericPoint ∈ U₁ ∧ U₂ ≤ τ ⁻¹ᵁ U₁ ∧
      P₂.genericPoint ∈ U₂ ∧
      (∀ E : Mori.PrimeDivisor Y₁, E.genericPoint ∈ U₁ →
        (Finsupp.single P₁ 1 : Divisor Y₁) E = Y₁.ord u E.genericPoint) ∧
      Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U₁ (Finsupp.single P₁ 1 : Divisor Y₁)) ∧
      Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U₂ (Finsupp.single P₂ 1 : Divisor Y₂)) ∧
      ∀ (U : Y₁.Opens), U ≤ U₁ → P₁.genericPoint ∈ U → ∀ s : ℝ,
        ∀ (hB₁ : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
            (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)))
          (P₁' : Divisor (f₁ ⁻¹ᵁ U)),
          Divisor.IsPullback (f₁ ∣_ U)
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)) hB₁ P₁' →
        ∀ (hB₂ : ∀ Z : irreducibleComponents (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ U)),
            (f₂ ∣_ (U₂ ⊓ τ ⁻¹ᵁ U)) (componentGenericPoint (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ U)) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen (U₂ ⊓ τ ⁻¹ᵁ U)
                  (Finsupp.single P₂ 1 : Divisor Y₂)))
          (P₂' : Divisor (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ U))),
          Divisor.IsPullback (f₂ ∣_ (U₂ ⊓ τ ⁻¹ᵁ U))
            (DivisorWithCoeffs.restrictOpen (U₂ ⊓ τ ⁻¹ᵁ U)
              (Finsupp.single P₂ 1 : Divisor Y₂)) hB₂ P₂' →
        ∃ h : f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ U) ≤ ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U),
          IsRCartierPullback (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ U)) h)
            ((Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B₁).restrictOpen
                (f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor P₁')
            ((Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) +
                QDivisor.toRDivisor B₂).restrictOpen (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ U)) +
              ((e : ℝ) * s) • Divisor.toRDivisor P₂') := by
  haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
  intro hpbex
  obtain ⟨hB, hpb⟩ := hpbex
  have hη : τ P₂.genericPoint = P₁.genericPoint :=
    map_genericPoint_eq_of_support_eq_image τ P₂ P₁ hP
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hu
  have hτu0 : functionFieldMap τ u ≠ 0 := (map_ne_zero _).mpr hu0
  have he1 : 1 ≤ e := he ▸ one_le_ord_functionFieldMap τ hη hu
  -- the only prime divisor through the generic point of a prime divisor is itself
  have hsupp : ∀ {Y : Scheme.{u}} (P E : Mori.PrimeDivisor Y), P.genericPoint ∈ E.support →
      E = P := by
    intro Y P E hE
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at hE
    exact MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes hE
  -- the open `U₁`
  obtain ⟨U₁, hη₁, hU₁⟩ := exists_open_forall_coeff_eq_ord
    (D := (Finsupp.single P₁ 1 : Divisor Y₁)) (x := P₁.genericPoint) hu0 (fun E hE => by
      obtain rfl := hsupp P₁ E hE
      rw [hu]
      simp [DivisorWithCoeffs.coeff])
  -- the open `U₂`
  obtain ⟨ϖ, hϖ⟩ := exists_ord_genericPoint_eq_one P₂
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hϖ
  obtain ⟨V', hη₂', hV'⟩ := exists_open_forall_coeff_eq_ord
    (D := (Finsupp.single P₂ 1 : Divisor Y₂)) (x := P₂.genericPoint) hϖ0 (fun E hE => by
      obtain rfl := hsupp P₂ E hE
      rw [hϖ]
      simp [DivisorWithCoeffs.coeff])
  obtain ⟨V'', hη₂'', hV''⟩ := exists_open_forall_coeff_eq_ord
    (D := (e • Finsupp.single P₂ 1 : Divisor Y₂)) (x := P₂.genericPoint) hτu0 (fun E hE => by
      obtain rfl := hsupp P₂ E hE
      rw [he]
      simp [DivisorWithCoeffs.coeff])
  have hη₂U₁ : P₂.genericPoint ∈ τ ⁻¹ᵁ U₁ := by
    change τ P₂.genericPoint ∈ U₁
    rw [hη]
    exact hη₁
  have hη₂ : P₂.genericPoint ∈ V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁ := ⟨⟨hη₂', hη₂''⟩, hη₂U₁⟩
  refine ⟨he1, U₁, V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁, hη₁, inf_le_right, hη₂, hU₁,
    isCartier_restrictOpen_of_forall_coeff_eq_ord ⟨_, hη₁⟩ hu0 hU₁,
    isCartier_restrictOpen_of_forall_coeff_eq_ord ⟨_, hη₂⟩ hϖ0
      (fun E hE => hV' E hE.1.1), ?_⟩
  intro U hUU₁ hηU s hB₁ P₁' hP₁ hB₂ P₂' hP₂
  have hmem : P₂.genericPoint ∈ (V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁) ⊓ τ ⁻¹ᵁ U :=
    ⟨hη₂, by
      change τ P₂.genericPoint ∈ U
      rw [hη]
      exact hηU⟩
  have hD₁ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U
      (Finsupp.single P₁ 1 : Divisor Y₁)) :=
    isCartier_restrictOpen_of_forall_coeff_eq_ord ⟨_, hηU⟩ hu0 (fun E hE => hU₁ E (hUU₁ hE))
  have hD₂ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen ((V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁) ⊓ τ ⁻¹ᵁ U)
      (Finsupp.single P₂ 1 : Divisor Y₂)) :=
    isCartier_restrictOpen_of_forall_coeff_eq_ord ⟨_, hmem⟩ hϖ0 (fun E hE => hV' E hE.1.1.1)
  have hτ : ∀ hB, Divisor.IsPullback
      (τ.resLE U ((V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁) ⊓ τ ⁻¹ᵁ U) inf_le_right)
      (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)) hB
      (e • DivisorWithCoeffs.restrictOpen ((V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁) ⊓ τ ⁻¹ᵁ U)
        (Finsupp.single P₂ 1 : Divisor Y₂)) := by
    intro hB
    have := isPullback_resLE_restrictOpen τ U ((V' ⊓ V'' ⊓ τ ⁻¹ᵁ U₁) ⊓ τ ⁻¹ᵁ U) ⟨_, hmem⟩
      inf_le_right (D := (Finsupp.single P₁ 1 : Divisor Y₁))
      (D' := (e • Finsupp.single P₂ 1 : Divisor Y₂)) hu0
      (fun E hE => hU₁ E (hUU₁ hE)) (fun E hE => hV'' E hE.1.1.2) hB
    rwa [restrictOpen_zsmul] at this
  have hG : IsRCartierPullback ν
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B₁)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) +
        QDivisor.toRDivisor B₂) := by
    have := isRCartierPullback_of_isPullback' ν hKB hpb
    rwa [toRDivisor_toQDivisor_add, toRDivisor_toQDivisor_add] at this
  exact exists_isRCartierPullback_resLE_add_smul f₁ f₂ τ ν hcomm e U _ ⟨_, hmem⟩ inf_le_right
    hD₁ hD₂ hτ hG s hB₁ P₁' hP₁ hB₂ P₂' hP₂

end MMP.Flips
