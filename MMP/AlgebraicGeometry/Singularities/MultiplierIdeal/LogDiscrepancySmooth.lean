module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.SmoothProperDivisorOver
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.TopFormDivisors
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.LogDiscrepancyVector
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.ValuativeSections
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalCurveNegativity
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalImagePushforward
public import MMP.AlgebraicGeometry.Divisor.PullbackComponentOrd

/-!
# The log discrepancy of a divisor over a smooth variety

Let `X` be a smooth variety of dimension `n` over a field `k` and `(Y, φ, E)` a divisor over `X`,
with `Y` smooth and `φ` proper and birational. The log discrepancy of `E` with respect to the
pair `(X, 0)` is `a(E, X, 0) = 1 + coeff_E(K_{Y/X})`. For a nonzero rational `n`-form `ω` on `X`,
the divisors `K_X = div_X(ω)` and `K_Y = div_Y(φ^*ω)` are compatible canonical divisors of `X` and
`Y`, and `K_Y - φ^*K_X = K_{Y/X}`.

## Main results

* `Flips.SmoothProperDivisorOver.isLogDiscrepancy_zero`: `a(E, X, 0) = 1 + coeff_E(K_{Y/X})`.

## Implementation notes

`Intersection.IsLogDiscrepancy` is a predicate on the value of a log discrepancy, and
`Flips.SmoothProperDivisorOver.isLogDiscrepancy_zero` asserts that `1 + coeff_E(K_{Y/X})`
satisfies `Intersection.IsLogDiscrepancy` for `E` and the pair `(X, 0)`. The relative canonical
divisor `K_{Y/X}` is a Cartier divisor `K` on `Y` (`Intersection.IsRelativeCanonicalDivisor`), and
the coefficient of `K_{Y/X}` along `E` is read off a Weil divisor `wK` of `K`
(`Intersection.IsWeilDivisorOfCartier`). The rational forms `ω` on `X` and `φ^*ω` on `Y` have
degree `n`, where `topologicalKrullDim X = n`. The base field `k` is arbitrary, whereas
[Lazarsfeld2004] works over `ℂ`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], §9.1.B
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Intersection

section Aux

open TopologicalSpace MMP.Mori

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant_aux {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact notMem_cartierSupport_of_isArtinianRing A (genericPoint X) (hdense (Set.mem_univ _))

/-- **The Weil divisor of a pulled-back Cartier divisor is the pull-back of the Weil divisor.**
If `w₀ = [T₀]` on a normal integral `Z` and `w = [T₀']` for a pull-back `T₀'` of `T₀` along a
dominant `f : X ⟶ Z` from a normal integral `X`, then `w = f^*w₀`. -/
private theorem isPullback_of_isWeilDivisorOfCartier_aux {X Z : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (f : X ⟶ Z) [IsDominant f] {T₀ : Z.CartierDivisor} {T₀' : X.CartierDivisor}
    {w₀ : Divisor Z} {w : Divisor X} (hw₀ : IsWeilDivisorOfCartier T₀ w₀)
    (hT : IsPullback f T₀ T₀') (hw : IsWeilDivisorOfCartier T₀' w)
    (hB : ∀ Z' : irreducibleComponents X, f (componentGenericPoint X Z') ∉ w₀.supp) :
    w₀.IsPullback f hB w := by
  classical
  refine Divisor.IsPullback.of_forall_exists fun E => ?_
  set y := E.genericPoint with hy
  obtain ⟨a, b, ⟨g, hg, hab⟩, ha', hb', g', hg', hab'⟩ := hT.2 y
  obtain ⟨U₁, hz, g₁, hloc, hgerm⟩ := hg
  have hĝ0 : totalQuotientStalkToFunctionField (f y) g ≠ 0 :=
    totalQuotientStalkToFunctionField_ne_zero_of_isLocalEquationAt ⟨U₁, hz, g₁, hloc, hgerm⟩
  set ĝ := totalQuotientStalkToFunctionField (f y) g with hĝ
  set φ : (RationalFunctions Z)ˣ := Units.map functionFieldToRationalFunctions.toMonoidHom
    (Units.mk0 ĝ hĝ0) with hφdef
  have hevalφ : ∀ Z' : irreducibleComponents Z,
      MMP.Threefold.Mori.Helpers.evalFF Z' (φ : RationalFunctions Z) = ĝ := fun Z' => by
    simp [hφdef]
  have hφ : w₀.IsLocalEquation U₁ φ := by
    intro P hP
    have hηP : P.genericPoint ∈ U₁ := (P.genericPoint_mem_iff U₁).mpr hP
    have hlocP : IsLocalEquationAt T₀ P.genericPoint
        (Z.totalQuotientSheaf.presheaf.germ U₁ P.genericPoint hηP (g₁ : _)) :=
      ⟨U₁, hηP, g₁, hloc, rfl⟩
    rw [← ord_eq_coeff_of_isLocalEquationAt hw₀ P rfl hlocP,
      MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hevalφ, hĝ, ← hgerm,
      totalQuotientStalkToFunctionField_germ_eq (g₁ : _) hηP hz]
  have hE : (E.support ∩ f ⁻¹ᵁ U₁).Nonempty := (E.genericPoint_mem_iff (f ⁻¹ᵁ U₁)).mp hz
  refine ⟨U₁, φ, hφ, hE, ?_⟩
  have Z₀ : irreducibleComponents Z := ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩
  rw [E.ordUnit_pullbackComponent_eq_ord hB hφ hE Z₀, hevalφ,
    ← ord_eq_coeff_of_isLocalEquationAt hw E rfl hg']
  congr 1
  have h1 : ĝ * algebraMap (Z.presheaf.stalk (f y)) Z.functionField b =
      algebraMap (Z.presheaf.stalk (f y)) Z.functionField a := by
    have := congrArg (totalQuotientStalkToFunctionField (f y)) hab.2
    rw [map_mul, totalQuotientStalkToFunctionField_stalkToTotalQuotient,
      totalQuotientStalkToFunctionField_stalkToTotalQuotient] at this
    rw [mul_comm]; exact this
  have h2 : totalQuotientStalkToFunctionField y g' *
      algebraMap (X.presheaf.stalk y) X.functionField ((f.stalkMap y).hom b) =
      algebraMap (X.presheaf.stalk y) X.functionField ((f.stalkMap y).hom a) := by
    have := congrArg (totalQuotientStalkToFunctionField y) hab'.2
    rw [map_mul, totalQuotientStalkToFunctionField_stalkToTotalQuotient,
      totalQuotientStalkToFunctionField_stalkToTotalQuotient] at this
    rw [mul_comm]; exact this
  have hb0 : algebraMap (X.presheaf.stalk y) X.functionField ((f.stalkMap y).hom b) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb'
  have h3 := congrArg (functionFieldMap f) h1
  rw [map_mul, functionFieldMap_algebraMap_stalk, functionFieldMap_algebraMap_stalk] at h3
  rw [← h2] at h3
  exact (mul_right_cancel₀ hb0 h3).symm

end Aux

end MMP.Intersection

namespace MMP.Flips

open MMP.Mori (Divisor)
open MMP.Intersection (IsLogDiscrepancy IsRelativeCanonicalDivisor IsWeilDivisorOfCartier)

/-- **The log discrepancy over a smooth variety.** Let `X` be a smooth variety of dimension `n`
over `k` and `(Y, φ, E)` a divisor over `X` (`Y` smooth, `φ` proper birational). If `K` is the
relative canonical divisor `K_{Y/X}` and `wK` its Weil divisor, then the log discrepancy of `E`
with respect to `(X, 0)` is `a(E, X, 0) = 1 + coeff_E(K_{Y/X})`. -/
@[mmp "lem_ami_log_discrepancy_formula"]
public theorem SmoothProperDivisorOver.isLogDiscrepancy_zero {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (E : SmoothProperDivisorOver k sX) {n : ℕ} (hn : topologicalKrullDim X = n)
    {K : E.Y.CartierDivisor} (hK : IsRelativeCanonicalDivisor sX E.f K) {wK : Divisor E.Y}
    (hwK : IsWeilDivisorOfCartier K wK) :
    IsLogDiscrepancy sX n 0 E.toDivisorOver (1 + (wK.coeff E.E : ℝ)) := by
  classical
  have hXv : MMP.Mori.IsVariety k sX := inferInstance
  haveI hYs := E.isSmoothVariety
  have hYv : MMP.Mori.IsVariety k (E.f ≫ sX) := inferInstance
  have hXsm : MMP.Mori.IsSmoothScheme sX := (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  have hYsm : MMP.Mori.IsSmoothScheme (E.f ≫ sX) :=
    (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral sX
  haveI : IsIntegral E.Y := AlgebraicGeometry.IsVariety.toIsIntegral (E.f ≫ sX)
  haveI : LocallyOfFiniteType (E.f ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian E.Y := LocallyOfFiniteType.isLocallyNoetherian (E.f ≫ sX)
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  haveI : IsNormal E.Y := isNormal_of_smooth_over_field (E.f ≫ sX)
  haveI : IsNoetherian E.Y := ⟨⟩
  haveI : IsDominant E.f := E.isBirationalMorphism.isDominant
  have hXn : MMP.Mori.IsNormalVariety k sX := ⟨hXv, inferInstance⟩
  have hsmX : ∀ Γ : MMP.Mori.PrimeDivisor X, Γ.genericPoint ∈ MMP.Mori.smoothLocus sX :=
    fun Γ => by
      have h : MMP.Mori.smoothLocus sX = ⊤ := hXsm
      rw [h]
      trivial
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme sX hXsm hn
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq_of_forall_mem_smoothLocus
    hXn hsmX hK₀
  have hDiv : MMP.Mori.divisorOfForm ω = K₀ :=
    MMP.Mori.DivisorWithCoeffs.ext' fun Γ => by rw [MMP.Mori.coeff_divisorOfForm, hω]
  have hK₀c : K₀.IsCartier := (MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 K₀
  obtain ⟨D, hD⟩ := hK₀c.exists_isWeilDivisorOfCartier
  obtain ⟨D', hD'⟩ := MMP.Intersection.exists_isPullback
    (MMP.Intersection.pullbackCondition_of_isDominant_aux E.f D)
  obtain ⟨wD', hwD'⟩ := MMP.Intersection.exists_isWeilDivisorOfCartier D'
  have hB := MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp E.f K₀
  have key := MMP.Intersection.IsRelativeCanonicalDivisor.divisorOfForm_pullbackRationalPluriForms
    hXsm hYsm E.isBirationalMorphism hn hω0 (hDiv ▸ hD) hD' hwD' hK hwK
  have hbridge := MMP.Intersection.isPullback_of_isWeilDivisorOfCartier_aux E.f hD hD' hwD' hB
  have hcoeff := congrArg (fun G => MMP.Mori.DivisorWithCoeffs.coeff G E.E) key
  simp only [MMP.Mori.coeff_divisorOfForm, MMP.Mori.DivisorWithCoeffs.coeff_add,
    one_smul] at hcoeff
  refine ⟨hXn, E.isProper, ω, hω0, ⟨K₀, hK₀, fun Γ => (hω Γ).symm⟩, 1, fun _ => 1,
    fun _ => K₀, fun _ => wD', fun _ => hK₀c, ?_, fun _ => ⟨hB, hbridge⟩, ?_⟩
  · intro Γ
    simp [hω Γ]
  · have h2 : (E.toDivisorOver.ordPullback ω : ℝ) = (wD'.coeff E.E : ℝ) + (wK.coeff E.E : ℝ) := by
      exact_mod_cast hcoeff
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    rw [h2]
    ring

end MMP.Flips
