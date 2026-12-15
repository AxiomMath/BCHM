module
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Valuation
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward

/-!
# The fractional part of a pulled-back `ℝ`-Cartier divisor

Let `X` be a normal variety, `N` and `K` divisors and `Θ` an `ℝ`-divisor on `X` such that
`P' = N - K - Θ` is `ℝ`-Cartier, and let `g : W ⟶ X` be a proper birational morphism from a normal
variety, with `P = g^*P'`. If `F` is a prime divisor of `W` along which `P` has a non-integral
coefficient, then `F` is `g`-exceptional or a component of the strict transform `g⁻¹_*Θ`.

If `F` is not `g`-exceptional, then `F` is the strict transform of a prime divisor `E` of `X`, and
the coefficient of `P` along `F` equals the coefficient of `P' = g_*P` along `E`, namely
`coeff_E N - coeff_E K - coeff_E Θ`. The coefficient `coeff_E N - coeff_E K - coeff_E Θ` is an
integer unless `E` is a component of `Θ`, in which case `F` is a component of `g⁻¹_*Θ`.

## Main results

* `IsRCartierPullback.isExceptional_or_mem_support_inverseTransformDivisor`: every prime divisor of
  `W` along which `g^*(N - K - Θ)` has a non-integral coefficient is `g`-exceptional or a component
  of `g⁻¹_*Θ`.

## Implementation notes

In [BCHM] the pair `(X, Θ)` is moreover klt, `K` is a canonical divisor of `X`, `g` is a log
resolution and `K_W` is a canonical divisor of `W` with `g_* K_W = K`. The statement here assumes
only that `N` and `K` have integer coefficients and that `g` is a proper birational morphism of
normal varieties. "Non-integral coefficient" is `Int.fract (P.coeff F) ≠ 0`; "component of
`g⁻¹_*Θ`" is membership in the support of `Mori.inverseTransformDivisor g Θ`, and "`g`-exceptional"
is `Mori.RationalMap.IsExceptional` for `g` viewed as a rational map.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Non-integral coefficients of `g^*P'` lie on the exceptional locus or on `g⁻¹_*Θ`.** Let
`X` be a normal variety, `N`, `K` divisors and `Θ` an `ℝ`-divisor on `X` with `P' = N - K - Θ`
`ℝ`-Cartier, `g : W ⟶ X` a proper birational morphism from a normal variety and `P = g^*P'`. Then
every prime divisor `F` of `W` along which `P` has a non-integral coefficient is `g`-exceptional or
a component of the strict transform `g⁻¹_*Θ`. -/
@[mmp "lem_bnv_roundup_fractional"]
public theorem IsRCartierPullback.isExceptional_or_mem_support_inverseTransformDivisor
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (hX : IsNormalVariety k sX)
    {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] {g : W ⟶ X}
    [IsProper g] (hW : IsNormalVariety k (g ≫ sX)) (hg : IsBirationalMorphism g)
    {N K : Divisor X} {Θ : RDivisor X} {P : RDivisor W}
    (hP : IsRCartierPullback g (Divisor.toRDivisor N - Divisor.toRDivisor K - Θ) P)
    {F : Mori.PrimeDivisor W} (hF : Int.fract (P.coeff F) ≠ 0) :
    RationalMap.IsExceptional g.toRationalMap F ∨ F ∈ (inverseTransformDivisor g Θ).support := by
  classical
  haveI := hX.1.toIsIntegral
  haveI := hX.1.toLocallyOfFiniteType
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : IsSeparated (X ↘ Limits.terminal Scheme) := by
    rw [show (X ↘ Limits.terminal Scheme) = sX ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsReduced W := inferInstance
  by_cases hex : RationalMap.IsExceptional g.toRationalMap F
  · exact Or.inl hex
  right
  have hc : ¬ 2 ≤ Order.coheight (g F.genericPoint) := by
    intro h2
    refine hex (RationalMap.isExceptional_iff.mpr fun _ => ?_)
    rw [MMP.Flips.le_closedsCodimension_iff_le_coheight,
      MMP.Flips.coe_transform_eq_closure_singleton g.toPartialMap rfl F (trivial)]
    intro x hx
    have hxy : x ≤ g F.genericPoint := specializes_iff_mem_closure.mpr hx
    exact h2.trans (Order.coheight_anti hxy)
  have hnex : ¬ IsExceptionalPrimeDivisor sX g F := fun h =>
    hc ((Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
      hX hW hg F).mp h)
  obtain ⟨E, hEF, -, htr⟩ :=
    Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
      hX g hW hg F hnex
  have hgP := transformDivisor_of_isRCartierPullback hX hW hg hP
  have h1 : P.coeff F =
      ((N.coeff E : ℤ) : ℝ) - ((K.coeff E : ℤ) : ℝ) - Θ.coeff E := by
    have := htr P
    rw [hgP] at this
    exact this.symm
  have hV : E.genericPoint ∈ biregularLocus g :=
    MMP.Spreading.mem_biregularLocus_of_coheight_le_one_of_isNormal g hg
      E.coheight_genericPoint.le
  have hinv : inverseTransformPrimeDivisor g E = some F :=
    (MMP.ProgramBaseChange.inverseTransformPrimeDivisor_eq_some_iff' g E F).2 ⟨hV, hEF⟩
  have h2 : (inverseTransformDivisor g Θ) F = Θ E :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hinv (fun E' hE' =>
      AlgebraicGeometry.PrimeDivisor.genericPoint_injective
        (((MMP.ProgramBaseChange.inverseTransformPrimeDivisor_eq_some_iff' g E' F).1 hE').2.symm.trans
          hEF)) Θ
  rw [Finsupp.mem_support_iff, h2]
  intro h0
  apply hF
  have h0' : Θ.coeff E = 0 := h0
  rw [h1, h0', sub_zero, ← Int.cast_sub]
  exact Int.fract_intCast _

end MMP.Flips
