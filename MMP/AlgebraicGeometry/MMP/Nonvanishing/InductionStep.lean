module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Absolute
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.AbsoluteOfRelative
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.GenericFibreReduction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.GenericFibre.EffectivityLift
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.GenericFibre.Noetherian
public import MMP.AlgebraicGeometry.GenericFibre.Integral

/-!
# Non-vanishing in dimension `n` from special finiteness and lower-dimensional non-vanishing

If special finiteness (`SpecialFiniteness`) and existence of log terminal models
(`ExistenceOfLogTerminalModels`) hold in dimension `n`, and non-vanishing (`Nonvanishing`) holds in
every dimension `d < n`, then non-vanishing holds in dimension `n`.

Given a projective morphism `π : X ⟶ U` to a normal projective variety and a klt pair `(X, Δ)`
with `Δ` big over `U` and `K_X + Δ` pseudo-effective over `U`, the morphism `π` is surjective and
`X` is projective. Absolute non-vanishing holds in the relative dimension `d = dim X - dim U`: from
special finiteness and existence of log terminal models when `d = n`, and from non-vanishing in
dimension `d` when `d < n`. Non-vanishing on the generic fibre of `π` follows, and since `U` is
quasi-projective it spreads out to an `ℝ`-divisor `D ≥ 0` on `X` with `K_X + Δ ∼_{ℝ,U} D`.

## Main results

* `BCHM.SpecialFiniteness.nonvanishing`: special finiteness and existence of log terminal models in
  dimension `n`, together with non-vanishing in every dimension `d < n`, imply non-vanishing in
  dimension `n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.SpecialFiniteness

open MMP.Mori MMP.Flips

/-- If special finiteness (`SpecialFiniteness`) and existence of log terminal models
(`ExistenceOfLogTerminalModels`) hold in dimension `n`, and non-vanishing (`Nonvanishing`) holds in
every dimension `d < n`, then non-vanishing holds in dimension `n`. -/
@[mmp "lem_bnv_c_to_d"]
public theorem nonvanishing {n : ℕ} (hB : SpecialFiniteness n)
    (hC : ExistenceOfLogTerminalModels n) (hD : ∀ d < n, Nonvanishing d) :
    Nonvanishing n := by
  intro U sU _ hU X sX _ _ _ _ _ π hπ hπs K Δ hklt hbig hpsef
  classical
  obtain ⟨-, hdom, a, b, ha, hb, -⟩ := id hbig
  haveI : IsDominant π := hdom
  haveI hpπ : IsProper π := AlgebraicGeometry.IsProjective.isProper hπ
  haveI : Surjective π := inferInstance
  have hUproj : AlgebraicGeometry.IsProjectiveVariety ℂ sU := hU
  haveI : IsIntegral U := hUproj.toIsIntegral
  have hXdim : topologicalKrullDim X = n := hklt.2.1.topologicalKrullDim_eq
  have han : a = n := by
    rw [ha] at hXdim
    exact_mod_cast hXdim
  subst han
  haveI : IsIntegral (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsNormal (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isNormal_fiber_genericPoint π
  haveI : IsNoetherian (π.fiber (genericPoint U)) := MMP.Mori.isNoetherian_fiber π (genericPoint U)
  haveI : IsDominant (π.fiberι (genericPoint U)) :=
    Helpers_lem_bfd_geometric_generic_fibre_klt.isDominant_of_map_genericPoint_eq _
      (MMP.Scheme.Hom.fiberι_genericPoint_eq_and_isIso_stalkMap π).1
  haveI : TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U)) := inferInstance
  haveI : IrreducibleSpace (π.fiber (genericPoint U)) := inferInstance
  haveI : IsLocallyNoetherian (π.fiber (genericPoint U)) := inferInstance
  haveI : CompactSpace (π.fiber (genericPoint U)) := inferInstance
  haveI : MMP.Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hXproj : AlgebraicGeometry.IsProjectiveVariety ℂ sX := MMP.Mori.IsProjectiveVariety.of_isProjective hUproj hπ hπs
  have hAN : AbsoluteNonvanishing (a - b) := by
    by_cases h : a - b < a
    · exact (hD _ h).absoluteNonvanishing
    · have : a - b = a := by omega
      rw [this]
      exact absoluteNonvanishing hB hC
  obtain ⟨B', hB', m, s, χ, h⟩ :=
    AbsoluteNonvanishing.exists_nonneg_restrictAlong_fiberι_sub_eq_sum hXproj hUproj hπ hπs hb
      hklt hbig hpsef hAN
  exact MMP.Mori.RDivisor.exists_nonneg_rLinearlyEquivalentOver_of_restrictAlong_fiber sU π hπ _ B' hB' s χ h

end MMP.BCHM.SpecialFiniteness
