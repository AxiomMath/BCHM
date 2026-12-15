module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs

/-!
# Base change of a log smooth scheme along a base modification

Given a log smooth `B`-scheme `(W, D_W, f)` (`IsLogSmoothOver`) and a base modification
`β : (B'', D'') ⟶ (B, D_B)` (`IsBaseModification`), the *base change* of `(W, D_W, f)` along `β`
is the normalization `W''` of the closure of `W ×_B (B'' ∖ D'')` in `W ×_B B''`, together with the
projections `g : W'' ⟶ W` and `f'' : W'' ⟶ B''` and the boundary
`D_W'' := (g⁻¹(D_W) ∪ f''⁻¹(D''))_red`.

## Main definitions

* `IsNormalizedBaseChange`: the scheme `W''` with the morphisms `g : W'' ⟶ W`,
  `f'' : W'' ⟶ B''` and the boundary `D_W''` is the base change of `(W, D_W, f)` along `β`.

## Implementation notes

* The base change is described by a characteristic predicate on `(W'', g, f'', D_W'')`, so that
  it is determined up to isomorphism over `W ×_B B''`, in the manner of
  `CategoryTheory.IsPullback`.
* Write `U := W ×_B (B'' ∖ D'')`, the preimage of the open `B'' ∖ D''` under the second
  projection `W ×_B B'' ⟶ B''`, and `j : U ⟶ W ×_B B''` for its inclusion. The normalization of
  the closure of `U` in `W ×_B B''` is the relative normalization of `W ×_B B''` in `U`,
  `AlgebraicGeometry.Scheme.Hom.normalization j`: when `U` is normal, which holds since `U` is an
  open subscheme of the log smooth scheme `W`, the integral closure of `𝒪_{W ×_B B''}` in `j_* 𝒪_U`
  is the normalization of the reduced closure of `U`. The relative normalization is defined for
  quasi-compact `j`, so quasi-compactness of `j` is part of the predicate; it holds whenever
  `W ×_B B''` is locally noetherian. Since `j` is a monomorphism it is quasi-separated, and this
  instance is supplied explicitly by `AlgebraicGeometry.instQuasiSeparatedOfMonoScheme`.
* The boundary is the reduced closed subscheme with support `g⁻¹(D_W) ∪ f''⁻¹(D'')`, that is the
  vanishing ideal `AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal` of this closed set.
* Neither log smoothness of `(W, D_W, f)` nor the axioms of a base modification are needed to
  state the definition; they are hypotheses of the results about base changes. The boundary
  `D_B` of the base does not enter.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace MMP

/-- `(W'', D_W'', f'')` with `g : W'' ⟶ W` is the *base change* of `(W, D_W, f)` along
`β : (B'', D'') ⟶ B`: writing `j` for the inclusion of the open `W ×_B (B'' ∖ D'')` into
`W ×_B B''`, `j` is quasi-compact, `W''` is identified with the normalization of `W ×_B B''`
in `W ×_B (B'' ∖ D'')` (the normalization of the closure of `W ×_B (B'' ∖ D'')`) so that `g` and
`f''` are the two projections, and `D_W''` is the reduced closed subscheme
`(g⁻¹(D_W) ∪ f''⁻¹(D''))_red`. -/
@[expose, mmp "def_tzn1_base_change"]
public def IsNormalizedBaseChange {B W B'' W'' : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (β : B'' ⟶ B) (D'' : Mori.Divisor B'') (g : W'' ⟶ W)
    (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData) : Prop :=
  ∃ (_ : QuasiCompact (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι)
    (e : W'' ≅ @Scheme.Hom.normalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι _
      (instQuasiSeparatedOfMonoScheme _)),
    e.hom ≫ @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι _
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.fst f β = g ∧
    e.hom ≫ @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι _
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.snd f β = f'' ∧
    DW'' = Scheme.IdealSheafData.vanishingIdeal
      (DW.support.preimage g.continuous ⊔ D''.supp.preimage f''.continuous)

end MMP
