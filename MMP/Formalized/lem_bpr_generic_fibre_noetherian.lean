module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.NoetherianFibres

/-!
# Fibres of morphisms from Noetherian schemes are Noetherian

Let `π : X ⟶ U` be a morphism of schemes and `η` the generic point of `U`. The generic fibre
`X_η = X ×_U Spec κ(η)` is `π.fiber (genericPoint U)`. When `X` is a normal complex variety, the
generic fibre is a Noetherian scheme.

More generally, the fibre `π.fiber u` over any point `u : U` is Noetherian as soon as `X` is
locally Noetherian and `π` is quasi-compact. The fibre `π.fiber u` is quasi-compact, being the base
change of `π` to the quasi-compact scheme `Spec κ(u)`. The fibre `π.fiber u` is locally Noetherian,
since over an affine open `Spec R ⊆ U` with `u` corresponding to the prime `𝔭`, an affine open
`Spec A` of `X` lying over `Spec R` contributes `Spec (A ⊗_R κ(𝔭))`, and `A ⊗_R κ(𝔭)` is a
localization of the Noetherian ring `A / 𝔭A`. Local Noetherianity of the fibre is the instance
`AlgebraicGeometry.Scheme.Hom.isLocallyNoetherian_fiber`.

## Main results

* `Mori.isNoetherian_fiber`: if `X` is locally Noetherian and `π : X ⟶ U` is quasi-compact, then
  every fibre `π.fiber u` is a Noetherian scheme. In particular the generic fibre
  `π.fiber (genericPoint U)` of a morphism from a variety is Noetherian.

## Implementation notes

[BCHM, §3.1] asserts that the generic fibre of a dominant morphism from a normal complex variety
`X` to a variety `U` is Noetherian. Quasi-compactness and local Noetherianity of `π.fiber u` hold
without dominance, normality, a base field, or genericity of `u`, so `isNoetherian_fiber` is stated
for an arbitrary point `u : U` under the hypotheses `[IsLocallyNoetherian X]` and
`[QuasiCompact π]`. A variety is Noetherian, and every morphism out of a Noetherian scheme is
quasi-compact, so `[IsLocallyNoetherian X]` and `[QuasiCompact π]` hold for every morphism of
varieties.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open AlgebraicGeometry

universe u

namespace MMP.Mori

/-- The fibre `π.fiber u` of a quasi-compact morphism `π : X ⟶ U` from a locally Noetherian scheme
is a Noetherian scheme. In particular the generic fibre `π.fiber (genericPoint U)` of a morphism
from a variety is Noetherian. -/
@[mmp "lem_bpr_generic_fibre_noetherian"]
public theorem isNoetherian_fiber {X U : Scheme.{u}} [IsLocallyNoetherian X] (π : X ⟶ U)
    [QuasiCompact π] (u : U) : IsNoetherian (π.fiber u) :=
  ⟨⟩

end MMP.Mori
