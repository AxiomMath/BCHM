module
public import MMP.AlgebraicGeometry.GenericFibre.SteinField

/-!
# The geometric generic fibre of a morphism

Let `π : X ⟶ U` be a morphism of schemes with `U` irreducible, with generic point `η`, let
`X_η = π.fiber η` be its generic fibre and `K' = Γ(X_η, 𝒪_{X_η})` its Stein field
`AlgebraicGeometry.Scheme.Hom.steinField`, so that `X_η` lies over `Spec K'` through the canonical
morphism `X_η ⟶ Spec K'`. Given a ring homomorphism `ι : K' → R`, the *geometric generic fibre*
of `π` along `ι` is the base change `Y = X_η ×_{Spec K', ι} Spec R`. It is a scheme over `R`
through its second projection `pullback.snd`, and it comes with its first projection
`q = pullback.fst : Y ⟶ X_η`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.geometricGenericFibre`: the base change of the generic fibre of
  `π` along a ring homomorphism out of the Stein field of `π`.

## Implementation notes

The source takes `π` a surjective projective morphism of normal complex projective varieties,
`R = ℂ` and `ι` a field embedding of `K'` into `ℂ` with `ℂ` algebraic over `ι(K')`. None of these
hypotheses is needed to form the fibre product, so the definition only asks that `U` be
irreducible (for the generic point to exist) and that `ι` be a ring homomorphism into an arbitrary
commutative ring `R`. The structure morphism over `Spec R` is `pullback.snd`, and the projection
`q : Y ⟶ X_η` is `pullback.fst`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The *geometric generic fibre* of `π : X ⟶ U` along a ring homomorphism
`ι : π.steinField →+* R` out of its Stein field: the fibre product
`X_η ×_{Spec K', ι} Spec R` of the generic fibre `X_η = π.fiber (genericPoint U)`, lying over
`Spec K'` by `X_η.toSpecΓ`, with `Spec R`. It lies over `Spec R` by `pullback.snd`, and its
projection to the generic fibre is `pullback.fst`. -/
@[mmp "def_bfd_geometric_generic_fibre"]
public abbrev geometricGenericFibre {X U : Scheme.{u}} [IrreducibleSpace U] (π : X ⟶ U)
    {R : Type u} [CommRing R] (ι : π.steinField →+* R) : Scheme.{u} :=
  pullback (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))

end AlgebraicGeometry.Scheme.Hom

end
