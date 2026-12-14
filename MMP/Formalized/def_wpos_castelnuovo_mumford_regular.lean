module
public import MMP.AlgebraicGeometry.ProjectiveBundle.VectorBundles

/-!
# Castelnuovo–Mumford regularity

Let `X` be a scheme, `B` an `𝒪_X`-module and `m` an integer. An `𝒪_X`-module `𝓕` is *`m`-regular
with respect to `B`* if `Hⁱ(X, 𝓕 ⊗ B^{⊗(m - i)}) = 0` for every integer `i > 0`.

## Main definitions

* `IsCastelnuovoMumfordRegular`: `IsCastelnuovoMumfordRegular B m 𝓕` says that the `𝒪_X`-module `𝓕`
  is `m`-regular with respect to the `𝒪_X`-module `B`.

## Implementation notes

* Sheaf cohomology `Hⁱ(X, -)` is the `i`-th right derived functor of global sections `Γ(X, -)` on
  `𝒪_X`-modules.
* Integer tensor powers `B^{⊗n}` are `tensorZPow B n`; for `n < 0` `B^{⊗n}` is a tensor power of
  the dual `B^∨`, the inverse of `B` when `B` is invertible.
* `IsCastelnuovoMumfordRegular` is stated for an arbitrary scheme `X` and arbitrary `𝒪_X`-modules
  `B` and `𝓕`. The classical setting is a projective variety `X`, a coherent sheaf `𝓕` and an
  ample, globally generated line bundle `B`.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry I*][lazarsfeld2004], Definition 1.8.4
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory

open MMP.Intersection.Scheme.Modules (tensorZPow)

namespace MMP.Cohomology

/-- An `𝒪_X`-module `𝓕` is *`m`-regular with respect to `B`* if `Hⁱ(X, 𝓕 ⊗ B^{⊗(m - i)}) = 0` for
every integer `i > 0`, where `Hⁱ(X, -)` is the `i`-th right derived functor of global sections
on `𝒪_X`-modules. -/
@[expose, mmp "def_wpos_castelnuovo_mumford_regular"]
public def IsCastelnuovoMumfordRegular {X : Scheme.{u}} (B : X.Modules) (m : ℤ) (𝓕 : X.Modules) :
    Prop :=
  ∀ i : ℕ, 0 < i →
    IsZero (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived i).obj
      (𝓕 ⊗ tensorZPow B (m - i) : X.Modules))

end MMP.Cohomology
