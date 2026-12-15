module
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationBijective

/-!
# Étale morphisms induce isomorphisms of henselized local rings

Let `g : X ⟶ Y` be a morphism of schemes over an algebraically closed field `k`, with `X` locally
of finite type over `k`, and let `x ∈ X` be a closed point. If `g` is étale, then the map from a
henselization of the stalk `𝒪_{Y, g x}` to a henselization of the stalk `𝒪_{X, x}` induced by `g`
is an isomorphism.

## Main results

* `bijective_henselizationMap_of_etale`: every ring homomorphism between henselizations of
  `𝒪_{Y, g x}` and `𝒪_{X, x}` compatible with the stalk map `g^♯ : 𝒪_{Y, g x} ⟶ 𝒪_{X, x}` is
  bijective.

## Implementation notes

* The base field `k` is an arbitrary algebraically closed field, only `X` is assumed locally of
  finite type over `k`, and `g` is assumed étale everywhere; since the étale locus is open, the
  case of a morphism étale at `x` reduces to this one.
* A henselization of a local ring `R` is a local ring `Rʰ` with
  `IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rʰ`. The map of henselizations is
  any ring homomorphism compatible with the stalk map; the universal property of henselization
  provides such a map.

## References

* [Stacks Project, Tags 04GS, 04GV]
-/

universe u v w

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **Étale maps induce isomorphisms of henselizations.** Let `g : X ⟶ Y` be an étale morphism
of `k`-schemes, `k` algebraically closed and `X` locally of finite type over `k`, and let `x ∈ X`
be a closed point. If `Hy` and `Hx` are henselizations of `𝒪_{Y, g x}` and `𝒪_{X, x}`, then every
ring homomorphism `φ : Hy →+* Hx` compatible with the stalk map `g^♯ : 𝒪_{Y, g x} ⟶ 𝒪_{X, x}` is
bijective. -/
@[mmp "lem_tzn1_qt_etale_local_rings"]
public theorem bijective_henselizationMap_of_etale {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] (g : X ⟶ Y) [Etale g] (hg : g ≫ sY = sX)
    {x : X} (hx : IsClosed ({x} : Set X))
    (Hy : Type v) [CommRing Hy] [IsLocalRing Hy] [Algebra (Y.presheaf.stalk (g x)) Hy]
    [IsLocalRing.IsHenselization (Y.presheaf.stalk (g x))
      (IsLocalRing.ResidueField (Y.presheaf.stalk (g x))) Hy]
    (Hx : Type w) [CommRing Hx] [IsLocalRing Hx] [Algebra (X.presheaf.stalk x) Hx]
    [IsLocalRing.IsHenselization (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) Hx]
    (φ : Hy →+* Hx)
    (hφ : φ.comp (algebraMap (Y.presheaf.stalk (g x)) Hy) =
      (algebraMap (X.presheaf.stalk x) Hx).comp (g.stalkMap x).hom) :
    Function.Bijective φ :=
  MMP.bijective_of_isHenselization_of_etale sX sY g hg hx Hy Hx φ hφ

end MMP
