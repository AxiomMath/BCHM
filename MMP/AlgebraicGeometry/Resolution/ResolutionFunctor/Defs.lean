module
public import MMP.AlgebraicGeometry.Resolution.Principalization

/-!
# Resolution functors

A *resolution functor* over a field `k` is a rule `𝓑𝓡` assigning to every disjoint union of
varieties `X` over `k` a blow-up sequence `𝓑𝓡(X) = (X_i, Z_i)_{i ≤ r}` starting with `X`, each
`X_{i+1} = B_{Z_i}X_i` the blow-up of `X_i` along `Z_i`, with composite `Π : X_r → X`, such that

* `X_r` is smooth over `k`;
* `Π` restricts to an isomorphism `Π⁻¹(X_sm) → X_sm` over the smooth locus of `X`;
* for every `d ≥ 0` and every smooth morphism `h : Y → X` of `k`-schemes of relative dimension
  `d` between disjoint unions of varieties over `k`, `𝓑𝓡(Y) = (h^*𝓑𝓡(X))^red`, and
  `𝓑𝓡(Y) = h^*𝓑𝓡(X)` when `h` is surjective.

Kollár [kollar2007] proves that resolution functors exist over every field of characteristic `0`.

## Main definitions

* `ResolutionFunctor`: resolution functors over a field `k`.

## Implementation notes

Kollár [kollar2007] works with varieties over `ℂ`; `ResolutionFunctor` is stated over an arbitrary
field `k`. A scheme over `k` is a scheme `X` with a morphism `s_X : X ⟶ Spec k`; a morphism of
`k`-schemes `h : Y ⟶ X` makes `Y` a `k`-scheme by `h ≫ s_X`.

A smooth morphism `h` of relative dimension `d`, that is, a smooth morphism with `Ω_{Y/X}` finite
locally free of rank `d`, is a morphism satisfying
`AlgebraicGeometry.SmoothOfRelativeDimension d h`.

A blow-up sequence over `X` is a term of `ClosedBlowupSequence X`, in which each `X_{i+1}` is the
blow-up `B_{Z_i}X_i` of `X_i` along the ideal sheaf of `Z_i`. The composite `Π` is
`ClosedBlowupSequence.toBase`, the pullback `h^*𝐁` of a blow-up sequence `𝐁` is
`ClosedBlowupSequence.pullback`, and its reduction `𝐁^red` is `ClosedBlowupSequence.reduction`. The
smooth locus `X_sm` is `smoothLocus s_X`, and the isomorphism over `X_sm` is `IsIso (Π ∣_ X_sm)`.

## References

* [J. Kollár, *Lectures on resolution of singularities*][kollar2007]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Resolution

/-- A *resolution functor* over a field `k`: an assignment `𝓑𝓡` of a blow-up sequence
`𝓑𝓡(X) = (X_i, Z_i)_{i ≤ r}` starting with `X` to every disjoint union of varieties `X` over `k`,
with composite `Π : X_r → X`, such that `X_r` is smooth over `k`, `Π` is an isomorphism over the
smooth locus `X_sm`, and for every smooth morphism `h : Y → X` of `k`-schemes of relative
dimension `d` between disjoint unions of varieties, `𝓑𝓡(Y) = (h^*𝓑𝓡(X))^red`, and
`𝓑𝓡(Y) = h^*𝓑𝓡(X)` if `h` is surjective. -/
@[mmp "def_tsr_res2_resolution_functor"]
public structure ResolutionFunctor (k : Type u) [Field k] where
  /-- The blow-up sequence `𝓑𝓡(X)` of a disjoint union of varieties `X` over `k`. -/
  toFun : ∀ {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)), IsDisjointUnionOfVarieties sX →
    ClosedBlowupSequence X
  /-- The last scheme `X_r` of `𝓑𝓡(X)` is smooth over `k`. -/
  isSmoothScheme_toBase_comp : ∀ {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (hX : IsDisjointUnionOfVarieties sX), IsSmoothScheme ((toFun sX hX).toBase ≫ sX)
  /-- The composite `Π : X_r → X` restricts to an isomorphism `Π⁻¹(X_sm) → X_sm`. -/
  isIso_toBase_restrict_smoothLocus : ∀ {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (hX : IsDisjointUnionOfVarieties sX), IsIso ((toFun sX hX).toBase ∣_ smoothLocus sX)
  /-- For a smooth morphism `h : Y → X` of relative dimension `d` between disjoint unions of
  varieties over `k`, `𝓑𝓡(Y) = (h^*𝓑𝓡(X))^red`. -/
  toFun_eq_reduction_pullback : ∀ {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (hX : IsDisjointUnionOfVarieties sX) (h : Y ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d h]
    (hY : IsDisjointUnionOfVarieties (h ≫ sX)),
    toFun (h ≫ sX) hY = ((toFun sX hX).pullback h).reduction
  /-- For a surjective smooth morphism `h : Y → X` of relative dimension `d` between disjoint
  unions of varieties over `k`, `𝓑𝓡(Y) = h^*𝓑𝓡(X)`. -/
  toFun_eq_pullback : ∀ {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (hX : IsDisjointUnionOfVarieties sX) (h : Y ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d h]
    [Surjective h] (hY : IsDisjointUnionOfVarieties (h ≫ sX)),
    toFun (h ≫ sX) hY = (toFun sX hX).pullback h

end MMP.Resolution
