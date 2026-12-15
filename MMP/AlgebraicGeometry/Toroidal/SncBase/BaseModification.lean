module

public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective

/-!
# Base modifications of SNC bases

This file defines base modifications between SNC bases over a field `k` (`IsSNCBase`). For SNC
bases `(B, D_B)` and `(B'', D'')`, a *base modification* `(B'', D'') ⟶ (B, D_B)` is a projective
birational `k`-morphism `β : B'' ⟶ B` such that `β⁻¹(D_B) ⊆ D''`, the image `β(B'' ∖ D'')` is open
in `B`, and the restriction `β⁻¹(β(B'' ∖ D'')) ⟶ β(B'' ∖ D'')` is an isomorphism.

## Main definitions

* `IsBaseModification`: `β : (B'', D'') ⟶ (B, D_B)` is a base modification.

## Implementation notes

The bases `B` and `B''` are `k`-schemes with structure morphisms `sB : B ⟶ Spec k` and
`sB'' : B'' ⟶ Spec k`, for an arbitrary field `k`. The morphism `β` is required to be a morphism
over `k`, that is `β ≫ sB = sB''`. The divisors `D_B` and `D''` are reduced, so the containment
`β⁻¹(D_B) ⊆ D''` and the complement `B'' ∖ D''` are expressed through their supports
`Mori.DivisorWithCoeffs.supp`. Projectivity is `IsGrothendieckProjective`, birationality is
`Mori.IsBirationalMorphism`, and for an open subset `V` of `B`, "`β` is an isomorphism over `V`" is
`Mori.IsBiregular β V`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273, [arXiv:alg-geom/9707012](https://arxiv.org/abs/alg-geom/9707012).
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- `β : B'' ⟶ B` is a *base modification* `(B'', D'') ⟶ (B, D_B)` of SNC bases over `k`:
`(B, D_B)` and `(B'', D'')` are SNC bases, `β` is a projective birational `k`-morphism with
`β⁻¹(D_B) ⊆ D''`, the image `β(B'' ∖ D'')` is open in `B`, and `β` is an isomorphism over it. -/
@[mmp "def_tzn1_base_modification"]
public structure IsBaseModification {k : Type u} [Field k] {B B'' : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (sB'' : B'' ⟶ Spec (.of k)) (D_B : Mori.Divisor B)
    (D'' : Mori.Divisor B'') (β : B'' ⟶ B) : Prop where
  /-- `(B, D_B)` is an SNC base. -/
  isSNCBase : IsSNCBase sB D_B
  /-- `(B'', D'')` is an SNC base. -/
  isSNCBase_source : IsSNCBase sB'' D''
  /-- `β` is a morphism over `k`. -/
  comp_eq : β ≫ sB = sB''
  /-- `β` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective β
  /-- `β` is birational. -/
  isBirationalMorphism : Mori.IsBirationalMorphism β
  /-- `β⁻¹(D_B) ⊆ D''`. -/
  preimage_supp_subset : β ⁻¹' (D_B.supp : Set B) ⊆ D''.supp
  /-- The image `β(B'' ∖ D'')` is open in `B`. -/
  isOpen_image_compl_supp : IsOpen (β '' (D''.supp : Set B'')ᶜ)
  /-- `β` is an isomorphism over the open `β(B'' ∖ D'')`. -/
  isBiregular : Mori.IsBiregular β ⟨β '' (D''.supp : Set B'')ᶜ, isOpen_image_compl_supp⟩

end MMP
