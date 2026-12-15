module
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificIdeal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs

/-!
# The torific blow-up

Let `k` be a field, `M` a commutative monoid, and let the diagonalizable group `T = Spec k[M]` act
on a `k`-scheme `Z` with a good quotient `π : Z → Y`. Let `S = (l_i)_{i ∈ ι}` be a finite family of
characters `l_i ∈ M` forming a torific family, and `𝓘_S` the torific ideal (`torificIdeal`). Let
`B` be a scheme and `(Z, D_Z, f)` a log smooth `B`-scheme (`IsLogSmoothOver`), with boundary
`D_Z ⊆ Z` and structure morphism `f : Z → B`. Let `b : Z^tor → Z` be the normalized blow-up of `Z`
along `𝓘_S`, that is, the normalization of `Bl_{𝓘_S} Z` followed by the blow-up map
(`normalizedBlowUp`). The *torific blow-up* is the triple `(Z^tor, D^tor, f ∘ b)`, where
`D^tor = (b⁻¹(D_Z) ∪ b⁻¹(V(𝓘_S)))_red`.

## Main definitions

* `torificBoundary`: the boundary `D^tor` of the torific blow-up, an ideal sheaf on `Z^tor`.

## Implementation notes

* The `k`-scheme `Z` is `X.left` for `X : Over (Spec k)` carrying an action of `T`, the family `S`
  is `l : ι → M`, and the boundary `D_Z` is the ideal sheaf `DZ : X.left.IdealSheafData`.
* The scheme `Z^tor` and the morphism `b` are those of `normalizedBlowUp` applied to
  `torificIdeal X π l`, and the structure morphism of the torific blow-up is the composite `b ≫ f`.
  The boundary does not depend on `f`.
* Closed subschemes are recorded by their ideal sheaves. The inverse image `b⁻¹(W)` of a closed
  subscheme is `AlgebraicGeometry.Scheme.IdealSheafData.comap`, the union of two closed subschemes
  is the infimum of their ideals, and the reduced closed subscheme with the same support is the
  radical. So `D^tor` is `(D_Z.comap b ⊓ (𝓘_S).comap b).radical`.
* The normalization of `Bl_{𝓘_S} Z` [Stacks, Tag 035E] is formed under the hypothesis `hI` of
  `torificBoundary`, that every quasi-compact open of the blow-up has finitely many irreducible
  components. The construction does not require `π` to be a good quotient, `S` to be a torific
  family or `(Z, D_Z, f)` to be log smooth.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.3
* [The Stacks project, Tag 035E]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The boundary `D^tor = (b⁻¹(D_Z) ∪ b⁻¹(V(𝓘_S)))_red` of the *torific blow-up* of `Z = X.left`
with boundary `D_Z = DZ`, where `𝓘_S = torificIdeal X π l` is the torific ideal and
`b = normalizedBlowUp 𝓘_S hI : Z^tor ⟶ Z` is the normalization of `Bl_{𝓘_S} Z` followed by the
blow-up map. It is the radical of the ideal sheaf `D_Z 𝒪_{Z^tor} ⊓ 𝓘_S 𝒪_{Z^tor}` on `Z^tor`. -/
@[mmp "def_tzn1_qt_torific_blowup"]
public noncomputable def torificBoundary {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} (π : X.left ⟶ Y) {ι : Type*} [Fintype ι] (l : ι → M)
    (hI : ∀ U : (blowUp (torificIdeal X π l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal X π l))) → (irreducibleComponents U).Finite)
    (DZ : X.left.IdealSheafData) :
    (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (torificIdeal X π l)) hI).IdealSheafData :=
  (DZ.comap (normalizedBlowUp (torificIdeal X π l) hI) ⊓
    (torificIdeal X π l).comap (normalizedBlowUp (torificIdeal X π l) hI)).radical

end MMP

end
