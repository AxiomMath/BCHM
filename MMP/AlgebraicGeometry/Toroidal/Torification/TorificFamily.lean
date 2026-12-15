module
public import MMP.AlgebraicGeometry.DiagonalizableAction.PointStabilizer

/-!
# Torific families of characters

For a diagonalizable group `T = Spec k[M]` acting on a `k`-scheme `X`, a *torific family* for
`X` is a finite family `(l_j)` of nonzero characters `l_j ∈ M` with `∑_j l_j = 0` such that for
every closed point `z ∈ X` and every nontrivial character `ψ` of the stabilizer `T_z` some `l_j`
restricts to `ψ` on `T_z`. When `T` is a split torus of rank `n`, the character lattice `M` is
`ℤⁿ`.

## Main definitions

* `IsTorificFamily X l`: the family `l : ι → M` of characters of `T = Spec k[M]` is a torific
  family for the `k`-scheme `X` with its `T`-action.

## Implementation notes

* The action is a `CategoryTheory.ModObj` of `T` on `X : Over (Spec k)`, a closed point is a
  `k`-point `𝟙_ ⟶ X`, and `T_z` is `pointStabilizer T X z`, a subgroup of the group `T(k)` of
  `k`-points of `T`.
* The value `χ(t)` of a character `χ ∈ M` at `t ∈ T(k)` is the pullback along `t` of the monomial
  `χ ∈ k[M]`, an element of `Γ(Spec k, ⊤) ≅ k`, and a character of `T_z` is a group homomorphism
  `T_z →* Γ(Spec k, ⊤)ˣ`.
* The finite sequence `(l_j)` is a family indexed by a finite type `ι`; repetitions are allowed.
* The stabilizers `T_z` are not assumed to be finite: the condition makes sense for every action.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.2
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-- A family `l : ι → M` of characters of `T = Spec k[M]`, indexed by a finite type, is a
*torific family* for the `k`-scheme `X` with a `T`-action if every `l j` is nonzero,
`∑ j, l j = 0`, and for every `k`-point `z` of `X` and every nontrivial character
`ψ : T_z →* kˣ` of its stabilizer there is `j` with `l j` restricting to `ψ` on `T_z`. -/
@[mmp "def_tzn1_qt_torific_set"]
public structure IsTorificFamily {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {ι : Type*} [Fintype ι] (l : ι → M) : Prop where
  /-- Every character of the family is nonzero. -/
  ne_zero : ∀ j, l j ≠ 0
  /-- The family is balanced: its characters sum to zero. -/
  sum_eq_zero : ∑ j, l j = 0
  /-- Every nontrivial character of the stabilizer `T_z` of a `k`-point `z` is the restriction
  of some `l j`. -/
  exists_restrict_eq : ∀ (z : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (ψ : pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X z →*
      (Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤))ˣ),
    ψ ≠ 1 → ∃ j, ∀ h : pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver
        (Spec (.of k))) X z,
      h.1.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M (l j))) = (ψ h : Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤))

end MMP
