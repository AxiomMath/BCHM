module
public import MMP.AlgebraicGeometry.DiagonalizableAction.ActionGrading

/-!
# Monoid gradings of an algebra are actions of a diagonalizable group scheme

Let `M` be a commutative monoid, `k` a field and `D(M) = Spec k[M]` the diagonalizable group
scheme over `k` with character monoid `M`. Let `A` be a commutative `k`-algebra with an
`M`-grading, a decomposition `A = ⨁_χ A^{(χ)}` into `k`-subspaces with `1 ∈ A^{(0)}` and
`A^{(χ)} A^{(ψ)} ⊆ A^{(χ + ψ)}`. Then `Spec` of the coaction `c : A → k[M] ⊗_k A`,
`a ↦ ∑_χ χ ⊗ a_χ`, is an action of `D(M)` on `Spec A` whose graded pieces `A_χ`
(`homogeneousSections`) are exactly the subspaces `A^{(χ)}`.

## Main results

* `exists_modObj_forall_mem_homogeneousSections_iff`: every `M`-grading of a `k`-algebra `A` is
  the family of graded pieces of an action of `Spec k[M]` on `Spec A`.

## Implementation notes

* An `M`-grading of `A` is a family `𝒜 : M → Submodule k A` with `DirectSum.IsInternal 𝒜` and
  `SetLike.GradedMonoid 𝒜`, the data of a `GradedAlgebra 𝒜`.
* An action of `Spec k[M]` on `Spec A` is a `CategoryTheory.ModObj` structure of `Spec k[M]`,
  a monoid object of `Over (Spec k)`, on `Spec A` viewed over `Spec k`; graded pieces are sections
  over `⊤`, identified with `A` through `AlgebraicGeometry.Scheme.ΓSpecIso`.
* [abramovichkaru2000] works over `ℂ` with `M = X(H)` the character group of a finite subgroup `H`
  of a torus; `exists_modObj_forall_mem_homogeneousSections_iff` allows any field `k` and any
  commutative monoid `M`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][abramovichkaru2000]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Gradings by the character group are actions.** Let `A` be a commutative `k`-algebra with an
`M`-grading `A = ⨁_χ 𝒜 χ` by `k`-subspaces, `1 ∈ 𝒜 0`, `𝒜 χ * 𝒜 ψ ⊆ 𝒜 (χ + ψ)`. Then there is an
action of `Spec k[M]` on `Spec A` whose sections homogeneous of degree `χ` are exactly `𝒜 χ`. -/
@[mmp "lem_tzn1_qt_drop_units_grading_action"]
public theorem exists_modObj_forall_mem_homogeneousSections_iff {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] [DecidableEq M] {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : M → Submodule k A) (h𝒜 : DirectSum.IsInternal 𝒜) [SetLike.GradedMonoid 𝒜] :
    ∃ _ : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k))),
      ∀ (χ : M) (a : A), (Scheme.ΓSpecIso (.of A)).inv a ∈
        homogeneousSections χ ((Spec (.of A)).asOver (Spec (.of k))) ⊤ ↔ a ∈ 𝒜 χ := by
  have hr := (homogeneousSections_injective_and_range_eq (k := k) (M := M) A).2
  have hmem : (fun χ => (𝒜 χ).toAddSubgroup) ∈ Set.range
      (fun (act : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))) (χ : M) =>
        (@homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k))) act ⊤).map
          (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom) := by
    rw [hr]
    exact ⟨𝒜, fun _ => rfl, h𝒜, inferInstance⟩
  obtain ⟨act, hact⟩ := hmem
  refine ⟨act, fun χ a => ?_⟩
  have h := congrFun hact χ
  have h2 : a ∈ (𝒜 χ) ↔ a ∈ (𝒜 χ).toAddSubgroup := Iff.rfl
  rw [h2, ← h]
  constructor
  · exact fun hx => ⟨_, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    have : (Scheme.ΓSpecIso (.of A)).inv ((Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom x) = x :=
      by simp
    rw [this]
    exact hx

end MMP

end
