module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import MMP.AlgebraicGeometry.ProjectiveSpace.ProjComparison
public import MMP.Helpers.lem_tzn1_lg_equivariant_embedding_segre
public import MMP.Helpers.lem_tzn1_lg_equivariant_embedding_segre_permutation
public import MMP.Helpers.lem_tzn1_lg_equivariant_embedding_projective
public import MMP.Formalized.lem_tzn1_lg_equivariant_embedding_segre_closed
public import MMP.Formalized.lem_tzn1_lg_equivariant_embedding_segre_permutation

/-!
# Equivariant embeddings of projective varieties by permutations of coordinates

Let `Z` be a projective scheme over a field `k` and let a finite group `G` act on `Z` by
`k`-automorphisms. Then there are a finite set `Λ` with a right action `(I, γ) ↦ I <• γ` of `G`
and a closed immersion `j : Z ⟶ ℙ^Λ_k = Proj k[y_I : I ∈ Λ]` over `k` such that
`j ∘ γ = Proj(φ_γ) ∘ j` for every `γ ∈ G`, where `φ_γ` is the graded `k`-algebra automorphism
`y_I ↦ y_{I <• γ}` of `k[y_I]`. In other words `G` acts on `ℙ^Λ` by permutations of the
coordinates, and `j` is `G`-equivariant.

The embedding is the composite of `z ↦ (j₀(γ z))_γ : Z ⟶ (ℙ^M)^G`, for a closed immersion
`j₀ : Z ⟶ ℙ^M`, with the Segre embedding `(ℙ^M)^G ⟶ ℙ^Λ`, `Λ = G → {0, …, M}`; the action of
`δ ∈ G` permutes the factors of `(ℙ^M)^G` by `γ ↦ γ δ`, hence permutes the Segre coordinates.

## Main results

* `Mori.exists_isClosedImmersion_projSpace_comp_eq_comp_proj_map`: the equivariant closed
  immersion into a projective space on which `G` acts by permuting the coordinates.

## Implementation notes

* [Włodarczyk] works over `ℂ` with `Z` a projective variety. Here `k` is any field and only
  the projectivity of the structure morphism `sZ : Z ⟶ Spec k` is assumed, as
  `AlgebraicGeometry.IsProjectiveMorphism sZ` (a closed immersion into `ℙ^N_k` over `k`).
* The action of `G` is a group homomorphism `ρ : G →* Aut (Over.mk sZ)`, so each `ρ γ` is an
  automorphism of the `k`-scheme `Z`. In `Aut` the product `γ * δ` has underlying morphism
  `(ρ δ).hom ≫ (ρ γ).hom`, which is the law `(γ δ) z = γ (δ z)`.
* A right action of `G` on `Λ` is a `MulAction Gᵐᵒᵖ Λ`; `I <• γ` is `MulOpposite.op γ • I`.
* The closed immersion `j` is a morphism over `k`, as are all morphisms in [Włodarczyk].
* The graded automorphism `φ_γ` is characterised by its values on constants and on variables,
  together with the condition that makes `Proj.map φ_γ` defined; the conclusion holds for every
  such `φ_γ` (one exists: the renaming of variables by `I ↦ I <• γ`).

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Intersection

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace MMP.Mori

open Helpers_lem_tzn1_lg_equivariant_embedding_projective

/-- **Equivariant embeddings by permutations of coordinates.** Let `Z` be a projective scheme
over a field `k`, with structure morphism `sZ`, and let a finite group `G` act on `Z` by
`k`-automorphisms through `ρ : G →* Aut (Over.mk sZ)`. Then there are a finite type `Λ` with a
right action `(I, γ) ↦ I <• γ` of `G` and a closed immersion `j : Z ⟶ ℙ^Λ_k` over `k` such that
for every `γ ∈ G` and every graded `k`-algebra endomorphism `φ` of `k[y_I : I ∈ Λ]` with
`φ (y_I) = y_{I <• γ}`, `γ ≫ j = j ≫ Proj.map φ`. -/
@[mmp "lem_tzn1_lg_equivariant_embedding_projective"]
public theorem exists_isClosedImmersion_projSpace_comp_eq_comp_proj_map {k : Type u} [Field k]
    {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} (hZ : IsProjectiveMorphism sZ)
    {G : Type v} [Group G] [Finite G] (ρ : G →* Aut (Over.mk sZ)) :
    ∃ (Λ : Type u) (_ : Finite Λ) (_ : MulAction Gᵐᵒᵖ Λ) (j : Z ⟶ ProjSpace k Λ),
      IsClosedImmersion j ∧ j ≫ ProjSpace.toSpec k Λ = sZ ∧
      ∀ (γ : G)
        (φ : MvPolynomial.homogeneousSubmodule Λ k →+*ᵍ MvPolynomial.homogeneousSubmodule Λ k)
        (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule Λ k) ≤
          HomogeneousIdeal.map φ
            (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule Λ k))),
        (∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) →
        (∀ I : Λ, φ (MvPolynomial.X I) = MvPolynomial.X (MulOpposite.op γ • I)) →
        (ρ γ).asIso.hom.left ≫ j = j ≫ Proj.map φ hφ := by
  classical
  obtain ⟨n, i, hi, hiS⟩ := hZ
  let ι : Type u := ULift.{u} (Fin (n + 1))
  let j₀ : Z ⟶ ProjSpace k ι := i ≫ (ProjSpace.isoProjectiveSpaceOver k n).inv
  have hj₀ : IsClosedImmersion j₀ := inferInstance
  have hj₀S : j₀ ≫ ProjSpace.toSpec k ι = sZ := by
    rw [← ProjSpace.isoProjectiveSpaceOver_hom_over k n]
    simp only [j₀, Category.assoc, Iso.inv_hom_id_assoc]
    exact hiS
  let S : Type u := ULift.{u} (Fin (Nat.card G))
  let e : S ≃ G := Equiv.ulift.trans (Finite.equivFin G).symm
  obtain ⟨s, hs₀, hsU, hs⟩ := exists_segre_over k S ι
  have hsC : IsClosedImmersion s :=
    isClosedImmersion_of_segre (R := k) (S := S) (ι := fun _ => ι) s hs₀ hsU
      (fun I K => hs I K)
  have hρS : ∀ g : G, (ρ g).asIso.hom.left ≫ sZ = sZ := fun g => by
    simpa using Over.w (ρ g).asIso.hom
  have hgS : ∀ σ : S, ((ρ (e σ)).asIso.hom.left ≫ j₀) ≫ ProjSpace.toSpec k ι = sZ := fun σ => by
    rw [Category.assoc, hj₀S, hρS]
  let ι₀ : Z ⟶ sgP k S ι := WidePullback.lift sZ (fun σ => (ρ (e σ)).asIso.hom.left ≫ j₀) hgS
  have hι₀π : ∀ σ, ι₀ ≫ sgPr k S ι σ = (ρ (e σ)).asIso.hom.left ≫ j₀ := fun σ =>
    WidePullback.lift_π _ _ _ hgS σ
  have hι₀b : ι₀ ≫ WidePullback.base (fun _ : S => ProjSpace.toSpec k ι) = sZ :=
    WidePullback.lift_base _ _ _ hgS
  have hsep : IsSeparated (WidePullback.base (fun _ : S => ProjSpace.toSpec k ι)) := by
    rw [← hs₀]
    haveI := hsC
    haveI : Finite (S → ι) := inferInstance
    infer_instance
  let σ₀ : S := e.symm 1
  have hπsep : IsSeparated (sgPr k S ι σ₀) := by
    haveI : IsSeparated (sgPr k S ι σ₀ ≫ ProjSpace.toSpec k ι) := by
      change IsSeparated (WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) σ₀ ≫
        ProjSpace.toSpec k ι)
      rw [WidePullback.π_arrow]
      exact hsep
    exact IsSeparated.of_comp (sgPr k S ι σ₀) (ProjSpace.toSpec k ι)
  have hι₀C : IsClosedImmersion ι₀ := by
    haveI : IsClosedImmersion (ι₀ ≫ sgPr k S ι σ₀) := by
      rw [hι₀π]
      simpa [σ₀] using hj₀
    exact IsClosedImmersion.of_comp ι₀ (sgPr k S ι σ₀)
  haveI := hsC
  haveI := hι₀C
  refine ⟨S → ι, inferInstance, permSMul e, ι₀ ≫ s, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, hs₀, hι₀b]
  · intro γ φ hφ hφC hφX
    let τ : Equiv.Perm S :=
      { toFun := fun σ => e.symm (e σ * γ)
        invFun := fun σ => e.symm (e σ * γ⁻¹)
        left_inv := fun σ => by simp
        right_inv := fun σ => by simp }
    have htw : ∀ σ, sgPr k S ι (τ σ) ≫ ProjSpace.toSpec k ι =
        WidePullback.base (fun _ : S => ProjSpace.toSpec k ι) := fun σ =>
      WidePullback.π_arrow (fun _ : S => ProjSpace.toSpec k ι) (τ σ)
    let t : sgP k S ι ⟶ sgP k S ι :=
      WidePullback.lift (WidePullback.base _) (fun σ => sgPr k S ι (τ σ)) htw
    have ht₀ : t ≫ WidePullback.base _ = WidePullback.base _ :=
      WidePullback.lift_base _ _ _ htw
    have ht : ∀ σ, t ≫ sgPr k S ι σ = sgPr k S ι (τ σ) := fun σ =>
      WidePullback.lift_π _ _ _ htw σ
    have hmain : (ρ γ).asIso.hom.left ≫ ι₀ = ι₀ ≫ t := by
      refine WidePullback.hom_ext _ _ _ (fun σ => ?_) ?_
      · have hτ : e (τ σ) = e σ * γ := by simp [τ]
        have hmul : (ρ (e σ * γ)).asIso.hom.left =
            (ρ γ).asIso.hom.left ≫ (ρ (e σ)).asIso.hom.left := by simp
        rw [Category.assoc, Category.assoc, ht, hι₀π, hι₀π, hτ, hmul, Category.assoc]
      · rw [Category.assoc, Category.assoc, ht₀, hι₀b, hρS]
    rw [← Category.assoc, hmain, Category.assoc]
    rw [perm_comp_segre_eq_segre_comp_proj_map s hs₀ hsU hs τ t ht₀ ht φ hφ hφC hφX]
    rw [Category.assoc]

end MMP.Mori
