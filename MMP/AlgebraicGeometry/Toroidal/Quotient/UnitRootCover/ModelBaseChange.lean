module
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import MMP.Attr

/-!
# Changing the monoid of a toroidal model is a base change

Let `B` be a `k`-scheme, `V ⊆ B` an open subscheme, `E` a set, `u_e ∈ 𝒪(V)` (`e ∈ E`), `Q` a
commutative monoid, `θ : ℕ^E → Q` a homomorphism and `M = V ×_{𝔸^E} Spec k[Q] × 𝔸^ι` the fibre
product formed with `(u_e)_e : V → 𝔸^E = Spec k[ℕ^E]` and `Spec k[θ]`, with projections
`pr_V : M → V`, `ϖ : M → Spec k[Q]` and the coordinates `z_l` of `𝔸^ι`. For a homomorphism
`g : Q → Q'` of commutative monoids, let `M'` be the model formed in the same way with
`θ' = g ∘ θ`, and `γ = Spec k[g] : Spec k[Q'] → Spec k[Q]`. Then there is a morphism
`α : M' → M` with `pr_V ∘ α = pr'_V`, `ϖ ∘ α = γ ∘ ϖ'` and `α^* z_l = z'_l`, and the square
formed by `α`, `ϖ'`, `ϖ` and `γ` is cartesian; in particular `α` is étale when `γ` is.

The reason is the pasting law for fibre products:
`V ×_{𝔸^E} Spec k[Q'] = (V ×_{𝔸^E} Spec k[Q]) ×_{Spec k[Q]} Spec k[Q']`, and taking `𝔸^ι` over
both sides is again a base change.

## Main results

* `exists_isPullback_affineSpace_pullback_mapDomain`: the morphism `α : M' → M` and the cartesian
  square.

## Implementation notes

* `ℕ^E` is `E →₀ ℕ`, so `𝔸^E = Spec k[ℕ^E]` is the spectrum of `MvPolynomial E k`, the
  morphism `V → 𝔸^E` is given by the `u_e`, and the model is `𝔸(ι; V ×_{𝔸^E} Spec k[Q])`.
* Abramovich and Karu work over `ℂ`, with `V` affine and finitely many coordinates
  `z_1, …, z_k`. The statement holds over any commutative ring `k`, for any open `V` and any
  index type `ι` of coordinates, since only the pasting law for fibre products is used.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- **Changing the monoid of a model is a base change.** Let `M = 𝔸(ι; V ×_{𝔸^E} Spec k[Q])` be
the model formed with `u : V → 𝔸^E` and `Spec k[θ]`, and `M' = 𝔸(ι; V ×_{𝔸^E} Spec k[Q'])` the one
formed with `Spec k[g ∘ θ]`, for a monoid homomorphism `g : Q → Q'`; let
`γ = Spec k[g] : Spec k[Q'] → Spec k[Q]`. Then there is `α : M' ⟶ M` commuting with the
projections to `V`, with `ϖ ∘ α = γ ∘ ϖ'` and `α^* z_l = z'_l`, such that the square formed by
`α`, `ϖ'`, `ϖ`, `γ` is cartesian; in particular `α` is étale when `γ` is. -/
@[mmp "lem_tzn1_qt_drop_units_model_base_change"]
public theorem exists_isPullback_affineSpace_pullback_mapDomain {k : Type u} [CommRing k]
    {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {E : Type u} (u : E → Γ(B, V))
    {Q Q' : Type u} [AddCommMonoid Q] [AddCommMonoid Q'] (θ : (E →₀ ℕ) →+ Q) (g : Q →+ Q')
    (ι : Type u) :
    -- the morphism `u : V ⟶ 𝔸^E`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun e : E ↦ V.topIso.inv (u e)) :
          CommRingCat.of (AddMonoidAlgebra k (E →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `Spec k[Q] ⟶ 𝔸^E` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- the morphism `Spec k[Q'] ⟶ 𝔸^E` induced by `θ' = g ∘ θ`
    let c' : Spec (.of (AddMonoidAlgebra k Q')) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (g.comp θ)))
    -- the morphism `γ = Spec k[g] : Spec k[Q'] ⟶ Spec k[Q]`
    let γ : Spec (.of (AddMonoidAlgebra k Q')) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g))
    -- the projections `ϖ : M ⟶ Spec k[Q]` and `ϖ' : M' ⟶ Spec k[Q']`
    let prQ : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    let prQ' : 𝔸(ι; pullback a c') ⟶ Spec (.of (AddMonoidAlgebra k Q')) :=
      (𝔸(ι; pullback a c') ↘ pullback a c') ≫ pullback.snd a c'
    ∃ α : 𝔸(ι; pullback a c') ⟶ 𝔸(ι; pullback a c),
      -- `pr_V ∘ α = pr'_V`
      α ≫ (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
        (𝔸(ι; pullback a c') ↘ pullback a c') ≫ pullback.fst a c' ∧
      -- `ϖ ∘ α = γ ∘ ϖ'`
      α ≫ prQ = prQ' ≫ γ ∧
      -- `α^* z_l = z'_l`
      (∀ l : ι, α.appTop (AffineSpace.coord (pullback a c) l) =
        AffineSpace.coord (pullback a c') l) ∧
      -- the square `α, ϖ', ϖ, γ` is cartesian
      IsPullback α prQ' prQ γ ∧
      -- in particular `α` is étale if `γ` is
      (Etale γ → Etale α) := by
  intro a c c' γ prQ prQ'
  have hc : c' = γ ≫ c := by
    simp only [c', γ, c]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AddMonoidAlgebra.mapDomainRingHom_comp]
  let β : pullback a c' ⟶ pullback a c :=
    pullback.map a c' a c (𝟙 _) γ (𝟙 _) (by simp) (by simp [hc])
  have hβ1 : β ≫ pullback.fst a c = pullback.fst a c' := by simp [β]
  have hβ2 : β ≫ pullback.snd a c = pullback.snd a c' ≫ γ := by simp [β]
  have hsq : IsPullback β (pullback.snd a c') (pullback.snd a c) γ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst a c) (v₁₃ := a) (h₂₂ := c) ?_ hβ2.symm.symm
      (IsPullback.of_hasPullback a c)
    rw [hβ1, ← hc]
    exact IsPullback.of_hasPullback a c'
  have hA := AffineSpace.isPullback_map (n := ι) β
  refine ⟨AffineSpace.map ι β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hA.w, Category.assoc, hβ1]
  · simp only [prQ, prQ']
    rw [← Category.assoc, hA.w, Category.assoc, hβ2, Category.assoc]
  · intro l
    exact AffineSpace.map_appTop_coord (n := ι) β l
  · exact hA.paste_vert hsq
  · intro h
    exact MorphismProperty.of_isPullback (hA.paste_vert hsq).flip h

end MMP
