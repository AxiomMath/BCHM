module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOfEqualSections

/-!
# Cobordant blow-ups depend only on their weighted ideals of sections

Let `X` be a scheme, `K, K' ⊆ 𝒪_X` ideal sheaves and `d, d'` natural numbers such that
`J_e(K, d) = J_e(K', d')` for every `e ∈ ℤ` (`weightedSectionIdeal`). Since the Rees algebra
`A(K^{1/d}) = ⨁_e J_e(K, d) s^{-e}` (`weightedReesAlgebra`) and the ideal of its vertex
(`weightedReesVertexIdeal`) are built from the `J_e` alone, `A(K^{1/d}) = A(K'^{1/d'})`, the two
vertices coincide, and a morphism `σ : X' ⟶ X` with a global section `s` and an action of `𝔾ₘ` is
the cobordant blow-up along `K^{1/d}` with exceptional coordinate `s` iff it is the one along
`K'^{1/d'}` (`IsCobordantBlowup`).

Moreover, let `φ : X ⟶ Z` be an isomorphism, `L ⊆ 𝒪_Z` an ideal sheaf and `δ` a natural number
with `φ^* J_e(L, δ) = J_e(K, d)` for all `e ∈ ℤ`, where `d ≥ 1`. If `σ_X : X' ⟶ X` and
`σ_Z : Z' ⟶ Z` are cobordant blow-ups along `K^{1/d}` and `L^{1/δ}` with exceptional coordinates
`s_X` and `s_Z`, then there is a unique `φ' : X' ⟶ Z'` with `σ_Z ∘ φ' = φ ∘ σ_X` and
`φ'^* s_Z = s_X`, and it is an isomorphism.

## Main results

* `isCobordantBlowup_iff_of_weightedSectionIdeal_eq`: the Rees algebras, the vertices and the
  cobordant blow-ups of `K^{1/d}` and `K'^{1/d'}` agree, and cobordant blow-ups along centres whose
  ideals of sections correspond under an isomorphism `φ` are identified by a unique isomorphism
  over `φ` respecting the exceptional coordinates.

## Implementation notes

* Włodarczyk's *Functorial resolution except for toroidal locus* asks `X` and `Z` to be log smooth
  `B`-schemes, `K` and `K'` to be coherent, `d, d' ≥ 1`, `(L, δ)` to be a centre in his sense and
  `φ` to be an isomorphism of `B`-schemes. None of this is used except `d ≥ 1`, needed in the
  second part only: so `X` and `Z` are arbitrary schemes, the ideal sheaves arbitrary
  `AlgebraicGeometry.Scheme.IdealSheafData`, the structure morphisms `p_X : X ⟶ Spec k` and
  `p_Z : Z ⟶ Spec k` (through which the `𝔾ₘ`-actions are actions over `k`) arbitrary, and `φ` an
  isomorphism of schemes.
* The Rees algebra and the vertex are given by their sections over the affine opens of `X`, and
  their equality is stated over every affine open.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private lemma weightedReesAlgebra_congr_of_sections {X : Scheme.{u}} {K K' : X.IdealSheafData}
    {d d' : ℕ} (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e) :
    weightedReesAlgebra K d = weightedReesAlgebra K' d' := by
  funext U
  ext f
  change (∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K d e).ideal U) ↔
    (∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K' d' e).ideal U)
  simp only [h]

private lemma weightedReesVertexIdeal_congr_of_sections {X : Scheme.{u}}
    {K K' : X.IdealSheafData} {d d' : ℕ}
    (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e) :
    weightedReesVertexIdeal K d = weightedReesVertexIdeal K' d' := by
  funext U
  simp only [weightedReesVertexIdeal, weightedReesAlgebra_congr_of_sections h]

private lemma isCobordantBlowup_of_sections_eq {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K K' : W.IdealSheafData} {d d' : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e)
    (hσ : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d' σ s := by
  refine ⟨hσ.smul_comp, fun U => ?_⟩
  have := hσ.exists_chart U
  rw [weightedReesAlgebra_congr_of_sections h, weightedReesVertexIdeal_congr_of_sections h]
    at this
  exact this

/-- **The cobordant blow-up depends only on the ideals of sections.** If
`J_e(K, d) = J_e(K', d')` for all `e ∈ ℤ`, then `A(K^{1/d}) = A(K'^{1/d'})`, the two vertices
coincide, and the cobordant blow-ups along `K^{1/d}` and along `K'^{1/d'}` are the same. Moreover,
for `d ≥ 1`, an isomorphism `φ : X ⟶ Z` and `L` on `Z` with `φ^* J_e(L, δ) = J_e(K, d)` for all
`e`, cobordant blow-ups `σ_X` along `K^{1/d}` and `σ_Z` along `L^{1/δ}` are related by a unique
`φ' : X' ⟶ Z'` with `φ' ≫ σ_Z = σ_X ≫ φ` and `φ'^* s_Z = s_X`, and every such `φ'` is an
isomorphism. -/
@[mmp "lem_tzn1_al_contact_independence_blowup_sections"]
public theorem isCobordantBlowup_iff_of_weightedSectionIdeal_eq {k : Type u} [Field k]
    {X : Scheme.{u}} {K K' : X.IdealSheafData} {d d' : ℕ}
    (hJ : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e) :
    (∀ U : X.affineOpens, weightedReesAlgebra K d U = weightedReesAlgebra K' d' U) ∧
    (∀ U : X.affineOpens, weightedReesVertexIdeal K d U = weightedReesVertexIdeal K' d' U) ∧
    (∀ {X' : Scheme.{u}} (p : X ⟶ Spec (.of k)) (σ : X' ⟶ X) (s : Γ(X', ⊤))
      [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))],
      IsCobordantBlowup p K d σ s ↔ IsCobordantBlowup p K' d' σ s) ∧
    ∀ {Z X' Z' : Scheme.{u}} (pX : X ⟶ Spec (.of k)) (pZ : Z ⟶ Spec (.of k))
      (L : Z.IdealSheafData) (δ : ℕ) (σX : X' ⟶ X) (sX : Γ(X', ⊤)) (σZ : Z' ⟶ Z)
      (sZ : Γ(Z', ⊤))
      [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σX ≫ pX))]
      [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σZ ≫ pZ))]
      (φ : X ⟶ Z) [IsIso φ], 0 < d →
      (∀ e : ℤ, (weightedSectionIdeal L δ e).comap φ = weightedSectionIdeal K d e) →
      IsCobordantBlowup pX K d σX sX → IsCobordantBlowup pZ L δ σZ sZ →
      (∃! φ' : X' ⟶ Z', φ' ≫ σZ = σX ≫ φ ∧ φ'.appTop sZ = sX) ∧
        ∀ φ' : X' ⟶ Z', φ' ≫ σZ = σX ≫ φ → φ'.appTop sZ = sX → IsIso φ' := by
  refine ⟨fun U => by rw [weightedReesAlgebra_congr_of_sections hJ],
    fun U => by rw [weightedReesVertexIdeal_congr_of_sections hJ],
    fun p σ s _ => ⟨isCobordantBlowup_of_sections_eq hJ,
      isCobordantBlowup_of_sections_eq (fun e => (hJ e).symm)⟩, ?_⟩
  intro Z X' Z' pX pZ L δ σX sX σZ sZ _ _ φ _ hd hφ hσX hσZ
  have h1 : ∀ e : ℤ, weightedSectionIdeal L δ e =
      weightedSectionIdeal (K.comap (inv φ)) d e := fun e => by
    rw [weightedSectionIdeal_comap_of_smooth (inv φ) K hd e, ← hφ e,
      ← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have h2 : ∀ e : ℤ, (weightedSectionIdeal (K.comap (inv φ)) d e).comap φ =
      weightedSectionIdeal K d e := fun e => by
    rw [weightedSectionIdeal_comap_of_smooth (inv φ) K hd e,
      ← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  exact IsCobordantBlowup.existsUnique_iso_of_weightedSectionIdeal_eq φ hd h2 hσX
    (isCobordantBlowup_of_sections_eq h1 hσZ)

end MMP

end
