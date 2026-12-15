module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.InducedMap

/-!
# Cobordant blow-ups along centres with the same ideals of sections

Let `φ : X ⟶ Z` be an isomorphism of schemes, `K_X` and `K_Z` ideal sheaves on `X` and `Z` and
`d ≥ 1` such that `φ^* J_e(K_Z, d) = J_e(K_X, d)` for all `e ∈ ℤ` (`weightedSectionIdeal`). Let
`σ_X : X' ⟶ X` and `σ_Z : Z' ⟶ Z` be cobordant blow-ups along `K_X^{1/d}` and `K_Z^{1/d}` with
exceptional coordinates `s_X` and `s_Z` (`IsCobordantBlowup`). Then there is a unique morphism
`φ' : X' ⟶ Z'` with `σ_Z ∘ φ' = φ ∘ σ_X` and `φ'^* s_Z = s_X`, and it is an isomorphism.

## Main results

* `IsCobordantBlowup.existsUnique_iso_of_weightedSectionIdeal_eq`: the morphism `φ'` exists, is
  unique, and is an isomorphism.

## Implementation notes

* In J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  `X` and `Z` are assumed log smooth and `(K_X, d)` and `(K_Z, d)` are assumed to be centres.
  `IsCobordantBlowup.existsUnique_iso_of_weightedSectionIdeal_eq` assumes only `d ≥ 1`.
* `φ` is an isomorphism of schemes only; it need not be compatible with the structure morphisms
  to `Spec k`, and the actions of `𝔾ₘ` on `X'` and `Z'` play no role.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private lemma weightedReesAlgebra_congr_aux {X : Scheme.{u}} {K K' : X.IdealSheafData} {d : ℕ}
    (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d e) :
    weightedReesAlgebra K d = weightedReesAlgebra K' d := by
  funext U
  ext f
  change (∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K d e).ideal U) ↔
    (∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K' d e).ideal U)
  simp only [h]

private lemma weightedReesVertexIdeal_congr_aux {X : Scheme.{u}} {K K' : X.IdealSheafData}
    {d : ℕ} (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d e) :
    weightedReesVertexIdeal K d = weightedReesVertexIdeal K' d := by
  funext U
  simp only [weightedReesVertexIdeal, weightedReesAlgebra_congr_aux h]

private lemma isCobordantBlowup_congr_aux {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K K' : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d e)
    (hσ : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d σ s := by
  refine ⟨hσ.smul_comp, fun U => ?_⟩
  have := hσ.exists_chart U
  rw [weightedReesAlgebra_congr_aux h, weightedReesVertexIdeal_congr_aux h] at this
  exact this

/-- **Cobordant blow-ups along centres with the same ideals of sections.** Let `φ : X ⟶ Z` be an
isomorphism, `d ≥ 1`, and `K_X`, `K_Z` ideal sheaves with `φ^* J_e(K_Z, d) = J_e(K_X, d)` for all
`e ∈ ℤ`. If `σ_X : X' ⟶ X` and `σ_Z : Z' ⟶ Z` are cobordant blow-ups along `K_X^{1/d}` and
`K_Z^{1/d}` with exceptional coordinates `s_X` and `s_Z`, then there is a unique
`φ' : X' ⟶ Z'` with `φ' ≫ σ_Z = σ_X ≫ φ` and `φ'^* s_Z = s_X`, and every such `φ'` is an
isomorphism. -/
@[mmp "lem_tzn1_al_descent_blowup_iso"]
public theorem IsCobordantBlowup.existsUnique_iso_of_weightedSectionIdeal_eq {k : Type u}
    [Field k] {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {KX : X.IdealSheafData} {KZ : Z.IdealSheafData} {d : ℕ} {σX : X' ⟶ X} {sX : Γ(X', ⊤)}
    {σZ : Z' ⟶ Z} {sZ : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σX ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σZ ≫ pZ))]
    (φ : X ⟶ Z) [IsIso φ] (hd : 0 < d)
    (hJ : ∀ e : ℤ, (weightedSectionIdeal KZ d e).comap φ = weightedSectionIdeal KX d e)
    (hσX : IsCobordantBlowup pX KX d σX sX) (hσZ : IsCobordantBlowup pZ KZ d σZ sZ) :
    (∃! φ' : X' ⟶ Z', φ' ≫ σZ = σX ≫ φ ∧ φ'.appTop sZ = sX) ∧
      ∀ φ' : X' ⟶ Z', φ' ≫ σZ = σX ≫ φ → φ'.appTop sZ = sX → IsIso φ' := by
  have h1 : ∀ e : ℤ, weightedSectionIdeal (KZ.comap φ) d e = weightedSectionIdeal KX d e :=
    fun e => by rw [weightedSectionIdeal_comap_of_smooth φ KZ hd e]; exact hJ e
  have h2 : ∀ e : ℤ, weightedSectionIdeal (KX.comap (inv φ)) d e = weightedSectionIdeal KZ d e :=
    fun e => by
      rw [weightedSectionIdeal_comap_of_smooth (inv φ) KX hd e, ← hJ e,
        ← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hσX' : IsCobordantBlowup pX (KZ.comap φ) d σX sX :=
    isCobordantBlowup_congr_aux (fun e => (h1 e).symm) hσX
  have hσZ' : IsCobordantBlowup pZ (KX.comap (inv φ)) d σZ sZ :=
    isCobordantBlowup_congr_aux (fun e => (h2 e).symm) hσZ
  obtain ⟨⟨φ', ⟨hφ1, hφ2⟩, huniq⟩, -⟩ := IsCobordantBlowup.existsUnique_map hd hσZ hσX'
  obtain ⟨⟨ψ', ⟨hψ1, hψ2⟩, -⟩, -⟩ := IsCobordantBlowup.existsUnique_map hd hσX hσZ'
  have hiso : IsIso φ' := by
    refine ⟨ψ', ?_, ?_⟩
    · refine hσX.hom_ext (f₁ := φ' ≫ ψ') (f₂ := 𝟙 X') ?_ ?_ ?_
      · rw [Category.assoc, hψ1, ← Category.assoc, hφ1, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id, Category.id_comp]
      · rw [Scheme.Hom.comp_appTop]
        simp [hψ2, hφ2]
      · intro O
        have : (φ' ≫ ψ').appTop sX = Scheme.Hom.appTop (𝟙 X') sX := by
          rw [Scheme.Hom.comp_appTop]
          simp [hψ2, hφ2]
        rw [this]
        exact hσX.appLE_mem_nonZeroDivisors (𝟙 X') O
    · refine hσZ.hom_ext (f₁ := ψ' ≫ φ') (f₂ := 𝟙 Z') ?_ ?_ ?_
      · rw [Category.assoc, hφ1, ← Category.assoc, hψ1, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id, Category.id_comp]
      · rw [Scheme.Hom.comp_appTop]
        simp [hψ2, hφ2]
      · intro O
        have : (ψ' ≫ φ').appTop sZ = Scheme.Hom.appTop (𝟙 Z') sZ := by
          rw [Scheme.Hom.comp_appTop]
          simp [hψ2, hφ2]
        rw [this]
        exact hσZ.appLE_mem_nonZeroDivisors (𝟙 Z') O
  refine ⟨⟨φ', ⟨hφ1, hφ2⟩, huniq⟩, fun φ'' h1' h2' => ?_⟩
  rw [huniq φ'' ⟨h1', h2'⟩]
  exact hiso

end MMP

end
