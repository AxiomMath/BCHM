module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor

/-!
# Comparison of cobordant blow-ups

Let `k` be a field, `W` a `k`-scheme with structure morphism `p : W ⟶ Spec k`, `K` an ideal sheaf
on `W` and `d` a natural number. Let `σ : W' ⟶ W` be the cobordant blow-up of `W` along the
weighted ideal sheaf `K^{1/d}`, with exceptional coordinate `s`, a global section of `W'`
(`IsCobordantBlowup`). Let `σ₁ : W₁ ⟶ W` and `σ₂ : W₂ ⟶ W` be morphisms, `s₁` and `s₂` global
sections of `W₁` and `W₂`, and `ε₁ : W₁ ⟶ W'` and `ε₂ : W₂ ⟶ W'` isomorphisms with `ε₁ ≫ σ = σ₁`,
`ε₂ ≫ σ = σ₂`, `ε₁^* s = s₁` and `ε₂^* s = s₂`. Then every morphism `a : W₁ ⟶ W₂` with
`a ≫ σ₂ = σ₁` and `a^* s₂ = s₁` is an isomorphism; in fact `a = ε₁ ≫ inv ε₂`, since an endomorphism
of `W'` over `W` fixing `s` is the identity (`s` being a non-zero-divisor on every open subset of
`W'`).

## Main results

* `IsCobordantBlowup.isIso_of_comp_eq_of_appTop_eq`: a morphism between two copies of the
  cobordant blow-up, compatible with the projections to `W` and the exceptional coordinates, is an
  isomorphism.

## Implementation notes

* The statement is made for an arbitrary ideal sheaf `K`, natural number `d` and structure
  morphism `p : W ⟶ Spec k`, with no further hypotheses on `K` or `W`.
* The isomorphisms `ε₁` and `ε₂` are morphisms with `IsIso` instances, and `ε₁^* s` is
  `ε₁.appTop s`.

## References

* J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  <https://arxiv.org/abs/2007.13846>.
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Comparison of cobordant blow-ups.** Let `σ : W' ⟶ W` be the cobordant blow-up of `W` along
`K^{1/d}` with exceptional coordinate `s`, and let `ε₁ : W₁ ⟶ W'` and `ε₂ : W₂ ⟶ W'` be
isomorphisms with `ε₁ ≫ σ = σ₁`, `ε₂ ≫ σ = σ₂`, `ε₁^* s = s₁` and `ε₂^* s = s₂`. A morphism
`a : W₁ ⟶ W₂` with `a ≫ σ₂ = σ₁` and `a^* s₂ = s₁` is an isomorphism. -/
@[mmp "lem_tzn1_al_full_pullback_comparison"]
public theorem IsCobordantBlowup.isIso_of_comp_eq_of_appTop_eq {k : Type u} [Field k]
    {W W' W₁ W₂ : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s)
    {σ₁ : W₁ ⟶ W} {σ₂ : W₂ ⟶ W} {s₁ : Γ(W₁, ⊤)} {s₂ : Γ(W₂, ⊤)}
    (ε₁ : W₁ ⟶ W') (ε₂ : W₂ ⟶ W') [IsIso ε₁] [IsIso ε₂]
    (hε₁ : ε₁ ≫ σ = σ₁) (hε₂ : ε₂ ≫ σ = σ₂)
    (hs₁ : ε₁.appTop s = s₁) (hs₂ : ε₂.appTop s = s₂)
    (a : W₁ ⟶ W₂) (ha : a ≫ σ₂ = σ₁) (has : a.appTop s₂ = s₁) : IsIso a := by
  have hbσ : (𝟙 W' : W' ⟶ W') ≫ σ = (inv ε₁ ≫ a ≫ ε₂) ≫ σ := by
    rw [Category.id_comp, Category.assoc, Category.assoc, hε₂, ha, ← hε₁, IsIso.inv_hom_id_assoc]
  have hbs : (𝟙 W' : W' ⟶ W').appTop s = (inv ε₁ ≫ a ≫ ε₂).appTop s := by
    have h1 : (inv ε₁ ≫ a ≫ ε₂).appTop s = (inv ε₁).appTop (a.appTop (ε₂.appTop s)) := rfl
    rw [h1, hs₂, has, ← hs₁]
    have h2 : (inv ε₁).appTop (ε₁.appTop s) = (inv ε₁ ≫ ε₁).appTop s := rfl
    rw [h2]
    simp
  have hreg : ∀ O : W'.Opens, (((𝟙 W' : W' ⟶ W').appTop s) |_ O) ∈ nonZeroDivisors Γ(W', O) := by
    intro O
    exact IsCobordantBlowup.appLE_mem_nonZeroDivisors hσ (𝟙 W') O
  have hb : 𝟙 W' = inv ε₁ ≫ a ≫ ε₂ := hσ.hom_ext hbσ hbs hreg
  have : a = ε₁ ≫ inv ε₂ := by
    rw [IsIso.eq_comp_inv]
    simpa using ((IsIso.inv_comp_eq ε₁).1 hb.symm)
  rw [this]
  infer_instance

end MMP

end
