module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.SmoothBaseChange
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Varieties
public import MMP.AlgebraicGeometry.Morphisms.Birational.LiftGroupAction

/-!
# Equivariance of a resolution functor

Let `𝓑𝓡` be a resolution functor over a field `k`, `X` a variety over `k` with nonempty smooth
locus `X_sm`, and `Π : X' → X` the composite of the blow-up sequence `𝓑𝓡(X)`. If a group `G`
acts on `X` by automorphisms `γ_X` of the `k`-scheme `X`, then the action lifts to an action
`γ ↦ γ'` of `G` on `X'` by automorphisms of the `k`-scheme `X'`, with `Π ∘ γ' = γ_X ∘ Π`.

Each `γ_X` is a surjective étale morphism of `k`-schemes, so the base change property
`ResolutionFunctor.exists_iso_pullback_toBase` identifies `X'` with `X' ×_{Π, X, γ_X} X` over
`X`; the first projection is the lift `γ'`. Since `X'` is a variety and `Π` is an isomorphism
over the nonempty open `X_sm`, such lifts are unique, hence they form a group action.

## Main results

* `ResolutionFunctor.exists_monoidHom_aut_toBase_comm`: the action of `G` on `X` lifts along
  `Π` to a group homomorphism `G →* Aut X'`.

## Implementation notes

The statement holds over an arbitrary field `k`, not only over `ℂ` as in [kollar2007], Thm. 3.36.
An action of `G` on `X` by automorphisms of the `k`-scheme `X` is a group homomorphism
`act : G →* Aut X` whose values commute with the structure morphism `s_X`. In `Aut X` the product
`a * b` has underlying morphism `b ≫ a`, the composite `a ∘ b`, so a group homomorphism
`Φ : G →* Aut X'` is exactly a family of automorphisms `γ'` with `1' = id` and
`(γδ)' = γ' ∘ δ'`. The scheme `X'` is the target of `𝓑𝓡(X)`, with structure morphism `Π ≫ s_X`.
Since `𝓑𝓡` is defined on disjoint unions of varieties, the hypothesis
`IsDisjointUnionOfVarieties s_X` is an explicit argument.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][abramovich_karu_2000]
* [J. Kollár, *Lectures on resolution of singularities*][kollar2007], Thm. 3.36
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u v

namespace MMP.Resolution

private theorem truncate_length_self {X : Scheme.{u}} (B : ClosedBlowupSequence X) :
    B.truncate B.length = B := by
  induction B with
  | nil X => rfl
  | cons Z B ih =>
    change ClosedBlowupSequence.cons Z (B.truncate (B.length)) = _
    rw [ih]

/-- **A resolution functor is equivariant.** Let `𝓑𝓡` be a resolution functor over `k`, `X` a
variety over `k` with nonempty smooth locus, and `Π : X' → X` the composite of `𝓑𝓡(X)`. Let a
group `G` act on `X` through `act : G →* Aut X` by automorphisms of the `k`-scheme `X`. Then there
is a group homomorphism `Φ : G →* Aut X'` such that every `Φ g` is an automorphism of the
`k`-scheme `X'` and `Π ∘ Φ g = act g ∘ Π`. -/
@[mmp "lem_tsr_res2_br_equivariant"]
public theorem ResolutionFunctor.exists_monoidHom_aut_toBase_comm {k : Type u} [Field k]
    (BR : ResolutionFunctor k) {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [AlgebraicGeometry.IsVariety k sX] (hX : IsDisjointUnionOfVarieties sX)
    (hsm : (smoothLocus sX : Set X).Nonempty) {G : Type v} [Group G] (act : G →* Aut X)
    (hact : ∀ g, (act g).asIso.hom ≫ sX = sX) :
    ∃ Φ : G →* Aut (BR.toFun sX hX).target, ∀ g,
      (Φ g).asIso.hom ≫ (BR.toFun sX hX).toBase = (BR.toFun sX hX).toBase ≫ (act g).asIso.hom ∧
      (Φ g).asIso.hom ≫ (BR.toFun sX hX).toBase ≫ sX = (BR.toFun sX hX).toBase ≫ sX := by
  have key : ∀ g, ∃ lift : (BR.toFun sX hX).target ⟶ (BR.toFun sX hX).target,
      lift ≫ (BR.toFun sX hX).toBase = (BR.toFun sX hX).toBase ≫ (act g).asIso.hom := by
    intro g
    have hY : IsDisjointUnionOfVarieties ((act g).asIso.hom ≫ sX) := by
      rw [hact g]; exact hX
    haveI : SmoothOfRelativeDimension 0 (act g).asIso.hom := inferInstance
    have E : ∀ (s : X ⟶ Spec (.of k)) (e : s = sX) (hs : IsDisjointUnionOfVarieties s),
        (∃ α : (BR.toFun s hs).target ≅
          Limits.pullback (BR.toFun sX hX).toBase (act g).asIso.hom,
          α.hom ≫ Limits.pullback.snd _ _ = (BR.toFun s hs).toBase) →
        ∃ α : (BR.toFun sX hX).target ≅
          Limits.pullback (BR.toFun sX hX).toBase (act g).asIso.hom,
          α.hom ≫ Limits.pullback.snd _ _ = (BR.toFun sX hX).toBase := by
      intro s e hs; subst e; exact id
    obtain ⟨α, hα⟩ := E _ (hact g) hY
      (BR.exists_iso_pullback_toBase sX hX (act g).asIso.hom 0 hY)
    refine ⟨α.hom ≫ Limits.pullback.fst _ _, ?_⟩
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hα]
  choose lift hlift using key
  letI : (BR.toFun sX hX).target.Over (Spec (.of k)) := ⟨(BR.toFun sX hX).toBase ≫ sX⟩
  have hV : AlgebraicGeometry.IsVariety k ((BR.toFun sX hX).toBase ≫ sX) := by
    have := BR.isVariety_truncate_toBase_comp sX hX hsm (BR.toFun sX hX).length
    rwa [truncate_length_self] at this
  haveI : IsIntegral (BR.toFun sX hX).target := IsVariety.toIsIntegral (k := k) (f := (BR.toFun sX hX).toBase ≫ sX)
  haveI : IsSeparated ((BR.toFun sX hX).target ↘ Spec (.of k)) :=
    IsVariety.toIsSeparated (k := k) (f := (BR.toFun sX hX).toBase ≫ sX)
  haveI : IsIntegral X := IsVariety.toIsIntegral (k := k) (f := sX)
  haveI : IrreducibleSpace X := inferInstance
  haveI : IsIso ((BR.toFun sX hX).toBase ∣_ smoothLocus sX) :=
    BR.isIso_toBase_restrict_smoothLocus sX hX
  haveI hov : ∀ g, (lift g).IsOver (Spec (.of k)) := by
    intro g
    refine ⟨?_⟩
    change lift g ≫ (BR.toFun sX hX).toBase ≫ sX = (BR.toFun sX hX).toBase ≫ sX
    rw [← Category.assoc, hlift g, Category.assoc, hact g]
  obtain ⟨Φ, hΦ⟩ := MMP.Scheme.exists_monoidHom_aut_of_isIso_morphismRestrict
    (S := Spec (.of k)) (BR.toFun sX hX).toBase (smoothLocus sX) hsm act lift hlift
  refine ⟨Φ, fun g => ?_⟩
  rw [hΦ g]
  exact ⟨hlift g, by rw [← Category.assoc, hlift g, Category.assoc, hact g]⟩

end MMP.Resolution
