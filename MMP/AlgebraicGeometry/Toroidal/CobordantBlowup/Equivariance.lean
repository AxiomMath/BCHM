module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor

/-!
# Equivariance of morphisms between cobordant blow-ups

Let monoid `k`-schemes `G` and `G'` act on `k`-schemes `X` and `Z`, and let `h : Z → X` be a
morphism over `k` which is equivariant along a morphism `κ : G' → G`, `h(t · z) = κ(t) · h(z)`.
Let `σ : X' → X` and `σ' : Z' → Z` be cobordant blow-ups (`IsCobordantBlowup`) along `K^{1/d}` on
`X` and `K'^{1/d'}` on `Z`, with exceptional coordinates `s` and `s'`, carrying lifted actions of
`G × 𝔾ₘ` on `X'` and of `G' × 𝔾ₘ` on `Z'`, and let `h' : Z' → X'` be a morphism over `k` with
`σ ∘ h' = h ∘ σ'` and `h'^* s = s'`. Then `h'` is equivariant along `κ × id : G' × 𝔾ₘ → G × 𝔾ₘ`:
`h'((t, μ) · z') = (κ(t), μ) · h'(z')`.

The morphisms `(t, μ, z') ↦ h'((t, μ) · z')` and `(t, μ, z') ↦ (κ(t), μ) · h'(z')` from
`(G' × 𝔾ₘ) × Z'` to `X'` have equal composites with `σ` by the equivariance of `σ`, `σ'` and `h`,
and both pull `s` back to `μ⁻¹ · pr^* s'`, a non-zero-divisor over every open set. A morphism into
a cobordant blow-up is determined by its composite with `σ` and the pullback of `s`
(`IsCobordantBlowup.hom_ext`), so these two morphisms are equal.

## Main results

* `IsCobordantBlowup.smul_comp_eq_of_comp_eq`: the morphism `h'` between cobordant blow-ups
  lifting an equivariant morphism `h` is equivariant for the lifted actions.

## Implementation notes

* Actions are `CategoryTheory.ModObj` structures in `Over (Spec k)`; the acting objects are
  arbitrary monoid objects `G`, `G'` and `κ` is an arbitrary morphism, where Włodarczyk takes split
  tori and a homomorphism of tori. Morphisms over `k` are morphisms in `Over (Spec k)`, and `h'` is
  one between `Z'` and `X'` viewed over `k` through `σ'` and `σ`.
* The lifted action of `G × 𝔾ₘ` on `X'` is recorded by its two characterising properties: `σ` is
  equivariant for the projection `G × 𝔾ₘ → G`, and the coaction sends `s` to `λ⁻¹ · pr^* s`, `λ`
  the coordinate of `𝔾ₘ = Spec k[λ, λ⁻¹]`.
* The statement assumes neither log smoothness, nor that `K` and `K'` are centres, nor that `K`,
  `K'` and their ideals of sections are stable under the actions, nor any relation between the
  `𝔾ₘ`-actions of the blow-ups and the lifted actions. The blow-up `σ'` is along an arbitrary
  `K'^{1/d'}` on `Z`, where Włodarczyk takes `(K 𝒪_Z)^{1/d}`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Morphisms of cobordant blow-ups are equivariant.** Let `h : Z ⟶ X` be a morphism over `k`,
equivariant along `κ : G' ⟶ G` for actions of `G'` on `Z` and of `G` on `X`. Let `σ : X' ⟶ X` and
`σ' : Z' ⟶ Z` be cobordant blow-ups with exceptional coordinates `s` and `s'`, with the lifted
actions `actX'` of `G × 𝔾ₘ` and `actZ'` of `G' × 𝔾ₘ` (`σ`, `σ'` equivariant for the projections
to `G`, `G'`, and `s ↦ λ⁻¹ s`, `s' ↦ λ⁻¹ s'`). If `h' : Z' ⟶ X'` over `k` satisfies
`σ ∘ h' = h ∘ σ'` and `h'^* s = s'`, then `h'((t, μ) · z') = (κ(t), μ) · h'(z')`. -/
@[mmp "lem_tzn1_al_full_pullback_stage_equivariant"]
public theorem IsCobordantBlowup.smul_comp_eq_of_comp_eq {k : Type u} [Field k]
    {X Z X' Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {G G' : Over (Spec (.of k))} [MonObj G] [MonObj G'] (κ : G' ⟶ G)
    (actX : ModObj G (Over.mk pX)) (actZ : ModObj G' (Over.mk pZ))
    (h : Over.mk pZ ⟶ Over.mk pX) (hh : actZ.smul ≫ h = (κ ⊗ₘ h) ≫ actX.smul)
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    (actX' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)))
    (hσX' : actX'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        actX.smul).left)
    (hsX' : actX'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ pX))).left.appTop s)
    {K' : Z.IdealSheafData} {d' : ℕ} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ' : IsCobordantBlowup pZ K' d' σ' s')
    (actZ' : ModObj (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)))
    (hσZ' : actZ'.smul.left ≫ σ' =
      ((fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
        actZ.smul).left)
    (hsZ' : actZ'.smul.left.appTop s' =
      (fst _ _ ≫ snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ' ≫ pZ))).left.appTop s')
    (h' : Over.mk (σ' ≫ pZ) ⟶ Over.mk (σ ≫ pX)) (hσh : h'.left ≫ σ = σ' ≫ h.left)
    (hs : h'.left.appTop s = s') :
    actZ'.smul ≫ h' =
      (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫ actX'.smul := by
  have hmor : Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp) ≫ h =
      h' ≫ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp) := by
    ext
    simp [hσh]
  have hsq : (fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp)) ≫ (κ ⊗ₘ h) =
      (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
        (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hmor]
    simp
  have hσeq : (actZ'.smul ≫ h').left ≫ σ =
      ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫ actX'.smul).left ≫ σ := by
    have e1 : actZ'.smul.left ≫ h'.left ≫ σ =
        ((fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp)) ≫
          (κ ⊗ₘ h) ≫ actX.smul).left := by
      rw [hσh, ← Category.assoc, hσZ', ← Over.comp_left, Category.assoc, hh]
    have e2 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫
        actX'.smul.left ≫ σ =
        ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
          (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
            Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp)) ≫
          actX.smul).left := by
      rw [hσX']
      simp only [Over.comp_left]
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, e1, e2, ← Category.assoc,
      hsq, Category.assoc]
  have e3 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
      fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
        snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) =
      fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) := by
    simp
  have e4 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
      snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) =
      snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫ h' := by
    simp
  have a3 : ∀ x, (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left.appTop
      ((fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
        snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop x) =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop x := by
    intro x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, e3]
  have a4 : ∀ x, (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left.appTop
      ((snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))).left.appTop x) =
      (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
        (h'.left.appTop x) := by
    intro x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, e4,
      Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hf1 : (actZ'.smul.left ≫ h'.left).appTop s =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
          s' := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, hsZ']
  have hf2 : ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫
      actX'.smul.left).appTop s =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
          s' := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsX', map_mul]
    refine congrArg₂ (· * ·) (a3 _) ?_
    rw [a4, hs]
  haveI : Flat (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ' ≫ pZ))).left := by
    rw [Over.snd_left]
    infer_instance
  have hreg : ∀ O : ((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
      Over.mk (σ' ≫ pZ)).left.Opens,
      ((actZ'.smul.left ≫ h'.left).appTop s |_ O) ∈ nonZeroDivisors _ := by
    intro O
    rw [hf1]
    have h1 := hσ'.appLE_mem_nonZeroDivisors
      (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left O
    have h2 : IsUnit ((fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) |_ O) := by
      refine IsUnit.map (((_ : Scheme).presheaf.map (homOfLE le_top).op).hom) ?_
      refine IsUnit.map _ (IsUnit.map _ (isUnit_T (-1)))
    have e : ∀ a b : Γ(((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ' ≫ pZ)).left, ⊤), ((a * b) |_ O) = (a |_ O) * (b |_ O) := fun a b =>
      map_mul (((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ' ≫ pZ)).left.presheaf.map (homOfLE le_top).op).hom a b
    rw [e]
    exact mul_mem (h2.mem_nonZeroDivisors) h1
  apply Over.OverMorphism.ext
  exact hσ.hom_ext (f₁ := actZ'.smul.left ≫ h'.left)
    (f₂ := (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫ actX'.smul.left)
    hσeq (hf1.trans hf2.symm) hreg

end MMP

end
