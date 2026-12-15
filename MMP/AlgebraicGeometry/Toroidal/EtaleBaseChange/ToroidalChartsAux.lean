module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.ChartAux

/-!
Helpers of card `lem_tzn1_or_etale_base`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_etale_base` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_etale_base

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace








/-- The morphism `u = (u_1, …, u_r) : V ⟶ 𝔸^r`. -/
noncomputable abbrev uMap (k : Type u) [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

theorem appTop_morphismRestrict_topIso_inv {B B₁ : Scheme.{u}} (π : B₁ ⟶ B)
    (V : B.Opens) (x : Γ(B, V)) :
    (π ∣_ V).appTop (V.topIso.inv x) = (π ⁻¹ᵁ V).topIso.inv (π.app V x) := by
  rw [morphismRestrict_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv]
  have h := π.naturality (eqToHom (show V.ι ''ᵁ ⊤ = V by simp)).op
  have h2 := ConcreteCategory.congr_hom h x
  change (B₁.presheaf.map (eqToHom _).op).hom ((π.app (V.ι ''ᵁ ⊤)).hom
    ((B.presheaf.map (eqToHom _).op).hom x)) = _
  have h3 : (π.app (V.ι ''ᵁ ⊤)).hom
    ((B.presheaf.map (eqToHom (show V.ι ''ᵁ ⊤ = V by simp)).op).hom x) = _ := h2
  rw [h3]
  rw [← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp]
  rfl

theorem uMap_preimage {k : Type u} [Field k] {B B₁ : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (π : B₁ ⟶ B) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    uMap k (π ≫ sB) (π ⁻¹ᵁ V) (fun i => π.app V (u i)) = (π ∣_ V) ≫ uMap k sB V u := by
  unfold uMap
  rw [← Category.assoc (π ∣_ V), Scheme.toSpecΓ_naturality, Category.assoc]
  erw [← Spec.map_comp]
  congr 2
  have htop : Scheme.Hom.appTop ((π ⁻¹ᵁ V).ι ≫ π ≫ sB) =
      Scheme.Hom.appTop (V.ι ≫ sB) ≫ Scheme.Hom.appTop (π ∣_ V) := by
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, Scheme.Hom.comp_appTop]
  refine CommRingCat.hom_ext ?_
  show _ = ((Scheme.Hom.appTop (π ∣_ V)).hom.comp (MvPolynomial.eval₂Hom _ _))
  rw [MvPolynomial.comp_eval₂Hom, CommRingCat.hom_ofHom]
  congr 1
  · rw [htop]; rfl
  · funext i
    exact (appTop_morphismRestrict_topIso_inv π V (u i.down)).symm


/-- Points of a pullback: if `f x = g y`, some point of the pullback lies over `x` and `y`. -/
theorem exists_preimage_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X) (y : Y)
    (hxy : f.base x = g.base y) : ∃ z : P, fst.base z = x ∧ snd.base z = y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y hxy
  refine ⟨h.isoPullback.inv.base z, ?_, ?_⟩
  · have := congrArg (fun φ => φ.base z) h.isoPullback_inv_fst
    exact this.trans hz1
  · have := congrArg (fun φ => φ.base z) h.isoPullback_inv_snd
    exact this.trans hz2

/-- The pullback of a pullback square along an open subscheme: if `S = aU ≫ V.ι` factors through
`V`, then `U₁ = U ×_V π⁻¹V`. -/
theorem exists_isPullback_restrict {B B₁ U U₁ : Scheme.{u}} (π : B₁ ⟶ B) (V : B.Opens)
    (S : U ⟶ B) (p₁ : U₁ ⟶ U) (p₂ : U₁ ⟶ B₁) (hS : IsPullback p₁ p₂ S π)
    (aU : U ⟶ V.toScheme) (haU : aU ≫ V.ι = S) :
    ∃ b : U₁ ⟶ (π ⁻¹ᵁ V).toScheme, b ≫ (π ⁻¹ᵁ V).ι = p₂ ∧ IsPullback p₁ b aU (π ∣_ V) := by
  have hPb := isPullback_morphismRestrict π V
  have hw : (p₁ ≫ aU) ≫ V.ι = p₂ ≫ π := by rw [Category.assoc, haU]; exact hS.w
  refine ⟨hPb.lift (p₁ ≫ aU) p₂ hw, hPb.lift_snd _ _ _, ?_⟩
  refine IsPullback.of_bot (v₂₁ := (π ⁻¹ᵁ V).ι) (v₂₂ := V.ι) ?_ ?_ hPb
  · rw [hPb.lift_snd, haU]; exact hS
  · exact hPb.lift_fst _ _ _ |>.symm

/-- The square of fibre products over a morphism: if `N₁ = V₁ ×_A S` and `N = V ×_A S` with
`V₁ → A` factoring through `pV : V₁ → V`, then `N₁ = N ×_V V₁`. -/
theorem isPullback_pullback_lift {V₁ V A S : Scheme.{u}} (pV : V₁ ⟶ V) (u : V ⟶ A)
    (u₁ : V₁ ⟶ A) (hu : u₁ = pV ≫ u) (q : S ⟶ A) :
    IsPullback (pullback.lift (pullback.fst u₁ q ≫ pV) (pullback.snd u₁ q)
        (by rw [Category.assoc, ← hu]; exact pullback.condition))
      (pullback.fst u₁ q) (pullback.fst u q) pV := by
  subst hu
  refine IsPullback.of_right (h₁₂ := pullback.snd u q) (h₂₂ := u) ?_ ?_
    (IsPullback.of_hasPullback u q).flip
  · simpa using (IsPullback.of_hasPullback (pV ≫ u) q).flip
  · simp

/-- The base change of an étale morphism to an affine space `𝔸^n_N`: if `U₁ = U ×_N N₁`, then
`ψ₁ : U₁ ⟶ 𝔸^n_{N₁}` with the same coordinates is étale. -/
theorem exists_etale_lift {n : Type u} {U U₁ N N₁ : Scheme.{u}} (qN : N₁ ⟶ N)
    (ψ : U ⟶ 𝔸(n; N)) [Etale ψ] (p₁ : U₁ ⟶ U) (ρ : U₁ ⟶ N₁)
    (hρ : IsPullback p₁ ρ (ψ ≫ (𝔸(n; N) ↘ N)) qN) :
    ∃ ψ₁ : U₁ ⟶ 𝔸(n; N₁), ψ₁ ≫ (𝔸(n; N₁) ↘ N₁) = ρ ∧
      (∀ i, ψ₁.appTop (AffineSpace.coord N₁ i) = p₁.appTop (ψ.appTop (AffineSpace.coord N i))) ∧
      Etale ψ₁ := by
  set ψ₁ : U₁ ⟶ 𝔸(n; N₁) :=
    AffineSpace.homOfVector ρ (fun i => (p₁ ≫ ψ).appTop (AffineSpace.coord N i)) with hψ₁
  have hover : ψ₁ ≫ (𝔸(n; N₁) ↘ N₁) = ρ := AffineSpace.homOfVector_over _ _
  have hcoord : ∀ i, ψ₁.appTop (AffineSpace.coord N₁ i) =
      (p₁ ≫ ψ).appTop (AffineSpace.coord N i) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ _
  have hcomm : ψ₁ ≫ AffineSpace.map n qN = p₁ ≫ ψ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, hover, Category.assoc]
      exact hρ.w.symm
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord, hcoord]
  have hP : IsPullback p₁ ψ₁ ψ (AffineSpace.map n qN) :=
    IsPullback.of_bot (v₂₁ := (𝔸(n; N₁) ↘ N₁)) (v₂₂ := (𝔸(n; N) ↘ N))
      (by rw [hover]; exact hρ) hcomm.symm (AffineSpace.isPullback_map (n := n) qN)
  exact ⟨ψ₁, hover, hcoord, MorphismProperty.of_isPullback (P := @Etale) hP inferInstance⟩

/-- Maps into a pullback. -/
theorem exists_lift_aux {P X Y Z U₁ : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (a : U₁ ⟶ X) (b : U₁ ⟶ Y)
    (hab : a ≫ f = b ≫ g) : ∃ φ : U₁ ⟶ P, φ ≫ fst = a ∧ φ ≫ snd = b :=
  ⟨h.lift a b hab, h.lift_fst a b hab, h.lift_snd a b hab⟩

end Helpers_lem_tzn1_or_etale_base
