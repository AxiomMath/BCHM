module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_equivariant_neighbourhood_chart_transport`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_equivariant_neighbourhood_chart_transport` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_equivariant_neighbourhood_chart_transport

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- The restriction of sections along `V' ≤ V` commutes with the identifications of the global
sections of the open subschemes. -/
theorem topIso_homOfLE {B : Scheme.{u}} (V' V : B.Opens) (hV' : V' ≤ V) :
    B.presheaf.map (homOfLE hV').op ≫ V'.topIso.inv =
      V.topIso.inv ≫ (B.homOfLE hV').appTop := by
  rw [← cancel_mono V'.topIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Iso.eq_inv_comp]
  simp only [Scheme.Opens.topIso_hom, Scheme.homOfLE_appTop]
  refine (B.presheaf.map_comp _ _).symm.trans
    (Eq.trans (congrArg B.presheaf.map ?_) (B.presheaf.map_comp _ _))
  exact Subsingleton.elim _ _

/-- The map `V' → 𝔸^r` of the restricted base chart is the composite `V' ⊆ V → 𝔸^r`. -/
theorem baseSq {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V' V : B.Opens) (hV' : V' ≤ V) (r : ℕ) (u : Fin r → Γ(B, V)) :
    V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦
              V'.topIso.inv (B.presheaf.map (homOfLE hV').op (u i.down))) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶
              Γ(V'.toScheme, ⊤)) =
      B.homOfLE hV' ≫ V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)) := by
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc]
  congr 1
  refine (congrArg Spec.map ?_).trans (Spec.map_comp _ _)
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    refine (MvPolynomial.eval₂Hom_C _ _ _).trans (Eq.trans ?_
      (congrArg (Scheme.Hom.appTop (B.homOfLE hV')).hom (MvPolynomial.eval₂Hom_C _ _ _)).symm)
    rw [← Scheme.homOfLE_ι B hV']
    simp only [Scheme.Hom.comp_appTop, Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply]
    rfl
  · intro i
    refine (MvPolynomial.eval₂Hom_X' _ _ _).trans (Eq.trans ?_
      (congrArg (Scheme.Hom.appTop (B.homOfLE hV')).hom (MvPolynomial.eval₂Hom_X' _ _ _)).symm)
    exact congrArg (fun φ => φ.hom (u i.down)) (topIso_homOfLE V' V hV')

/-- Restricting the base of a relative affine space over a fibre product along an open
immersion `V' → V`: an étale morphism into the big model that lies over `V'` lifts to an étale
morphism into the small model. -/
theorem exists_etale_lift_affineSpace_pullback {A V' V Q U' : Scheme.{u}} {n : Type u}
    (h : V' ⟶ V) [IsOpenImmersion h]
    (a : V' ⟶ A) (a₀ : V ⟶ A) (b : Q ⟶ A) (ha : h ≫ a₀ = a)
    (ψ₀ : U' ⟶ 𝔸(n; pullback a₀ b)) [Etale ψ₀] (q : U' ⟶ V')
    (hq : q ≫ h = ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) ≫ pullback.fst a₀ b) :
    ∃ ψ : U' ⟶ 𝔸(n; pullback a b), Etale ψ ∧
      ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.fst a b = q ∧
      ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.snd a b =
        ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) ≫ pullback.snd a₀ b ∧
      ∀ j : n, ψ.appTop (AffineSpace.coord (pullback a b) j) =
        ψ₀.appTop (AffineSpace.coord (pullback a₀ b) j) := by
  have hc : q ≫ a = (ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) ≫ pullback.snd a₀ b) ≫ b := by
    rw [← ha, ← Category.assoc, hq]
    simp [pullback.condition]
  let pm : pullback a b ⟶ pullback a₀ b :=
    pullback.map a b a₀ b h (𝟙 Q) (𝟙 A) (by simp [ha]) (by simp)
  have hpm : IsOpenImmersion pm := by
    have h1 : IsPullback pm (pullback.fst a b) (pullback.fst a₀ b) h := by
      have hR : IsPullback (pullback.snd a₀ b) (pullback.fst a₀ b) b a₀ :=
        (IsPullback.of_hasPullback a₀ b).flip
      have hO : IsPullback (pullback.snd a b) (pullback.fst a b) b (h ≫ a₀) := by
        rw [ha]; exact (IsPullback.of_hasPullback a b).flip
      refine IsPullback.of_right (h₁₁ := pm) (h₁₂ := pullback.snd a₀ b) (h₂₁ := h) (h₂₂ := a₀)
        ?_ ?_ hR
      · simpa [pm] using hO
      · simp [pm]
    exact MorphismProperty.of_isPullback h1.flip (inferInstance : IsOpenImmersion h)
  let p : U' ⟶ pullback a b := pullback.lift q
    (ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) ≫ pullback.snd a₀ b) hc
  let ψ : U' ⟶ 𝔸(n; pullback a b) :=
    AffineSpace.homOfVector p (fun j => ψ₀.appTop (AffineSpace.coord (pullback a₀ b) j))
  have hp : p ≫ pm = ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b) := by
    apply pullback.hom_ext
    · simp [p, pm, hq]
    · simp [p, pm]
  have hψ : ψ ≫ AffineSpace.map n pm = ψ₀ := by
    have : ψ₀ = AffineSpace.homOfVector (ψ₀ ≫ (𝔸(n; pullback a₀ b) ↘ pullback a₀ b))
        (fun j => ψ₀.appTop (AffineSpace.coord (pullback a₀ b) j)) := by
      apply AffineSpace.hom_ext
      · simp [AffineSpace.homOfVector_over]
      · intro i; simp [AffineSpace.homOfVector_appTop_coord]
    conv_rhs => rw [this]
    rw [AffineSpace.map, AffineSpace.comp_homOfVector]
    congr 1
    · simp [ψ, AffineSpace.homOfVector_over, hp]
    · funext j; simp [ψ, AffineSpace.homOfVector_appTop_coord]
  have hι : IsOpenImmersion (AffineSpace.map n pm) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map pm).flip hpm
  have hover : ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) = p :=
    AffineSpace.homOfVector_over _ _
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · have h2 : Etale (ψ ≫ AffineSpace.map n pm) := by rw [hψ]; infer_instance
    exact MorphismProperty.of_postcomp (@Etale) (W' := @Etale) _ _
      (inferInstance : Etale (AffineSpace.map n pm)) h2
  · rw [reassoc_of% hover]; simp [p]
  · rw [reassoc_of% hover]; simp [p]
  · intro j; simp [ψ, AffineSpace.homOfVector_appTop_coord]

end Helpers_lem_tzn1_qt_equivariant_neighbourhood_chart_transport
