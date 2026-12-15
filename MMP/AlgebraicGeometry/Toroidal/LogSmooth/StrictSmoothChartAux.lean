module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Helpers of card `lem_tzn1_strict_smooth_chart`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_strict_smooth_chart` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_strict_smooth_chart

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- Over `S`, let `σ : X ⟶ 𝔸^n_S` be étale and `g : U ⟶ 𝔸^d_X` étale. Then the morphism
`U ⟶ 𝔸^{n+d}_S` whose first `n` coordinates are those of `σ` and whose last `d` coordinates are the
fibre coordinates of `g` is étale, being the composite of `g` and the base change of `σ`. -/
theorem etaleAffineSpacePullback {S X U : Scheme.{u}} (n d : ℕ) (f : X ⟶ S)
    (σ : X ⟶ 𝔸(ULift.{u} (Fin n); S)) [Etale σ] (hσ : σ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = f)
    (g : U ⟶ 𝔸(ULift.{u} (Fin d); X)) [Etale g] :
    ∃ e : U ⟶ 𝔸(ULift.{u} (Fin (n + d)); S), Etale e ∧
      e ≫ 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S = g ≫ 𝔸(ULift.{u} (Fin d); X) ↘ X ≫ f ∧
      (∀ l : Fin n, e.appTop (AffineSpace.coord S ⟨Fin.castAdd d l⟩) =
        g.appTop ((𝔸(ULift.{u} (Fin d); X) ↘ X).appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)))) ∧
      ∀ j : Fin d, e.appTop (AffineSpace.coord S ⟨Fin.natAdd n j⟩) =
        g.appTop (AffineSpace.coord X ⟨j⟩) := by
  let π : 𝔸(ULift.{u} (Fin d); X) ⟶ X := 𝔸(ULift.{u} (Fin d); X) ↘ X
  let ρ : 𝔸(ULift.{u} (Fin (n + d)); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
    AffineSpace.homOfVector (𝔸(ULift.{u} (Fin (n + d)); S) ↘ S)
      (fun l => AffineSpace.coord S ⟨Fin.castAdd d l.down⟩)
  let ψ : 𝔸(ULift.{u} (Fin d); X) ⟶ 𝔸(ULift.{u} (Fin (n + d)); S) :=
    AffineSpace.homOfVector (π ≫ f)
      (fun j => Fin.addCases (motive := fun _ => Γ(𝔸(ULift.{u} (Fin d); X), ⊤))
        (fun l => π.appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)))
        (fun j => AffineSpace.coord X ⟨j⟩) j.down)
  have hψS : ψ ≫ 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S = π ≫ f := AffineSpace.homOfVector_over _ _
  have hρS : ρ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S :=
    AffineSpace.homOfVector_over _ _
  have hψl : ∀ l : Fin n, ψ.appTop (AffineSpace.coord S ⟨Fin.castAdd d l⟩) =
      π.appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)) := by
    intro l
    simp only [ψ, AffineSpace.homOfVector_appTop_coord, Fin.addCases_left]
  have hψr : ∀ j : Fin d, ψ.appTop (AffineSpace.coord S ⟨Fin.natAdd n j⟩) =
      AffineSpace.coord X ⟨j⟩ := by
    intro j
    simp only [ψ, AffineSpace.homOfVector_appTop_coord, Fin.addCases_right]
  have hρl : ∀ l : Fin n, ρ.appTop (AffineSpace.coord S ⟨l⟩) =
      AffineSpace.coord S ⟨Fin.castAdd d l⟩ := fun l => AffineSpace.homOfVector_appTop_coord _ _ _
  have hw : π ≫ σ = ψ ≫ ρ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hρS, hψS, hσ]
    · rintro ⟨l⟩
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hρl, hψl]
  have hP : IsPullback π ψ σ ρ := by
    refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
      (fun s => AffineSpace.homOfVector s.fst
        (fun j => s.snd.appTop (AffineSpace.coord S ⟨Fin.natAdd n j.down⟩))) ?_ ?_ ?_)
    · intro s
      exact AffineSpace.homOfVector_over _ _
    · intro s
      have hl : AffineSpace.homOfVector s.fst
          (fun j : ULift.{u} (Fin d) => s.snd.appTop (AffineSpace.coord S ⟨Fin.natAdd n j.down⟩))
            ≫ π = s.fst := AffineSpace.homOfVector_over _ _
      refine AffineSpace.hom_ext ?_ ?_
      · rw [Category.assoc, hψS, ← Category.assoc, hl, ← hσ, ← Category.assoc, s.condition,
          Category.assoc, hρS]
      · rintro ⟨i⟩
        induction i using Fin.addCases with
        | left l =>
          rw [Scheme.Hom.comp_appTop]
          simp only [CommRingCat.hom_comp, RingHom.comp_apply]
          rw [hψl l, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hl,
            ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, s.condition,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hρl]
        | right j =>
          rw [Scheme.Hom.comp_appTop]
          simp only [CommRingCat.hom_comp, RingHom.comp_apply]
          rw [hψr j, AffineSpace.homOfVector_appTop_coord]
    · intro s m h1 h2
      refine AffineSpace.hom_ext ?_ ?_
      · rw [AffineSpace.homOfVector_over, h1]
      · rintro ⟨j⟩
        rw [AffineSpace.homOfVector_appTop_coord, ← h2, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        rw [hψr j]
  haveI : Etale ψ := MorphismProperty.of_isPullback (P := @Etale) hP ‹Etale σ›
  refine ⟨g ≫ ψ, inferInstance, ?_, ?_, ?_⟩
  · rw [Category.assoc, hψS]
  · intro l
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [hψl l]
  · intro j
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [hψr j]

/-- If the preimage of an ideal sheaf `I` along a smooth morphism `h` is the preimage of a reduced
closed subscheme along a smooth morphism `k`, then so is the preimage of the radical of `I`. -/
theorem radical_comap_eq_of_comap_eq {X Y Z : Scheme.{u}} (I : Y.IdealSheafData)
    (Tb : TopologicalSpace.Closeds Z) (h : X ⟶ Y) [Smooth h] (k : X ⟶ Z) [Smooth k]
    (hJ : I.comap h = (Scheme.IdealSheafData.vanishingIdeal Tb).comap k) :
    I.radical.comap h = (Scheme.IdealSheafData.vanishingIdeal Tb).comap k := by
  have h1 : I.radical.comap h = Scheme.IdealSheafData.vanishingIdeal
      (⟨h.base ⁻¹' (I.support : Set Y), I.support.isClosed.preimage h.continuous⟩ :
        TopologicalSpace.Closeds X) := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := I)]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h _ _ rfl
  have h2 : (Scheme.IdealSheafData.vanishingIdeal Tb).comap k = Scheme.IdealSheafData.vanishingIdeal
      (⟨k.base ⁻¹' (Tb : Set Z), Tb.isClosed.preimage k.continuous⟩ :
        TopologicalSpace.Closeds X) :=
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth k Tb _ rfl
  rw [h1, h2]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  have h3 : h.base ⁻¹' (I.support : Set Y) =
      k.base ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal Tb).support : Set Z) := by
    have := congrArg (fun J : X.IdealSheafData => (J.support : Set X)) hJ
    simp only [Scheme.IdealSheafData.support_comap] at this
    exact this
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h3
  exact h3


end Helpers_lem_tzn1_strict_smooth_chart
