module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_slice_pullback_degree_ideals`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_pullback_degree_ideals` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_pullback_degree_ideals

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry




theorem appLE_congr_hom {A B : Scheme} {φ ψ : A ⟶ B} (hφψ : φ = ψ) (U : B.Opens)
    (V : A.Opens) (e : V ≤ φ ⁻¹ᵁ U) (e' : V ≤ ψ ⁻¹ᵁ U) :
    φ.appLE U V e = ψ.appLE U V e' := by
  subst hφψ; rfl

theorem appLE_homogeneous_aux {A A' X X' B : Scheme} (a pr : A ⟶ X) (a' pr' : A' ⟶ X')
    (fs : A ⟶ B) (fs' : A' ⟶ B) (f : X ⟶ X')
    (g : A ⟶ A') (e1 : a ≫ f = g ≫ a') (e2 : pr ≫ f = g ≫ pr') (e3 : g ≫ fs' = fs) (c : Γ(B, ⊤))
    (V : X'.Opens) (U : X.Opens) (h : U ≤ f ⁻¹ᵁ V) (s : Γ(X', V))
    (hs : a'.appLE V (a' ⁻¹ᵁ V ⊓ pr' ⁻¹ᵁ V) inf_le_left s =
      fs'.appLE ⊤ (a' ⁻¹ᵁ V ⊓ pr' ⁻¹ᵁ V) le_top c *
        pr'.appLE V (a' ⁻¹ᵁ V ⊓ pr' ⁻¹ᵁ V) inf_le_right s) :
    a.appLE U (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) inf_le_left (f.appLE V U h s) =
      fs.appLE ⊤ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) le_top c *
        pr.appLE U (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) inf_le_right (f.appLE V U h s) := by
  have ha : a ⁻¹ᵁ U ≤ g ⁻¹ᵁ (a' ⁻¹ᵁ V) := by
    have := Scheme.Hom.preimage_mono a h
    rwa [← Scheme.Hom.comp_preimage, e1, Scheme.Hom.comp_preimage] at this
  have hp : pr ⁻¹ᵁ U ≤ g ⁻¹ᵁ (pr' ⁻¹ᵁ V) := by
    have := Scheme.Hom.preimage_mono pr h
    rwa [← Scheme.Hom.comp_preimage, e2, Scheme.Hom.comp_preimage] at this
  have hO : a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U ≤ g ⁻¹ᵁ (a' ⁻¹ᵁ V ⊓ pr' ⁻¹ᵁ V) :=
    le_inf (inf_le_left.trans ha) (inf_le_right.trans hp)
  have k1 : f.appLE V U h ≫ a.appLE U (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) inf_le_left =
      a'.appLE V (a' ⁻¹ᵁ V ⊓ pr' ⁻¹ᵁ V) inf_le_left ≫ g.appLE _ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) hO := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom e1 _ _ _ _
  have k2 : f.appLE V U h ≫ pr.appLE U (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) inf_le_right =
      pr'.appLE V (a' ⁻¹ᵁ V ⊓ pr' ⁻¹ᵁ V) inf_le_right ≫ g.appLE _ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) hO := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom e2 _ _ _ _
  have k3 : fs'.appLE ⊤ (a' ⁻¹ᵁ V ⊓ pr' ⁻¹ᵁ V) le_top ≫ g.appLE _ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) hO =
      fs.appLE ⊤ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) le_top :=
    (Scheme.Hom.appLE_comp_appLE g fs' ⊤ (a' ⁻¹ᵁ V ⊓ pr' ⁻¹ᵁ V) (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) le_top
      hO).trans (appLE_congr_hom e3 _ _ _ _)
  have k1' := congrArg (fun φ => φ.hom s) k1
  have k2' := congrArg (fun φ => φ.hom s) k2
  have k3' := congrArg (fun φ => φ.hom c) k3
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at k1' k2' k3'
  rw [k1', k2', ← k3', hs, map_mul]


lemma span_eq_map_span_of_graded {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommMonoid M] [DecidableEq M]
    (𝒜 : M → AddSubgroup A) (ℬ : M → AddSubgroup B) [GradedRing 𝒜] [GradedRing ℬ]
    (f : B →+* A) (hf : ∀ μ b, b ∈ ℬ μ → f b ∈ 𝒜 μ)
    (hφ : AddSubmonoid.closure (Set.image2 (fun a b ↦ a * f b) (𝒜 0 : Set A) Set.univ) = ⊤)
    (lam : M) :
    Ideal.span (𝒜 lam : Set A) = Ideal.map f (Ideal.span (ℬ lam : Set B)) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro c hc
    have key : ∀ x : A, GradedRing.proj 𝒜 lam x ∈ Ideal.map f (Ideal.span (ℬ lam : Set B)) := by
      intro x
      have hx : x ∈ AddSubmonoid.closure
          (Set.image2 (fun a b ↦ a * f b) (𝒜 0 : Set A) Set.univ) := by
        rw [hφ]; trivial
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨a, ha, b, -, rfl⟩ := hx
        have h1 : GradedRing.proj 𝒜 lam (f b) = f (GradedRing.proj ℬ lam b) := by
          induction b using DirectSum.Decomposition.inductionOn ℬ with
          | zero => simp
          | homogeneous m =>
            rename_i i
            by_cases h : i = lam
            · subst h
              simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (hf _ _ m.2),
                DirectSum.decompose_of_mem_same ℬ m.2]
            · simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 (hf _ _ m.2) h,
                DirectSum.decompose_of_mem_ne ℬ m.2 h, map_zero]
          | add x y hx hy => simp [map_add, hx, hy]
        have h2 : GradedRing.proj 𝒜 lam (a * f b) = a * GradedRing.proj 𝒜 lam (f b) := by
          simp only [GradedRing.proj_apply]
          exact DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 ha
        rw [h2, h1]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f (Ideal.subset_span
          (by rw [GradedRing.proj_apply]; exact (DirectSum.decompose ℬ b lam).2)))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    have := key c
    rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hc] at this
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact Ideal.subset_span (hf _ _ hb)

end Helpers_lem_tzn1_qt_slice_pullback_degree_ideals
