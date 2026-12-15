module

public import Mathlib
public import MMP.Attr
public import MMP.Algebra.Homology.FiniteResolutionDerivedVanishingAux

/-!
Helpers of card `lem_wpos_chase_surjective`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_wpos_chase_surjective` is a card.
-/

@[expose] public section

namespace Helpers_lem_wpos_chase_surjective

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




section Generic

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]

/-- The short complex `ker f ⟶ X₁ ⟶ ker g` attached to a short complex `X₁ ⟶ X₂ ⟶ X₃`. -/
noncomputable def kerSC (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (kernel.ι S.f) (kernel.lift S.g S.f S.zero) (by
    rw [← cancel_mono (kernel.ι S.g)]; simp)

lemma kerSC_shortExact {S : ShortComplex C} (hS : S.Exact) : (kerSC S).ShortExact := by
  haveI : Epi (kernel.lift S.g S.f S.zero) := (ShortComplex.exact_iff_epi_kernel_lift S).1 hS
  refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (kernel.ι S.f))) this
  let φ : kerSC S ⟶ ShortComplex.mk (kernel.ι S.f) S.f (by simp) :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι S.g) (by simp [kerSC]) (by simp [kerSC])
  haveI : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  haveI : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι S.g))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel S.f)

variable [HasInjectiveResolutions C]

theorem isZero_rightDerived_of_isZero (G : C ⥤ D) [G.Additive] (p : ℕ) {Z : C}
    (h : IsZero Z) : IsZero ((G.rightDerived p).obj Z) := by
  haveI := Helpers_lem_wpos_chase_vanishing.enoughInjectives_of_hasInjectiveResolutions (C := C)
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  exact Functor.map_isZero
    (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G |>.functor p) h

/-- Dimension shifting along the cycles `ker (K.d (j + 1) j)` of the resolution. -/
theorem isZero_rightDerived_ker (G : C ⥤ D) [G.Additive] {ℓ : ℕ} (K : ChainComplex C ℕ)
    (hzero : ∀ i, ℓ < i → IsZero (K.X i)) (hexact : ∀ i, 0 < i → K.ExactAt i)
    (hvan : ∀ i, 1 ≤ i → i ≤ ℓ → IsZero ((G.rightDerived i).obj (K.X i))) :
    ∀ k j, ℓ ≤ j + 1 + k → IsZero ((G.rightDerived (j + 2)).obj (kernel (K.d (j + 1) j))) := by
  have hT : ∀ j, (kerSC (ShortComplex.mk (K.d (j + 2) (j + 1)) (K.d (j + 1) j)
      (K.d_comp_d _ _ _))).ShortExact := fun j =>
    kerSC_shortExact ((HomologicalComplex.exactAt_iff' K (j + 2) (j + 1) j (by simp)
      (by simp)).1 (hexact (j + 1) (by omega)))
  have hX : ∀ j, IsZero ((G.rightDerived (j + 2)).obj (K.X (j + 2))) := fun j => by
    by_cases h : j + 2 ≤ ℓ
    · exact hvan _ (by omega) h
    · exact isZero_rightDerived_of_isZero G _ (hzero _ (by omega))
  intro k
  induction k with
  | zero =>
    intro j hj
    refine isZero_rightDerived_of_isZero G _ ?_
    have hz : IsZero (K.X (j + 2)) := hzero _ (by omega)
    exact @IsZero.of_epi _ _ _ _ _ (kerSC (ShortComplex.mk (K.d (j + 2) (j + 1)) (K.d (j + 1) j)
      (K.d_comp_d _ _ _))).g (hT j).epi_g hz
  | succ k ih =>
    intro j hj
    exact Helpers_lem_wpos_chase_vanishing.isZero_rightDerived_X₃_of_shortExact G (hT j) (j + 2)
      (hX j) (ih (j + 1) (by omega))

/-- The generic form of the surjectivity statement, for a left exact additive functor. -/
theorem epi_map_of_resolution (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {F : C} {ℓ : ℕ} (K : ChainComplex C ℕ) (ε : K.X 0 ⟶ F)
    (hzero : ∀ i, ℓ < i → IsZero (K.X i)) (hexact : ∀ i, 0 < i → K.ExactAt i) [Epi ε]
    (w : K.d 1 0 ≫ ε = 0) (hex : (ShortComplex.mk _ _ w).Exact)
    (hvan : ∀ i, 1 ≤ i → i ≤ ℓ → IsZero ((G.rightDerived i).obj (K.X i))) :
    Epi (G.map ε) := by
  have hZ := isZero_rightDerived_ker G K hzero hexact hvan ℓ 0 (by omega)
  have hT := kerSC_shortExact hex
  have h1 : IsZero ((G.rightDerived 1).obj (kernel ε)) := by
    refine Helpers_lem_wpos_chase_vanishing.isZero_rightDerived_X₃_of_shortExact G hT 1 ?_ hZ
    by_cases h : 1 ≤ ℓ
    · exact hvan 1 le_rfl h
    · exact isZero_rightDerived_of_isZero G _ (hzero 1 (by omega))
  have hT2 : (ShortComplex.mk (kernel.ι ε) ε (kernel.condition ε)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel ε) inferInstance inferInstance
  haveI := Helpers_lem_wpos_chase_vanishing.enoughInjectives_of_hasInjectiveResolutions (C := C)
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  have h := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G).exact_δ₁ hT2 0
  have hepi : Epi ((G.rightDerived 0).map ε) := h.epi_f (h1.eq_of_tgt _ _)
  rw [← NatIso.naturality_1 G.rightDerivedZeroIsoSelf ε]
  infer_instance

end Generic

end Helpers_lem_wpos_chase_surjective
