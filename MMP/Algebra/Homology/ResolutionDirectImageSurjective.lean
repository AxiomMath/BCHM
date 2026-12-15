module
public import Mathlib
public import MMP.Attr
public import MMP.Algebra.Homology.FiniteResolutionDerivedVanishingAux

/-!
# Surjectivity of direct images along a resolution

Let `f : X ⟶ Y` be a morphism of schemes, let `ℓ` be a natural number and let
`0 → 𝓕_ℓ → ⋯ → 𝓕_1 → 𝓕_0 → 𝓕 → 0` be an exact sequence of `𝒪_X`-modules with final map
`ε : 𝓕_0 → 𝓕`. If `R^i f_* 𝓕_i = 0` for `1 ≤ i ≤ ℓ`, then `f_* ε : f_* 𝓕_0 → f_* 𝓕` is
surjective.

Writing `𝓖 = ker ε`, the sequence `0 → 𝓕_ℓ → ⋯ → 𝓕_1 → 𝓖 → 0` is exact, and dimension shifting
along it gives `R^1 f_* 𝓖 = 0`. The long exact sequence of higher direct images attached to
`0 → 𝓖 → 𝓕_0 → 𝓕 → 0` then shows that `f_* ε` is an epimorphism.

## Main results

* `epi_pushforward_map_of_isZero_rightDerived`: let `f : X ⟶ Y` be a morphism of schemes, `ℓ` a
  natural number, `𝓕` an `𝒪_X`-module, `K` a chain complex of `𝒪_X`-modules and `ε : K.X 0 ⟶ 𝓕` a
  morphism such that `0 → K.X ℓ → ⋯ → K.X 0 → 𝓕 → 0` is exact. If `R^i f_* (K.X i) = 0` for
  `1 ≤ i ≤ ℓ`, then `f_* ε` is an epimorphism of `𝒪_Y`-modules.

## Implementation notes

An exact sequence `0 → 𝓕_ℓ → ⋯ → 𝓕_0 → 𝓕 → 0` is encoded as a chain complex `K` of `𝒪_X`-modules,
with `K.X i = 𝓕_i` for `i ≤ ℓ`, together with an augmentation `ε : K.X 0 ⟶ 𝓕`: `K` vanishes in
degrees above `ℓ`, is exact in every positive degree, `ε` is an epimorphism and
`K.X 1 ⟶ K.X 0 ⟶ 𝓕` is exact. For `i : ℕ`, the higher direct image `R^i f_*` is Mathlib's right
derived functor `(Scheme.Modules.pushforward f).rightDerived i`, and surjectivity of a morphism of
sheaves is `Epi` in the abelian category `Y.Modules`.

Lazarsfeld [lazarsfeld2004] states surjectivity of `f_* ε` for `ℓ ≥ 1`. Surjectivity also holds
for `ℓ = 0`, where `ε` is an isomorphism, so no lower bound on `ℓ` is imposed.

Surjectivity of `G.map ε` is proved for any left exact additive functor `G : C ⥤ D` between abelian
categories, where `C` has injective resolutions, and specialised to `G = f_*`. The vanishing of
`R^1 G (ker ε)` comes from dimension shifting along `ker (K.d (j + 1) j)`, using for each `j : ℕ`
the short exact sequence `ker (K.d (j + 2) (j + 1)) ⟶ K.X (j + 2) ⟶ ker (K.d (j + 1) j)`.

## References

* [Lazarsfeld, *Positivity in Algebraic Geometry I*, proof of Theorem 1.8.3][lazarsfeld2004]
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

section Generic

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]

/-- The short complex `ker f ⟶ X₁ ⟶ ker g` attached to a short complex `X₁ ⟶ X₂ ⟶ X₃`. -/
private noncomputable def kerSC (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (kernel.ι S.f) (kernel.lift S.g S.f S.zero) (by
    rw [← cancel_mono (kernel.ι S.g)]; simp)

private lemma kerSC_shortExact {S : ShortComplex C} (hS : S.Exact) : (kerSC S).ShortExact := by
  haveI : Epi (kernel.lift S.g S.f S.zero) := (ShortComplex.exact_iff_epi_kernel_lift S).1 hS
  refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (kernel.ι S.f))) this
  let φ : kerSC S ⟶ ShortComplex.mk (kernel.ι S.f) S.f (by simp) :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι S.g) (by simp [kerSC]) (by simp [kerSC])
  haveI : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  haveI : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι S.g))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel S.f)

variable [HasInjectiveResolutions C]

private theorem isZero_rightDerived_of_isZero (G : C ⥤ D) [G.Additive] (p : ℕ) {Z : C}
    (h : IsZero Z) : IsZero ((G.rightDerived p).obj Z) := by
  haveI := MMP.FiniteResolutionDerivedVanishing.enoughInjectives_of_hasInjectiveResolutions (C := C)
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  exact Functor.map_isZero
    (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G |>.functor p) h

/-- If `K` vanishes above degree `ℓ`, is exact in positive degrees and `R^i G (K.X i) = 0` for
`1 ≤ i ≤ ℓ`, then `R^(j + 2) G (ker (K.d (j + 1) j)) = 0` whenever `ℓ ≤ j + 1 + k`. -/
private theorem isZero_rightDerived_ker (G : C ⥤ D) [G.Additive] {ℓ : ℕ} (K : ChainComplex C ℕ)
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
    exact MMP.FiniteResolutionDerivedVanishing.isZero_rightDerived_X₃_of_shortExact G (hT j) (j + 2)
      (hX j) (ih (j + 1) (by omega))

/-- Let `G` be a left exact additive functor and `K.X ℓ → ⋯ → K.X 0 → F → 0` an exact sequence with
last map `ε`. If `R^i G (K.X i) = 0` for `1 ≤ i ≤ ℓ`, then `G.map ε` is an epimorphism. -/
private theorem epi_map_of_resolution (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {F : C} {ℓ : ℕ} (K : ChainComplex C ℕ) (ε : K.X 0 ⟶ F)
    (hzero : ∀ i, ℓ < i → IsZero (K.X i)) (hexact : ∀ i, 0 < i → K.ExactAt i) [Epi ε]
    (w : K.d 1 0 ≫ ε = 0) (hex : (ShortComplex.mk _ _ w).Exact)
    (hvan : ∀ i, 1 ≤ i → i ≤ ℓ → IsZero ((G.rightDerived i).obj (K.X i))) :
    Epi (G.map ε) := by
  have hZ := isZero_rightDerived_ker G K hzero hexact hvan ℓ 0 (by omega)
  have hT := kerSC_shortExact hex
  have h1 : IsZero ((G.rightDerived 1).obj (kernel ε)) := by
    refine MMP.FiniteResolutionDerivedVanishing.isZero_rightDerived_X₃_of_shortExact G hT 1 ?_ hZ
    by_cases h : 1 ≤ ℓ
    · exact hvan 1 le_rfl h
    · exact isZero_rightDerived_of_isZero G _ (hzero 1 (by omega))
  have hT2 : (ShortComplex.mk (kernel.ι ε) ε (kernel.condition ε)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel ε) inferInstance inferInstance
  haveI := MMP.FiniteResolutionDerivedVanishing.enoughInjectives_of_hasInjectiveResolutions (C := C)
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  have h := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G).exact_δ₁ hT2 0
  have hepi : Epi ((G.rightDerived 0).map ε) := h.epi_f (h1.eq_of_tgt _ _)
  rw [← NatIso.naturality_1 G.rightDerivedZeroIsoSelf ε]
  infer_instance

end Generic

/-- **Chasing a resolution: surjectivity.** Let `f : X ⟶ Y` be a morphism of schemes and
`0 → K.X ℓ → ⋯ → K.X 0 → 𝓕 → 0` an exact sequence of `𝒪_X`-modules with last map `ε`. If
`R^i f_* (K.X i) = 0` for `1 ≤ i ≤ ℓ`, then `f_* ε` is an epimorphism. -/
@[mmp "lem_wpos_chase_surjective"]
public theorem epi_pushforward_map_of_isZero_rightDerived {X Y : Scheme.{u}} (f : X ⟶ Y)
    {𝓕 : X.Modules} {ℓ : ℕ} (K : ChainComplex X.Modules ℕ) (ε : K.X 0 ⟶ 𝓕)
    (hzero : ∀ i, ℓ < i → IsZero (K.X i)) (hexact : ∀ i, 0 < i → K.ExactAt i) [Epi ε]
    (w : K.d 1 0 ≫ ε = 0) (hex : (ShortComplex.mk _ _ w).Exact)
    (hvan : ∀ i, 1 ≤ i → i ≤ ℓ →
      IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj (K.X i))) :
    Epi ((Scheme.Modules.pushforward f).map ε) := by
  exact epi_map_of_resolution (Scheme.Modules.pushforward f) K ε hzero hexact w hex hvan

end MMP
