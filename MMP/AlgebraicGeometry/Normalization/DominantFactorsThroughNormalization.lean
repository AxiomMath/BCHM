module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.NormalizationOfVariety
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Dominant morphisms from normal schemes factor through the normalization

Let `V` be a variety with normalization `ν : Vᵛ ⟶ V` and let `h : Y ⟶ V` be a dominant morphism
from a normal variety. Then `h` factors uniquely as `h = hᵛ ≫ ν`.

The proof uses only that `ν` is finite and birational. Over a dense open `V₀ ⊆ V` the morphism `ν`
is an isomorphism, so `h` lifts through `ν` over `h⁻¹(V₀)`. This open contains the generic point
of `Y`. A section of the finite morphism `Y ×_V Vᵛ ⟶ Y` over such an open of the normal integral
scheme `Y` extends to a global section, and its composite with the projection to `Vᵛ` is the
lift. Uniqueness holds because two lifts agree on the dense open `h⁻¹(V₀)` and `ν` is separated.

## Main results

* `Mori.IsBirationalMorphism.existsUnique_lift_of_isFinite`: a dominant morphism from a normal
  integral scheme to `V` lifts uniquely through a finite birational morphism `ν : Vᵛ ⟶ V` of
  integral schemes.

## Implementation notes

The theorem is not stated for the normalization `ν` of a variety `V`
(`exists_normalization_of_isVariety`) and a dominant morphism of varieties `h : Y ⟶ V` with `Y`
normal, but in greater generality: `V` and `Vᵛ` are integral, `ν` is finite and birational
(`Mori.IsBirationalMorphism`), and `Y` is a normal integral scheme. Normality of `Vᵛ` and the base
field play no role. Since `h = hᵛ ≫ ν`, the lift is automatically a morphism over the base field.

## References

* [Stacks, Tag 035Q]
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace MMP.Mori

/-- **Dominant morphisms from normal schemes lift through the normalization.** Let `ν : Vᵛ ⟶ V` be
a finite birational morphism of integral schemes, for instance the normalization of a variety, and
`h : Y ⟶ V` a dominant morphism from a normal integral scheme. Then there is a unique morphism
`hᵛ : Y ⟶ Vᵛ` with `hᵛ ≫ ν = h`. -/
@[mmp "lem_bsl_stacks_normalization_factor"]
public theorem IsBirationalMorphism.existsUnique_lift_of_isFinite {V Vν Y : Scheme.{u}}
    [IsIntegral V] [IsIntegral Vν] {ν : Vν ⟶ V} [IsFinite ν] (hν : IsBirationalMorphism ν)
    [IsIntegral Y] [IsNormal Y] (h : Y ⟶ V) [IsDominant h] :
    ∃! g : Y ⟶ Vν, g ≫ ν = h := by
  haveI : Finite (irreducibleComponents V) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  haveI : Finite (irreducibleComponents Vν) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V₀, hV₀, hiso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational ν
    (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hν) (Or.inr inferInstance)
    (Or.inl ⟨inferInstance, inferInstance⟩)
  set U : Y.Opens := h ⁻¹ᵁ V₀
  have hU : genericPoint Y ∈ U := by
    show h (genericPoint Y) ∈ V₀
    rw [genericPoint_eq_of_isDominant h]
    exact ((genericPoint_spec V).mem_open_set_iff V₀.isOpen).mpr (by simpa using hV₀.nonempty)
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : IsDominant U.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨_, hU⟩⟩
  have huniq : ∀ g₁ g₂ : Y ⟶ Vν, g₁ ≫ ν = h → g₂ ≫ ν = h → g₁ = g₂ := by
    intro g₁ g₂ h₁ h₂
    have hle : ∀ g : Y ⟶ Vν, g ≫ ν = h → U ≤ g ⁻¹ᵁ (ν ⁻¹ᵁ V₀) := by
      intro g hg x hx
      show ν (g x) ∈ V₀
      rw [← Scheme.Hom.comp_apply, hg]
      exact hx
    have hres : ∀ g : Y ⟶ Vν, (hg : g ≫ ν = h) →
        g.resLE (ν ⁻¹ᵁ V₀) U (hle g hg) ≫ ((ν ∣_ V₀) ≫ V₀.ι) = U.ι ≫ h := by
      intro g hg
      rw [morphismRestrict_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hg]
    have hmono : Mono ((ν ∣_ V₀) ≫ V₀.ι) := mono_comp _ _
    have heq : g₁.resLE (ν ⁻¹ᵁ V₀) U (hle g₁ h₁) = g₂.resLE (ν ⁻¹ᵁ V₀) U (hle g₂ h₂) :=
      (cancel_mono ((ν ∣_ V₀) ≫ V₀.ι)).mp ((hres g₁ h₁).trans (hres g₂ h₂).symm)
    refine ext_of_isDominant_of_isSeparated ν (h₁.trans h₂.symm) U.ι ?_
    rw [← Scheme.Hom.resLE_comp_ι g₁ (hle g₁ h₁), ← Scheme.Hom.resLE_comp_ι g₂ (hle g₂ h₂), heq]
  let t : U.toScheme ⟶ Vν := (h ∣_ V₀) ≫ inv (ν ∣_ V₀) ≫ (ν ⁻¹ᵁ V₀).ι
  have ht : t ≫ ν = U.ι ≫ h := by
    simp only [t, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    exact morphismRestrict_ι h V₀
  let π := pullback.snd ν h
  let t' : U.toScheme ⟶ pullback ν h := pullback.lift t U.ι ht
  have ht' : t' ≫ π = U.ι := pullback.lift_snd _ _ _
  have hYfin' : ∀ W : Y.Opens, (irreducibleComponents (W : Set Y)).Finite := by
    intro W
    rcases (W : Set Y).eq_empty_or_nonempty with hW | hW
    · have : IsEmpty (W : Set Y) := Set.isEmpty_coe_sort.mpr hW
      exact Set.toFinite _
    · have : IrreducibleSpace (W : Set Y) := Subtype.irreducibleSpace
        ⟨hW, (IrreducibleSpace.isIrreducible_univ Y).2.open_subset W.isOpen (Set.subset_univ _)⟩
      rw [irreducibleComponents_eq_singleton]
      exact Set.finite_singleton _
  have hYfin : ∀ W : Y.Opens, IsCompact (W : Set Y) → (irreducibleComponents W).Finite :=
    fun W _ => hYfin' W
  have := Scheme.quasiCompactFromGenericPointResidueFields Y hYfin
  have := Scheme.quasiSeparatedFromGenericPointResidueFields Y
  let f := Scheme.fromGenericPointResidueFields Y
  have hrangef : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.range_fromGenericPointResidueFields, Scheme.Opens.range_ι,
      genericPoints_eq_singleton, Set.singleton_subset_iff]
    exact hU
  let ιg := IsOpenImmersion.lift U.ι f hrangef
  have hιg : ιg ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have H : f = (ιg ≫ t') ≫ π := by rw [Category.assoc, ht', hιg]
  have := Scheme.isIso_normalization_of_isNormal Y hYfin
  let s : Y ⟶ pullback ν h :=
    inv (Scheme.normalization Y hYfin) ≫ Scheme.Hom.normalizationDesc f _ π H
  have hs : s ≫ π = 𝟙 Y := by
    simp only [s, Category.assoc, Scheme.Hom.normalizationDesc_comp]
    exact IsIso.inv_hom_id _
  have hlift : (s ≫ pullback.fst ν h) ≫ ν = h := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (s ≫ π) ≫ h = h
    rw [hs, Category.id_comp]
  exact ⟨s ≫ pullback.fst ν h, hlift, fun g hg => huniq _ _ hg hlift⟩

end MMP.Mori
