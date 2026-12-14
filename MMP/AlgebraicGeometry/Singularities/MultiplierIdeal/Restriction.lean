module

public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.EffectiveIdealSheaf

/-!
# Stalks of ideal sheaves and restriction of multiplier ideals

An element of the stalk `I_x` of an ideal sheaf `I` at a point `x` of an affine open `U` is a
fraction `f / u` with `f ∈ I(U)` and `u` a function on `U` invertible at `x`, since `𝒪_{X,x}` is
a localisation of `Γ(X, U)`.

A multiplier ideal `𝒥 = 𝒥_μ(X, D) = μ_*𝒪_{X'}(K_{X'/X} - ⌊μ^*D⌋)` on an integral scheme `X` is
recorded by its sections over the opens of `X`, as subsets of `K(X)`. Since `μ` is dominant, a
section over `U` restricts to a section over every non-empty open `V ⊆ U`, and the only section
over `∅` is `0`. When `X` is a smooth variety and `D` is effective, `𝒥` is an ideal sheaf.

## Main results

* `AlgebraicGeometry.IdealSheafData.exists_mul_germ_eq_of_mem_stalk`: an element `s` of the
  stalk of `I` at `x ∈ U` satisfies `s u = f` on germs, with `f ∈ I(U)` and `u` a unit at `x`.
* `MMP.Intersection.IsMultiplierIdeal.subset_of_le_of_ne_bot`: `𝒥(U) ⊆ 𝒥(V)` for non-empty
  opens `V ⊆ U`.
* `MMP.Intersection.IsMultiplierIdeal.eq_zero_of_mem_bot`: `𝒥(∅) = 0`.
* `MMP.Intersection.IsMultiplierIdeal.exists_idealSheafData`: the multiplier ideal of an
  effective `ℝ`-divisor on a smooth variety is the ideal sheaf of some
  `AlgebraicGeometry.Scheme.IdealSheafData` on every non-empty affine open.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapter 9
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.IdealSheafData

/-- An element `s` of the stalk at `x` of an ideal sheaf `I` is a fraction of sections of `I` over
an affine open `U ∋ x`: `s · u = f` on germs at `x`, with `f ∈ I(U)` and `u ∈ Γ(X, U)` invertible
at `x`. -/
theorem exists_mul_germ_eq_of_mem_stalk {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) {x : X} (hx : x ∈ (U : X.Opens)) {s : X.presheaf.stalk x}
    (hs : s ∈ IdealSheafData.stalk I x) :
    ∃ f u : Γ(X, (U : X.Opens)), f ∈ I.ideal U ∧
      IsUnit ((X.presheaf.germ (U : X.Opens) x hx).hom u) ∧
      s * (X.presheaf.germ (U : X.Opens) x hx).hom u =
        (X.presheaf.germ (U : X.Opens) x hx).hom f := by
  letI : Algebra Γ(X, (U : X.Opens)) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : (U : X.Opens))
  haveI := U.2.isLocalization_stalk ⟨x, hx⟩
  have hmap := TopCat.Presheaf.stalk_open_algebraMap (X := X.toTopCat) X.presheaf
    (U := (U : X.Opens)) ⟨x, hx⟩
  rw [IdealSheafData.stalk_eq_map_germ I x U hx, ← hmap] at hs
  obtain ⟨⟨⟨f, hf⟩, ⟨u, hu⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x)).mp hs
  refine ⟨f, u, hf, ?_, by simpa only [hmap] using h⟩
  rw [← hmap]
  exact IsLocalization.map_units (X.presheaf.stalk x)
    (⟨u, hu⟩ : (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)

end AlgebraicGeometry.IdealSheafData

namespace MMP.Intersection

/-- The preimage of an open under a dominant morphism is empty only if the open is. -/
private theorem preimage_eq_bot_iff {X' X : Scheme.{u}} (μ : X' ⟶ X) [IsDominant μ]
    (U : X.Opens) : μ ⁻¹ᵁ U = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => ?_, fun h => h ▸ Scheme.Hom.preimage_bot μ⟩
  by_contra hU
  obtain ⟨a, ha⟩ := μ.denseRange.exists_mem_open U.2
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU)
  exact (h ▸ (ha : a ∈ μ ⁻¹ᵁ U) : a ∈ (⊥ : X'.Opens))

namespace IsMultiplierIdeal

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}
  {Dc : RCartierDivisor X} {J : X.Opens → Set X.functionField}

/-- A section of a multiplier ideal over `U` restricts to a section over every non-empty open
`V ⊆ U`. -/
theorem subset_of_le_of_ne_bot (h : IsMultiplierIdeal sX Dc J) {U V : X.Opens} (hVU : V ≤ U)
    (hV : V ≠ ⊥) : J U ⊆ J V := by
  obtain ⟨X', μ, -, _, _, _, _, _, _, _, -, -, -, rfl⟩ := h
  rintro g ⟨-, h1⟩
  refine ⟨fun h => absurd ((preimage_eq_bot_iff μ V).mp h) hV, fun P hP => h1 P ?_⟩
  obtain ⟨y, hy1, hy2⟩ := hP
  exact ⟨y, hy1, hVU (show μ y ∈ V from hy2)⟩

/-- The only section of a multiplier ideal over the empty open is `0`. -/
theorem eq_zero_of_mem_bot (h : IsMultiplierIdeal sX Dc J) {g : X.functionField}
    (hg : g ∈ J ⊥) : g = 0 := by
  obtain ⟨X', μ, -, _, _, _, _, _, _, _, -, -, -, rfl⟩ := h
  exact hg.1 ((preimage_eq_bot_iff μ ⊥).mpr rfl)

/-- **The multiplier ideal of an effective `ℝ`-divisor on a smooth variety is an ideal sheaf**:
there is an ideal sheaf `I` whose ideal on every non-empty affine open `U` is the set of sections
of `𝒥(X, D)` over `U`. -/
theorem exists_idealSheafData [IsSmoothVariety k sX] {D : MMP.Mori.RDivisor X}
    (hw : IsWeilRDivisorOf Dc D) (hD : 0 ≤ D) (hJ : IsMultiplierIdeal sX Dc J) :
    ∃ I : X.IdealSheafData, ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      J U = X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)) := by
  obtain ⟨X', μ, hμ⟩ := hJ
  exact (hμ.exists_idealSheafData inferInstance
    ((MMP.Mori.isSmoothScheme_iff _).mpr inferInstance) hw (fun P => hD P)).2

end IsMultiplierIdeal

end MMP.Intersection
