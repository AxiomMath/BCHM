module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.SemistableReduction.BaseChangeMainComponent
public import MMP.AlgebraicGeometry.Toroidal.MainComponentAutomorphismInvariance

/-!
# Automorphisms over the base act on the main component of a base change

Let `f : X ⟶ B` and `a : B₁ ⟶ B` be morphisms of schemes with `B₁` irreducible, and let `M` be
the main component of `X ×_B B₁`, with closed immersion `i : M ⟶ X ×_B B₁`. An automorphism `γ`
of `X` over `B` (that is, `γ ≫ f = f`) induces the automorphism `γ ×_B id_{B₁}` of `X ×_B B₁`,
which preserves the fibre over the generic point of `B₁` and hence its closure.
Therefore it restricts to a unique automorphism `ε` of `M` with `ε ≫ i = i ≫ (γ ×_B id_{B₁})`.

## Main results

* `existsUnique_baseChangeMainComponent_iso_comm`: there is a unique automorphism of the main
  component compatible with `γ ×_B id_{B₁}`.

## Implementation notes

The main component is `(baseChangeMainComponent f a).subscheme` and `i` is its inclusion
`(baseChangeMainComponent f a).subschemeι`; the morphism `γ ×_B id_{B₁}` is
`pullback.map f a f a γ.hom (𝟙 B₁) (𝟙 B)`. The statement holds for arbitrary schemes, with only
`B₁` irreducible (so that its generic point exists); the hypotheses that the schemes are varieties
and the morphisms dominant are not needed.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- If two mutually inverse endomorphisms `φ`, `ψ` of a scheme both pull the ideal sheaf `I` back
to itself, then `φ` restricts uniquely to an automorphism of the closed subscheme of `I`. -/
private lemma exists_unique_restrict_of_comap_eq {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (φ ψ : Y ⟶ Y) (h1 : φ ≫ ψ = 𝟙 Y) (h2 : ψ ≫ φ = 𝟙 Y)
    (hφ : I.comap φ = I) (hψ : I.comap ψ = I) :
    ∃! ε : I.subscheme ≅ I.subscheme, ε.hom ≫ I.subschemeι = I.subschemeι ≫ φ := by
  have m : Mono I.subschemeι := inferInstance
  let a := I.subschemeMap I φ (Scheme.IdealSheafData.le_map_iff_comap_le.2 hφ.le)
  let b := I.subschemeMap I ψ (Scheme.IdealSheafData.le_map_iff_comap_le.2 hψ.le)
  have ha : a ≫ I.subschemeι = I.subschemeι ≫ φ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hb : b ≫ I.subschemeι = I.subschemeι ≫ ψ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  refine ⟨⟨a, b, ?_, ?_⟩, ha, ?_⟩
  · rw [← cancel_mono I.subschemeι]; simp [reassoc_of% ha, hb, h1]
  · rw [← cancel_mono I.subschemeι]; simp [reassoc_of% hb, ha, h2]
  · intro ε hε
    ext1
    rw [← cancel_mono I.subschemeι, hε, ha]

/-- **An automorphism over the base acts on the main component.** Let `f : X ⟶ B`,
`a : B₁ ⟶ B` with `B₁` irreducible, and let `γ` be an automorphism of `X` with `γ ≫ f = f`.
Then there is a unique automorphism `ε` of the main component `M` of `X ×_B B₁` such that
`ε ≫ i = i ≫ (γ ×_B id_{B₁})`, where `i : M ⟶ X ×_B B₁` is the closed immersion. -/
@[mmp "lem_tzn2_main_component_action"]
public theorem existsUnique_baseChangeMainComponent_iso_comm {X B B₁ : Scheme.{u}} (f : X ⟶ B)
    (a : B₁ ⟶ B) [IrreducibleSpace B₁] (γ : X ≅ X) (hγ : γ.hom ≫ f = f) :
    ∃! ε : (baseChangeMainComponent f a).subscheme ≅ (baseChangeMainComponent f a).subscheme,
      ε.hom ≫ (baseChangeMainComponent f a).subschemeι =
        (baseChangeMainComponent f a).subschemeι ≫
          pullback.map f a f a γ.hom (𝟙 B₁) (𝟙 B) (by simp [hγ]) (by simp) := by
  have hγ' : γ.symm.hom ≫ f = f := by rw [Iso.symm_hom, Iso.inv_comp_eq, hγ]
  have hφ := genericFiberMainComponent_comap_pullbackMap f a γ hγ
  have hψ := genericFiberMainComponent_comap_pullbackMap f a γ.symm hγ'
  refine exists_unique_restrict_of_comap_eq (baseChangeMainComponent f a) _ _ ?_ ?_ hφ hψ
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext <;> simp

end MMP

end
