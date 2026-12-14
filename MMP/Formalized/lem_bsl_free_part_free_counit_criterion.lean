module
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
# Surjectivity of the pullback–pushforward counit on stalks

Let `h : Y ⟶ U` be a morphism of schemes and `F` an `𝒪_Y`-module. The counit
`h^* h_* F ⟶ F` of the adjunction `h^* ⊣ h_*` is an epimorphism of sheaves of modules as soon as,
for every `y ∈ Y`, the germs at `y` of the sections of `F` over the opens `h⁻¹ V`, with `V` an
open of `U` containing `h y`, span the stalk `F_y` over `𝒪_{Y,y}`.

## Main results

* `epi_counit_of_span_relativeGerms_eq_top`: if at every point the germs of sections
  over preimages of opens of the base span the stalk, the counit of the adjunction `h^* ⊣ h_*` is
  an epimorphism.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Fourfold

/-- Let `h : Y ⟶ U` be a morphism of schemes and `F` an `𝒪_Y`-module. If for every `y ∈ Y` the
germs at `y` of the sections of `F` over the opens `h⁻¹ V`, `h y ∈ V`, span the stalk `F_y` over
`𝒪_{Y,y}` (e.g. the germ `t_y` of one section `t ∈ F(h⁻¹ V)`, `h y ∈ V`, generates `F_y`), then
the counit `h^* h_* F ⟶ F` of the adjunction `h^* ⊣ h_*` is an epimorphism in `Y.Modules`. -/
@[mmp "lem_bsl_free_part_free_counit_criterion"]
public theorem epi_counit_of_span_relativeGerms_eq_top {Y U : Scheme.{u}} (h : Y ⟶ U)
    (F : Y.Modules)
    (hF : ∀ y : Y, Submodule.span (Stacks.ModuleSkyscraper.Stalk Y.ringCatSheaf y)
      (relativeGerms h F y) = ⊤) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction h).counit.app F) := by
  refine (SheafOfModules.epi_iff_surjective_stalkMap _).mpr ?_
  intro y
  have hle : Submodule.span (Stacks.ModuleSkyscraper.Stalk Y.ringCatSheaf y)
      (relativeGerms h F y) ≤
      LinearMap.range (ModuleCat.Hom.hom (SheafOfModules.stalkMap _ y
        ((Scheme.Modules.pullbackPushforwardAdjunction h).counit.app F))) := by
    rw [Submodule.span_le]
    rintro m ⟨V, hV, s, rfl⟩
    have := congr_arg (fun k => (ConcreteCategory.hom (k.val.app (Opposite.op V))) s)
      ((Scheme.Modules.pullbackPushforwardAdjunction h).right_triangle_components F)
    have e : (((Scheme.Modules.pullbackPushforwardAdjunction h).counit.app F).val.app
        (Opposite.op (h ⁻¹ᵁ V)))
        ((ConcreteCategory.hom (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
          ((Scheme.Modules.pushforward h).obj F)).val.app (Opposite.op V))) s) = s := this
    refine ⟨Stacks.ModuleSkyscraper.modGerm Y.ringCatSheaf y _ (h ⁻¹ᵁ V) hV
      ((ConcreteCategory.hom (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
        ((Scheme.Modules.pushforward h).obj F)).val.app (Opposite.op V))) s), ?_⟩
    refine Eq.trans ?_ (congrArg (Stacks.ModuleSkyscraper.modGerm Y.ringCatSheaf y F
      (h ⁻¹ᵁ V) hV) e)
    exact TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) _ _ _ _ _
  intro m
  have : m ∈ LinearMap.range (ModuleCat.Hom.hom (SheafOfModules.stalkMap _ y
        ((Scheme.Modules.pullbackPushforwardAdjunction h).counit.app F))) :=
    hle (by rw [hF y]; trivial)
  exact this

end MMP.Fourfold
