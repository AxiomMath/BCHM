module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.CompareTorifiedModelAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TorusReductionAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux

/-!
Helpers of card `lem_tzn1_qt_model_torific_reduction`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_model_torific_reduction` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_model_torific_reduction

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



lemma spec_mapDomain_comp_algebraMap {k : Type u} [Field k] {M₁ M₂ : Type u}
    [AddCommMonoid M₁] [AddCommMonoid M₂] (f : M₁ →+ M₂) :
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k f)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M₁))) =
    Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M₂))) := by
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  simp [AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.coe_algebraMap,
    AddMonoidAlgebra.mapDomain_single]


/-- The preimage of an intersection of ideal sheaves along an isomorphism. -/
lemma comap_inf_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (J₁ J₂ : Y.IdealSheafData) : (J₁ ⊓ J₂).comap f = J₁.comap f ⊓ J₂.comap f := by
  apply le_antisymm
  · exact le_inf (Scheme.IdealSheafData.comap_mono f inf_le_left)
      (Scheme.IdealSheafData.comap_mono f inf_le_right)
  · have h1 : (J₁.comap f ⊓ J₂.comap f).comap (inv f) ≤ J₁ := by
      calc (J₁.comap f ⊓ J₂.comap f).comap (inv f) ≤ (J₁.comap f).comap (inv f) :=
            Scheme.IdealSheafData.comap_mono _ inf_le_left
        _ = J₁ := Scheme.IdealSheafData.comap_comap_inv f J₁
    have h2 : (J₁.comap f ⊓ J₂.comap f).comap (inv f) ≤ J₂ := by
      calc (J₁.comap f ⊓ J₂.comap f).comap (inv f) ≤ (J₂.comap f).comap (inv f) :=
            Scheme.IdealSheafData.comap_mono _ inf_le_right
        _ = J₂ := Scheme.IdealSheafData.comap_comap_inv f J₂
    have h3 := Scheme.IdealSheafData.comap_mono f (le_inf h1 h2)
    simp only at h3
    rwa [← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at h3

/-- Relative affine space over a smooth scheme over a locally noetherian scheme is locally
noetherian. -/
lemma isLocallyNoetherian_affineSpace_of_smooth {S T : Scheme.{u}} (t : S ⟶ T)
    [Smooth t] [IsLocallyNoetherian T] (n : Type u) [Finite n] :
    IsLocallyNoetherian 𝔸(n; S) := by
  haveI : Smooth (𝔸(n; S) ↘ S) := inferInstance
  haveI : LocallyOfFiniteType (𝔸(n; S) ↘ S ≫ t) := inferInstance
  exact Helpers_lem_tzn1_qt_slice_torified_compare.isLocallyNoetherian_of_lft_aux
    (X := 𝔸(n; S)) (Y := T) (𝔸(n; S) ↘ S ≫ t)


/-- Local noetherianity and normality transfer along an isomorphism. -/
lemma regular_of_iso {X Y : Scheme.{u}} (β : X ≅ Y) [IsLocallyNoetherian X]
    [IsNormal X] : IsLocallyNoetherian Y ∧ IsNormal Y := by
  refine ⟨?_, ?_⟩
  · haveI : LocallyOfFiniteType β.inv := inferInstance
    exact Helpers_lem_tzn1_qt_slice_torified_compare.isLocallyNoetherian_of_lft_aux
      (X := Y) (Y := X) β.inv
  · haveI : Smooth β.inv := inferInstance
    exact isNormal_of_smooth β.inv

end Helpers_lem_tzn1_qt_model_torific_reduction
