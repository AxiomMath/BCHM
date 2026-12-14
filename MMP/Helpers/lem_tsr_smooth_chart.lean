module

public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
Helpers of card `lem_tsr_smooth_chart`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_smooth_chart` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_smooth_chart

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open MMP.Mori





section Lift

theorem mapDomain_equiv_symm {k M₁ M₂ : Type*} [CommSemiring k] [AddCommMonoid M₁]
    [AddCommMonoid M₂] (e : M₁ ≃+ M₂) (x : AddMonoidAlgebra k M₂) :
    AddMonoidAlgebra.mapDomain (e : M₁ →+ M₂)
      (AddMonoidAlgebra.mapDomain (e.symm : M₂ →+ M₁) x) = x := by
  have : ((e : M₁ →+ M₂) ∘ (e.symm : M₂ →+ M₁)) = id := by funext m; simp
  unfold AddMonoidAlgebra.mapDomain
  rw [← Finsupp.mapDomain_comp, this, Finsupp.mapDomain_id]




/-- Smoothness at a point descends along a smooth morphism `h`: if `h ≫ sX` is smooth at `y`,
then `sX` is smooth at `h y`. -/
theorem smoothLocus_base_of_mem_comp {S X Y : Scheme.{u}} (sX : X ⟶ S) (h : Y ⟶ X)
    [Smooth h] (y : Y) (hy : y ∈ smoothLocus (h ≫ sX)) : h.base y ∈ smoothLocus sX := by
  obtain ⟨U, hyU, hU⟩ := mem_smoothLocus_iff.1 hy
  rw [mem_smoothLocus_iff]
  have : UniversallyOpen h := UniversallyOpen.of_flat h
  let V : X.Opens := ⟨_, h.isOpenMap _ U.2⟩
  have e : U ≤ h ⁻¹ᵁ V := fun z hz => ⟨z, hz, rfl⟩
  have hf : h.resLE V U e ≫ V.ι = U.ι ≫ h := Scheme.Hom.resLE_comp_ι _ _
  have : Surjective (h.resLE V U e) :=
    ⟨fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, Subtype.ext (by simp)⟩⟩
  have : Smooth (h.resLE V U e ≫ V.ι ≫ sX) := by rwa [← Category.assoc, hf, Category.assoc]
  exact ⟨V, e hyU, Stacks.Smooth.smooth_of_comp_surjective_smooth (h.resLE V U e) (V.ι ≫ sX)⟩


end Lift

section Chart

/-- The spectrum of a `k`-algebra map commutes with the structure morphisms to `Spec k`. -/
theorem spec_map_algHom_comp_structure (k : Type u) [CommRing k] (S S' : Type u)
    [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S'] (f : S' →ₐ[k] S) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k S')) =
      Spec.map (CommRingCat.ofHom (algebraMap k S)) := by
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r => f.commutes r)


/-- If `W ⟶ Xs ×_A V` is étale, `V ⟶ A` is smooth and `W` is smooth over `k`, then `Xs` is
smooth over `k` at the image of every point of `W`. -/
theorem mem_smoothLocus_of_etale_pullback {k : Type u} [Field k] {Xs A V W : Scheme.{u}}
    (sXs : Xs ⟶ Spec (.of k)) (pA : A ⟶ Spec (.of k)) (G : Xs ⟶ A) (hG : G ≫ pA = sXs)
    (z : V ⟶ A) [Smooth z] (sV : V ⟶ Spec (.of k)) (hz : z ≫ pA = sV)
    (cc : W ⟶ pullback G z) [Etale cc] (sW : W ⟶ Spec (.of k)) [Smooth sW]
    (hW : cc ≫ pullback.snd G z ≫ sV = sW) (w : W) :
    (cc ≫ pullback.fst G z).base w ∈ smoothLocus sXs := by
  haveI : Smooth (cc ≫ pullback.fst G z) := inferInstance
  have h1 : (cc ≫ pullback.fst G z) ≫ sXs = sW := by
    rw [← hW, ← hz, ← hG]
    simp only [Category.assoc]
    rw [pullback.condition_assoc]
  refine smoothLocus_base_of_mem_comp sXs _ w ?_
  rw [h1]
  exact mem_smoothLocus_iff.2 ⟨⊤, trivial, inferInstance⟩

end Chart

end Helpers_lem_tsr_smooth_chart
