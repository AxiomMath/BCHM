module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.ExistsSmoothChartAux

/-!
Helpers of card `lem_tsr_res2_chartwise_smooth`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_res2_chartwise_smooth` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_res2_chartwise_smooth

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open MMP.Mori





section Aux



/-- Smoothness of `X` over `k` at a point `x̃` of `X ×_Y W`, when `X ×_Y W ≅ X' ×_S W` over `W`,
`W ⟶ S` is smooth, `W ⟶ Y` is étale, and `x̃` maps into the image of an open immersion from a
`k`-smooth `T` over `S`. -/
theorem fst_mem_smoothLocus_of_iso_pullback {k : Type u} [Field k]
    {X Y W S X' T : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (ρ : X ⟶ Y) (g : W ⟶ Y) [Etale g]
    (ρ' : X' ⟶ S) (h : W ⟶ S) [Smooth h]
    (θ : pullback ρ g ≅ pullback ρ' h) (hθ : θ.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (sS : S ⟶ Spec (.of k))
    (hsX : pullback.fst ρ g ≫ sX = pullback.snd ρ g ≫ h ≫ sS)
    (ι : T ⟶ X') [IsOpenImmersion ι] (sT : T ⟶ Spec (.of k)) [Smooth sT]
    (hι : ι ≫ ρ' ≫ sS = sT) (x : ↥(pullback ρ g))
    (hx : (θ.hom ≫ pullback.fst ρ' h).base x ∈ Set.range ι.base) :
    (pullback.fst ρ g).base x ∈ smoothLocus sX := by
  obtain ⟨t, ht⟩ := hx
  have hcomm : ι.base t = (pullback.fst ρ' h).base (θ.hom.base x) := by
    rw [ht]; rfl
  obtain ⟨r, hr1, hr2⟩ := Scheme.Pullback.exists_preimage_pullback (f := ι)
    (g := pullback.fst ρ' h) t (θ.hom.base x) hcomm
  let gR : pullback ι (pullback.fst ρ' h) ⟶ X :=
    pullback.snd ι (pullback.fst ρ' h) ≫ θ.inv ≫ pullback.fst ρ g
  haveI : Etale gR := by
    haveI : IsOpenImmersion (pullback.snd ι (pullback.fst ρ' h)) := inferInstance
    infer_instance
  have hgR : gR ≫ sX = pullback.fst ι (pullback.fst ρ' h) ≫ sT := by
    have h1 : θ.inv ≫ pullback.snd ρ g = pullback.snd ρ' h := by
      rw [Iso.inv_comp_eq, hθ]
    have h2 := pullback.condition (f := ι) (g := pullback.fst ρ' h)
    have h3 := pullback.condition (f := ρ') (g := h)
    calc gR ≫ sX = pullback.snd ι (pullback.fst ρ' h) ≫ θ.inv ≫
          pullback.fst ρ g ≫ sX := by simp only [gR, Category.assoc]
      _ = pullback.snd ι (pullback.fst ρ' h) ≫ θ.inv ≫ pullback.snd ρ g ≫ h ≫ sS := by
          rw [hsX]
      _ = pullback.snd ι (pullback.fst ρ' h) ≫ pullback.snd ρ' h ≫ h ≫ sS := by
          rw [← Category.assoc θ.inv, h1]
      _ = pullback.snd ι (pullback.fst ρ' h) ≫ pullback.fst ρ' h ≫ ρ' ≫ sS := by
          rw [← Category.assoc (pullback.snd ρ' h), ← h3, Category.assoc]
      _ = pullback.fst ι (pullback.fst ρ' h) ≫ ι ≫ ρ' ≫ sS := by
          rw [← Category.assoc (pullback.snd ι _), ← h2, Category.assoc]
      _ = _ := by rw [hι]
  have hy : r ∈ smoothLocus (gR ≫ sX) := by
    rw [hgR]
    exact mem_smoothLocus_iff.2 ⟨⊤, trivial, inferInstance⟩
  have key := Helpers_lem_tsr_smooth_chart.smoothLocus_base_of_mem_comp sX gR r hy
  have : gR.base r = (pullback.fst ρ g).base x := by
    show (pullback.fst ρ g).base (θ.inv.base ((pullback.snd ι (pullback.fst ρ' h)).base r)) = _
    rw [hr2]
    congr 1
    exact congrArg (fun φ => φ.base x) θ.hom_inv_id
  rwa [this] at key

/-- Through a morphism `c` to a fibre product `X_σ ×_A V`, the two structure morphisms to
`Spec k` agree. -/
theorem comp_fst_structure {k : Type u} [Field k] {W Xs A V : Scheme.{u}}
    {ξ : Xs ⟶ A} {z : V ⟶ A} (c : W ⟶ pullback ξ z) (pA : A ⟶ Spec (.of k))
    (sV : V ⟶ Spec (.of k)) (hz : z ≫ pA = sV) (sσ : Xs ⟶ Spec (.of k)) (hξ : ξ ≫ pA = sσ) :
    c ≫ pullback.fst ξ z ≫ sσ = c ≫ pullback.snd ξ z ≫ sV := by
  rw [← hξ, ← hz, ← Category.assoc (pullback.fst ξ z), pullback.condition, Category.assoc]




end Aux

end Helpers_lem_tsr_res2_chartwise_smooth
