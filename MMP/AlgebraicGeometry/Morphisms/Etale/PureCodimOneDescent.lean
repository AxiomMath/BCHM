module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Pure codimension one descends along étale morphisms

For an étale morphism of schemes with locally Noetherian target and a closed subset of the
target, if every irreducible component of the preimage of the subset has codimension one in the
source, then every irreducible component of the subset meeting the image of the morphism has
codimension one in the target.

## Main results

* `MMP.Etale.coheight_eq_one_of_components_preimage`: pure codimension one of the preimage of a
  closed subset under an étale morphism implies codimension one of each irreducible component of
  the subset meeting the image.

## Implementation notes

Only local Noetherianity of the target is used, since it makes the stalk maps of an étale
morphism preserve Krull dimension. An irreducible component of a closed set is an irreducible
subset maximal among the irreducible subsets of the set, and its codimension is its coheight in
the poset of irreducible closed subsets.
-/

universe u

open AlgebraicGeometry TopologicalSpace

namespace MMP.Etale

/-- **Pure codimension one descends along étale morphisms.** Let `g : W ⟶ X` be étale with `X`
locally Noetherian and `Z ⊆ X` closed. If every irreducible component of the preimage of `Z`
has codimension one in `W`, then every irreducible component of `Z` meeting the image of `g` has
codimension one in `X`. -/
@[mmp "lem_tsr_tor_etale_pure_codim_one"]
public theorem coheight_eq_one_of_components_preimage {W X : Scheme.{u}} (g : W ⟶ X) [Etale g]
    [IsLocallyNoetherian X] (Z : Closeds X)
    (hZ : ∀ C' : IrreducibleCloseds W,
      Maximal (fun T : Set W => IsIrreducible T ∧ T ⊆ g ⁻¹' (Z : Set X)) (C' : Set W) →
        Order.coheight C' = 1)
    (C : IrreducibleCloseds X)
    (hC : Maximal (fun T : Set X => IsIrreducible T ∧ T ⊆ (Z : Set X)) (C : Set X))
    (hCg : ((C : Set X) ∩ Set.range g).Nonempty) :
    Order.coheight C = 1 := by
  classical
  have hlt : ∀ x : X, ringKrullDim (X.presheaf.stalk x) < ⊤ := fun x => by
    haveI : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
    exact ringKrullDim_lt_top
  set e := irreducibleSetEquivPoints (α := X) with he
  set η : X := e C with hη
  have hCe : e.symm η = C := e.symm_apply_apply C
  have hCη : (C : Set X) = closure {η} := by
    rw [← hCe]
    rfl
  obtain ⟨x, hxC, w, hw⟩ := hCg
  have hηx : η ⤳ x := specializes_iff_mem_closure.mpr (hCη ▸ hxC)
  obtain ⟨ζ, hζ⟩ : η ∈ Set.range g :=
    hηx.mem_open g.isOpenMap.isOpen_range ⟨w, hw⟩
  have hηZ : η ∈ (Z : Set X) := hC.1.2 (hCη ▸ subset_closure rfl)
  have hgZ : IsClosed (g ⁻¹' (Z : Set X)) := Z.isClosed.preimage g.continuous
  have hζZ : ζ ∈ g ⁻¹' (Z : Set X) := by simpa [hζ] using hηZ
  have hcoh : ∀ z : W, (Order.coheight z : WithBot ℕ∞) = Order.coheight (g z) := fun z => by
    have h1 := (MMP.Etale.stalkMap_structure g z).2.2.2.2.2
    rwa [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  have hcoh' : ∀ z : W, Order.coheight z = Order.coheight (g z) := fun z => mod_cast hcoh z
  have hfin : Order.coheight ζ < ⊤ := by
    have h := hlt (g ζ)
    rw [ringKrullDim_stalk_eq_coheight] at h
    rw [hcoh']
    exact WithBot.coe_lt_coe.mp h
  have hkey : ∀ ζ'' : W, ζ'' ∈ g ⁻¹' (Z : Set X) → ζ'' ⤳ ζ → ζ'' = ζ := by
    intro ζ'' hζ''Z hsp
    have hsp' : g ζ'' ⤳ η := hζ ▸ hsp.map g.continuous
    have hsub : closure {η} ⊆ closure {g ζ''} :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp'))
        isClosed_closure
    have hle := hC.2 (y := closure {g ζ''})
      ⟨isIrreducible_singleton.closure, closure_minimal (by simpa using hζ''Z) Z.isClosed⟩
      (hCη ▸ hsub)
    have hsp'' : η ⤳ g ζ'' :=
      specializes_iff_mem_closure.mpr (hCη ▸ hle (subset_closure rfl))
    have heq : g ζ'' = η := (hsp'.antisymm hsp'').eq
    by_contra hne
    have hlt' : ζ < ζ'' := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
      (fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hsp).eq.symm)
    have hc : Order.coheight ζ'' = Order.coheight ζ := by
      rw [hcoh' ζ'', hcoh' ζ, heq, hζ]
    have := Order.coheight_strictAnti hlt' (hc ▸ hfin)
    rw [hc] at this
    exact lt_irrefl _ this
  have hmax : Maximal (fun T : Set W => IsIrreducible T ∧ T ⊆ g ⁻¹' (Z : Set X))
      (closure {ζ}) := by
    refine ⟨⟨isIrreducible_singleton.closure, closure_minimal (by simpa using hζZ) hgZ⟩, ?_⟩
    rintro T' ⟨hirr', hsub'⟩ hle
    have hT'ζ : ζ ∈ T' := hle (subset_closure rfl)
    have hgen := hirr'.closure.isGenericPoint_genericPoint_closure
    have hcl := closure_minimal hsub' hgZ
    have hz1 : hirr'.closure.genericPoint ∈ g ⁻¹' (Z : Set X) :=
      hcl (by have := hgen.mem; rwa [closure_closure] at this)
    have hz2 : hirr'.closure.genericPoint ⤳ ζ :=
      specializes_iff_mem_closure.mpr (by
        rw [hgen.def]; exact subset_closure (subset_closure hT'ζ))
    calc T' ⊆ closure T' := subset_closure
      _ = closure {ζ} := by
        have := hgen.def
        rw [closure_closure, hkey _ hz1 hz2] at this
        exact this.symm
  have h1 := hZ ⟨closure {ζ}, isIrreducible_singleton.closure, isClosed_closure⟩ hmax
  have h2 : Order.coheight ζ = 1 := by
    rw [← h1]
    exact (Order.coheight_orderIso (irreducibleSetEquivPoints (α := W)).symm ζ).symm
  rw [← hCe, Order.coheight_orderIso, ← hζ, ← hcoh', h2]

end MMP.Etale
