module
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.BoundaryCodimOne
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap

/-!
# The boundary of a log smooth scheme is a divisor

Let $k$ be a field, let $B$ be a $k$-scheme with a divisor $D_B$, let $W$ be a scheme with a
morphism $f : W \to B$ and a closed subscheme $D_W \subseteq W$ such that $(W, D_W, f)$ is a log
smooth $B$-scheme. Then $D_W$ is empty or of pure codimension one in $W$: every irreducible
component of the support of $D_W$ has codimension one.

## Main results

* `IsLogSmoothOver.coheight_eq_one_of_maximal_subset_support`: every irreducible component
  of the support of the boundary of a log smooth $B$-scheme has codimension one.

## Implementation notes

The closed subscheme $D_W$ is recorded by its ideal sheaf, whose support is the underlying closed
set. The codimension of an irreducible closed subset $Z$ of a topological space $X$ is its coheight
in the poset of irreducible closed subsets of $X$, ordered by inclusion. The irreducible components
of a closed subset $S \subseteq X$ are the maximal irreducible closed subsets of $X$ contained in
$S$.
"Empty or of pure codimension one" is stated as: every irreducible closed subset maximal among
those contained in the support of $D_W$ has coheight one; when $D_W$ is empty there are no such
subsets and the statement is vacuous.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, arXiv:alg-geom/9707012
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace IsLocalRing

universe u

namespace MMP

/-- An étale morphism preserves the coheight of a point whose local ring is Noetherian. -/
private lemma coheight_eq_of_etale_of_isNoetherianRing {W X : Scheme.{u}} (g : W ⟶ X) [Etale g]
    (w : W) [IsNoetherianRing (W.presheaf.stalk w)] :
    Order.coheight w = Order.coheight (g w) := by
  algebraize [(g.stalkMap w).hom]
  have hloc : IsLocalHom (algebraMap (X.presheaf.stalk (g w)) (W.presheaf.stalk w)) :=
    inferInstanceAs <| IsLocalHom (g.stalkMap w).hom
  have hflat : Module.Flat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact Flat.stalkMap g w
  have hess : Algebra.EssFiniteType (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap g w
  have hfu : Algebra.FormallyUnramified (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap g w
  have hff : Module.FaithfullyFlat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hN : IsNoetherianRing (X.presheaf.stalk (g w)) :=
    (isNoetherianRing_iff_ideal_fg _).2 fun I =>
      Ideal.FG.of_FG_map_of_faithfullyFlat (IsNoetherian.noetherian
        (Ideal.map (algebraMap (X.presheaf.stalk (g w)) (W.presheaf.stalk w)) I))
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := X.presheaf.stalk (g w))
    (S := W.presheaf.stalk w)
  have : Algebra.HasGoingDown (X.presheaf.stalk (g w)) (W.presheaf.stalk w) :=
    Algebra.HasGoingDown.of_flat
  have : (maximalIdeal (W.presheaf.stalk w)).LiesOver (maximalIdeal (X.presheaf.stalk (g w))) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap _ (W.presheaf.stalk w))).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal (X.presheaf.stalk (g w))) (maximalIdeal (W.presheaf.stalk w))
  rw [hmax, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  have h2 : ringKrullDim (W.presheaf.stalk w) = ringKrullDim (X.presheaf.stalk (g w)) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h2
  exact_mod_cast h2

/-- A smooth morphism to a locally Noetherian scheme has locally Noetherian source. -/
private lemma isLocallyNoetherian_affineSpace_pullback {V A B : Scheme.{u}} (u : V ⟶ A) [Smooth u]
    (v : B ⟶ A) [IsLocallyNoetherian B] (n : Type u) [Finite n] :
    IsLocallyNoetherian 𝔸(n; pullback u v) :=
  LocallyOfFiniteType.isLocallyNoetherian ((𝔸(n; pullback u v) ↘ _) ≫ pullback.snd u v)

/-- Let `φ : U ⟶ W` and `ψ : U ⟶ M` be étale, with `M` locally Noetherian, and let `S ⊆ W`,
`T ⊆ M` be closed with `φ⁻¹ S = ψ⁻¹ T`. If every irreducible component of `T` has codimension one
in `M`, then every irreducible component `Z` of `S` whose generic point lies in the image of `φ`
has codimension one in `W`. -/
private lemma coheight_eq_one_of_etale_pair {U W M : Scheme.{u}} (φ : U ⟶ W) [Etale φ]
    (ψ : U ⟶ M) [Etale ψ] [IsLocallyNoetherian M] (S : Set W) (hS : IsClosed S) (T : Set M)
    (hT : IsClosed T) (hST : φ ⁻¹' S = ψ ⁻¹' T)
    (hM : ∀ Z' : IrreducibleCloseds M,
      Maximal (fun Y : IrreducibleCloseds M ↦ (Y : Set M) ⊆ T) Z' → Order.coheight Z' = 1)
    (Z : IrreducibleCloseds W)
    (hZ : Maximal (fun Y : IrreducibleCloseds W ↦ (Y : Set W) ⊆ S) Z)
    (x : U) (hx : φ x = irreducibleSetEquivPoints (α := W) Z) :
    Order.coheight Z = 1 := by
  classical
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian ψ
  set e := irreducibleSetEquivPoints (α := W)
  set eM := irreducibleSetEquivPoints (α := M)
  set η : W := e Z
  have hZe : e.symm η = Z := e.symm_apply_apply Z
  have hZη : (Z : Set W) = closure {η} := by
    rw [← hZe]; rfl
  have hcohU : ∀ z : U, Order.coheight z = Order.coheight (φ z) := fun z =>
    coheight_eq_of_etale_of_isNoetherianRing φ z
  have hcohψ : ∀ z : U, (Order.coheight z : WithBot ℕ∞) = Order.coheight (ψ z) := fun z => by
    have h1 := (MMP.Etale.stalkMap_structure ψ z).2.2.2.2.2
    rwa [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  have hcohψ' : ∀ z : U, Order.coheight z = Order.coheight (ψ z) := fun z => by
    exact_mod_cast hcohψ z
  have hfin : Order.coheight x < ⊤ := by
    have h := ringKrullDim_lt_top (R := M.presheaf.stalk (ψ x))
    rw [ringKrullDim_stalk_eq_coheight] at h
    rw [hcohψ']
    exact WithBot.coe_lt_coe.mp h
  have hkey : ∀ x' : U, x' ⤳ x → φ x' ∈ S → x' = x := by
    intro x' hsp hx'S
    have hsp' : φ x' ⤳ η := hx ▸ hsp.map φ.continuous
    have hsub : closure {η} ⊆ closure {φ x'} :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp'))
        isClosed_closure
    let Y : IrreducibleCloseds W :=
      ⟨closure {φ x'}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hYS : (Y : Set W) ⊆ S :=
      closure_minimal (Set.singleton_subset_iff.mpr hx'S) hS
    have hZY : Z ≤ Y := by
      show (Z : Set W) ⊆ closure {φ x'}
      rw [hZη]; exact hsub
    have hle : Y ≤ Z := hZ.2 (y := Y) hYS hZY
    have hsp'' : η ⤳ φ x' :=
      specializes_iff_mem_closure.mpr (hZη ▸ hle (subset_closure rfl))
    have heq : φ x' = η := (hsp'.antisymm hsp'').eq
    by_contra hne
    have hlt' : x < x' := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
      (fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hsp).eq.symm)
    have hc : Order.coheight x' = Order.coheight x := by
      rw [hcohU x', hcohU x, heq, hx]
    have := Order.coheight_strictAnti hlt' (hc ▸ hfin)
    rw [hc] at this
    exact lt_irrefl _ this
  set y : M := ψ x
  have hgd : GeneralizingMap ψ := Flat.generalizingMap ψ
  have hymin : ∀ y' : M, y' ⤳ y → y' ∈ T → y' = y := by
    intro y' hsp hy'T
    obtain ⟨x', hx'sp, hx'⟩ := hgd (a := x) (b := y') hsp
    have hx'S : φ x' ∈ S := by
      have : x' ∈ ψ ⁻¹' T := by simpa [hx'] using hy'T
      rw [← hST] at this
      exact this
    rw [← hx', hkey x' hx'sp hx'S]
  have hmax : Maximal (fun Y : IrreducibleCloseds M ↦ (Y : Set M) ⊆ T) (eM.symm y) := by
    have hyT : y ∈ T := by
      have : x ∈ φ ⁻¹' S := by
        show φ x ∈ S
        rw [hx]
        exact hZ.1 (hZη ▸ subset_closure rfl)
      rw [hST] at this
      exact this
    refine ⟨?_, ?_⟩
    · show closure {y} ⊆ T
      exact closure_minimal (Set.singleton_subset_iff.mpr hyT) hT
    · intro Y hYT hle
      set ξ' : M := eM Y
      have hYe : eM.symm ξ' = Y := eM.symm_apply_apply Y
      have hYξ : (Y : Set M) = closure {ξ'} := by rw [← hYe]; rfl
      have hyY : y ∈ (Y : Set M) := hle (subset_closure rfl)
      have hsp : ξ' ⤳ y := specializes_iff_mem_closure.mpr (hYξ ▸ hyY)
      have hξ'T : ξ' ∈ T := hYT (hYξ ▸ subset_closure rfl)
      have hξξ' : ξ' = y := hymin ξ' hsp hξ'T
      rw [← hYe, hξξ']
  have h1 : Order.coheight y = 1 := by
    rw [← Order.coheight_orderIso eM.symm y]
    exact hM _ hmax
  rw [← hZe, Order.coheight_orderIso, ← hx, ← hcohU, hcohψ']
  exact h1

/-- The version of `coheight_eq_one_of_etale_pair` for closed subschemes, given by ideal sheaves
with `D.comap φ = J.comap ψ`. -/
private lemma coheight_eq_one_of_etale_comap_eq {U W M : Scheme.{u}} (φ : U ⟶ W) [Etale φ]
    (ψ : U ⟶ M) [Etale ψ] [IsLocallyNoetherian M] (D : W.IdealSheafData) (J : M.IdealSheafData)
    (hJ : D.comap φ = J.comap ψ)
    (hM : ∀ Z' : IrreducibleCloseds M,
      Maximal (fun Y : IrreducibleCloseds M ↦ (Y : Set M) ⊆ J.support) Z' →
        Order.coheight Z' = 1)
    (Z : IrreducibleCloseds W)
    (hZ : Maximal (fun Y : IrreducibleCloseds W ↦ (Y : Set W) ⊆ D.support) Z)
    (x : U) (hx : φ x = irreducibleSetEquivPoints (α := W) Z) :
    Order.coheight Z = 1 := by
  refine coheight_eq_one_of_etale_pair φ ψ (D.support : Set W) D.support.isClosed
    (J.support : Set M) J.support.isClosed ?_ hM Z hZ x hx
  have h := congrArg Scheme.IdealSheafData.support hJ
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at h
  exact congrArg (fun C : Closeds U ↦ (C : Set U)) h

/-- If `(W, D_W, f)` is a log smooth `B`-scheme, then `D_W` is empty or of pure codimension one in
`W`: every irreducible component `Z` of the support of `D_W` has codimension one, that is,
`Order.coheight Z = 1` in the poset of irreducible closed subsets of `W`. -/
@[mmp "lem_tzn1_log_smooth_boundary_codim_one"]
public theorem IsLogSmoothOver.coheight_eq_one_of_maximal_subset_support {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) (Z : IrreducibleCloseds W)
    (hZ : Maximal (fun Y : IrreducibleCloseds W ↦ (Y : Set W) ⊆ DW.support) Z) :
    Order.coheight Z = 1 := by
  obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase (irreducibleSetEquivPoints (α := W) Z)
  obtain ⟨x, hx⟩ := c.mem_range
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  obtain ⟨-, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k c.Q
  haveI : IsLocallyNoetherian (Spec (.of (AddMonoidAlgebra k c.Q))) := inferInstance
  haveI := @isLocallyNoetherian_affineSpace_pullback _ _ _ _ c.isBaseChart.smooth
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) _
    (ULift.{u} (Fin c.m)) _
  exact coheight_eq_one_of_etale_comap_eq c.φ c.ψ DW _ c.comap_eq
    (fun Z' hZ' ↦ coheight_eq_one_of_maximal_subset_support_toroidalModelBoundary k _ c.θ
      (ULift.{u} (Fin c.m)) Z' hZ') Z hZ x hx

end MMP
