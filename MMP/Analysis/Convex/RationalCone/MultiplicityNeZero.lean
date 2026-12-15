module
public import MMP.Analysis.Convex.RationalCone.Multiplicity
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.Order.CompletePartialOrder

/-!
# The multiplicity of a simplicial cone is finite

Let `N` be a lattice, let `τ` be a simplicial cone with `r` rays in the real vector space
`ℝ ⊗[ℤ] N`, let `v₁, …, v_r ∈ N` be the primitive generators of the rays of `τ`, and let `W` be
the linear span of `τ`. The multiplicity of `τ`, the index `[N ∩ W : ℤ v₁ + ⋯ + ℤ v_r]`, is
finite: the vectors `v₁, …, v_r` are linearly independent and span `W`, so `N ∩ W` is free of rank
`r` and contains the subgroup `ℤ v₁ + ⋯ + ℤ v_r`, also of rank `r`.

## Main results

* `PointedCone.IsRationalPolyhedral.multiplicity_ne_zero`: a simplicial rational polyhedral cone
  has nonzero multiplicity `PointedCone.multiplicity`.

## Implementation notes

The lattice `N` with its dual lattice `M` is encoded as a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`
with `N` finite and free, and `ℝ` is replaced by an arbitrary linearly ordered field `𝕜`. The
multiplicity is a natural number defined by `AddSubgroup.relIndex`, which takes the value `0`
exactly when the index is infinite; finiteness of the index is therefore the statement
`PointedCone.multiplicity p τ ≠ 0`.

A simplicial cone is a rational polyhedral cone that is simplicial in the sense of
`PointedCone.IsSimplicial`. No salience hypothesis is needed, since the conic hull of a finite
linearly independent set is salient.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §11.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §2.6
-/

open TensorProduct

public section

namespace MMP

private lemma salient_hull_of_linearIndepOn {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] {s : Set V} (hs : s.Finite)
    (hli : LinearIndepOn 𝕜 id s) :
    ((_root_.PointedCone.hull 𝕜 s : _root_.PointedCone 𝕜 V) : ConvexCone 𝕜 V).Salient := by
  classical
  intro x hx hx0 hnx
  have hst : (hs.toFinset : Set V) = s := hs.coe_toFinset
  have hx' : x ∈ Submodule.span (Nonneg 𝕜) (hs.toFinset : Set V) := by rwa [hst]
  have hnx' : -x ∈ Submodule.span (Nonneg 𝕜) (hs.toFinset : Set V) := by rwa [hst]
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hx'
  obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp hnx'
  have hf' : ∑ a ∈ hs.toFinset, (f a : 𝕜) • a = x := hf
  have hg' : ∑ a ∈ hs.toFinset, (g a : 𝕜) • a = -x := hg
  have hsum : ∑ a ∈ hs.toFinset, ((f a : 𝕜) + (g a : 𝕜)) • (id a) = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, id]
    rw [hf', hg', add_neg_cancel]
  have hzero := linearIndepOn_iff'.mp hli hs.toFinset (fun a => (f a : 𝕜) + (g a : 𝕜))
    (by rw [hst]) hsum
  apply hx0
  rw [← hf']
  refine Finset.sum_eq_zero fun a ha => ?_
  have h1 := hzero a ha
  have h2 : (f a : 𝕜) = 0 := le_antisymm (by linarith [(g a).2]) (f a).2
  rw [h2, zero_smul]

private lemma relIndex_ne_zero_of_span_eq {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (G : Set N) (W : Submodule 𝕜 (𝕜 ⊗[ℤ] N))
    (hW : Submodule.span 𝕜 ((TensorProduct.mk ℤ 𝕜 N 1) '' G) = W) :
    (AddSubgroup.closure G).relIndex
      (W.toAddSubgroup.comap (TensorProduct.mk ℤ 𝕜 N 1).toAddMonoidHom) ≠ 0 := by
  classical
  set φ := TensorProduct.mk ℤ 𝕜 N 1 with hφ
  let L : Submodule ℤ N := (W.restrictScalars ℤ).comap φ
  let H : Submodule ℤ N := Submodule.span ℤ G
  have hL : W.toAddSubgroup.comap φ.toAddMonoidHom = L.toAddSubgroup := rfl
  have hH : AddSubgroup.closure G = H.toAddSubgroup := by
    have := congrArg AddSubgroup.toIntSubmodule.symm (AddSubgroup.toIntSubmodule_closure G)
    simpa using this
  have hGW : ∀ g ∈ G, φ g ∈ W := fun g hg => hW ▸ Submodule.subset_span ⟨g, hg, rfl⟩
  have hHL : H ≤ L := Submodule.span_le.mpr hGW
  let bL := Module.finBasis ℤ L
  let bH := Module.finBasis ℤ H
  have h1 : Module.finrank ℤ L ≤ Module.finrank 𝕜 W := by
    have hli : LinearIndependent ℤ (fun i => ((bL i : L) : N)) :=
      bL.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    have hli' : LinearIndependent 𝕜 (fun i => φ ((bL i : L) : N)) :=
      Module.Flat.linearIndependent_one_tmul hli
    have := finrank_span_eq_card hli'
    rw [Fintype.card_fin] at this
    rw [← this]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact (bL i).2
  have h2 : Module.finrank 𝕜 W ≤ Module.finrank ℤ H := by
    have hle : W ≤ Submodule.span 𝕜 (Set.range fun i => φ ((bH i : H) : N)) := by
      rw [← hW]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, hg, rfl⟩
      have hgH : g ∈ H := Submodule.subset_span hg
      have h3 : φ g = ∑ i, (bH.repr ⟨g, hgH⟩ i) • φ ((bH i : H) : N) := by
        have h4 := congrArg (fun x : H => φ (x : N)) (bH.sum_repr ⟨g, hgH⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul] at h4
        exact h4.symm
      rw [h3]
      refine Submodule.sum_mem _ fun i _ => ?_
      have : φ ((bH i : H) : N) ∈ Submodule.span 𝕜 (Set.range fun i => φ ((bH i : H) : N)) :=
        Submodule.subset_span (Set.mem_range_self i)
      exact zsmul_mem this _
    refine (Submodule.finrank_mono hle).trans ?_
    exact (finrank_range_le_card _).trans (by simp)
  have h3 : Module.finrank ℤ H ≤ Module.finrank ℤ L := Submodule.finrank_mono hHL
  have hfin : Finite (↥L ⧸ H.submoduleOf L) := by
    apply Submodule.finiteQuotientOfFreeOfRankEq
    refine (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hHL)).trans ?_
    omega
  rw [hL, hH]
  have : (H.toAddSubgroup).relIndex L.toAddSubgroup =
      (H.submoduleOf L).toAddSubgroup.index := rfl
  rw [this]
  exact @AddSubgroup.index_ne_zero_of_finite _ _ _ hfin

/-- The multiplicity `[N ∩ span τ : ℤ v₁ + ⋯ + ℤ v_r]` of a simplicial cone `τ ⊆ 𝕜 ⊗[ℤ] N`,
where `N` is a lattice paired perfectly with its dual lattice `M` by `p`, is finite. -/
@[mmp "lem_tsr_res_multiplicity_finite"]
public theorem PointedCone.IsRationalPolyhedral.multiplicity_ne_zero
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hτ : PointedCone.IsRationalPolyhedral τ) (hτs : τ.IsSimplicial) :
    PointedCone.multiplicity p τ ≠ 0 := by
  obtain ⟨s, hsfin, hli, hhull⟩ := hτs
  have hsal : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient := by
    rw [← hhull]
    exact salient_hull_of_linearIndepOn hsfin hli
  have hgen := PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hτ hsal
  unfold PointedCone.multiplicity
  refine relIndex_ne_zero_of_span_eq _ _ ?_
  conv_rhs => rw [hgen]
  exact (Submodule.span_span_of_tower (Nonneg 𝕜) 𝕜 _).symm

end MMP

end
