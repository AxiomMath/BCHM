module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfPlFlips
public import MMP.AlgebraicGeometry.Morphisms.Birational.IsoOfIntegralOntoNormal
public import MMP.AlgebraicGeometry.Morphisms.FiniteOfProperFiniteFibres
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.ChowForm.FibreDegreeRank

/-!
# Existence of pl-flips in dimension at most two

The existence of pl-flips, `BCHM.ExistenceOfPlFlips n`, holds trivially in dimension `n ≤ 2`. A
pl-flipping contraction `f : X ⟶ Z` is a small proper birational morphism of normal varieties, so
its exceptional locus has codimension at least two; when `dim X ≤ 2` this locus is a finite set of
points, so every fibre of `f` over a closed point is finite, `f` is finite, and a finite birational
morphism onto a normal variety is an isomorphism. Then `ρ(X/Z) = 0`, contradicting `ρ(X/Z) = 1`, so
there are no pl-flipping contractions in these dimensions.

## Main results

* `BCHM.existenceOfPlFlips_of_le_two`: `BCHM.ExistenceOfPlFlips n` holds for every `n ≤ 2`.

## Implementation notes

The dimension in `BCHM.ExistenceOfPlFlips` is a natural number (the topological Krull dimension
of an integral, hence nonempty, scheme is never negative), so the statement for all integers
`n ≤ 2` is the statement for `n ∈ {0, 1, 2}`.

Connectedness of the fibres is not needed: a small contraction is injective on the complement of
the finite exceptional set, so each fibre is the union of a subset of that finite set and at most
one further point.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem A
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

section Helpers

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

private theorem coheight_le_two_of_dim_le_two {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType sX]
    (hdim : topologicalKrullDim X ≤ 2) (p : X) : Order.coheight p ≤ 2 := by
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX p
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (closure {p} : Set X) := by
    haveI : Nonempty (TopologicalSpace.IrreducibleCloseds (closure {p} : Set X)) :=
      ⟨TopologicalSpace.IrreducibleCloseds.closureSingleton ⟨p, subset_closure rfl⟩⟩
    exact Order.krullDim_nonneg
  have : ((Order.coheight p : ℕ∞) : WithBot ℕ∞) ≤ 2 := by
    calc ((Order.coheight p : ℕ∞) : WithBot ℕ∞) = 0 + (Order.coheight p : ℕ∞) := by simp
      _ ≤ _ := by gcongr
      _ = _ := h
      _ ≤ 2 := hdim
  exact WithBot.coe_le_coe.mp (by simpa using this)

/-- A point of coheight `≥ 2` on an integral scheme locally of finite type with dimension `≤ 2`
is a closed point. -/
private theorem isClosed_singleton_of_two_le_coheight {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType sX]
    (hdim : topologicalKrullDim X ≤ 2) {x : X} (hx : 2 ≤ Order.coheight x) :
    IsClosed ({x} : Set X) := by
  have hxc : Order.coheight x = 2 :=
    le_antisymm (coheight_le_two_of_dim_le_two (sX := sX) hdim x) hx
  refine closure_subset_iff_isClosed.mp fun y hy => ?_
  by_contra hne
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have hlt : y < x :=
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy) fun h =>
      hne (Set.mem_singleton_iff.mpr (hxy.antisymm (Scheme.le_iff_specializes.mp h)).symm.eq)
  have h1 := Order.coheight_strictAnti hlt (by rw [hxc]; exact ENat.coe_lt_top 2)
  have h2 := coheight_le_two_of_dim_le_two (sX := sX) hdim y
  rw [hxc] at h1
  exact absurd (h1.trans_le h2) (lt_irrefl _)

/-- A closed subset of a noetherian scheme all of whose points are closed is finite. -/
private theorem finite_of_forall_isClosed_singleton {X : Scheme.{u}} [IsNoetherian X]
    {V : Set X} (hV : IsClosed V) (h : ∀ x ∈ V, IsClosed ({x} : Set X)) : V.Finite := by
  obtain ⟨S, hS, hcl, hirr, rfl⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hV
  refine hS.sUnion fun t ht => ?_
  obtain ⟨η, hη, hmem⟩ : ∃ η, IsGenericPoint η t ∧ η ∈ t := by
    have hη := (hirr t ht).isGenericPoint_genericPoint_closure
    rw [(hcl t ht).closure_eq] at hη
    exact ⟨_, hη, hη.mem⟩
  have := h _ ⟨t, ht, hmem⟩
  have hc : t = {η} := hη.def.symm.trans this.closure_eq
  rw [hc]
  exact Set.finite_singleton _

/-- A morphism with `ρ(X/Z) = 1` is not an isomorphism: an isomorphism contracts no curve, so
every `ℝ`-Cartier divisor is numerically trivial over the target. -/
private theorem not_isIso_of_relativePicardNumber_eq_one {k : Type*} [Field k] {X Z : Scheme}
    (sX : X ⟶ Spec (.of k)) (f : X ⟶ Z) (h : MMP.Flips.relativePicardNumber sX f = 1) :
    ¬ IsIso f := by
  intro hf
  have hC : ∀ C : MMP.Mori.ProperCurve sX, ¬ C.IsContractedBy f := by
    intro C hC
    have hcl : closure ({C.point} : Set X) = {C.point} :=
      subset_antisymm (fun x hx => f.isOpenEmbedding.injective (hC x hx)) subset_closure
    have hd := C.dim_eq
    rw [MMP.Chow.topologicalKrullDim_curveSubschemeAt_eq, hcl] at hd
    have h0 := topologicalKrullDim_zero_of_discreteTopology (({C.point} : Set X))
    rw [hd] at h0
    exact absurd h0 (by norm_num)
  have htop : MMP.Flips.relativeNumericallyTrivialDivisors sX f = ⊤ :=
    eq_top_iff.2 fun D _ => (MMP.Flips.mem_relativeNumericallyTrivialDivisors sX f).2
      fun C hc => absurd hc (hC C)
  haveI : Subsingleton (MMP.Flips.RelativeNumericalDivisorClasses sX f) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (Submodule.Quotient.eq _).2 (htop ▸ Submodule.mem_top)
  rw [MMP.Flips.relativePicardNumber, rank_subsingleton'] at h
  simp at h

/-- There is no pl-flipping contraction from a variety of dimension at most two. -/
private theorem false_of_isPlFlippingContraction_of_dim_le_two {k : Type u} [Field k]
    {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hdim : topologicalKrullDim X ≤ 2) {Δ : MMP.Mori.RDivisor X} {f : X ⟶ Z}
    (hf : IsPlFlippingContraction sX sZ Δ f) : False := by
  have hs := hf.isSmall
  have hbc := hs.toIsBirationalContraction
  have hZ := hf.isNormalVariety_target
  have hb : MMP.Mori.IsBirationalMorphism f := hbc.surjective_and_isBirational.2
  haveI : IsProper f := hs.isProper
  haveI : IsIntegral Z := hZ.1.toIsIntegral
  haveI : IsNormal Z := hZ.2
  haveI : QuasiCompact sZ := hZ.1.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  obtain ⟨V, W, hV, hW, h, hiso⟩ := hs.exists_isIso
  have hV' := MMP.Flips.le_closedsCodimension_iff_le_coheight.mp hV
  have hVfin : (V : Set X).Finite :=
    finite_of_forall_isClosed_singleton V.isClosed fun x hx =>
      isClosed_singleton_of_two_le_coheight (sX := sX) hdim (hV' x hx)
  have hfin : ∀ y : Z, (f ⁻¹' {y}).Finite := by
    intro y
    have hsub : (f ⁻¹' {y} ∩ (V : Set X)ᶜ).Subsingleton := by
      rintro a ⟨ha, haV⟩ b ⟨hb', hbV⟩
      haveI := hiso
      have hc := Scheme.Hom.resLE_comp_ι f h
      have hca : ∀ p, (Scheme.Opens.ι W.compl) (f.resLE W.compl V.compl h p) =
          f (Scheme.Opens.ι V.compl p) := fun p => by
        rw [← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply]
      obtain ⟨p, hp⟩ : a ∈ Set.range (Scheme.Opens.ι V.compl) := by
        rw [Scheme.Opens.range_ι]; exact haV
      obtain ⟨q, hq⟩ : b ∈ Set.range (Scheme.Opens.ι V.compl) := by
        rw [Scheme.Opens.range_ι]; exact hbV
      have e : f.resLE W.compl V.compl h p = f.resLE W.compl V.compl h q := by
        apply (Scheme.Opens.ι W.compl).isOpenEmbedding.injective
        rw [hca p, hca q, hp, hq]
        exact ha.trans hb'.symm
      rw [← hp, ← hq, (f.resLE W.compl V.compl h).isOpenEmbedding.injective e]
    refine (hVfin.union hsub.finite).subset ?_
    intro x hx
    by_cases hxV : x ∈ (V : Set X)
    · exact Or.inl hxV
    · exact Or.inr ⟨hx, hxV⟩
  haveI : IsFinite f :=
    MMP.isFinite_of_isProper_of_finite_preimage_closedPoints f fun y _ => hfin y
  haveI : IsIso f := MMP.Mori.IsBirationalMorphism.isIso_of_isIntegralHom hb
  exact not_isIso_of_relativePicardNumber_eq_one sX f hf.relativePicardNumber_eq_one ‹_›

end Helpers

/-- For every `n ≤ 2`, the existence of pl-flips `ExistenceOfPlFlips n` holds in dimension `n`. -/
@[mmp "thm_bqp_a_low"]
public theorem existenceOfPlFlips_of_le_two {n : ℕ} (hn : n ≤ 2) : ExistenceOfPlFlips n := by
  intro X sX _ _ _ _ _ hdim Z sZ _ Δ f hf
  exact (false_of_isPlFlippingContraction_of_dim_le_two
    (by rw [hdim]; exact_mod_cast hn) hf).elim

end MMP.BCHM
