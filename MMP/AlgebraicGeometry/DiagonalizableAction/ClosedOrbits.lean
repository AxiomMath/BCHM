module
public import MMP.AlgebraicGeometry.DiagonalizableAction.PointStabilizer
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas
public import MMP.Topology.KrullDimensionProperClosed
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.AffineDiagonal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.ClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
public import StacksFrontier.Topology.Specialization.Constructible

/-!
# Finite stabilizers give closed orbits

Let a group scheme `G` of finite type over an algebraically closed field `k` act on a `k`-scheme
`X` locally of finite type, and suppose that every closed point of `X` has finite stabilizer. Then
the orbit `G · x` of every closed point `x` is closed in `X`. The orbit `O = G · x` is open in the
closure `Ō` of `O` [Borel1991, I.1.8], and `Ō \ O` is a `G`-stable closed set of dimension
`< dim O = dim G - dim G_x = dim G`; a closed point `y` of `Ō \ O` would have an orbit
`G · y ⊆ Ō \ O` of dimension `dim G - dim G_y = dim G`, so `Ō \ O` has no closed point and is
empty.

## Main results

* `isClosed_range_orbitMap_of_finite_pointStabilizer`: if all stabilizers of `k`-points are finite,
  the image of the orbit map `G → X`, `t ↦ t · x`, of every `k`-point `x` is closed.

## Implementation notes

* As in `pointStabilizer`, `G` is a group object of `Over (Spec k)`, the action is a
  `CategoryTheory.ModObj G X`, and closed points of `X` are represented by `k`-points
  `𝟙_ ⟶ X`; for `X` locally of finite type over an algebraically closed field, `k`-points and
  closed points of `X` correspond bijectively.
* The orbit `G · x` is the set-theoretic image of the orbit morphism
  `lift (𝟙 G) (toUnit G ≫ x) ≫ ModObj.smul : G ⟶ X`, whose composite with a `k`-point `t` of `G`
  is `t • x`. The closed points of the orbit are the `t • x`; the orbit also contains the images of
  the generic points of the irreducible components of `G`.
* Abramovich and Karu [AbramovichKaru2000] state closedness of orbits for a split torus `T = 𝔾ₘⁿ`
  acting on a separated scheme of finite type over `ℂ`. In
  `isClosed_range_orbitMap_of_finite_pointStabilizer`, `G` is any group scheme of finite type over
  an algebraically closed field and `X` need only be locally of finite type: neither the torus
  structure, nor separatedness, nor quasi-compactness of `X` is used. Quasi-compactness of `G`
  cannot be dropped (the constant group `ℤ` acting on `𝔸¹` by translations has trivial stabilizers
  and non-closed orbits).
* `isClosed_range_orbitMap_of_finite_pointStabilizer` is proved via the irreducible components `Gᵢ`
  of `G`. For a `k`-point `z` of `X` the orbit morphism restricted to `Gᵢ` has finite fibres over
  closed points, so the closure of the image of `Gᵢ` has the dimension of `Gᵢ` [stacks-project,
  Tags 0B2L and 05F7]. By Chevalley's theorem the orbit of `x` contains an open subset of the
  closure of the image of each `Gᵢ`, so for a `k`-point `y` lying in the closure of the orbit of
  `x` but not in the orbit of `x`, the closure of the image of each `Gⱼ` under the orbit morphism
  of `y` is a proper subset of the closure of the image of some `Gᵢ` under the orbit morphism of
  `x`; a dimension count then gives a contradiction.

## References

* [A. Borel, *Linear algebraic groups*][Borel1991]
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AbramovichKaru2000]
* [The Stacks project authors, *The Stacks project*][stacks-project]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

section Dimension

open TopologicalSpace

variable {k : Type u} [Field k]

/-- An irreducible scheme locally of finite type over a field has finite topological Krull
dimension. -/
private lemma exists_topologicalKrullDim_eq_natCast_of_irreducible {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of k)) [LocallyOfFiniteType pW] [IrreducibleSpace W] :
    ∃ n : ℕ, topologicalKrullDim W = n := by
  let η : W := genericPoint W
  have hη : IsGenericPoint η Set.univ := genericPoint_spec W
  let : Algebra k (W.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ pW.appTop ≫ W.Γevaluation η).hom.toAlgebra
  have hηtrdeg : Algebra.trdeg k (W.residueField η) < Cardinal.aleph0 := by
    let : FinTrdeg k (W.residueField η) := residueField_finTrdeg k pW η
    exact trdeg_lt_aleph0 k _
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hηtrdeg
  refine ⟨n, ?_⟩
  rw [topologicalKrullDim_eq_trdeg_residueField k W pW η hη, hn, Cardinal.toENat_nat]
  rfl

private lemma topologicalKrullDim_nonneg_of_nonempty {T : Type*} [TopologicalSpace T]
    [Nonempty T] : 0 ≤ topologicalKrullDim T := by
  obtain ⟨p⟩ := ‹Nonempty T›
  haveI : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨closure {p}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- The closure of the image of an irreducible scheme has at most the dimension of the scheme. -/
private lemma topologicalKrullDim_closure_range_le_of_irreducible {W V : Scheme.{u}}
    (pW : W ⟶ Spec (.of k)) (pV : V ⟶ Spec (.of k)) [LocallyOfFiniteType pW]
    [LocallyOfFiniteType pV] [IrreducibleSpace W] (h : W ⟶ V) (hh : h ≫ pV = pW) :
    topologicalKrullDim (closure (Set.range h)) ≤ topologicalKrullDim W := by
  have key := MMP.Flips.topologicalKrullDim_eq_fiber_add_closure_range h k pW pV hh
  haveI : Nonempty (h.fiber (h (genericPoint W))) := ⟨h.asFiber _⟩
  rw [key]
  exact le_add_of_nonneg_left topologicalKrullDim_nonneg_of_nonempty

/-- The closure of the image of a morphism, as a space, has the dimension of the vanishing-ideal
subscheme on that closure. -/
private lemma topologicalKrullDim_subscheme_closure_range' {W V : Scheme.{u}} (h : W ⟶ V) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure (Set.range (fun x : W => h x)))).subscheme =
      topologicalKrullDim (closure (Set.range h)) := by
  set I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range (fun x : W => h x)))
  have hrange : Set.range I.subschemeι = closure (Set.range h) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_closure]
  let e : I.subscheme ≃ₜ closure (Set.range h) :=
    I.subschemeι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  exact e.isHomeomorph.topologicalKrullDim_eq

/-- The local dimension of the fibre over a closed point at a point of the fibre is `≤ 0` as soon
as the fibre has only finitely many closed points. -/
private lemma topologicalKrullDimAt_fiber_le_zero {W V : Scheme.{u}}
    (pW : W ⟶ Spec (.of k)) (pV : V ⟶ Spec (.of k)) [LocallyOfFiniteType pW]
    (h : W ⟶ V) (hh : h ≫ pV = pW) (v : V) (hv : IsClosed ({v} : Set V))
    (hfin : {w : W | IsClosed ({w} : Set W) ∧ h w = v}.Finite) (z : h.fiber v) :
    topologicalKrullDimAt (h.fiber v) z ≤ 0 := by
  have hlft : LocallyOfFiniteType (h.fiberToSpecResidueField v) :=
    locallyOfFiniteType_fiberToSpecResidueField k pW pV h hh v
  haveI : JacobsonSpace (h.fiber v) := LocallyOfFiniteType.jacobsonSpace
    (h.fiberToSpecResidueField v)
  have hclosed : IsClosed (h ⁻¹' {v}) := hv.preimage h.continuous
  let e := h.fiberHomeo v
  have hfinF : (closedPoints (h.fiber v)).Finite := by
    refine (Set.Finite.preimage (f := fun z : h.fiber v => (e z).1) ?_ hfin).subset ?_
    · intro a _ b _ hab
      exact e.injective (Subtype.ext hab)
    · intro a ha
      refine ⟨?_, (e a).2⟩
      have h1 : IsClosed ({e a} : Set (h ⁻¹' {v})) := by
        rw [← Set.image_singleton]
        exact e.isClosedMap _ ha
      have h2 := hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ h1
      rw [Set.image_singleton] at h2
      exact h2
  haveI : DiscreteTopology (h.fiber v) := JacobsonSpace.discreteTopology hfinF
  rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents (V.residueField v) (h.fiber v)
    (h.fiberToSpecResidueField v) z]
  refine iSup₂_le fun Z _ => ?_
  exact topologicalKrullDim_zero_of_discreteTopology _

/-- If the closed points of `W` over each closed point of `V` are finite in number, an irreducible
`W` has at most the dimension of the closure of its image. -/
private lemma topologicalKrullDim_le_closure_range_of_finite_closed_fibres {W V : Scheme.{u}}
    (pW : W ⟶ Spec (.of k)) (pV : V ⟶ Spec (.of k)) [LocallyOfFiniteType pW]
    [LocallyOfFiniteType pV] [IrreducibleSpace W] (h : W ⟶ V) (hh : h ≫ pV = pW)
    (hfin : ∀ v : V, IsClosed ({v} : Set V) →
      {w : W | IsClosed ({w} : Set W) ∧ h w = v}.Finite) :
    topologicalKrullDim W ≤ topologicalKrullDim (closure (Set.range h)) := by
  haveI : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace pW
  haveI : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace pV
  haveI : LocallyOfFiniteType h := by
    subst hh
    exact locallyOfFiniteType_of_comp h pV
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := W) (Z := Set.univ)
    ⟨genericPoint W, Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  have hx' : IsClosed ({h x} : Set V) :=
    h.closedPoints_subset_preimage_closedPoints hx
  have key := topologicalKrullDim_le_fiber_add_imageClosure k pW pV h hh x
  rw [topologicalKrullDim_subscheme_closure_range' h] at key
  have h0 := topologicalKrullDimAt_fiber_le_zero pW pV h hh (h x) hx' (hfin _ hx')
    (h.asFiber x)
  calc topologicalKrullDim W ≤ _ := key
    _ ≤ 0 + topologicalKrullDim (closure (Set.range h)) := by gcongr
    _ = _ := zero_add _

end Dimension

section Chevalley

open TopologicalSpace

/-- In a Noetherian sober space, a constructible set `C` containing a point `η` contains every
specialization of `η` lying in a suitable open neighbourhood of `η`: the specializations of `η`
outside `C` form a constructible set whose closure misses `η`. -/
private theorem exists_isOpen_forall_specializes_mem_of_isConstructible {A : Type*}
    [TopologicalSpace A] [NoetherianSpace A] [QuasiSober A] [T0Space A] {C : Set A}
    (hC : Topology.IsConstructible C) {η : A} (hη : η ∈ C) :
    ∃ O : Set A, IsOpen O ∧ η ∈ O ∧ ∀ t ∈ O, η ⤳ t → t ∈ C := by
  have := SpectralSpace.of_noetherianSpace A
  have hcl : Topology.IsConstructible (closure ({η} : Set A)) :=
    Topology.isConstructible_compl.mp
      ((NoetherianSpace.isCompact _).isConstructible isClosed_closure.isOpen_compl)
  have hD : Topology.IsConstructible (closure ({η} : Set A) ∩ Cᶜ) := hcl.inter hC.compl
  refine ⟨(closure (closure ({η} : Set A) ∩ Cᶜ))ᶜ, isClosed_closure.isOpen_compl, fun hηD ↦ ?_,
    fun t ht hηt ↦ ?_⟩
  · obtain ⟨z, hz, hzη⟩ := hD.exists_mem_specializes_of_mem_closure hηD
    have hz' : z = η := (hzη.antisymm (specializes_iff_mem_closure.mpr hz.1)).eq
    exact hz.2 (hz' ▸ hη)
  · by_contra htC
    exact ht (subset_closure ⟨specializes_iff_mem_closure.mp hηt, htC⟩)

/-- **Chevalley.** For `f : X ⟶ S` locally of finite type with `S` locally Noetherian and `a ∈ X`,
every specialization of `f a` in a suitable open neighbourhood of `f a` is the image of a
specialization of `a`: the image of the closure of `a` in an affine chart is constructible. -/
private theorem exists_isOpen_forall_specializes_exists_specializes {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsLocallyNoetherian S] (a : X) :
    ∃ O : Set S, IsOpen O ∧ f a ∈ O ∧ ∀ t ∈ O, f a ⤳ t → ∃ b : X, a ⤳ b ∧ f b = t := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V, hV, hfaV, -⟩ := (Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
    (show f a ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨W, hW, haW, hWV⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show a ∈ f ⁻¹ᵁ V from hfaV)
  have : IsAffine (V : Scheme.{u}) := hV
  have : IsAffine (W : Scheme.{u}) := hW
  have : IsNoetherian (V : Scheme.{u}) := {}
  have : IsNoetherian (W : Scheme.{u}) := {}
  let g : (W : Scheme.{u}) ⟶ V := f.resLE V W hWV
  have hg : ∀ w, ((Scheme.Opens.ι V) (g w) : S) = f ((Scheme.Opens.ι W) w) := fun w ↦ by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
  have : QuasiCompact g := inferInstance
  let a' : (W : Scheme.{u}) := ⟨a, haW⟩
  let η' : (V : Scheme.{u}) := ⟨f a, hfaV⟩
  have hcl : Topology.IsConstructible (closure ({a'} : Set (W : Scheme.{u}))) :=
    Topology.isConstructible_compl.mp
      ((NoetherianSpace.isCompact _).isConstructible isClosed_closure.isOpen_compl)
  have hC := g.isConstructible_image hcl
  have hη' : η' ∈ g '' closure ({a'} : Set (W : Scheme.{u})) := by
    refine ⟨a', subset_closure rfl, (Scheme.Opens.ι V).isOpenEmbedding.injective ?_⟩
    rw [hg]
    rfl
  obtain ⟨O, hO, hηO, hOC⟩ := exists_isOpen_forall_specializes_mem_of_isConstructible hC hη'
  refine ⟨(Scheme.Opens.ι V) '' O, (Scheme.Opens.ι V).isOpenEmbedding.isOpenMap _ hO,
    ⟨η', hηO, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hηt
  have hηt' : η' ⤳ t := (Scheme.Opens.ι V).isOpenEmbedding.isInducing.specializes_iff.mp hηt
  obtain ⟨w, hw, hwt⟩ := hOC t ht hηt'
  refine ⟨(Scheme.Opens.ι W) w,
    (specializes_iff_mem_closure.mpr hw).map (Scheme.Opens.ι W).continuous, ?_⟩
  rw [← hg, hwt]

/-- **Chevalley.** The image of a morphism locally of finite type from an irreducible scheme to a
locally Noetherian scheme contains an open neighbourhood of the image of the generic point in the
closure of the image. -/
private theorem exists_isOpen_closure_range_inter_subset {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IrreducibleSpace X] [LocallyOfFiniteType f] [IsLocallyNoetherian Y] :
    ∃ O : Set Y, IsOpen O ∧ f (genericPoint X) ∈ O ∧
      closure (Set.range f.base) ∩ O ⊆ Set.range f.base := by
  obtain ⟨O, hO, haO, hOt⟩ := exists_isOpen_forall_specializes_exists_specializes f
    (genericPoint X)
  refine ⟨O, hO, haO, fun t ⟨ht, htO⟩ => ?_⟩
  have hcl : closure (Set.range f.base) ⊆ closure {f (genericPoint X)} := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map f.continuous)
  obtain ⟨b, -, rfl⟩ := hOt t htO (specializes_iff_mem_closure.mpr (hcl ht))
  exact ⟨b, rfl⟩

end Chevalley

section Orbit

open TopologicalSpace

variable {k : Type u} [Field k]

/-- A closed irreducible subset of a scheme locally of finite type over `k` is the underlying set
of an irreducible scheme locally of finite type over `k`, closed-embedded in it. -/
private lemma exists_irreducible_closed_subscheme {G : Scheme.{u}} (pG : G ⟶ Spec (.of k))
    [LocallyOfFiniteType pG] (t : Set G) (ht : IsClosed t) (hirr : IsIrreducible t) :
    ∃ (Gt : Scheme.{u}) (ι : Gt ⟶ G), IrreducibleSpace Gt ∧ Topology.IsClosedEmbedding ι ∧
      Set.range ι = t ∧ LocallyOfFiniteType (ι ≫ pG) := by
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨t, ht⟩ : Closeds G)
  have hrange : Set.range J.subschemeι = t := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨J.subscheme, J.subschemeι, ?_, J.subschemeι.isClosedEmbedding, hrange, inferInstance⟩
  let e : J.subscheme ≃ₜ t :=
    J.subschemeι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  haveI : IrreducibleSpace t := Subtype.irreducibleSpace hirr
  have h := (IrreducibleSpace.isIrreducible_univ t).image e.symm e.symm.continuous.continuousOn
  rw [Set.image_univ, e.symm.surjective.range_eq] at h
  exact (irreducibleSpace_def _).mpr h

private lemma locallyOfFiniteType_of_comp_eq' {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {h : A ⟶ C} [LocallyOfFiniteType h] (e : f ≫ g = h) : LocallyOfFiniteType f := by
  subst e
  exact locallyOfFiniteType_of_comp f g

/-- The closure of the image of an irreducible scheme is irreducible. -/
lemma isIrreducible_closure_range_of_irreducibleSpace {W V : Scheme.{u}} [IrreducibleSpace W]
    (h : W ⟶ V) : IsIrreducible (closure (Set.range h)) := by
  have := (IrreducibleSpace.isIrreducible_univ W).image h h.continuous.continuousOn
  rw [Set.image_univ] at this
  exact this.closure

/-- The image of a morphism from a scheme covered by finitely many pieces is the union of the
images of the pieces, so its closure is the union of their closures. -/
lemma closure_range_eq_iUnion_closure_range_comp {G X : Scheme.{u}} {ι : Type*} [Finite ι]
    {Gi : ι → Scheme.{u}} (ιi : ∀ i, Gi i ⟶ G) (hcover : ∀ w : G, ∃ i, w ∈ Set.range (ιi i))
    (f : G ⟶ X) : closure (Set.range f) = ⋃ i, closure (Set.range (ιi i ≫ f)) := by
  have : Set.range f = ⋃ i, Set.range (ιi i ≫ f) := by
    ext p
    simp only [Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨i, w', rfl⟩ := hcover w
      exact ⟨i, w', rfl⟩
    · rintro ⟨i, w, rfl⟩
      exact ⟨ιi i w, rfl⟩
  rw [this, closure_iUnion_of_finite]

/-- An irreducible set contained in a finite union of closed sets is contained in one of them. -/
lemma exists_subset_of_isIrreducible_of_subset_iUnion {α ι : Type*} [TopologicalSpace α]
    [Finite ι] {s : Set α} (hs : IsIrreducible s) {Z : ι → Set α} (hZ : ∀ i, IsClosed (Z i))
    (h : s ⊆ ⋃ i, Z i) : ∃ i, s ⊆ Z i := by
  classical
  haveI := Fintype.ofFinite ι
  obtain ⟨W, hW, hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp hs (Finset.univ.image Z)
    (by
      intro W hW
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hW
      obtain ⟨i, rfl⟩ := hW
      exact hZ i)
    (by
      intro p hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hp)
      exact Set.mem_sUnion.mpr ⟨_, Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩)
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hW
  obtain ⟨i, rfl⟩ := hW
  exact ⟨i, hsub⟩

/-- If `pt y` is not in the orbit of `x`, then the closures of the images of two irreducible
schemes `A`, `B` mapping to `G` under the orbit maps of `y` and `x` are different. -/
lemma closure_range_comp_ne_of_notMem_range {G X : Scheme.{u}} [JacobsonSpace G]
    [JacobsonSpace X] [IsLocallyNoetherian X] {P : Type*} (pt : P → X) (F : P → (G ⟶ X))
    (hback : ∀ x z, ∀ w : G, IsClosed ({w} : Set G) → F z w ∈ Set.range (F x) →
      pt z ∈ Set.range (F x))
    (x y : P) (hyO : pt y ∉ Set.range (F x)) {A B : Scheme.{u}} [IrreducibleSpace A]
    [IrreducibleSpace B] (a : A ⟶ G) (b : B ⟶ G) [LocallyOfFiniteType (a ≫ F y)]
    [LocallyOfFiniteType (b ≫ F x)] :
    closure (Set.range (a ≫ F y)) ≠ closure (Set.range (b ≫ F x)) := by
  intro heq
  obtain ⟨O', hO', hξ0, hO'sub⟩ := exists_isOpen_closure_range_inter_subset (a ≫ F y)
  obtain ⟨Oi, hOi, hξi, hOisub⟩ := exists_isOpen_closure_range_inter_subset (b ≫ F x)
  have e1 : closure ({(a ≫ F y) (genericPoint A)} : Set X) =
      closure {(b ≫ F x) (genericPoint B)} :=
    (MMP.Flips.closure_range_eq_closure_genericPoint (a ≫ F y)).symm.trans
      (heq.trans (MMP.Flips.closure_range_eq_closure_genericPoint (b ≫ F x)))
  have hab : (a ≫ F y) (genericPoint A) = (b ≫ F x) (genericPoint B) :=
    (Specializes.antisymm
      (specializes_iff_mem_closure.mpr (e1 ▸ subset_closure rfl))
      (specializes_iff_mem_closure.mpr (e1.symm ▸ subset_closure rfl))).eq
  have hξY : (a ≫ F y) (genericPoint A) ∈ closure (Set.range (a ≫ F y)) :=
    subset_closure ⟨_, rfl⟩
  have hξi' : (a ≫ F y) (genericPoint A) ∈ Oi := hab ▸ hξi
  have hVlc : IsLocallyClosed (closure (Set.range (a ≫ F y)) ∩ O' ∩ Oi) :=
    (isClosed_closure.isLocallyClosed.inter hO'.isLocallyClosed).inter hOi.isLocallyClosed
  obtain ⟨v, ⟨⟨hvY, hvO'⟩, hvOi⟩, hvc⟩ :=
    nonempty_inter_closedPoints
      (show (closure (Set.range (a ≫ F y)) ∩ O' ∩ Oi).Nonempty from ⟨_, ⟨hξY, hξ0⟩, hξi'⟩) hVlc
  obtain ⟨w, hw⟩ : v ∈ Set.range (a ≫ F y) := hO'sub ⟨hvY, hvO'⟩
  have hfib : (F y ⁻¹' {v}).Nonempty :=
    Set.nonempty_of_mem (show a w ∈ F y ⁻¹' {v} from hw)
  obtain ⟨w', hw'fib, hw'c⟩ := nonempty_inter_closedPoints hfib
    ((hvc.preimage (F y).continuous).isLocallyClosed)
  refine hyO (hback x y w' hw'c ?_)
  obtain ⟨u, hu⟩ : v ∈ Set.range (b ≫ F x) := hOisub ⟨heq ▸ hvY, hvOi⟩
  refine ⟨b u, ?_⟩
  rw [show F y w' = v from hw'fib, ← hu]
  rfl

/-- A point of the closure of an orbit which comes from a `k`-point lies in the orbit. -/
private theorem mem_range_of_mem_closure_range {G X : Scheme.{u}} (pG : G ⟶ Spec (.of k))
    (pX : X ⟶ Spec (.of k)) [LocallyOfFiniteType pG] [LocallyOfFiniteType pX]
    {P : Type*} (pt : P → X) (F : P → (G ⟶ X)) (hF : ∀ z, F z ≫ pX = pG)
    (hfin : ∀ z v, IsClosed ({v} : Set X) →
      {w : G | IsClosed ({w} : Set G) ∧ F z w = v}.Finite)
    (hstab : ∀ x z, pt z ∈ closure (Set.range (F x)) → ∀ w : G, IsClosed ({w} : Set G) →
      F z w ∈ closure (Set.range (F x)))
    (hback : ∀ x z, ∀ w : G, IsClosed ({w} : Set G) → F z w ∈ Set.range (F x) →
      pt z ∈ Set.range (F x))
    (x : P) {ι : Type u} [Finite ι] [Nonempty ι] (Gi : ι → Scheme.{u}) (ιi : ∀ i, Gi i ⟶ G)
    [∀ i, IrreducibleSpace (Gi i)] [∀ i, LocallyOfFiniteType (ιi i ≫ pG)]
    (hemb : ∀ i, Topology.IsClosedEmbedding (ιi i))
    (hcover : ∀ w : G, ∃ i, w ∈ Set.range (ιi i)) (y : P)
    (hy : pt y ∈ closure (Set.range (F x))) : pt y ∈ Set.range (F x) := by
  haveI : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace pG
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace pX
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian pX
  by_contra hyO
  have hdimU : ∀ i z, topologicalKrullDim (closure (Set.range (ιi i ≫ F z))) ≤
      topologicalKrullDim (Gi i) := fun i z =>
    topologicalKrullDim_closure_range_le_of_irreducible (ιi i ≫ pG) pX (ιi i ≫ F z)
      (by rw [Category.assoc, hF z])
  have hdimL : ∀ i z, topologicalKrullDim (Gi i) ≤
      topologicalKrullDim (closure (Set.range (ιi i ≫ F z))) := fun i z =>
    topologicalKrullDim_le_closure_range_of_finite_closed_fibres (ιi i ≫ pG) pX (ιi i ≫ F z)
      (by rw [Category.assoc, hF z]) fun v hv => by
        refine (Set.Finite.preimage (f := ιi i) ((hemb i).injective.injOn) (hfin z v hv)).subset ?_
        rintro w ⟨hw, hwv⟩
        refine ⟨?_, hwv⟩
        have := (hemb i).isClosedMap _ hw
        rwa [Set.image_singleton] at this
  have hfinG : ∀ i, topologicalKrullDim (Gi i) ≠ ⊤ := fun i => by
    obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_irreducible (ιi i ≫ pG)
    rw [hn]
    intro h
    have h' : ((n : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
    exact ENat.coe_ne_top n (WithBot.coe_injective h')
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => topologicalKrullDim (Gi i))
  have hall : ∀ w : G, F y w ∈ closure (Set.range (F x)) := by
    have hsub : closedPoints G ⊆ F y ⁻¹' closure (Set.range (F x)) :=
      fun w hw => hstab x y hy w hw
    have := closure_minimal hsub (isClosed_closure.preimage (F y).continuous)
    rw [closure_closedPoints] at this
    exact fun w => this (Set.mem_univ w)
  have hYsub : closure (Set.range (ιi i0 ≫ F y)) ⊆ closure (Set.range (F x)) := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨w, rfl⟩
    exact hall (ιi i0 w)
  obtain ⟨i, hi⟩ := exists_subset_of_isIrreducible_of_subset_iUnion
    (isIrreducible_closure_range_of_irreducibleSpace (ιi i0 ≫ F y)) (fun _ => isClosed_closure)
    (hYsub.trans (closure_range_eq_iUnion_closure_range_comp ιi hcover (F x)).subset)
  have hlft0 : LocallyOfFiniteType (ιi i0 ≫ F y) :=
    locallyOfFiniteType_of_comp_eq' (ιi i0 ≫ F y) pX (h := ιi i0 ≫ pG)
      (by rw [Category.assoc, hF y])
  have hlfti : LocallyOfFiniteType (ιi i ≫ F x) :=
    locallyOfFiniteType_of_comp_eq' (ιi i ≫ F x) pX (h := ιi i ≫ pG)
      (by rw [Category.assoc, hF x])
  have hne := closure_range_comp_ne_of_notMem_range pt F hback x y hyO (ιi i0) (ιi i)
  have hfin_i : topologicalKrullDim (closure (Set.range (ιi i ≫ F x))) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinG i) (hdimU i x)
  exact lt_irrefl _ <|
    calc topologicalKrullDim (Gi i0)
        ≤ topologicalKrullDim (closure (Set.range (ιi i0 ≫ F y))) := hdimL i0 y
      _ < topologicalKrullDim (closure (Set.range (ιi i ≫ F x))) :=
        MMP.topologicalKrullDim_lt_of_subset_of_ne
          (isIrreducible_closure_range_of_irreducibleSpace (ιi i ≫ F x)) isClosed_closure
          hi hne hfin_i
      _ ≤ topologicalKrullDim (Gi i) := hdimU i x
      _ ≤ topologicalKrullDim (Gi i0) := hi0 i

/-- A Noetherian scheme locally of finite type over `k` is covered by finitely many irreducible
schemes locally of finite type over `k`, closed-embedded in it. -/
lemma exists_finite_cover_irreducible_closed_subschemes {G : Scheme.{u}}
    (pG : G ⟶ Spec (.of k)) [LocallyOfFiniteType pG] [NoetherianSpace G] :
    ∃ (ι : Type u) (_ : Finite ι) (Gi : ι → Scheme.{u}) (ιi : ∀ i, Gi i ⟶ G),
      (∀ i, IrreducibleSpace (Gi i)) ∧ (∀ i, Topology.IsClosedEmbedding (ιi i)) ∧
      (∀ w : G, ∃ i, w ∈ Set.range (ιi i)) ∧ ∀ i, LocallyOfFiniteType (ιi i ≫ pG) := by
  obtain ⟨S, hSfin, hSclosed, hSirr, hSunion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := G) (s := Set.univ) isClosed_univ
  haveI : Finite S := hSfin.to_subtype
  choose Gi ιi hirr hemb hrange hlftι using fun t : S =>
    exists_irreducible_closed_subscheme pG t.1 (hSclosed _ t.2) (hSirr _ t.2)
  refine ⟨S, inferInstance, Gi, ιi, hirr, hemb, fun w => ?_, hlftι⟩
  have hw : w ∈ (Set.univ : Set G) := Set.mem_univ w
  rw [hSunion] at hw
  obtain ⟨t, htS, hwt⟩ := hw
  exact ⟨⟨t, htS⟩, by rwa [hrange]⟩

/-- The range of a continuous map from a Noetherian sober space to a Jacobson space is closed as
soon as it contains every closed point of its closure. -/
lemma isClosed_range_of_closedPoints_mem {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    [NoetherianSpace G] [QuasiSober G] [T0Space X] [JacobsonSpace X] {f : G → X}
    (hf : Continuous f)
    (h : ∀ s ∈ closedPoints X, s ∈ closure (Set.range f) → s ∈ Set.range f) :
    IsClosed (Set.range f) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  set C := closure ({p} : Set X)
  have hCirr : IsIrreducible C := isIrreducible_singleton.closure
  have hCsub : C ⊆ closure (Set.range f) :=
    closure_minimal (Set.singleton_subset_iff.mpr hp) isClosed_closure
  have hJ : closure (C ∩ closedPoints X) = C :=
    JacobsonSpace.closure_inter_closedPoints isClosed_closure
  have hclosedsub : C ∩ closedPoints X ⊆ Set.range f := fun s hs => h s hs.2 (hCsub hs.1)
  obtain ⟨T, hTfin, hTcl, hTirr, hTunion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := G) (s := f ⁻¹' C)
      (isClosed_closure.preimage hf)
  have h1 : C ∩ closedPoints X ⊆ ⋃ t ∈ T, closure (f '' t) := by
    intro s hs
    obtain ⟨w, rfl⟩ := hclosedsub hs
    have hw : w ∈ f ⁻¹' C := hs.1
    rw [hTunion] at hw
    obtain ⟨t, htT, hwt⟩ := hw
    exact Set.mem_biUnion htT (subset_closure ⟨w, hwt, rfl⟩)
  have h2 : IsClosed (⋃ t ∈ T, closure (f '' t)) :=
    hTfin.isClosed_biUnion fun t _ => isClosed_closure
  have h3 : C ⊆ ⋃ t ∈ T, closure (f '' t) := by
    rw [← hJ]
    exact closure_minimal h1 h2
  haveI : Finite T := hTfin.to_subtype
  obtain ⟨⟨t, htT⟩, hCt⟩ := exists_subset_of_isIrreducible_of_subset_iUnion hCirr
    (Z := fun t : T => closure (f '' t.1)) (fun _ => isClosed_closure) fun q hq => by
      obtain ⟨t, htT, hqt⟩ := Set.mem_iUnion₂.mp (h3 hq)
      exact Set.mem_iUnion.mpr ⟨⟨t, htT⟩, hqt⟩
  replace hCt : C ⊆ closure (f '' t) := hCt
  have htirr := hTirr t htT
  have htcl := hTcl t htT
  have hη : closure ({htirr.genericPoint} : Set G) = t := by
    have := htirr.isGenericPoint_genericPoint_closure
    rw [htcl.closure_eq] at this
    exact this.def
  have hηt : htirr.genericPoint ∈ t := by
    have : htirr.genericPoint ∈ closure ({htirr.genericPoint} : Set G) :=
      subset_closure (Set.mem_singleton _)
    rwa [hη] at this
  have htsub : t ⊆ f ⁻¹' C := by
    rw [hTunion]
    exact Set.subset_sUnion_of_mem htT
  have hqC : f htirr.genericPoint ∈ C := htsub hηt
  have hCq : C ⊆ closure {f htirr.genericPoint} := by
    refine hCt.trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨w, hw, rfl⟩
    rw [← hη] at hw
    have := image_closure_subset_closure_image hf ⟨w, hw, rfl⟩
    rwa [Set.image_singleton] at this
  have hpq : p ∈ closure ({f htirr.genericPoint} : Set X) := hCq (subset_closure rfl)
  have hqp : f htirr.genericPoint ∈ closure ({p} : Set X) := hqC
  exact ⟨htirr.genericPoint, (Specializes.antisymm (specializes_iff_mem_closure.mpr hqp)
    (specializes_iff_mem_closure.mpr hpq)).eq.symm⟩

/-- Let `P` be a type of "`k`-points" of `X` with underlying points `pt`, and let `F z : G ⟶ X` be
the orbit maps. If the orbit maps have finite closed fibres, the closure of an orbit is stable
under the orbit maps of its `k`-points, and a `k`-point is in an orbit as soon as one of its
translates is, then orbits are closed. -/
private theorem isClosed_range_of_orbit_data {G X : Scheme.{u}} (pG : G ⟶ Spec (.of k))
    (pX : X ⟶ Spec (.of k)) [LocallyOfFiniteType pG] [QuasiCompact pG] [LocallyOfFiniteType pX]
    {P : Type*} (pt : P → X) (F : P → (G ⟶ X)) (hF : ∀ z, F z ≫ pX = pG)
    (hfin : ∀ z v, IsClosed ({v} : Set X) →
      {w : G | IsClosed ({w} : Set G) ∧ F z w = v}.Finite)
    (hpt : ∀ v : X, IsClosed ({v} : Set X) → ∃ z, pt z = v)
    (hstab : ∀ x z, pt z ∈ closure (Set.range (F x)) → ∀ w : G, IsClosed ({w} : Set G) →
      F z w ∈ closure (Set.range (F x)))
    (hback : ∀ x z, ∀ w : G, IsClosed ({w} : Set G) → F z w ∈ Set.range (F x) →
      pt z ∈ Set.range (F x))
    (x : P) : IsClosed (Set.range (F x)) := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace pX
  haveI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian pG
  haveI : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace pG
  haveI : IsNoetherian G := {}
  haveI : NoetherianSpace G := inferInstance
  obtain ⟨ι, _, Gi, ιi, hirr, hemb, hcover, hlft⟩ :=
    exists_finite_cover_irreducible_closed_subschemes pG
  haveI := hirr
  haveI := hlft
  refine isClosed_range_of_closedPoints_mem (F x).continuous fun s hs hsC => ?_
  obtain ⟨z, rfl⟩ := hpt s hs
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    haveI : IsEmpty G := ⟨fun w => (hcover w).elim fun i _ => hι.elim i⟩
    rw [Set.range_eq_empty, closure_empty] at hsC
    exact hsC
  · exact mem_range_of_mem_closure_range pG pX pt F hF hfin hstab hback x Gi ιi hemb hcover z hsC

end Orbit

section Points

variable {k : Type u} [Field k] (G X : Over (Spec (.of k))) [GrpObj G] [ModObj G X]

/-- The orbit morphism `G ⟶ X` of a `k`-point `z`. -/
private noncomputable def orb (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) : G ⟶ X :=
  lift (𝟙 G) (toUnit G ≫ z) ≫ ModObj.smul (M := G) (X := X)

/-- Translation `X ⟶ X` by a `k`-point of `G`. -/
private noncomputable def trans (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) : X ⟶ X :=
  lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := G) (X := X)

variable {G X}

private lemma comp_orb {Z : Over (Spec (.of k))} (t : Z ⟶ G)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    t ≫ orb G X z = t • (toUnit Z ≫ z) := by
  rw [orb, ← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit,
    Hom.smul_def]

private lemma comp_trans {Z : Over (Spec (.of k))} (q : Z ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    q ≫ trans G X g = (toUnit Z ≫ g) • q := by
  rw [trans, ← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit,
    Hom.smul_def]

private lemma orb_comp_trans (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    orb G X x ≫ trans G X g = ((toUnit G ≫ g) * 𝟙 G) ≫ orb G X x := by
  rw [comp_trans, comp_orb]
  have : orb G X x = (𝟙 G) • (toUnit G ≫ x) := by
    rw [orb, Hom.smul_def]
  rw [this, ← mul_smul]

/-- The underlying point of a `k`-point. -/
private noncomputable def ptOf {Y : Over (Spec (.of k))} (z : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    Y.left :=
  z.left (IsLocalRing.closedPoint k)

private lemma toUnit_unit' : toUnit (𝟙_ (Over (Spec (.of k)))) = 𝟙 _ := Subsingleton.elim _ _

private lemma orb_apply_ptOf (t : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) : (orb G X z).left (ptOf t) = ptOf (t • z) := by
  have h : t ≫ orb G X z = t • z := by
    rw [comp_orb, toUnit_unit', Category.id_comp]
  rw [← h]
  rfl

private lemma ptOf_smul (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    ptOf (g • z) = (trans G X g).left (ptOf z) := by
  have h : z ≫ trans G X g = g • z := by
    rw [comp_trans, toUnit_unit', Category.id_comp]
  rw [← h]
  rfl

private lemma trans_orb_apply (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (p : G.left) :
    (trans G X g).left ((orb G X x).left p) =
      (orb G X x).left (((toUnit G ≫ g) * 𝟙 G).left p) :=
  congrArg (fun f => f.left p) (orb_comp_trans x g)

private lemma trans_mapsTo (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Set.MapsTo (trans G X g).left (Set.range (orb G X x).left) (Set.range (orb G X x).left) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, (trans_orb_apply g x p).symm⟩

/-- The `k`-point of a scheme over `k` associated to a closed point. -/
private noncomputable def kpt [IsAlgClosed k] {Y : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] (w : Y.left) (hw : IsClosed ({w} : Set Y.left)) :
    𝟙_ (Over (Spec (.of k))) ⟶ Y :=
  Over.homMk (pointOfClosedPoint Y.hom w hw) (pointOfClosedPoint_comp Y.hom w hw)

private lemma ptOf_kpt [IsAlgClosed k] {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    (w : Y.left) (hw : IsClosed ({w} : Set Y.left)) : ptOf (kpt w hw) = w :=
  pointOfClosedPoint_apply Y.hom w hw _

/-- The closed points of `G` over a point of `X` under the orbit map of a `k`-point correspond to a
coset of the stabilizer, hence form a finite set when the stabilizer is finite. -/
private lemma finite_closed_fibre [IsAlgClosed k] [LocallyOfFiniteType G.hom]
    [LocallyOfFiniteType X.hom]
    (hfin : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      (pointStabilizer G X y : Set (𝟙_ (Over (Spec (.of k))) ⟶ G)).Finite)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) (v : X.left) :
    {w : G.left | IsClosed ({w} : Set G.left) ∧ (orb G X z).left w = v}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty
      {w : G.left | IsClosed ({w} : Set G.left) ∧ (orb G X z).left w = v} with h | ⟨w0, hw0c, hw0⟩
  · rw [h]
    exact Set.finite_empty
  let kp : G.left → (𝟙_ (Over (Spec (.of k))) ⟶ G) := fun w =>
    if hw : IsClosed ({w} : Set G.left) then kpt w hw else 1
  have hkp : ∀ w (hw : IsClosed ({w} : Set G.left)), kp w = kpt w hw := fun w hw => dif_pos hw
  refine Set.Finite.of_injOn (f := fun w => (kp w0)⁻¹ * kp w)
    (t := (pointStabilizer G X z : Set (𝟙_ (Over (Spec (.of k))) ⟶ G))) ?_ ?_ (hfin z)
  · rintro w ⟨hwc, hw⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    rw [hkp w hwc, hkp w0 hw0c]
    refine Over.OverMorphism.ext ?_
    refine ext_of_apply_closedPoint_eq X.hom (Over.w _) (Over.w _) ?_
    change ptOf _ = ptOf _
    rw [← orb_apply_ptOf, ← orb_apply_ptOf, ptOf_kpt, ptOf_kpt, hw, hw0]
  · intro w hw w' hw' h
    have h1 := mul_left_cancel h
    rw [hkp w hw.1, hkp w' hw'.1] at h1
    have h2 := congrArg ptOf h1
    rwa [ptOf_kpt, ptOf_kpt] at h2

end Points

/-- **Finite stabilizers give closed orbits** (Borel, I.1.8). Let a group scheme `G` of finite
type over an algebraically closed field `k` act on a `k`-scheme `X` locally of finite type such
that every closed point of `X` has finite stabilizer. Then the orbit of every closed point `x`,
the image of the orbit map `G → X`, `t ↦ t · x`, is closed in `X`. -/
@[mmp "lem_tzn1_qt_orbits_closed"]
public theorem isClosed_range_orbitMap_of_finite_pointStabilizer {k : Type u} [Field k]
    [IsAlgClosed k] (G X : Over (Spec (.of k))) [GrpObj G] [ModObj G X]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [LocallyOfFiniteType X.hom]
    (hfin : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      (pointStabilizer G X y : Set (𝟙_ (Over (Spec (.of k))) ⟶ G)).Finite)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    IsClosed (Set.range (lift (𝟙 G) (toUnit G ≫ x) ≫ ModObj.smul (M := G) (X := X)).left) := by
  have hF : ∀ z, (orb G X z).left ≫ X.hom = G.hom := fun z => Over.w (orb G X z)
  have hstab : ∀ x z, ptOf z ∈ closure (Set.range (orb G X x).left) → ∀ w : G.left,
      IsClosed ({w} : Set G.left) →
        (orb G X z).left w ∈ closure (Set.range (orb G X x).left) := by
    intro x z hz w hw
    have e := orb_apply_ptOf (kpt w hw) z
    rw [ptOf_kpt, ptOf_smul] at e
    rw [e]
    have := image_closure_subset_closure_image (trans G X (kpt w hw)).left.continuous
      ⟨_, hz, rfl⟩
    exact closure_mono (trans_mapsTo (kpt w hw) x).image_subset this
  have hback : ∀ x z, ∀ w : G.left, IsClosed ({w} : Set G.left) →
      (orb G X z).left w ∈ Set.range (orb G X x).left → ptOf z ∈ Set.range (orb G X x).left := by
    intro x z w hw hmem
    have e := orb_apply_ptOf (kpt w hw) z
    rw [ptOf_kpt, ptOf_smul] at e
    have e2 : (trans G X (kpt w hw)⁻¹).left ((trans G X (kpt w hw)).left (ptOf z)) = ptOf z := by
      rw [← ptOf_smul, ← ptOf_smul, inv_smul_smul]
    rw [e] at hmem
    have := trans_mapsTo (kpt w hw)⁻¹ x hmem
    rwa [e2] at this
  exact isClosed_range_of_orbit_data G.hom X.hom ptOf (fun z => (orb G X z).left) hF
    (fun z v _ => finite_closed_fibre hfin z v) (fun v hv => ⟨kpt v hv, ptOf_kpt v hv⟩)
    hstab hback x

end MMP
