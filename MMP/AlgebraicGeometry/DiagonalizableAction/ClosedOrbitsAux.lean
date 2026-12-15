module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas
public import MMP.Topology.KrullDimensionProperClosed

/-!
Helpers of card `lem_tzn1_qt_orbits_closed`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_orbits_closed` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_orbits_closed

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Hom.group
open TopologicalSpace
open TopologicalSpace
open TopologicalSpace


attribute [local instance] Hom.group



section Dimension


variable {k : Type u} [Field k]

/-- An irreducible scheme locally of finite type over a field has finite topological Krull
dimension. -/
lemma exists_topologicalKrullDim_eq_natCast_of_irreducible {W : Scheme.{u}}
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

lemma topologicalKrullDim_nonneg_of_nonempty {T : Type*} [TopologicalSpace T]
    [Nonempty T] : 0 ≤ topologicalKrullDim T := by
  obtain ⟨p⟩ := ‹Nonempty T›
  haveI : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨closure {p}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- The closure of the image of an irreducible scheme has at most the dimension of the scheme. -/
lemma topologicalKrullDim_closure_range_le_of_irreducible {W V : Scheme.{u}}
    (pW : W ⟶ Spec (.of k)) (pV : V ⟶ Spec (.of k)) [LocallyOfFiniteType pW]
    [LocallyOfFiniteType pV] [IrreducibleSpace W] (h : W ⟶ V) (hh : h ≫ pV = pW) :
    topologicalKrullDim (closure (Set.range h)) ≤ topologicalKrullDim W := by
  have key := MMP.Flips.topologicalKrullDim_eq_fiber_add_closure_range h k pW pV hh
  haveI : Nonempty (h.fiber (h (genericPoint W))) := ⟨h.asFiber _⟩
  rw [key]
  exact le_add_of_nonneg_left topologicalKrullDim_nonneg_of_nonempty

/-- The closure of the image of a morphism, as a space, has the dimension of the vanishing-ideal
subscheme on that closure. -/
lemma topologicalKrullDim_subscheme_closure_range' {W V : Scheme.{u}} (h : W ⟶ V) :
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
lemma topologicalKrullDimAt_fiber_le_zero {W V : Scheme.{u}}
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
lemma topologicalKrullDim_le_closure_range_of_finite_closed_fibres {W V : Scheme.{u}}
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


/-- In a Noetherian sober space, a constructible set `C` containing a point `η` contains every
specialization of `η` lying in a suitable open neighbourhood of `η`: the specializations of `η`
outside `C` form a constructible set whose closure misses `η`. -/
theorem exists_isOpen_forall_specializes_mem_of_isConstructible {A : Type*}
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
theorem exists_isOpen_forall_specializes_exists_specializes {X S : Scheme.{u}} (f : X ⟶ S)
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
theorem exists_isOpen_closure_range_inter_subset {X Y : Scheme.{u}} (f : X ⟶ Y)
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


variable {k : Type u} [Field k]

/-- A closed irreducible subset of a scheme locally of finite type over `k` is the underlying set
of an irreducible scheme locally of finite type over `k`, closed-embedded in it. -/
lemma exists_irreducible_closed_subscheme {G : Scheme.{u}} (pG : G ⟶ Spec (.of k))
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

lemma locallyOfFiniteType_of_comp_eq' {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {h : A ⟶ C} [LocallyOfFiniteType h] (e : f ≫ g = h) : LocallyOfFiniteType f := by
  subst e
  exact locallyOfFiniteType_of_comp f g

/-- **Key step.** A point of the closure of an orbit which comes from a `k`-point lies in the
orbit. -/
theorem mem_range_of_mem_closure_range {G X : Scheme.{u}} (pG : G ⟶ Spec (.of k))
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
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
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
  have hcl : ∀ z, closure (Set.range (F z)) = ⋃ i, closure (Set.range (ιi i ≫ F z)) := by
    intro z
    have : Set.range (F z) = ⋃ i, Set.range (ιi i ≫ F z) := by
      ext p
      simp only [Set.mem_range, Set.mem_iUnion]
      constructor
      · rintro ⟨w, rfl⟩
        obtain ⟨i, w', rfl⟩ := hcover w
        exact ⟨i, w', rfl⟩
      · rintro ⟨i, w, rfl⟩
        exact ⟨ιi i w, rfl⟩
    rw [this, closure_iUnion_of_finite]
  have hall : ∀ w : G, F y w ∈ closure (Set.range (F x)) := by
    have hsub : closedPoints G ⊆ F y ⁻¹' closure (Set.range (F x)) :=
      fun w hw => hstab x y hy w hw
    have := closure_minimal hsub (isClosed_closure.preimage (F y).continuous)
    rw [closure_closedPoints] at this
    exact fun w => this (Set.mem_univ w)
  set h0 := ιi i0 ≫ F y with h0def
  have hirr : ∀ {W : Scheme.{u}} [IrreducibleSpace W] (h : W ⟶ X),
      IsIrreducible (closure (Set.range h)) := by
    intro W _ h
    have := (IrreducibleSpace.isIrreducible_univ W).image h h.continuous.continuousOn
    rw [Set.image_univ] at this
    exact this.closure
  have hgen : ∀ {W : Scheme.{u}} [IrreducibleSpace W] (h : W ⟶ X),
      closure (Set.range h) = closure {h (genericPoint W)} := by
    intro W _ h
    apply le_antisymm
    · refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨w, rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes w).map h.continuous)
    · exact closure_minimal (Set.singleton_subset_iff.mpr (subset_closure ⟨_, rfl⟩))
        isClosed_closure
  have hYsub : closure (Set.range h0) ⊆ closure (Set.range (F x)) := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨w, rfl⟩
    exact hall (ιi i0 w)
  have hYsub' := hYsub
  rw [hcl x] at hYsub'
  obtain ⟨i, hi⟩ : ∃ i, closure (Set.range h0) ⊆ closure (Set.range (ιi i ≫ F x)) := by
    obtain ⟨Z, hZ, hZsub⟩ := isIrreducible_iff_sUnion_isClosed.mp (hirr h0)
      (Finset.univ.image fun i => closure (Set.range (ιi i ≫ F x)))
      (by
        intro Z hZ
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hZ
        obtain ⟨i, rfl⟩ := hZ
        exact isClosed_closure)
      (by
        intro p hp
        have := hYsub' hp
        simp only [Set.mem_iUnion] at this
        obtain ⟨i, hi⟩ := this
        exact Set.mem_sUnion.mpr ⟨_, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩)
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hZ
    obtain ⟨i, rfl⟩ := hZ
    exact ⟨i, hZsub⟩
  have hlft0 : LocallyOfFiniteType h0 :=
    locallyOfFiniteType_of_comp_eq' h0 pX (h := ιi i0 ≫ pG) (by rw [h0def, Category.assoc, hF y])
  have hlfti : LocallyOfFiniteType (ιi i ≫ F x) :=
    locallyOfFiniteType_of_comp_eq' (ιi i ≫ F x) pX (h := ιi i ≫ pG)
      (by rw [Category.assoc, hF x])
  have hne : closure (Set.range h0) ≠ closure (Set.range (ιi i ≫ F x)) := by
    intro heq
    obtain ⟨O', hO', hξ0, hO'sub⟩ := exists_isOpen_closure_range_inter_subset h0
    obtain ⟨Oi, hOi, hξi, hOisub⟩ := exists_isOpen_closure_range_inter_subset (ιi i ≫ F x)
    have e1 : closure ({h0 (genericPoint (Gi i0))} : Set X) =
        closure {(ιi i ≫ F x) (genericPoint (Gi i))} := by
      rw [← hgen h0, ← hgen (ιi i ≫ F x)]
      exact heq
    have hab : h0 (genericPoint (Gi i0)) = (ιi i ≫ F x) (genericPoint (Gi i)) :=
      (Specializes.antisymm
        (specializes_iff_mem_closure.mpr (e1 ▸ subset_closure rfl))
        (specializes_iff_mem_closure.mpr (e1.symm ▸ subset_closure rfl))).eq
    have hξY : h0 (genericPoint (Gi i0)) ∈ closure (Set.range h0) := subset_closure ⟨_, rfl⟩
    have hξi' : h0 (genericPoint (Gi i0)) ∈ Oi := hab ▸ hξi
    have hVlc : IsLocallyClosed (closure (Set.range h0) ∩ O' ∩ Oi) :=
      (isClosed_closure.isLocallyClosed.inter hO'.isLocallyClosed).inter hOi.isLocallyClosed
    obtain ⟨v, ⟨⟨hvY, hvO'⟩, hvOi⟩, hvc⟩ :=
      nonempty_inter_closedPoints
        (show (closure (Set.range h0) ∩ O' ∩ Oi).Nonempty from ⟨_, ⟨hξY, hξ0⟩, hξi'⟩) hVlc
    obtain ⟨w, hw⟩ : v ∈ Set.range h0 := hO'sub ⟨hvY, hvO'⟩
    have hfib : (F y ⁻¹' {v}).Nonempty :=
      Set.nonempty_of_mem (show ιi i0 w ∈ F y ⁻¹' {v} from hw)
    obtain ⟨w', hw'fib, hw'c⟩ := nonempty_inter_closedPoints hfib
      ((hvc.preimage (F y).continuous).isLocallyClosed)
    refine hyO (hback x y w' hw'c ?_)
    obtain ⟨u, hu⟩ : v ∈ Set.range (ιi i ≫ F x) := hOisub ⟨heq ▸ hvY, hvOi⟩
    refine ⟨ιi i u, ?_⟩
    rw [show F y w' = v from hw'fib, ← hu]
    rfl
  have hfin_i : topologicalKrullDim (closure (Set.range (ιi i ≫ F x))) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinG i) (hdimU i x)
  have hlt := MMP.topologicalKrullDim_lt_of_subset_of_ne (hirr (ιi i ≫ F x)) isClosed_closure
    hi hne hfin_i
  have : topologicalKrullDim (Gi i0) < topologicalKrullDim (Gi i0) :=
    calc topologicalKrullDim (Gi i0) ≤ topologicalKrullDim (closure (Set.range h0)) := hdimL i0 y
      _ < topologicalKrullDim (closure (Set.range (ιi i ≫ F x))) := hlt
      _ ≤ topologicalKrullDim (Gi i) := hdimU i x
      _ ≤ topologicalKrullDim (Gi i0) := hi0 i
  exact lt_irrefl _ this

/-- **Orbit closedness from point data.** An abstract form of the closed orbit lemma: `P` is a
set of "`k`-points" of `X` with underlying points `pt`, and `F z : G ⟶ X` are the orbit maps. If
the orbit maps have finite closed fibres, the closure of an orbit is stable under the orbit maps
of its `k`-points, and a `k`-point is in an orbit as soon as one of its translates is, then orbits
are closed. -/
theorem isClosed_range_of_orbit_data {G X : Scheme.{u}} (pG : G ⟶ Spec (.of k))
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
  classical
  haveI : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace pG
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace pX
  haveI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian pG
  haveI : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace pG
  haveI : IsNoetherian G := {}
  haveI : NoetherianSpace G := inferInstance
  obtain ⟨S, hSfin, hSclosed, hSirr, hSunion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := G) (s := Set.univ) isClosed_univ
  haveI : Finite S := hSfin.to_subtype
  have hex := fun t : S =>
    exists_irreducible_closed_subscheme pG t.1 (hSclosed _ t.2) (hSirr _ t.2)
  choose Gi ιi hirr hemb hrange hlftι using hex
  haveI := hirr
  haveI := hlftι
  have hcover : ∀ w : G, ∃ i, w ∈ Set.range (ιi i) := by
    intro w
    have hw : w ∈ (Set.univ : Set G) := Set.mem_univ w
    rw [hSunion] at hw
    obtain ⟨t, htS, hwt⟩ := hw
    exact ⟨⟨t, htS⟩, by rw [hrange]; exact hwt⟩
  have claimA : ∀ z, pt z ∈ closure (Set.range (F x)) → pt z ∈ Set.range (F x) := by
    intro z hz
    rcases isEmpty_or_nonempty S with hS | hS
    · exfalso
      haveI : IsEmpty G := ⟨fun w => (hcover w).elim fun i _ => hS.elim i⟩
      rw [Set.range_eq_empty, closure_empty] at hz
      exact hz
    · exact mem_range_of_mem_closure_range pG pX pt F hF hfin hstab hback x Gi ιi hemb hcover z hz
  refine isClosed_of_closure_subset fun p hp => ?_
  set C := closure ({p} : Set X) with hCdef
  have hCirr : IsIrreducible C := isIrreducible_singleton.closure
  have hCsub : C ⊆ closure (Set.range (F x)) :=
    closure_minimal (Set.singleton_subset_iff.mpr hp) isClosed_closure
  have hJ : closure (C ∩ closedPoints X) = C :=
    JacobsonSpace.closure_inter_closedPoints isClosed_closure
  have hclosedsub : C ∩ closedPoints X ⊆ Set.range (F x) := by
    rintro s ⟨hsC, hs⟩
    obtain ⟨z, rfl⟩ := hpt s hs
    exact claimA z (hCsub hsC)
  obtain ⟨T, hTfin, hTcl, hTirr, hTunion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := G) (s := F x ⁻¹' C)
      (isClosed_closure.preimage (F x).continuous)
  have h1 : C ∩ closedPoints X ⊆ ⋃ t ∈ T, closure (F x '' t) := by
    intro s hs
    obtain ⟨w, rfl⟩ := hclosedsub hs
    have hw : w ∈ F x ⁻¹' C := hs.1
    rw [hTunion] at hw
    obtain ⟨t, htT, hwt⟩ := hw
    exact Set.mem_biUnion htT (subset_closure ⟨w, hwt, rfl⟩)
  have h2 : IsClosed (⋃ t ∈ T, closure (F x '' t)) :=
    hTfin.isClosed_biUnion fun t _ => isClosed_closure
  have h3 : C ⊆ ⋃ t ∈ T, closure (F x '' t) := by
    rw [← hJ]
    exact closure_minimal h1 h2
  obtain ⟨t, htT, hCt⟩ : ∃ t ∈ T, C ⊆ closure (F x '' t) := by
    obtain ⟨Z, hZ, hZsub⟩ := isIrreducible_iff_sUnion_isClosed.mp hCirr
      (hTfin.toFinset.image fun t => closure (F x '' t))
      (by
        intro Z hZ
        simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hZ
        obtain ⟨t, -, rfl⟩ := hZ
        exact isClosed_closure)
      (by
        intro q hq
        have := h3 hq
        simp only [Set.mem_iUnion] at this
        obtain ⟨t, htT, hqt⟩ := this
        exact Set.mem_sUnion.mpr ⟨_, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset hTfin).mpr htT)), hqt⟩)
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hZ
    obtain ⟨t, htT, rfl⟩ := hZ
    exact ⟨t, htT, hZsub⟩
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
  have htsub : t ⊆ F x ⁻¹' C := by
    rw [hTunion]
    exact Set.subset_sUnion_of_mem htT
  have hqC : F x htirr.genericPoint ∈ C := htsub hηt
  have hCq : C ⊆ closure {F x htirr.genericPoint} := by
    refine hCt.trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨w, hw, rfl⟩
    rw [← hη] at hw
    have := image_closure_subset_closure_image (F x).continuous ⟨w, hw, rfl⟩
    rwa [Set.image_singleton] at this
  have hpq : p ∈ closure ({F x htirr.genericPoint} : Set X) := hCq (subset_closure rfl)
  have hqp : F x htirr.genericPoint ∈ closure ({p} : Set X) := hqC
  refine ⟨htirr.genericPoint, ?_⟩
  exact (Specializes.antisymm (specializes_iff_mem_closure.mpr hqp)
    (specializes_iff_mem_closure.mpr hpq)).eq.symm

end Orbit

section Points

variable {k : Type u} [Field k] (G X : Over (Spec (.of k))) [GrpObj G] [ModObj G X]

/-- The orbit morphism `G ⟶ X` of a `k`-point `z`. -/
noncomputable def orb (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) : G ⟶ X :=
  lift (𝟙 G) (toUnit G ≫ z) ≫ ModObj.smul (M := G) (X := X)

/-- Translation `X ⟶ X` by a `k`-point of `G`. -/
noncomputable def trans (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) : X ⟶ X :=
  lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := G) (X := X)

variable {G X}

lemma comp_orb {Z : Over (Spec (.of k))} (t : Z ⟶ G)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    t ≫ orb G X z = t • (toUnit Z ≫ z) := by
  rw [orb, ← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit,
    Hom.smul_def]

lemma comp_trans {Z : Over (Spec (.of k))} (q : Z ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    q ≫ trans G X g = (toUnit Z ≫ g) • q := by
  rw [trans, ← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit,
    Hom.smul_def]

lemma orb_comp_trans (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    orb G X x ≫ trans G X g = ((toUnit G ≫ g) * 𝟙 G) ≫ orb G X x := by
  rw [comp_trans, comp_orb]
  have : orb G X x = (𝟙 G) • (toUnit G ≫ x) := by
    rw [orb, Hom.smul_def]
  rw [this, ← mul_smul]

/-- The underlying point of a `k`-point. -/
noncomputable def ptOf {Y : Over (Spec (.of k))} (z : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    Y.left :=
  z.left (IsLocalRing.closedPoint k)

lemma toUnit_unit' : toUnit (𝟙_ (Over (Spec (.of k)))) = 𝟙 _ := Subsingleton.elim _ _

lemma orb_apply_ptOf (t : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) : (orb G X z).left (ptOf t) = ptOf (t • z) := by
  have h : t ≫ orb G X z = t • z := by
    rw [comp_orb, toUnit_unit', Category.id_comp]
  rw [← h]
  rfl

lemma ptOf_smul (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    ptOf (g • z) = (trans G X g).left (ptOf z) := by
  have h : z ≫ trans G X g = g • z := by
    rw [comp_trans, toUnit_unit', Category.id_comp]
  rw [← h]
  rfl

lemma trans_orb_apply (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (p : G.left) :
    (trans G X g).left ((orb G X x).left p) =
      (orb G X x).left (((toUnit G ≫ g) * 𝟙 G).left p) :=
  congrArg (fun f => f.left p) (orb_comp_trans x g)

lemma trans_mapsTo (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Set.MapsTo (trans G X g).left (Set.range (orb G X x).left) (Set.range (orb G X x).left) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, (trans_orb_apply g x p).symm⟩

/-- The `k`-point of a scheme over `k` associated to a closed point. -/
noncomputable def kpt [IsAlgClosed k] {Y : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] (w : Y.left) (hw : IsClosed ({w} : Set Y.left)) :
    𝟙_ (Over (Spec (.of k))) ⟶ Y :=
  Over.homMk (pointOfClosedPoint Y.hom w hw) (pointOfClosedPoint_comp Y.hom w hw)

lemma ptOf_kpt [IsAlgClosed k] {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    (w : Y.left) (hw : IsClosed ({w} : Set Y.left)) : ptOf (kpt w hw) = w :=
  pointOfClosedPoint_apply Y.hom w hw _


end Points

end Helpers_lem_tzn1_qt_orbits_closed
