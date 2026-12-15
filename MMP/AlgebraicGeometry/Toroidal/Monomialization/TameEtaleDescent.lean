module
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.TameIdeal
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux

/-!
# Tameness descends along étale base changes

Let `(B₀, D₀)` be an SNC base over a field `k`, `(W₀, D_{W₀}, f₀)` a `B₀`-scheme and
`π₀ : B₀' ⟶ B₀` an étale morphism with `B₀'` connected, and let `(W₀', D_{W₀'}, f₀')`, with
projection `p₀ : W₀' ⟶ W₀`, be the étale base change of `(W₀, D_{W₀}, f₀)` along `π₀`
(`IsEtaleBaseChange`). If, for an ideal sheaf `𝒦₀ ⊆ 𝒪_{W₀}` and a point `w₀' ∈ W₀'`, the extension
`𝒦₀ 𝒪_{W₀'}` is tame at `w₀'` (`IsTameAt`), then `𝒦₀` is tame at `p₀(w₀')`.

Tame data `(e, Z')` at `w₀'` gives tame data `(e ≫ p₀, Z)` at `p₀(w₀')`, where `e ≫ p₀` is étale
since `p₀` is a base change of `π₀`, and `Z` is the closure of `π₀(Z')`. As `B₀'` is connected and
étale over the smooth variety `B₀`, it is irreducible, and a point of the proper closed subset
`Z' ⊊ B₀'` is not generic, so it does not map to the generic point of `B₀`; hence `Z ≠ B₀`.

## Main results

* `IsEtaleBaseChange.isTameAt_of_isTameAt_comap`: if `𝒦₀.comap p₀` is tame at `w₀'`, then `𝒦₀` is
  tame at `p₀(w₀')`.

## Implementation notes

* The extension `𝒦₀ 𝒪_{W₀'}` is the pullback ideal sheaf `𝒦₀.comap p₀`, the convention of
  `IsTameAt`.
* Log smoothness of `(W₀, D_{W₀}, f₀)` and affineness of `B₀'`, part of the setting of an étale
  base change in [ATW20], are not needed and are omitted; connectedness of `B₀'` is kept, since
  without it the image of a proper closed subset of `B₀'` may be dense in `B₀`.
* The tame data are shrunk to the open subscheme of the domain of `e` lying over an affine open
  `V'` of `B₀'` containing the image of `w₀'`, so that `Z` is the closure of `π₀(Z' ∩ V')`; this
  is needed since `B₀'` need not be quasi-compact, and the image of a proper closed subset of `B₀'`
  may then be dense in `B₀`.
* Ideal sheaves are quasi-coherent and the schemes involved are locally noetherian, so the
  coherence of `𝒦₀` assumed in [ATW20] is automatic.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace EtaleDescentAux

/-- A morphism that is smooth at every point is smooth. -/
private theorem smooth_of_isSmoothScheme {X S : Scheme.{u}} {f : X ⟶ S}
    (h : Mori.IsSmoothScheme f) : Smooth f := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (fun U : {U : X.Opens // Smooth (U.ι ≫ f)} => U.1) ?_ fun U => U.2
  rw [← h, Mori.smoothLocus, sSup_eq_iSup']
  rfl

/-- A connected scheme étale over a scheme smooth over a field is irreducible. -/
private theorem irreducibleSpace_of_etale {k : Type u} [Field k] {B B' : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (hsm : Mori.IsSmoothScheme sB) (π : B' ⟶ B) [Etale π]
    [ConnectedSpace B'] : IrreducibleSpace B' := by
  haveI : Smooth sB := smooth_of_isSmoothScheme hsm
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed k
  haveI : IsNormal B := isNormal_of_smooth sB
  haveI : IsNormal B' := isNormal_of_etale π
  haveI : IsLocallyNoetherian B' := LocallyOfFiniteType.isLocallyNoetherian (π ≫ sB)
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := B')
  obtain ⟨x₀⟩ := ‹ConnectedSpace B'›.toNonempty
  set c : _root_.ConnectedComponents B' := _root_.ConnectedComponents.mk x₀ with hc
  have hall : (U c : Set B') = Set.univ := by
    rw [hU]
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  haveI := (hUi c).1
  have h1 : IsIrreducible (Set.univ : Set (U c)) :=
    (AlgebraicGeometry.irreducibleSpace_of_isIntegral (X := (U c).toScheme)).isIrreducible_univ
  have h2 : IsIrreducible (Set.range (Subtype.val : U c → B')) := by
    rw [← Set.image_univ]
    exact h1.image _ continuous_subtype_val.continuousOn
  rw [Subtype.range_coe, hall] at h2
  exact (irreducibleSpace_def B').mpr h2

/-- Under an étale morphism between irreducible schemes, a point lying over the generic point
is the generic point. -/
private theorem closure_eq_univ_of_etale {X Y : Scheme.{u}} (π : X ⟶ Y) [Etale π]
    [IrreducibleSpace X] [IrreducibleSpace Y] {s : X}
    (hs : closure ({π.base s} : Set Y) = Set.univ) : closure ({s} : Set X) = Set.univ := by
  haveI : Flat π := inferInstance
  haveI : LocallyOfFinitePresentation π := inferInstance
  haveI : UniversallyOpen π := UniversallyOpen.of_flat π
  have hopen : IsOpenMap π.base := π.isOpenMap
  set η := genericPoint X with hηdef
  have hη : closure ({η} : Set X) = Set.univ := (genericPoint_spec X).def
  have hdense : Dense (Set.range π.base) := hopen.isOpen_range.dense ⟨π.base η, η, rfl⟩
  have hπη : closure ({π.base η} : Set Y) = Set.univ := by
    have hsub : Set.range π.base ⊆ closure {π.base η} := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ closure ({η} : Set X) := by rw [hη]; trivial
      have := image_closure_subset_closure_image π.continuous (s := ({η} : Set X)) ⟨x, hx, rfl⟩
      rwa [Set.image_singleton] at this
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_eq]
    exact closure_minimal hsub isClosed_closure
  have heq : π.base s = π.base η := by
    have : Inseparable (π.base s) (π.base η) := by
      rw [inseparable_iff_closure_eq, hs, hπη]
    exact this.eq
  haveI := (π.isDiscrete_preimage_singleton (π.base η)).to_subtype
  have hspec : η ⤳ s := by rw [specializes_iff_mem_closure, hη]; trivial
  let a : (π.base ⁻¹' {π.base η}) := ⟨η, rfl⟩
  let b : (π.base ⁻¹' {π.base η}) := ⟨s, heq⟩
  have hab : a ⤳ b := (Topology.IsInducing.subtypeVal.specializes_iff (x := a) (y := b)).mp hspec
  have hηs : η = s := congrArg Subtype.val hab.eq
  rw [← hηs]
  exact hη

open TopologicalSpace in
/-- The image under an étale morphism of a proper closed subset of a noetherian open of an
irreducible scheme is not dense in an irreducible target. -/
private theorem closure_image_ne_univ {X Y : Scheme.{u}} (π : X ⟶ Y) [Etale π]
    [IrreducibleSpace X] [IrreducibleSpace Y] (V : Set X) (hV : IsOpen V) [NoetherianSpace V]
    {Z : Set X} (hZ : IsClosed Z) (hZne : Z ≠ Set.univ) :
    closure (π.base '' (Z ∩ V)) ≠ Set.univ := by
  intro hcl
  haveI : QuasiSober V := hV.isOpenEmbedding_subtypeVal.quasiSober
  have hZV : IsClosed ((Subtype.val : V → X) ⁻¹' Z) := hZ.preimage continuous_subtype_val
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := V) hZV
  have hgen : ∀ t ∈ S, ∃ ξ : V, closure {ξ} = t := fun t ht => by
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober (hSirr t ht) (hScl t ht)
    exact ⟨ξ, hξ.def⟩
  classical
  set F : Finset (Set Y) :=
    hSfin.toFinset.image (fun t => closure (π.base '' (Subtype.val '' t))) with hF
  have hFcl : ∀ z ∈ (F : Set (Set Y)), IsClosed z := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    exact isClosed_closure
  have hcover : (Set.univ : Set Y) ⊆ ⋃₀ (F : Set (Set Y)) := by
    rw [← hcl]
    refine closure_minimal ?_ (Set.Finite.isClosed_sUnion F.finite_toSet hFcl)
    rintro _ ⟨x, ⟨hxZ, hxV⟩, rfl⟩
    have hx : (⟨x, hxV⟩ : V) ∈ ⋃₀ S := by rw [← hSeq]; exact hxZ
    obtain ⟨t, htS, hxt⟩ := hx
    refine ⟨closure (π.base '' (Subtype.val '' t)), ?_, subset_closure ⟨x, ⟨_, hxt, rfl⟩, rfl⟩⟩
    exact_mod_cast Finset.mem_image.mpr ⟨t, hSfin.mem_toFinset.mpr htS, rfl⟩
  obtain ⟨z, hzF, hz⟩ := (isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ Y)) F (fun z hz => hFcl z hz) hcover
  obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hzF
  have htS' : t ∈ S := hSfin.mem_toFinset.mp htS
  obtain ⟨ξ, hξ⟩ := hgen t htS'
  have hcl1 : closure ({π.base ξ.1} : Set Y) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    refine hz.trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [← hξ] at ha
    have hm : Set.MapsTo (fun a : V => π.base a.1) {ξ} {π.base ξ.1} := by
      intro b hb
      rw [Set.mem_singleton_iff.mp hb]
      exact Set.mem_singleton _
    have hc : Continuous (fun a : V => π.base a.1) :=
      Continuous.comp (g := π.base) π.continuous continuous_subtype_val
    exact map_mem_closure (f := fun a : V => π.base a.1) hc ha hm
  have hcl2 := closure_eq_univ_of_etale π hcl1
  have hξZ : ξ.1 ∈ Z := by
    change ξ ∈ (Subtype.val : V → X) ⁻¹' Z
    rw [hSeq]
    exact ⟨t, htS', hξ ▸ subset_closure rfl⟩
  refine hZne (Set.eq_univ_of_univ_subset ?_)
  rw [← hcl2]
  exact closure_minimal (Set.singleton_subset_iff.mpr hξZ) hZ

/-- An affine open of a locally noetherian scheme is a noetherian space. -/
private theorem noetherianSpace_of_isAffineOpen {X : Scheme.{u}} [IsLocallyNoetherian X]
    (V : X.Opens) (hV : IsAffineOpen V) : TopologicalSpace.NoetherianSpace (V : Set X) := by
  haveI : CompactSpace V := isCompact_iff_compactSpace.mp hV.isCompact
  haveI : IsLocallyNoetherian V.toScheme := inferInstance
  haveI : IsNoetherian V.toScheme := {}
  exact (inferInstance : TopologicalSpace.NoetherianSpace V.toScheme)

end EtaleDescentAux

/-- **Étale descent of tameness.** Let `(B₀, D₀)` be an SNC base, `π₀ : B₀' ⟶ B₀` étale with
`B₀'` connected, and `(W₀', D_{W₀'}, f₀')` with `p₀ : W₀' ⟶ W₀` the étale base change of
`(W₀, D_{W₀}, f₀)` along `π₀`. If `𝒦₀ 𝒪_{W₀'}` is tame at `w₀'`, then `𝒦₀` is tame at
`p₀(w₀')`. -/
@[mmp "lem_tzn1_or_algebraization_general_etale_descent"]
public theorem IsEtaleBaseChange.isTameAt_of_isTameAt_comap {k : Type u} [Field k]
    {B₀ W₀ B₀' W₀' : Scheme.{u}} {sB₀ : B₀ ⟶ Spec (.of k)} {D₀ : Mori.Divisor B₀}
    {f₀ : W₀ ⟶ B₀} {DW₀ : W₀.IdealSheafData} {π₀ : B₀' ⟶ B₀} [Etale π₀] [ConnectedSpace B₀']
    {p₀ : W₀' ⟶ W₀} {f₀' : W₀' ⟶ B₀'} {DW₀' : W₀'.IdealSheafData}
    (h : IsEtaleBaseChange f₀ DW₀ π₀ p₀ f₀' DW₀') (hB₀ : IsSNCBase sB₀ D₀)
    {K₀ : W₀.IdealSheafData} {w₀' : W₀'} (hK : IsTameAt f₀' DW₀' (K₀.comap p₀) w₀') :
    IsTameAt f₀ DW₀ K₀ (p₀.base w₀') := by
  obtain ⟨O₁, e, he, ⟨o, ho⟩, Z', hZ'c, hZ'ne, n, g, hgen, hzero⟩ := hK
  haveI := he
  haveI hp : Etale p₀ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)
    h.isPullback.flip inferInstance
  haveI : Smooth sB₀ := EtaleDescentAux.smooth_of_isSmoothScheme hB₀.isSmoothScheme
  haveI : IrreducibleSpace B₀' :=
    EtaleDescentAux.irreducibleSpace_of_etale sB₀ hB₀.isSmoothScheme π₀
  haveI : IrreducibleSpace B₀ :=
    haveI := hB₀.isVariety.toIsIntegral
    inferInstance
  haveI : IsLocallyNoetherian B₀' := LocallyOfFiniteType.isLocallyNoetherian (π₀ ≫ sB₀)
  obtain ⟨V', hV'aff, hxV', -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := f₀'.base w₀') (U := ⊤) trivial
  haveI := EtaleDescentAux.noetherianSpace_of_isAffineOpen V' hV'aff
  set Uo : O₁.Opens := (e ≫ f₀') ⁻¹ᵁ V' with hUo
  have hoU : o ∈ Uo := by
    show f₀'.base (e.base o) ∈ V'
    rw [ho]
    exact hxV'
  have hZne := EtaleDescentAux.closure_image_ne_univ π₀ (V' : Set B₀') V'.isOpen hZ'c hZ'ne
  refine ⟨Uo.toScheme, Uo.ι ≫ e ≫ p₀, inferInstance, ⟨⟨o, hoU⟩, ?_⟩,
    closure (π₀.base '' (Z' ∩ V')), isClosed_closure, hZne, n,
    fun i => ConcreteCategory.hom Uo.ι.appTop (g i), ?_, ?_⟩
  · show p₀.base (e.base o) = p₀.base w₀'
    rw [ho]
  · rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hgen,
      Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image', ← Set.range_comp]
    rfl
  · intro i x hx
    have hx1 : Uo.ι.base x ∈ ((O₁.basicOpen (g i) : Set O₁))ᶜ := by
      intro hmem
      apply hx
      have : x ∈ Uo.toScheme.basicOpen (ConcreteCategory.hom Uo.ι.appTop (g i)) := by
        rw [← Scheme.preimage_basicOpen_top]
        exact hmem
      exact this
    rcases hzero i hx1 with h1 | h2
    · left
      have h1' : e.base (Uo.ι.base x) ∈ (DW₀.comap p₀).radical.support := h.boundary_eq ▸ h1
      rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap] at h1'
      exact h1'
    · right
      have hxV : f₀'.base (e.base (Uo.ι.base x)) ∈ V' := x.2
      have hw : f₀.base (p₀.base (e.base (Uo.ι.base x))) =
          π₀.base (f₀'.base (e.base (Uo.ι.base x))) :=
        congrArg (fun φ => φ.base (e.base (Uo.ι.base x))) h.isPullback.w
      show f₀.base (p₀.base (e.base (Uo.ι.base x))) ∈
        closure (π₀.base '' (Z' ∩ (V' : Set B₀')))
      rw [hw]
      exact subset_closure ⟨_, ⟨h2, hxV⟩, rfl⟩

end MMP
