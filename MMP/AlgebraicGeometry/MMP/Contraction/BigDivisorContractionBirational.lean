module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.Morphisms.FiniteOfProperFiniteFibres
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve
public import MMP.AlgebraicGeometry.MMP.Contraction.RelativeContraction

/-!
# A contraction defined by a big divisor is birational

Let `U` be a quasi-projective complex variety, `π_Y : Y ⟶ U` a projective morphism from a normal
variety `Y`, `π_Z : Z ⟶ U` a morphism from a normal variety `Z` and `h : Y ⟶ Z` a contraction
with `π_Z ∘ h = π_Y`. If an `ℝ`-divisor `D` on `Y` which is big over `U` is `ℝ`-linearly
equivalent over `U` to the pull-back `h^*H` of an `ℝ`-Cartier divisor `H` on `Z`, then `h` is
birational.

A big divisor is ample plus effective up to `∼_{ℝ,U}`, so it is positive on every curve through
a general point contracted over `U`; `h^*H` is zero on curves contracted by `h`. Hence `h` has
finite general fibres, is finite over a dense open subset of `Z`, and is an isomorphism there
since `𝒪_Z = h_* 𝒪_Y`.

## Main results

* `Flips.IsContraction.isBirationalMorphism_of_isBigOver`: the contraction `h` is birational.

## Implementation notes

The pull-back `h^*H` is an `ℝ`-divisor `G` on `Y` with `Flips.IsRCartierPullback h H G`, which
also records that `H` is `ℝ`-Cartier. Projectivity of `π_Y` is part of `Mori.RDivisor.IsBigOver`,
so it is not a separate hypothesis. The base `U` is not assumed to be normal. The structure
morphism of `Z` is that of the contraction `h`; that `π_Z` commutes with the structure morphisms
follows from `h ≫ π_Z = π_Y`, as `h` is surjective with `𝒪_Z = h_* 𝒪_Y`, and is not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

section Internal

open TopologicalSpace

/-- A point closed in an open subscheme `W` of a Jacobson scheme is closed in the scheme. -/
private theorem isClosed_singleton_of_mem_closedPoints_opens {Z : Scheme.{0}} [JacobsonSpace Z]
    (W : Z.Opens) (y : W.toScheme) (hy : y ∈ closedPoints W.toScheme) :
    IsClosed ({W.ι y} : Set Z) := by
  have h1 : IsClosed ({y} : Set W.toScheme) := mem_closedPoints_iff.mp hy
  have h2 : IsLocallyClosed ({W.ι y} : Set Z) := by
    rw [← Set.image_singleton]
    exact h1.isLocallyClosed.image W.ι.isOpenEmbedding.isInducing
      (by rw [Scheme.Opens.range_ι]; exact W.isOpen.isLocallyClosed)
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Z := ({W.ι y} : Set Z)) ⟨W.ι y, rfl⟩ h2
  rw [Set.mem_singleton_iff.mp hz] at hzc
  exact mem_closedPoints_iff.mp hzc

/-- A proper morphism with finite fibres over the closed points of an affine open `W`, and
`𝒪_Z(W) ≅ 𝒪_Y(h⁻¹ W)`, is an isomorphism over `W`. -/
private theorem isIso_morphismRestrict_of_finite {Y Z : Scheme.{0}} (h : Y ⟶ Z) [IsProper h]
    (hiso : ∀ W : Z.Opens, IsIso (h.app W)) (W : Z.Opens) (hW : IsAffineOpen W)
    (hfin : ∀ z ∈ W, IsClosed ({z} : Set Z) → (h ⁻¹' {z}).Finite) [JacobsonSpace Z] :
    IsIso (h ∣_ W) := by
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp hW.isCompact
  haveI : IsProper (h ∣_ W) := inferInstance
  haveI : IsFinite (h ∣_ W) := MMP.isFinite_of_isProper_of_finite_preimage_closedPoints (h ∣_ W)
    (fun y hy => by
      have hc : ∀ x, ((h ∣_ W) x).1 = h ((h ⁻¹ᵁ W).ι x) := fun x => by
        have := congrArg (fun g => g x) (congrArg (fun g : (h ⁻¹ᵁ W).toScheme ⟶ Z => (g : _ → _))
          (morphismRestrict_ι h W))
        exact this
      have e : ((h ∣_ W) ⁻¹' {y}) = (h ⁻¹ᵁ W).ι ⁻¹' (h ⁻¹' {y.1}) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [← hc x]
        exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
      rw [e]
      exact Set.Finite.preimage ((h ⁻¹ᵁ W).ι.isEmbedding.injective.injOn)
        (hfin y.1 y.2 (isClosed_singleton_of_mem_closedPoints_opens W y hy)))
  haveI : IsAffine W.toScheme := hW
  haveI : IsAffineHom (h ∣_ W) := inferInstance
  have hq : IsAffine ((h ⁻¹ᵁ W).toScheme) := isAffine_of_isAffineHom (h ∣_ W)
  have hApp : IsIso (h ∣_ W).appTop := by
    rw [morphismRestrict_appTop]
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ (hiso _) ?_
    exact Functor.map_isIso _ _
  have key : (MorphismProperty.isomorphisms Scheme) (h ∣_ W) :=
    (@HasAffineProperty.iff_of_isAffine _ _
      instHasAffinePropertyIsomorphismsSchemeAndIsAffineIsIsoCommRingCatAppTop _ _ (h ∣_ W)
      _).mpr ⟨hq, hApp⟩
  exact key

/-- A surjective proper morphism of irreducible schemes with `𝒪_Z ≅ h_* 𝒪_Y`, finite over the
closed points of a nonempty open `V`, is birational. -/
private theorem isBirationalMorphism_of_finite_fibres {Y Z : Scheme.{0}} [IrreducibleSpace Y]
    [IrreducibleSpace Z] [JacobsonSpace Z] (h : Y ⟶ Z) [IsProper h] [Surjective h]
    (hiso : ∀ W : Z.Opens, IsIso (h.app W)) (V : Z.Opens) (hV : (V : Set Z).Nonempty)
    (hfin : ∀ z ∈ V, IsClosed ({z} : Set Z) → (h ⁻¹' {z}).Finite) :
    MMP.Mori.IsBirationalMorphism h := by
  have hbi : MMP.Mori.IsBiregular h V := by
    rw [MMP.Mori.isBiregular_iff_le_biregularLocus]
    intro z hz
    obtain ⟨W, hW, hzW, hWV⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := V) hz
    exact MMP.Mori.le_biregularLocus (isIso_morphismRestrict_of_finite h hiso W hW
      (fun z' hz' hc => hfin z' (hWV hz') hc)) hzW
  obtain ⟨v, hv⟩ := hV
  obtain ⟨x, hx⟩ := Surjective.surj (f := h) v
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE h (h ⁻¹ᵁ V) V
    ⟨x, by simpa [hx] using hv⟩ ⟨v, hv⟩ le_rfl ?_
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact hbi

/-- An irreducible `T₀` quasi-sober space of Krull dimension `≤ 0` has at most one point. -/
private theorem subsingleton_of_topologicalKrullDim_le_zero (X : Type*) [TopologicalSpace X]
    [QuasiSober X] [T0Space X] [IrreducibleSpace X] (h : topologicalKrullDim X ≤ 0) :
    Subsingleton X := by
  rw [topologicalKrullDim, Order.krullDim_nonpos_iff_forall_isMax] at h
  have hη := genericPoint_spec X
  refine ⟨fun a b => ?_⟩
  have key : ∀ x : X, x = genericPoint X := fun x => by
    let A : IrreducibleCloseds X :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let B : IrreducibleCloseds X :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
    have hAB : A ≤ B := fun y _ => Set.mem_univ y
    have := h A hAB
    have hB : (B : Set X) ⊆ A := this
    have : closure {x} = Set.univ := Set.eq_univ_of_univ_subset hB
    have h2 : closure {genericPoint X} = Set.univ := hη.def
    exact ((inseparable_iff_closure_eq.mpr (this.trans h2.symm)).eq)
  rw [key a, key b]

/-- A Noetherian sober `T₀` space all of whose irreducible components have dimension `≤ 0` is
finite. -/
private theorem finite_of_forall_dim_le_zero (F : Type*) [TopologicalSpace F] [NoetherianSpace F]
    [QuasiSober F] [T0Space F]
    (hd : ∀ T ∈ irreducibleComponents F, topologicalKrullDim T ≤ 0) : Finite F := by
  have hsing : ∀ T ∈ irreducibleComponents F, T.Finite := by
    intro T hT
    have hTc : IsClosed T := isClosed_of_mem_irreducibleComponents T hT
    haveI : IrreducibleSpace T := Subtype.irreducibleSpace hT.1
    haveI : QuasiSober T := hTc.isClosedEmbedding_subtypeVal.quasiSober
    haveI := subsingleton_of_topologicalKrullDim_le_zero T (hd T hT)
    exact (Set.subsingleton_coe T |>.mp this).finite
  have hfin := (NoetherianSpace.finite_irreducibleComponents (α := F)).sUnion hsing
  rw [sUnion_irreducibleComponents] at hfin
  exact Set.finite_univ_iff.mp hfin

/-- The fibre of a proper morphism `f` of `ℂ`-schemes over a closed point is proper over `ℂ`. -/
private theorem isProper_fiberι_comp {X Z : Scheme.{0}}
    (sZ : Z ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sZ] (f : X ⟶ Z) [IsProper f] (z : Z)
    (hz : IsClosed ({z} : Set Z)) : IsProper (f.fiberι z ≫ f ≫ sZ) := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace sZ
  have : LocallyOfFiniteType (Z.fromSpecResidueField z) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hz
  have : IsFinite (Z.fromSpecResidueField z ≫ sZ) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : IsProper (f.fiberToSpecResidueField z) :=
    inferInstanceAs (IsProper (Limits.pullback.snd f (Z.fromSpecResidueField z)))
  rw [Scheme.Hom.fiber_fac_assoc]
  infer_instance

/-- An injective morphism `ι : W ⟶ Y` to a separated `ℂ`-scheme of finite type maps a proper
curve of `W` onto a proper curve of `Y`. -/
private theorem isProperCurve_of_injective {W Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of ℂ)) [IsSeparated sY] [LocallyOfFiniteType sY] (ι : W ⟶ Y)
    (hι : Function.Injective ι) (C : MMP.Mori.ProperCurve (ι ≫ sY)) :
    MMP.Mori.IsProperCurve sY (ι C.point) := by
  have hφsY : (C.ι ≫ ι) ≫ sY = C.ι ≫ ι ≫ sY := Category.assoc _ _ _
  have : AlgebraicGeometry.IsCurve ℂ ((C.ι ≫ ι) ≫ sY) := hφsY ▸ C.isCurve
  have : IsProper ((C.ι ≫ ι) ≫ sY) := by rw [hφsY]; infer_instance
  have hnc : ¬ ∃ z, Set.range (C.ι ≫ ι) = {z} := by
    rintro ⟨z, hz⟩
    have : Subsingleton C.scheme := ⟨fun a b => C.ι.isEmbedding.injective (hι (by
      have ha : (C.ι ≫ ι) a ∈ ({z} : Set Y) := hz ▸ ⟨a, rfl⟩
      have hb : (C.ι ≫ ι) b ∈ ({z} : Set Y) := hz ▸ ⟨b, rfl⟩
      exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm))⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology C.scheme
    rw [C.dim_eq] at h0
    exact absurd h0 (by decide)
  have hker := C.ker_comp ι
  constructor
  · have h1 := (MMP.Mori.isCurve_imageι_comp sY (C.ι ≫ ι) hnc).topologicalKrullDim_eq_one
    change topologicalKrullDim (C.ι ≫ ι).ker.subscheme = 1 at h1
    rwa [hker] at h1
  · have h1 : IsProper ((C.ι ≫ ι).imageι ≫ sY) := isProper_imageι_comp _ sY
    change IsProper ((C.ι ≫ ι).ker.subschemeι ≫ sY) at h1
    rwa [hker] at h1

/-- The reduced closure of a point of a scheme of finite type over `ℂ` is a variety. -/
private theorem isVariety_curveSubschemeAt {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] (x : X) :
    AlgebraicGeometry.IsVariety ℂ (MMP.Mori.curveSubschemeAtι x ≫ sX) := by
  haveI : IsIntegral (MMP.Mori.curveSubschemeAt x) :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  exact (MMP.Mori.isVariety_iff ℂ _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The reduced closure of a point is homeomorphic to the closure as a subspace, so the two
have the same dimension. -/
private theorem topologicalKrullDim_curveSubschemeAt {X : Scheme} (x : X) :
    topologicalKrullDim (MMP.Mori.curveSubschemeAt x) =
      topologicalKrullDim (closure ({x} : Set X)) := by
  have hmem (t) : MMP.Mori.curveSubschemeAtι x t ∈ closure ({x} : Set X) :=
    MMP.Mori.range_curveSubschemeAtι x ▸ ⟨t, rfl⟩
  refine IsHomeomorph.topologicalKrullDim_eq (Set.codRestrict _ _ hmem) <|
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(MMP.Mori.curveSubschemeAtι x).isClosedEmbedding.isEmbedding.codRestrict _ hmem, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨t, rfl⟩ := (MMP.Mori.range_curveSubschemeAtι x).symm ▸ hy
  exact ⟨t, rfl⟩

/-- **A curve through a closed point.** If `w` is a closed point of `{t}⁻` in a scheme of finite
type over `ℂ`, and `{t}⁻` has positive dimension, then `w` lies on an irreducible curve contained
in `{t}⁻`, recorded by its generic point `c`. -/
private theorem exists_curve_through {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)}
    [LocallyOfFiniteType sW] [QuasiCompact sW] [IsSeparated sW] (t w : W)
    (hw : IsClosed ({w} : Set W)) (hwt : w ∈ closure ({t} : Set W))
    (hdim : 0 < topologicalKrullDim (closure ({t} : Set W))) :
    ∃ c : W, closure ({c} : Set W) ⊆ closure {t} ∧ w ∈ closure ({c} : Set W) ∧
      topologicalKrullDim (MMP.Mori.curveSubschemeAt c) = 1 := by
  haveI := isVariety_curveSubschemeAt (sX := sW) t
  obtain ⟨w', hw'⟩ : w ∈ Set.range (MMP.Mori.curveSubschemeAtι t) :=
    (MMP.Mori.range_curveSubschemeAtι t).symm ▸ hwt
  have hw'c : IsClosed ({w'} : Set (MMP.Mori.curveSubschemeAt t)) := by
    have : ({w'} : Set (MMP.Mori.curveSubschemeAt t)) = MMP.Mori.curveSubschemeAtι t ⁻¹' {w} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      rw [← hw']
      exact ⟨fun h => h ▸ rfl, fun h => (MMP.Mori.curveSubschemeAtι t).isClosedEmbedding.injective h⟩
    rw [this]
    exact hw.preimage (MMP.Mori.curveSubschemeAtι t).continuous
  have hdim' : 0 < topologicalKrullDim (MMP.Mori.curveSubschemeAt t) := by
    rwa [topologicalKrullDim_curveSubschemeAt]
  obtain ⟨C, i, hi, hCurve, ⟨x, hx⟩, -, -⟩ :=
    MMP.exists_isClosedImmersion_isCurve_and_isProper_of_isClosed_singleton
      (MMP.Mori.curveSubschemeAtι t ≫ sW) hdim' hw'c hw'c
  obtain ⟨hCV, hCd⟩ := (MMP.Mori.isCurve_iff ℂ _).1 hCurve
  haveI : AlgebraicGeometry.IsVariety ℂ (i ≫ MMP.Mori.curveSubschemeAtι t ≫ sW) := hCV
  haveI : IsIntegral C := (inferInstance : AlgebraicGeometry.IsVariety ℂ
    (i ≫ MMP.Mori.curveSubschemeAtι t ≫ sW)).toIsIntegral
  haveI := hi
  set j : C ⟶ W := i ≫ MMP.Mori.curveSubschemeAtι t with hj
  have hjce : Topology.IsClosedEmbedding j := j.isClosedEmbedding
  have hcl : closure ({j (genericPoint C)} : Set W) = Set.range j := by
    have h := (genericPoint_spec C).image j.continuous
    rw [Set.image_univ, hjce.isClosed_range.closure_eq] at h
    exact h.def
  refine ⟨j (genericPoint C), ?_, ?_, ?_⟩
  · rw [hcl]
    rintro _ ⟨y, rfl⟩
    exact (MMP.Mori.range_curveSubschemeAtι t) ▸ ⟨i y, rfl⟩
  · rw [hcl]
    exact ⟨x, by rw [hj]; exact (congrArg (MMP.Mori.curveSubschemeAtι t) hx).trans hw'⟩
  · rw [topologicalKrullDim_curveSubschemeAt, hcl, ← hCd]
    exact (hjce.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq).symm

/-- **A positive-dimensional fibre component through a closed point contains a contracted proper
curve through it.** Let `h : Y ⟶ Z` be a proper morphism of `ℂ`-schemes, `y` a closed point of `Y`
and `T` an irreducible component of the fibre of `h` through `y` of positive dimension. Then there
is a proper curve `C` contracted by `h` with `y ∈ C`. -/
private theorem exists_properCurve_of_component {Y Z : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sY] [IsSeparated sY]
    [LocallyOfFiniteType sZ] (h : Y ⟶ Z) (hfs : h ≫ sZ = sY) [IsProper h]
    {y : Y} (hy : IsClosed ({y} : Set Y)) {T : Set (h.fiber (h y))}
    (hT : T ∈ irreducibleComponents (h.fiber (h y))) (haT : h.asFiber y ∈ T)
    (hdim : 0 < topologicalKrullDim T) :
    ∃ C : MMP.Mori.ProperCurve sY, C.IsContractedBy h ∧ y ∈ closure ({C.point} : Set Y) := by
  have hz : IsClosed ({h y} : Set Z) := by
    have := h.isClosedMap _ hy
    rwa [Set.image_singleton] at this
  set ι := h.fiberι (h y) with hι
  have hsF : IsProper (ι ≫ sY) := by
    have h' := isProper_fiberι_comp sZ h (h y) hz
    rwa [hfs] at h'
  haveI := hsF
  haveI : LocallyOfFiniteType (ι ≫ sY) := hsF.toLocallyOfFiniteType
  haveI : QuasiCompact (ι ≫ sY) := inferInstance
  haveI : IsSeparated (ι ≫ sY) := hsF.toIsSeparated
  have hιemb : Topology.IsEmbedding ι := by
    have : (ι : _ → _) = Subtype.val ∘ h.fiberHomeo (h y) :=
      funext fun x => (h.fiberHomeo_apply (h y) x).symm
    rw [this]
    exact Topology.IsEmbedding.subtypeVal.comp (h.fiberHomeo (h y)).isEmbedding
  have hιce : Topology.IsClosedEmbedding ι :=
    ⟨hιemb, by rw [Scheme.Hom.range_fiberι]; exact hz.preimage h.continuous⟩
  have hια : ι (h.asFiber y) = y := h.fiberι_asFiber y
  have ha : IsClosed ({h.asFiber y} : Set (h.fiber (h y))) := by
    have : ({h.asFiber y} : Set (h.fiber (h y))) = ι ⁻¹' {y} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun hx => hx ▸ hια, fun hx => hιemb.injective (hx.trans hια.symm)⟩
    rw [this]
    exact hy.preimage ι.continuous
  have hTc : IsClosed T := isClosed_of_mem_irreducibleComponents T hT
  set t := hT.1.genericPoint with ht
  have hcl : closure ({t} : Set (h.fiber (h y))) = T := by
    rw [(hT.1.isGenericPoint_genericPoint_closure).def, hTc.closure_eq]
  obtain ⟨c, -, hc2, hc3⟩ := exists_curve_through (sW := ι ≫ sY) t (h.asFiber y) ha
    (hcl ▸ haT) (by rw [hcl]; exact hdim)
  have hcpc : MMP.Mori.IsProperCurve (ι ≫ sY) c := MMP.Mori.isProperCurve_of_isProper _ hc3
  have hcpy : MMP.Mori.IsProperCurve sY (ι c) :=
    isProperCurve_of_injective sY ι hιemb.injective ⟨c, hcpc⟩
  have hcl' : closure ({ι c} : Set Y) = ι '' closure {c} := by
    rw [← Set.image_singleton, hιce.closure_image_eq]
  refine ⟨⟨ι c, hcpy⟩, fun x hx => ?_, ?_⟩
  · change x ∈ closure ({ι c} : Set Y) at hx
    rw [hcl'] at hx
    obtain ⟨u, -, rfl⟩ := hx
    exact (h.apply_fiberι (h y) u).trans (h.apply_fiberι (h y) c).symm
  · change y ∈ closure ({ι c} : Set Y)
    rw [hcl']
    exact ⟨_, hc2, hια⟩

private theorem exists_nat_eq_of_ne_top_of_ne_bot (x : WithBot ℕ∞) (h1 : x ≠ ⊤) (h2 : x ≠ ⊥) :
    ∃ m : ℕ, x = (m : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd rfl h2
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd rfl h1
    | coe n => exact ⟨n, rfl⟩

private theorem le_zero_of_add_le (s : WithBot ℕ∞) (m : ℕ) (h : s + (m : WithBot ℕ∞) ≤ m) :
    s ≤ 0 := by
  induction s using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe s =>
    have h' : s + (m : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast h
    show (s : WithBot ℕ∞) ≤ ((0 : ℕ∞) : WithBot ℕ∞)
    norm_cast
    induction s using ENat.recTopCoe with
    | top => simp at h'
    | coe s =>
      have : s + m ≤ m := by exact_mod_cast h'
      exact_mod_cast (by omega : s ≤ 0)

/-- The support of a prime divisor on an integral scheme is a proper subset. -/
private theorem support_ne_univ {X : Scheme.{0}} (E : AlgebraicGeometry.PrimeDivisor X) :
    E.support ≠ Set.univ := by
  intro h
  have h1 := E.codimension_closureSingleton_genericPoint
  rw [codimension_eq_coheight] at h1
  have hmax : IsMax (TopologicalSpace.IrreducibleCloseds.closureSingleton E.genericPoint) := by
    intro b _
    rw [← SetLike.coe_subset_coe]
    intro x _
    have : x ∈ E.support := by rw [h]; trivial
    rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
  rw [Order.coheight_eq_zero.mpr hmax] at h1
  exact zero_ne_one h1

/-- Outside the support of an `ℝ`-divisor on an irreducible Jacobson scheme there is a closed
point. -/
private theorem exists_isClosed_singleton_notMem_supp {Y : Scheme.{0}} [IrreducibleSpace Y]
    [JacobsonSpace Y] (B : MMP.Mori.RDivisor Y) :
    ∃ y : Y, IsClosed ({y} : Set Y) ∧ y ∉ B.supp := by
  classical
  have hne : ((B.supp : Set Y)ᶜ).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hcon
    obtain ⟨z, hz, hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ Y)
      (B.support.image fun E => (E.support : Set Y))
      (by
        intro z hz
        obtain ⟨E, -, rfl⟩ := Finset.mem_image.mp hz
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact isClosed_closure)
      (by
        intro x _
        have hx : x ∈ (B.supp : Set Y) := by rw [hcon]; trivial
        rw [MMP.Mori.DivisorWithCoeffs.coe_supp] at hx
        obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_sUnion.mpr ⟨E.support,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨E, hE, rfl⟩), hxE⟩)
    obtain ⟨E, -, rfl⟩ := Finset.mem_image.mp hz
    exact support_ne_univ E (Set.eq_univ_of_univ_subset hsub)
  obtain ⟨y, hyO, hyc⟩ := nonempty_inter_closedPoints (Z := (B.supp : Set Y)ᶜ) hne
    B.supp.isClosed.isOpen_compl.isLocallyClosed
  exact ⟨y, mem_closedPoints_iff.mp hyc, hyO⟩

section Numerics

open MMP.Mori MMP.Flips

variable {Y Z U : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
  {sY : Y ⟶ Spec (.of ℂ)}

/-- `ℝ`-Cartier divisors form a real vector space. -/
private theorem isCartierCombination_add_smul {D N : RDivisor Y} (hD : IsCartierCombination D)
    (hN : IsCartierCombination N) (c : ℝ) : IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

/-- A presentation of an `ℝ`-Cartier divisor by Cartier divisors has an intersection number with
every proper curve. -/
private theorem isRIntersectionNumber_of_presentation' [QuasiCompact sY]
    (D : RDivisor Y) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) (hD : D = ∑ j, r j • Divisor.toRDivisor (L j))
    (C : ProperCurve sY) :
    IsRIntersectionNumber ℂ sY D r L C
      (∑ j, r j * (((L j).degreeOn ℂ sY C.ι C.dim_le (hL j) : ℤ) : ℝ)) :=
  ⟨hL, fun j => (L j).degreeOn ℂ sY C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- An `f`-ample Cartier divisor is ample over an affine neighbourhood of every point. -/
private theorem isRelativelyAmple_of_isRelativelyAmpleCartier' {X : Scheme.{0}}
    {f : Y ⟶ X} {W : Divisor Y} (hW : IsRelativelyAmpleCartier f W) :
    W.IsRelativelyAmple f hW.1 := by
  obtain ⟨hWc, hamp⟩ := hW
  have := hWc.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hamp V hV⟩

/-- A `π`-ample `ℝ`-divisor has positive intersection number with every proper curve contracted
by `π`. -/
private theorem pos_of_isRelativelyAmple' [QuasiCompact sY] {π : Y ⟶ U} {H : RDivisor Y}
    (hH : IsRelativelyAmple π H) (Γ : ProperCurve sY) (hΓ : Γ.IsContractedBy π) {m : ℕ}
    {r : Fin m → ℝ} {L : Fin m → Divisor Y} {x : ℝ}
    (hx : IsRIntersectionNumber ℂ sY H r L Γ x) : 0 < x := by
  obtain ⟨m', a, A, hm', ha, hA, hHA⟩ := hH
  have hAc : ∀ j, (A j).IsCartier := fun j => (hA j).1
  have h1 := isRIntersectionNumber_of_presentation' H a A hAc hHA Γ
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sY Γ).1 H r L a A x _ hx h1]
  obtain ⟨j₀⟩ : Nonempty (Fin m') := ⟨⟨0, hm'⟩⟩
  have hpos : ∀ j, 0 < ((A j).degreeOn ℂ sY Γ.ι Γ.dim_le (hAc j) : ℝ) := fun j => by
    have := (hAc j).isInvertibleModule_divisorialSheaf
    exact_mod_cast MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy π _
      (isRelativelyAmple_of_isRelativelyAmpleCartier' (hA j)) Γ hΓ
  exact Finset.sum_pos (fun j _ => mul_pos (ha j) (hpos j)) ⟨j₀, Finset.mem_univ _⟩

/-- A `π`-ample `ℝ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_isRelativelyAmple' {π : Y ⟶ U} {A : RDivisor Y}
    (h : IsRelativelyAmple π A) : IsCartierCombination A := by
  obtain ⟨m, r, L, -, -, hL, rfl⟩ := h
  exact ⟨m, r, L, fun j => (hL j).1, by simp only [toRDivisor_eq_mapCoeffs]⟩

/-- A proper curve contracted by `f` is not mapped onto a proper curve. -/
private theorem not_isProperCurve_of_isContractedBy {X T : Scheme.{0}}
    {sT : T ⟶ Spec (.of ℂ)} [IsSeparated sT]
    {sX : X ⟶ Spec (.of ℂ)} (f : X ⟶ T) (hf : f ≫ sT = sX) (C : ProperCurve sX)
    (hC : C.IsContractedBy f) : ¬ IsProperCurve sT (f C.point) := by
  subst hf
  refine C.not_isProperCurve_of_forall_eq f (y := f.base C.point) fun z => hC _ ?_
  rw [← C.range_ι]
  exact ⟨z, rfl⟩

/-- **Numerical contradiction.** Let `h : Y ⟶ Z` be a morphism with `h ≫ π_Z = π_Y`, `G = h^*H` a
pull-back, `D ∼_{ℝ,U} G` and `D ∼_{ℝ,U} A + B` with `A` `π_Y`-ample and `B ≥ 0`. Then no proper
curve contracted by `h` is outside the support of `B`. -/
private theorem false_of_contracted_curve [IsIntegral Y] [IsLocallyNoetherian Z] [IsNormal Z]
    [CompactSpace Z] {sZ : Z ⟶ Spec (.of ℂ)} [QuasiCompact sY] [IsSeparated sZ]
    [LocallyOfFiniteType sZ] [QuasiCompact sZ] (hY : IsNormalVariety ℂ sY)
    {πY : Y ⟶ U} {πZ : Z ⟶ U} {h : Y ⟶ Z} [IsProper h] (hfs : h ≫ sZ = sY)
    (hπZ : h ≫ πZ = πY) {H : RDivisor Z} {G : RDivisor Y} (hG : IsRCartierPullback h H G)
    {D A B : RDivisor Y} (hA : IsRelativelyAmple πY A) (hB0 : B.IsEffective)
    (hDG : D.RLinearlyEquivalentOver πY G) (hDAB : D.RLinearlyEquivalentOver πY (A + B))
    (C : ProperCurve sY) (hC : C.IsContractedBy h) (hCB : C.point ∉ B.supp) : False := by
  have hCπ : C.IsContractedBy πY := fun x hx => by
    rw [← hπZ]
    change πZ (h x) = πZ (h C.point)
    rw [hC x hx]
  have hn1 : IsNumericallyTrivialOver ℂ sY πY (D - G) :=
    RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sY) hDG
  have hn2 : IsNumericallyTrivialOver ℂ sY πY (D - (A + B)) :=
    RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sY) hDAB
  have hzero : ∀ {N : RDivisor Y}, IsNumericallyTrivialOver ℂ sY πY N →
      HasIntersectionNumber sY N C 0 :=
    fun {N} hN => by
      obtain ⟨x, m, r, L, hx⟩ := hN.1.exists_hasIntersectionNumber C
      obtain ⟨m0, r0, L0, h0⟩ := hasIntersectionNumber_zero C
      have := hN.2.2 C hCπ m r L x m0 r0 L0 0 hx h0
      exact this ▸ ⟨m, r, L, hx⟩
  have hGc : IsCartierCombination G := hG.isCartierCombination_pullback
  have hAc : IsCartierCombination A := isCartierCombination_of_isRelativelyAmple' hA
  have hDc : IsCartierCombination D := by
    have := isCartierCombination_add_smul hn1.1 hGc 1
    simpa using this
  have hBc : IsCartierCombination B := by
    have e : B = D + (-1 : ℝ) • A + (-1 : ℝ) • (D - (A + B)) := by
      simp only [neg_smul, one_smul]
      abel
    rw [e]
    exact isCartierCombination_add_smul (isCartierCombination_add_smul hDc hAc _) hn2.1 _
  have hIG : HasIntersectionNumber sY G C 0 := hG.hasIntersectionNumber_zero hfs C
    (not_isProperCurve_of_isContractedBy h hfs C hC)
  obtain ⟨a, ha⟩ := hAc.exists_hasIntersectionNumber C
  obtain ⟨b, hb⟩ := hBc.exists_hasIntersectionNumber C
  have ha0 : 0 < a := by
    obtain ⟨m, r, L, hx⟩ := ha
    exact pos_of_isRelativelyAmple' hA C hCπ hx
  have hb0 : 0 ≤ b := by
    obtain ⟨m, r, L, hx⟩ := hb
    exact IsRIntersectionNumber.nonneg_of_isEffective ℂ sY hY B hBc hB0 C hCB r L hx
  have h1 := (hzero hn1).sub (hzero hn2)
  have e1 : D - G - (D - (A + B)) = (A + B) - G := by abel
  rw [e1, sub_self] at h1
  have h2 := (ha.add hb).sub hIG
  have := h1.unique h2
  linarith

end Numerics

end Internal

namespace MMP.Flips.IsContraction

open MMP.Mori

/-- **A contraction defined by a big divisor is birational.** Let `U` be a quasi-projective
complex variety, `π_Y : Y ⟶ U` a morphism from a normal variety `Y`, `π_Z : Z ⟶ U` a morphism
from a normal variety `Z`, and `h : Y ⟶ Z` a contraction with `h ≫ π_Z = π_Y`. Let `H` be an
`ℝ`-Cartier divisor on `Z` with pull-back `G = h^*H`, and `D` an `ℝ`-divisor on `Y` big over `U`
(so `π_Y` is projective) with `D ∼_{ℝ,U} G`. Then `h` is birational. -/
@[mmp "lem_bmn_big_contraction_birational"]
public theorem isBirationalMorphism_of_isBigOver {Y Z U : Scheme.{0}}
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] [IrreducibleSpace Y]
    [IsLocallyNoetherian Z] [IsNormal Z]
    {sY : Y ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    (hU : Mori.IsQuasiProjectiveVariety ℂ sU) {πY : Y ⟶ U} (hπY : πY ≫ sU = sY) {πZ : Z ⟶ U}
    {h : Y ⟶ Z} (hh : IsContraction ℂ sZ sY h) (hπZ : h ≫ πZ = πY)
    {H : RDivisor Z} {G : RDivisor Y} (hG : IsRCartierPullback h H G)
    {D : RDivisor Y} (hD : D.IsBigOver πY) (hDG : D.RLinearlyEquivalentOver πY G) :
    IsBirationalMorphism h := by
  obtain ⟨hZv, hYv, hfs, hprop, hisoapp⟩ := hh
  haveI := hprop
  haveI := hYv
  haveI := hZv
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : IsSeparated sY := hYv.toIsSeparated
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace sY
  haveI : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace sZ
  have hYn : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  haveI : ∀ V, IsIso (h.c.app V) := fun V => hisoapp V.unop
  haveI : IsIso h.c := NatIso.isIso_of_isIso_app _
  haveI : Surjective h := VectorBundleCodimensionOne.surjective_of_isIso_cMap h inferInstance
  haveI : IsDominant h := inferInstance
  obtain ⟨A, -, hAamp, B, hB0, hDAB⟩ :=
    RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg hYv hU hπY hD
  have hB0' : B.IsEffective := DivisorWithCoeffs.isEffective_iff_nonneg.mpr hB0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, topologicalKrullDim Z = (m : WithBot ℕ∞) := by
    refine exists_nat_eq_of_ne_top_of_ne_bot _
      (AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType ℂ sZ) ?_
    intro hbot
    exact (Order.krullDim_eq_bot_iff.mp hbot).false
      (⟨closure {genericPoint Z}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        TopologicalSpace.IrreducibleCloseds Z)
  obtain ⟨hlow, ⟨V, hVd, hV⟩, -⟩ := MMP.topologicalKrullDim_fiber_of_isDominant ℂ sY sZ h hfs
  obtain ⟨y, hyc, hyB⟩ := exists_isClosed_singleton_notMem_supp B
  have hT := irreducibleComponent_mem_irreducibleComponents (h.asFiber y)
  have haT : h.asFiber y ∈ irreducibleComponent (h.asFiber y) := mem_irreducibleComponent
  have hTdim : topologicalKrullDim (irreducibleComponent (h.asFiber y)) ≤ 0 := by
    by_contra hpos
    obtain ⟨C, hC, hyC⟩ := exists_properCurve_of_component h hfs hyc hT haT (not_le.mp hpos)
    refine false_of_contracted_curve hYn hfs hπZ hG hAamp hB0' hDG hDAB C hC ?_
    intro hmem
    exact hyB (closure_minimal (Set.singleton_subset_iff.mpr hmem) B.supp.isClosed hyC)
  have hdimle : topologicalKrullDim Y ≤ (m : WithBot ℕ∞) := by
    rw [← hm]
    calc topologicalKrullDim Y
        ≤ topologicalKrullDim (irreducibleComponent (h.asFiber y)) + topologicalKrullDim Z :=
          hlow (h y) _ hT
      _ ≤ 0 + topologicalKrullDim Z := by gcongr
      _ = topologicalKrullDim Z := zero_add _
  have hfin : ∀ z ∈ V, IsClosed ({z} : Set Z) → (h ⁻¹' {z}).Finite := by
    intro z hzV hzc
    have hsF : IsProper (h.fiberι z ≫ sY) := by
      have h' := isProper_fiberι_comp sZ h z hzc
      rwa [hfs] at h'
    haveI := hsF
    haveI : IsLocallyNoetherian (h.fiber z) :=
      LocallyOfFiniteType.isLocallyNoetherian (h.fiberι z ≫ sY)
    haveI : CompactSpace (h.fiber z) := QuasiCompact.compactSpace_of_compactSpace (h.fiberι z ≫ sY)
    haveI : IsNoetherian (h.fiber z) := {}
    haveI := finite_of_forall_dim_le_zero (h.fiber z) (fun T hT => by
      refine le_zero_of_add_le _ m ?_
      rw [← hm, hV z hzV T hT, hm]
      exact hdimle)
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (h.fiberHomeo z).toEquiv)
  exact isBirationalMorphism_of_finite_fibres h hisoapp V hVd.nonempty hfin

end MMP.Flips.IsContraction

end
