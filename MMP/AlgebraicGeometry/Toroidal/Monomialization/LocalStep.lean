module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DSaturated
public import MMP.AlgebraicGeometry.Toroidal.Exactification.ExactAtPoint
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.NonmonomialLocus
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.Algebraization
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.TameEtaleDescent
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.ToroidalCharts
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.BaseModificationComm
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.DSaturated
public import MMP.AlgebraicGeometry.Morphisms.ClosureImageGeneralization
public import MMP.RingTheory.Etale.SeparableResidueExtension
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.DerivationStableCriterion
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.EtaleDescent
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.OffNonmonomialLocus
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.OpenBaseChange
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.TameMonomializable
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.ChartStalkDerivationStable
import all MMP.AlgebraicGeometry.Toroidal.Monomialization.AlgebraizationExactChart
import all MMP.AlgebraicGeometry.Toroidal.Exactification.ExactConeCriterion
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality

/-!
# The local step of monomialization at a point of the base

Let `(W, D_W, f)` be a log smooth `B`-scheme over `(B, D_B)` which is exact at every point, `𝒦` a
`𝒟`-saturated ideal on `W`, `β₀ : (B₀, D₀) ⟶ (B, D_B)` a base modification with base change
`g₀ : W₀ ⟶ W`, `f₀ : W₀ ⟶ B₀`, and `𝒦₀ = 𝒦 𝒪_{W₀}`. Let `b ∈ B` be such that no point of the
non-monomial locus `N(𝒦₀)` lies over a generization `b' ≠ b` of `b`. Then there are an open
neighbourhood `V_b` of `b` in `B` and a proper closed subset `Z_b ⊊ B₀` such that for every base
modification `β₁ : (B₁, D₁) ⟶ (B₀, D₀)` with `β₁⁻¹(Z_b) ⊆ D₁`, the ideal `𝒦 𝒪_{W₁}` on the base
change `W₁` of `W₀` along `β₁` is monomial on the preimage of `V_b` in `W₁`.

The points of `W₀` over `b` that are closed in the fibre are tame for `𝒦₀`, by algebraization in
an étale neighbourhood of `b` whose residue field is that of the point. Finitely many tame
neighbourhoods cover the quasi-compact fibre over `b`; their bad sets give `Z_b`. Together with
the open set `W₀ ∖ N(𝒦₀)` they cover the preimage of a neighbourhood `V_b` of `b`, by a
constructibility argument, and on each piece `𝒦 𝒪_{W₁}` is monomial.

## Main results

* `IsLogDSaturated.exists_forall_isMonomialIdeal_preimage`: there are an open neighbourhood `V_b`
  of `b` and a proper closed `Z_b ⊊ B₀` such that `𝒦 𝒪_{W₁}` is monomial over `V_b` for every base
  modification `β₁` with `β₁⁻¹(Z_b) ⊆ D₁`.

## Implementation notes

* Base changes are given by the characteristic predicate `IsNormalizedBaseChange`, so the
  conclusion is stated for every `(W₁, g₁, f₁, D_{W₁})` satisfying it.
* `𝒦 𝒪_{W₀}` is `𝒦.comap g₀` and `𝒦 𝒪_{W₁}` is `(𝒦.comap g₀).comap g₁`. A point `w₀ ∈ W₀` lies
  over `(f₀ ≫ β₀)(w₀) ∈ B`, and the preimage of `V_b` in `W₁` is `(f₁ ≫ β₁ ≫ β₀)⁻¹(V_b)`; on it
  the boundary is `D_{W₁}` restricted and the structure morphism is `f₁` restricted, as in
  `nonMonomialLocus`.
* A generization `b'` of `b` is a point with `b' ⤳ b`.
* [ATW_relative] works with schemes of finite type over `ℂ`. Here `k` is an algebraically closed
  field of characteristic `0`, and of the finiteness conventions only quasi-compactness of `f` is
  assumed: it makes the fibre of `W₀` over `b` quasi-compact and the morphism `W₀ ⟶ B`
  quasi-compact, which is what the proof of the local step uses. Finiteness of the residue field
  extensions at closed points of the fibre comes from the toroidal charts, whose sources are
  locally of finite type over the base.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry Topology

universe u

namespace MMP

section LocalStepAux

open CategoryTheory.Limits

namespace LocalStepAux

/-- The base change square commutes. -/
private theorem comm_of_isNormalizedBaseChange {B W B'' W'' : Scheme.{u}} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {D'' : Mori.Divisor B''} {g : W'' ⟶ W}
    {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') : g ≫ f = f'' ≫ β := by
  obtain ⟨_, e', hg, hf, -⟩ := hbc
  rw [← hg, ← hf]
  simp only [Category.assoc]
  rw [pullback.condition]

/-- The projection of a base change to the original scheme is closed. -/
private theorem isClosedMap_of_isNormalizedBaseChange {k : Type u} [Field k]
    {B W B'' W'' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {s'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {β : B'' ⟶ B} {D'' : Mori.Divisor B''} {g : W'' ⟶ W}
    {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hβ : IsBaseModification sB s'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
    QuasiCompact g ∧ IsClosedMap g.base := by
  obtain ⟨hqc, e, hg, -, -⟩ := hbc
  haveI : IsProper β := hβ.isGrothendieckProjective.isProper
  have hj : IsIntegralHom (@Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) :=
    @Scheme.Hom.instIsIntegralHomFromNormalization _ _ _ hqc (instQuasiSeparatedOfMonoScheme _)
  haveI := hj
  subst hg
  haveI : UniversallyClosed (@Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) :=
    inferInstance
  haveI : UniversallyClosed (pullback.fst f β) := inferInstance
  haveI : UniversallyClosed (e.hom ≫ @Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _) ≫
      pullback.fst f β) := inferInstance
  haveI : QuasiCompact (e.hom ≫ @Scheme.Hom.fromNormalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _) ≫
      pullback.fst f β) := inferInstance
  exact ⟨inferInstance, Scheme.Hom.isClosedMap _⟩

/-- Étale morphisms are open maps. -/
private theorem isOpenMap_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] : IsOpenMap f := by
  have : Flat f := inferInstance
  have : LocallyOfFinitePresentation f := inferInstance
  have : UniversallyOpen f := UniversallyOpen.of_flat f
  exact Scheme.Hom.isOpenMap f

/-- A finite union of proper closed subsets of an irreducible space is proper. -/
private theorem biUnion_ne_univ {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] {ι : Type*}
    (s : Set ι) (hs : s.Finite) (Z : ι → Set X) (hc : ∀ i ∈ s, IsClosed (Z i))
    (hne : ∀ i ∈ s, Z i ≠ Set.univ) : (⋃ i ∈ s, Z i) ≠ Set.univ := by
  classical
  intro huniv
  haveI := hs.fintype
  obtain ⟨z, hz, hsub⟩ := (isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X)) (Finset.univ.image (fun i : s => Z i))
    (fun z hz => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hc i i.2)
    (by
      rw [← huniv]; intro y hy
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨Z i, by simpa using ⟨i, hi, rfl⟩, hyi⟩)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  exact hne i i.2 (Set.eq_univ_of_univ_subset hsub)

/-! ### Closed points of fibres -/

private theorem finite_of_comp_finite_of_injective {K L M : Type*} [Field K] [Field L] [Field M]
    (a : K →+* L) (r : L →+* M) (hr : Function.Injective r) (h : (r.comp a).Finite) :
    a.Finite := by
  letI := a.toAlgebra
  letI := r.toAlgebra
  letI := (r.comp a).toAlgebra
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite K M := h
  exact Module.Finite.of_injective (IsScalarTower.toAlgHom K L M).toLinearMap hr

/-- At a closed point of the fibre of a morphism locally of finite type, the residue field
extension is finite. -/
private theorem finite_residueFieldMap_of_isClosed_fiber {X Y : Scheme.{u}} (p : X ⟶ Y)
    [LocallyOfFiniteType p] (y : Y) (z : p.fiber y) (hz : IsClosed ({z} : Set (p.fiber y))) :
    (p.residueFieldMap (p.fiberι y z)).hom.Finite := by
  have hε : LocallyOfFiniteType ((p.fiber y).fromSpecResidueField z) :=
    isClosed_singleton_iff_locallyOfFiniteType.1 hz
  have hfts : LocallyOfFiniteType (p.fiberToSpecResidueField y) := by
    show LocallyOfFiniteType (pullback.snd p (Y.fromSpecResidueField y))
    infer_instance
  set h' := Spec.preimage ((p.fiber y).fromSpecResidueField z ≫ p.fiberToSpecResidueField y)
    with hh'
  have hτ : LocallyOfFiniteType (Spec.map h') := by
    rw [hh', Spec.map_preimage]; infer_instance
  have hfin' : h'.hom.Finite := by
    have h1 : h'.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hτ
    letI := h'.hom.toAlgebra
    haveI : Algebra.FiniteType (Y.residueField y) ((p.fiber y).residueField z) := h1
    exact finite_of_finite_type_of_isJacobsonRing _ _
  have key : Spec.map ((p.fiberι y ≫ p).residueFieldMap z) ≫
      Y.fromSpecResidueField ((p.fiberι y ≫ p) z) =
      Spec.map h' ≫ Y.fromSpecResidueField y := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, hh', Spec.map_preimage,
      Category.assoc, ← Scheme.Hom.fiber_fac]
  have key2 := (Scheme.SpecToEquivOfField _ Y).symm.injective
    (a₁ := ⟨(p.fiberι y ≫ p) z, (p.fiberι y ≫ p).residueFieldMap z⟩) (a₂ := ⟨y, h'⟩) (by
      rw [Scheme.SpecToEquivOfField_symm_apply, Scheme.SpecToEquivOfField_symm_apply]
      exact key)
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.1 key2
  have he' : (p.fiberι y ≫ p).residueFieldMap z = (Scheme.residueFieldCongr e).hom ≫ h' := he
  have hθ : ((p.fiberι y ≫ p).residueFieldMap z).hom.Finite := by
    rw [he']
    refine RingHom.Finite.comp hfin' ?_
    exact RingHom.Finite.of_surjective _
      (Scheme.residueFieldCongr e).commRingCatIsoToRingEquiv.surjective
  rw [Scheme.residueFieldMap_comp] at hθ
  exact finite_of_comp_finite_of_injective _ _ (RingHom.injective _) hθ

/-- The same sharp chart regarded at a specialization of its point. -/
private noncomputable def respecializeChart {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : SharpChartOverBase sB DB f DW w) (w' : W) (x' : c.U) (hx : c.φ.base x' = w')
    (hf : f.base w' = f.base w) (hs : c.x ⤳ x') : SharpChartOverBase sB DB f DW w' :=
  { c with
    isBaseChart := hf ▸ c.isBaseChart
    mem_range := ⟨x', hx⟩
    x := x'
    φ_x := hx
    not_mem_basicOpen_u := fun i => by
      rw [hf]; exact c.not_mem_basicOpen_u i
    not_mem_basicOpen_monomial := fun q hq h =>
      c.not_mem_basicOpen_monomial q hq
        ((hs.map (Scheme.Hom.continuous _)).mem_open (TopologicalSpace.Opens.isOpen _) h) }

/-- Every point of the fibre over `b` specializes, inside the fibre, to a point over which there
is an exact sharp chart whose point has a residue field finite over that of `b`. -/
private theorem exists_good_point {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B₀ W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB₀ : B₀ ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {f : W ⟶ B}
    [QuasiCompact f] {DW : W.IdealSheafData} {β₀ : B₀ ⟶ B} {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀}
    {DW₀ : W₀.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW)
    (hexact : ∀ w : W, IsExactAt sB DB f DW w) (hβ₀ : IsBaseModification sB sB₀ DB D₀ β₀)
    (hbc₀ : IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀) (b : B)
    (y : W₀) (hy : (f₀ ≫ β₀).base y = b) :
    ∃ y' : W₀, y ⤳ y' ∧ (f₀ ≫ β₀).base y' = b ∧
      ∃ c : SharpChartOverBase sB DB f DW (g₀.base y'), c.IsExact ∧
        ((c.φ ≫ f).residueFieldMap c.x).hom.Finite := by
  classical
  have hcomm : g₀ ≫ f = f₀ ≫ β₀ := comm_of_isNormalizedBaseChange hbc₀
  obtain ⟨-, hclosed⟩ := isClosedMap_of_isNormalizedBaseChange hβ₀ hbc₀
  have hfy : f.base (g₀.base y) = b := by
    rw [← hy]; exact congrArg (fun m => m.base y) hcomm
  obtain ⟨c, hc⟩ := hexact (g₀.base y)
  haveI hlft : LocallyOfFiniteType ((c.φ ≫ f) ≫ sB) := c.locallyOfFiniteType_comp_comp
  haveI : LocallyOfFiniteType (c.φ ≫ f) := locallyOfFiniteType_of_comp (c.φ ≫ f) sB
  set p := c.φ ≫ f with hp
  set z₀ := p.asFiber c.x with hz₀
  obtain ⟨z, hzcl, hzclosed⟩ : ∃ z ∈ closure ({z₀} : Set (p.fiber (p.base c.x))), IsClosed {z} := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    have h := JacobsonSpace.closure_inter_closedPoints (X := p.fiber (p.base c.x))
      (Z := closure ({z₀} : Set (p.fiber (p.base c.x)))) isClosed_closure
    have hempty : closure ({z₀} : Set (p.fiber (p.base c.x))) ∩ closedPoints _ = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hzc
      exact hne z hz hzc
    rw [hempty, closure_empty] at h
    exact (Set.eq_empty_iff_forall_notMem.1 h.symm) z₀ (subset_closure rfl)
  have hfin := finite_residueFieldMap_of_isClosed_fiber p (p.base c.x) z hzclosed
  set x := p.fiberι (p.base c.x) z with hx
  have hspec : c.x ⤳ x := by
    have h1 : z₀ ⤳ z := specializes_iff_mem_closure.2 hzcl
    have h2 := h1.map (Scheme.Hom.continuous (p.fiberι (p.base c.x)))
    have h3 : (p.fiberι (p.base c.x)) z₀ = c.x := Scheme.Hom.fiberι_asFiber p c.x
    rwa [h3] at h2
  have hpx : p.base x = p.base c.x := by
    have : x ∈ Set.range (p.fiberι (p.base c.x)) := ⟨z, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  have hw'spec : g₀.base y ⤳ c.φ.base x := by
    have := hspec.map (Scheme.Hom.continuous c.φ)
    rwa [c.φ_x] at this
  obtain ⟨y', hy'cl, hy'⟩ : ∃ y' ∈ closure ({y} : Set W₀), g₀.base y' = c.φ.base x := by
    have hC : IsClosed (g₀.base '' closure ({y} : Set W₀)) := hclosed _ isClosed_closure
    have h1 : closure ({g₀.base y} : Set W) ⊆ g₀.base '' closure ({y} : Set W₀) :=
      closure_minimal (Set.singleton_subset_iff.2 ⟨y, subset_closure rfl, rfl⟩) hC
    exact h1 (specializes_iff_mem_closure.1 hw'spec)
  have hfx : f.base (g₀.base y') = f.base (g₀.base y) := by
    rw [hy', hfy]
    exact hpx.trans (by rw [hp]; show f.base (c.φ.base c.x) = b; rw [c.φ_x, hfy])
  refine ⟨y', specializes_iff_mem_closure.2 hy'cl, ?_,
    respecializeChart c (g₀.base y') x hy'.symm hfx hspec, hc, hfin⟩
  have h1 : (f₀ ≫ β₀).base y' = f.base (g₀.base y') := (congrArg (fun m => m.base y') hcomm).symm
  rw [h1, hfx, hfy]

/-! ### Gluing monomial ideals -/

/-- A toroidal chart of the restriction to an open `G` at `w'`, regarded as a chart of the
restriction to another open `U` at a point `w` over the same point. -/
private noncomputable def restrictToOpen {k : Type u} [Field k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : X ⟶ B} {DX : X.IdealSheafData}
    (G U : X.Opens) {w' : G.toScheme}
    (c : ToroidalChartOverBase sB DB (G.ι ≫ f) (DX.comap G.ι) w')
    (w : U.toScheme) (hw : G.ι.base w' = U.ι.base w) :
    ToroidalChartOverBase sB DB (U.ι ≫ f) (DX.comap U.ι) w :=
  haveI := c.etale_φ
  haveI := c.etale_ψ
  let O : c.U.Opens := (c.φ ≫ G.ι) ⁻¹ᵁ U
  have hrange : Set.range (O.ι ≫ c.φ ≫ G.ι).base ⊆ Set.range U.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact y.2
  have hlift : IsOpenImmersion.lift U.ι (O.ι ≫ c.φ ≫ G.ι) hrange ≫ U.ι = O.ι ≫ c.φ ≫ G.ι :=
    IsOpenImmersion.lift_fac _ _ _
  { V := c.V
    r := c.r
    u := c.u
    isBaseChart := by
      have : (U.ι ≫ f).base w = ((G.ι ≫ f).base w') := by
        show f.base (U.ι.base w) = f.base (G.ι.base w')
        rw [hw]
      rw [this]; exact c.isBaseChart
    Q := c.Q
    addCommMonoid := c.addCommMonoid
    isToricAddMonoid := c.isToricAddMonoid
    θ := c.θ
    injective_gp := c.injective_gp
    not_isAddUnit := c.not_isAddUnit
    m := c.m
    U := O.toScheme
    φ := IsOpenImmersion.lift U.ι (O.ι ≫ c.φ ≫ G.ι) hrange
    etale_φ := by
      have h2 : Etale (IsOpenImmersion.lift U.ι (O.ι ≫ c.φ ≫ G.ι) hrange ≫ U.ι) := by
        rw [hlift]; infer_instance
      exact MorphismProperty.of_postcomp (@Etale) (W' := @Etale) _ U.ι
        (inferInstance : Etale U.ι) h2
    mem_range := by
      obtain ⟨x, hx⟩ := c.mem_range
      have hxO : x ∈ O := by
        show G.ι.base (c.φ.base x) ∈ U
        rw [hx, hw]
        rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
        exact ⟨w, rfl⟩
      refine ⟨⟨x, hxO⟩, U.ι.isOpenEmbedding.injective ?_⟩
      have := congrArg (fun m => m.base ⟨x, hxO⟩) hlift
      refine this.trans ?_
      show G.ι.base (c.φ.base x) = U.ι.base w
      rw [hx, hw]
    range_subset := by
      rintro _ ⟨y, rfl⟩
      have h1 : IsOpenImmersion.lift U.ι (O.ι ≫ c.φ ≫ G.ι) hrange ≫ U.ι ≫ f =
          O.ι ≫ c.φ ≫ G.ι ≫ f := by
        rw [← Category.assoc, hlift, Category.assoc, Category.assoc]
      have h2 := c.range_subset ⟨O.ι.base y, rfl⟩
      show (IsOpenImmersion.lift U.ι (O.ι ≫ c.φ ≫ G.ι) hrange ≫ U.ι ≫ f).base y ∈ _
      rw [h1]
      exact h2
    ψ := O.ι ≫ c.ψ
    etale_ψ := inferInstance
    pr_comp_ψ := by
      have h1 : IsOpenImmersion.lift U.ι (O.ι ≫ c.φ ≫ G.ι) hrange ≫ U.ι ≫ f =
          O.ι ≫ c.φ ≫ G.ι ≫ f := by
        rw [← Category.assoc, hlift, Category.assoc, Category.assoc]
      rw [h1]
      simpa only [Category.assoc] using congrArg (O.ι ≫ ·) c.pr_comp_ψ
    comap_eq := by
      have h := congrArg (fun J => J.comap O.ι) c.comap_eq
      simp only [← Scheme.IdealSheafData.comap_comp] at h ⊢
      rw [← hlift] at h
      simpa only [Category.assoc] using h }

private theorem restrictToOpen_φ_comp {k : Type u} [Field k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : X ⟶ B} {DX : X.IdealSheafData}
    (G U : X.Opens) {w' : G.toScheme}
    (c : ToroidalChartOverBase sB DB (G.ι ≫ f) (DX.comap G.ι) w')
    (w : U.toScheme) (hw : G.ι.base w' = U.ι.base w) :
    (restrictToOpen G U c w hw).φ ≫ U.ι = ((c.φ ≫ G.ι) ⁻¹ᵁ U).ι ≫ c.φ ≫ G.ι :=
  IsOpenImmersion.lift_fac _ _ _

private theorem restrictToOpen_ψ {k : Type u} [Field k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : X ⟶ B} {DX : X.IdealSheafData}
    (G U : X.Opens) {w' : G.toScheme}
    (c : ToroidalChartOverBase sB DB (G.ι ≫ f) (DX.comap G.ι) w')
    (w : U.toScheme) (hw : G.ι.base w' = U.ι.base w) :
    (restrictToOpen G U c w hw).ψ = ((c.φ ≫ G.ι) ⁻¹ᵁ U).ι ≫ c.ψ := rfl

/-- The inverse image of the ideal sheaf generated by a set of global sections is the ideal sheaf
generated by the pull-backs of these sections. -/
private theorem comap_ofIdealTop_span_aux {X Y : Scheme.{u}} (h : Y ⟶ X) (G : Set Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span G)).comap h =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (h.appTop '' G)) := by
  have hU : ∀ x : Y, ∃ U : X.Opens, IsAffineOpen U ∧ h.base x ∈ U ∧ U ≤ ⊤ := fun x =>
    exists_isAffineOpen_mem_and_subset (x := h.base x) (U := ⊤) trivial
  choose U hUaff hxU _ using hU
  have hV : ∀ x : Y, ∃ V : Y.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ h ⁻¹ᵁ U x := fun x =>
    exists_isAffineOpen_mem_and_subset (x := x) (U := h ⁻¹ᵁ U x) (hxU x)
  choose V hVaff hxV hVU using hV
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun x => (⟨V x, hVaff x⟩ : Y.affineOpens))
    ?_ fun x => ?_
  · refine top_unique fun y _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨y, hxV y⟩
  · rw [Stacks.IdealSheaf.ideal_comap_appLE _ h ⟨U x, hUaff x⟩ ⟨V x, hVaff x⟩ (hVU x),
      Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ofIdealTop_ideal,
      Ideal.map_span, Ideal.map_span, Ideal.map_span, Set.image_image, Set.image_image]
    congr 2
    funext c
    have h1 := Scheme.Hom.map_appLE h (U := U x) (U' := ⊤) (V := V x) (hVU x)
      (homOfLE (le_top : U x ≤ ⊤)).op
    have h2 := Scheme.Hom.appLE_map h (U := ⊤) (V := ⊤) (V' := V x) le_top
      (homOfLE (le_top : V x ≤ ⊤)).op
    have e0 : Scheme.Hom.appLE h ⊤ ⊤ le_top = Scheme.Hom.appTop h := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
      exact Category.comp_id _
    rw [e0] at h2
    have h3 := congrArg (fun φ => φ.hom c) (h1.trans h2.symm)
    exact h3

/-- Monomiality on an open `G` gives monomial charts on any open `U` at the points of `U ∩ G`. -/
private theorem exists_chart_of_isMonomialIdeal_of_mem {k : Type u} [Field k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : X ⟶ B} {DX N : X.IdealSheafData}
    (G U : X.Opens)
    (hG : IsMonomialIdeal sB DB (G.ι ≫ f) (DX.comap G.ι) (N.comap G.ι))
    (w : U.toScheme) (hw : U.ι.base w ∈ G) :
    ∃ (c : ToroidalChartOverBase sB DB (U.ι ≫ f) (DX.comap U.ι) w) (S : Finset c.Q),
      (N.comap U.ι).comap c.φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span
      ((fun q : c.Q ↦ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.of' k c.Q q))) '' (S : Set c.Q))) := by
  obtain ⟨w', hw'⟩ : ∃ w' : G.toScheme, G.ι.base w' = U.ι.base w :=
    ⟨⟨U.ι.base w, hw⟩, rfl⟩
  obtain ⟨c, S, hS⟩ := hG w'
  refine ⟨restrictToOpen G U c w hw', S, ?_⟩
  have s3 : N.comap (((c.φ ≫ G.ι) ⁻¹ᵁ U).ι ≫ c.φ ≫ G.ι) =
      ((N.comap G.ι).comap c.φ).comap ((c.φ ≫ G.ι) ⁻¹ᵁ U).ι := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
  have e1 : (N.comap U.ι).comap (restrictToOpen G U c w hw').φ =
      ((N.comap G.ι).comap c.φ).comap ((c.φ ≫ G.ι) ⁻¹ᵁ U).ι :=
    (Scheme.IdealSheafData.comap_comp N _ U.ι).symm.trans
      ((congrArg N.comap (restrictToOpen_φ_comp G U c w hw')).trans s3)
  refine e1.trans ?_
  rw [hS, comap_ofIdealTop_span_aux, Set.image_image]
  rfl

/-- Monomiality glues along an open cover. -/
private theorem isMonomialIdeal_of_cover {k : Type u} [Field k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : X ⟶ B} {DX N : X.IdealSheafData}
    {ι : Type*} (G : ι → X.Opens) (U : X.Opens) (hU : U ≤ ⨆ i, G i)
    (hG : ∀ i, IsMonomialIdeal sB DB ((G i).ι ≫ f) (DX.comap (G i).ι) (N.comap (G i).ι)) :
    IsMonomialIdeal sB DB (U.ι ≫ f) (DX.comap U.ι) (N.comap U.ι) := by
  intro w
  have hwU : U.ι.base w ∈ U := by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
    exact ⟨w, rfl⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hU hwU)
  exact exists_chart_of_isMonomialIdeal_of_mem (G i) U (hG i) w hi

/-! ### Points of pullbacks with prescribed residue field -/

/-- The composite of a `K`-point with a morphism. -/
private theorem specToEquivOfField_comp {K : Type u} [Field K] {P X : Scheme.{u}}
    (L : Spec (.of K) ⟶ P) (q : P ⟶ X) :
    Scheme.SpecToEquivOfField K X (L ≫ q) =
      ⟨q ((Scheme.SpecToEquivOfField K P L).1),
        q.residueFieldMap _ ≫ (Scheme.SpecToEquivOfField K P L).2⟩ := by
  apply (Scheme.SpecToEquivOfField K X).symm.injective
  rw [Equiv.symm_apply_apply, Scheme.SpecToEquivOfField_symm_apply, Spec.map_comp,
    Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, ← Scheme.SpecToEquivOfField_symm_apply, Equiv.symm_apply_apply]

private theorem isIso_of_isIso_comp_of_injective {A B C : CommRingCat.{u}} (f : A ⟶ B) (σ : B ⟶ C)
    (hσ : Function.Injective σ.hom) (h : IsIso (f ≫ σ)) : IsIso f := by
  have hb : Function.Bijective (f ≫ σ).hom := (ConcreteCategory.isIso_iff_bijective _).1 h
  haveI : IsIso σ := (ConcreteCategory.isIso_iff_bijective σ).2
    ⟨hσ, fun c => by obtain ⟨a, ha⟩ := hb.2 c; exact ⟨f.hom a, ha⟩⟩
  exact IsIso.of_isIso_comp_right f σ

/-- A point of a pullback whose residue field is the common residue field. -/
private theorem exists_pullback_point {X B B₁ : Scheme.{u}} (p : X ⟶ B) (π : B₁ ⟶ B) (x : X)
    (b₁ : B₁) (h : π.base b₁ = p.base x) (e : B₁.residueField b₁ ≃+* X.residueField x)
    (he : ∀ a : B.residueField (p.base x),
      e (((B.residueFieldCongr h).inv ≫ π.residueFieldMap b₁) a) = (p.residueFieldMap x) a) :
    ∃ z : (pullback p π : Scheme.{u}), (pullback.fst p π).base z = x ∧
      (pullback.snd p π).base z = b₁ ∧
      IsIso ((pullback.fst p π).residueFieldMap z) ∧
      IsIso ((pullback.snd p π).residueFieldMap z) := by
  classical
  let ε : B₁.residueField b₁ ⟶ X.residueField x := CommRingCat.ofHom e.toRingHom
  have hcond : X.fromSpecResidueField x ≫ p = (Spec.map ε ≫ B₁.fromSpecResidueField b₁) ≫ π := by
    have h1 : X.fromSpecResidueField x ≫ p = Spec.map (p.residueFieldMap x) ≫
        B.fromSpecResidueField (p.base x) :=
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField p x).symm
    have h2 : (Spec.map ε ≫ B₁.fromSpecResidueField b₁) ≫ π =
        Spec.map (π.residueFieldMap b₁ ≫ ε) ≫ B.fromSpecResidueField (π.base b₁) := by
      rw [Spec.map_comp, Category.assoc, Category.assoc,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField π b₁]
    rw [h1, h2]
    have hsig : (⟨p.base x, p.residueFieldMap x⟩ : Σ y : B, B.residueField y ⟶
        .of (X.residueField x)) = ⟨π.base b₁, π.residueFieldMap b₁ ≫ ε⟩ :=
      Scheme.SpecToEquivOfField_eq_iff.2 ⟨h.symm, by
        ext a
        have hc : (Scheme.residueFieldCongr h.symm).hom = (Scheme.residueFieldCongr h).inv :=
          (Scheme.residueFieldCongr_inv h).symm
        show (p.residueFieldMap x) a = e (π.residueFieldMap b₁ ((Scheme.residueFieldCongr h.symm).hom a))
        rw [hc]
        exact (he a).symm⟩
    have := congrArg (Scheme.SpecToEquivOfField (X.residueField x) B).symm hsig
    rw [Scheme.SpecToEquivOfField_symm_apply, Scheme.SpecToEquivOfField_symm_apply] at this
    exact this
  let L : Spec (.of (X.residueField x)) ⟶ pullback p π :=
    pullback.lift (X.fromSpecResidueField x) (Spec.map ε ≫ B₁.fromSpecResidueField b₁) hcond
  have hf : Scheme.SpecToEquivOfField (X.residueField x) X (X.fromSpecResidueField x) =
      ⟨x, 𝟙 (CommRingCat.of (X.residueField x))⟩ := by
    rw [Equiv.apply_eq_iff_eq_symm_apply, Scheme.SpecToEquivOfField_symm_apply]
    show X.fromSpecResidueField x =
      Spec.map (𝟙 (CommRingCat.of (X.residueField x))) ≫ X.fromSpecResidueField x
    rw [Spec.map_id, Category.id_comp]
  have hs : Scheme.SpecToEquivOfField (X.residueField x) B₁
      (Spec.map ε ≫ B₁.fromSpecResidueField b₁) = ⟨b₁, ε⟩ := by
    rw [Equiv.apply_eq_iff_eq_symm_apply, Scheme.SpecToEquivOfField_symm_apply]
  set s := Scheme.SpecToEquivOfField (X.residueField x) (pullback p π) L with hsdef
  have h1 := specToEquivOfField_comp L (pullback.fst p π)
  have h2 := specToEquivOfField_comp L (pullback.snd p π)
  rw [show L ≫ pullback.fst p π = X.fromSpecResidueField x from pullback.lift_fst _ _ _, hf] at h1
  rw [show L ≫ pullback.snd p π = Spec.map ε ≫ B₁.fromSpecResidueField b₁ from
    pullback.lift_snd _ _ _, hs] at h2
  obtain ⟨e1, he1⟩ := Scheme.SpecToEquivOfField_eq_iff.1 h1.symm
  obtain ⟨e2, he2⟩ := Scheme.SpecToEquivOfField_eq_iff.1 h2.symm
  have hinj : Function.Injective s.2.hom := RingHom.injective _
  refine ⟨s.1, e1, e2, ?_, ?_⟩
  · have he1' : Scheme.Hom.residueFieldMap (pullback.fst p π) s.1 ≫ s.2 =
        (Scheme.residueFieldCongr e1).hom ≫ 𝟙 (CommRingCat.of (X.residueField x)) := he1
    have : IsIso (Scheme.Hom.residueFieldMap (pullback.fst p π) s.1 ≫ s.2) := by
      rw [he1']; infer_instance
    exact isIso_of_isIso_comp_of_injective _ _ hinj this
  · have he2' : Scheme.Hom.residueFieldMap (pullback.snd p π) s.1 ≫ s.2 =
        (Scheme.residueFieldCongr e2).hom ≫ ε := he2
    have hε : IsIso ε := (ConcreteCategory.isIso_iff_bijective ε).2 e.bijective
    have : IsIso (Scheme.Hom.residueFieldMap (pullback.snd p π) s.1 ≫ s.2) := by
      rw [he2']; infer_instance
    exact isIso_of_isIso_comp_of_injective _ _ hinj this

/-! ### Sharp charts of an étale base change -/

open AlgebraizationChartAux in
/-- A sharp chart of `W` at a point `x` of `U` over a point `z` of `U ×_B B₁` with the residue
field of `b₁` gives a sharp chart of the étale base change. -/
private theorem exists_sharpChart_etale {k : Type u} [Field k]
    {B W B₁ W₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {π : B₁ ⟶ B} {g : W₁ ⟶ W} {f₁ : W₁ ⟶ B₁}
    {DW₁ : W₁.IdealSheafData} (hB : IsSNCBase sB DB) (hDW : IsReduced DW.subscheme)
    [Etale π] [IsAffine B₁] (h : IsEtaleBaseChange f DW π g f₁ DW₁) {w : W}
    (c : SharpChartOverBase sB DB f DW w)
    (z : (pullback (c.φ ≫ f) π : Scheme.{u}))
    (hz1 : (pullback.fst (c.φ ≫ f) π).base z = c.x)
    (hiso : IsIso ((pullback.snd (c.φ ≫ f) π).residueFieldMap z)) :
    ∃ (w₁ : W₁) (c₁ : SharpChartOverBase (π ≫ sB) (Mori.preimageDivisor π DB.supp) f₁ DW₁ w₁),
      g.base w₁ = w ∧ f₁.base w₁ = (pullback.snd (c.φ ≫ f) π).base z ∧
      (c.IsExact → c₁.IsExact) ∧ IsIso ((c₁.φ ≫ f₁).residueFieldMap c₁.x) := by
  classical
  have hcondΘ : (pullback.fst (c.φ ≫ f) π ≫ c.φ) ≫ f = pullback.snd (c.φ ≫ f) π ≫ π := by
    rw [Category.assoc]; exact pullback.condition
  let Θ : (pullback (c.φ ≫ f) π : Scheme.{u}) ⟶ W₁ :=
    h.isPullback.lift (pullback.fst (c.φ ≫ f) π ≫ c.φ) (pullback.snd (c.φ ≫ f) π) hcondΘ
  have hΘ1 : Θ ≫ g = pullback.fst (c.φ ≫ f) π ≫ c.φ := h.isPullback.lift_fst _ _ _
  have hΘ2 : Θ ≫ f₁ = pullback.snd (c.φ ≫ f) π := h.isPullback.lift_snd _ _ _
  have hgw : g.base (Θ.base z) = w := by
    have := congrArg (fun m => m.base z) hΘ1
    refine this.trans ?_
    show c.φ.base ((pullback.fst (c.φ ≫ f) π).base z) = w
    rw [hz1, c.φ_x]
  have hfw : f₁.base (Θ.base z) = (pullback.snd (c.φ ≫ f) π).base z :=
    congrArg (fun m => m.base z) hΘ2
  have hcz : (c.φ ≫ f).base ((pullback.fst (c.φ ≫ f) π).base z) =
      π.base ((pullback.snd (c.φ ≫ f) π).base z) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hπb : π.base (f₁.base (Θ.base z)) = f.base w := by
    rw [hfw, ← hcz, hz1]
    exact congrArg f.base c.φ_x
  obtain ⟨c₁, hV, hr, ι₁, eU, hφg', hφf', hu, hθ, hchi'⟩ :=
    etale_chart_data hB hDW h (Θ.base z) c.toToroidalChartOverBase
      ⟨c.x, by rw [hgw]; exact c.φ_x⟩
  have hφΘ : c₁.φ = eU.hom ≫ Θ := by
    refine h.isPullback.hom_ext ?_ ?_
    · rw [hφg', Category.assoc, hΘ1]
    · rw [hφf', Category.assoc, hΘ2]
  have hx₂ : eU.hom.base (eU.inv.base z) = z := congrArg (fun m => m.base z) eU.inv_hom_id
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : c₁.U ⟶ c.U, q₁ = eU.hom ≫ pullback.fst (c.φ ≫ f) π := ⟨_, rfl⟩
  have hq₁x : q₁.base (eU.inv.base z) = c.x := by
    rw [hq₁]
    show (pullback.fst (c.φ ≫ f) π).base (eU.hom.base (eU.inv.base z)) = c.x
    rw [hx₂, hz1]
  have hφx : c₁.φ.base (eU.inv.base z) = Θ.base z := by
    rw [hφΘ]
    show Θ.base (eU.hom.base (eU.inv.base z)) = Θ.base z
    rw [hx₂]
  have hchi : ∀ q : c.Q, q₁.appTop (ExactCriterionAux.chi c.toToroidalChartOverBase q) =
      ExactCriterionAux.chi c₁ (ι₁ q) := by
    intro q; rw [hq₁]; exact hchi' q
  have hsharp : IsSharpAddMonoid c₁.Q := by
    haveI : Subsingleton (AddUnits c.Q) := c.isSharpAddMonoid
    exact Function.Injective.subsingleton (f := AddUnits.map (ι₁.symm : c₁.Q →+ c.Q))
      (AddUnits.map_injective ι₁.symm.injective)
  have hnu : ∀ i : Fin c₁.r, f₁.base (Θ.base z) ∉ B₁.basicOpen (c₁.u i) := by
    intro i hi
    have hi' := hu (Fin.cast hr i)
    rw [show Fin.cast hr.symm (Fin.cast hr i) = i from Fin.ext rfl] at hi'
    rw [hi', Scheme.basicOpen_res] at hi
    have h2 : f₁.base (Θ.base z) ∈ B₁.basicOpen (π.app c.V (c.u (Fin.cast hr i))) := hi.2
    rw [← Scheme.preimage_basicOpen] at h2
    apply c.not_mem_basicOpen_u (Fin.cast hr i)
    have h3 : π.base (f₁.base (Θ.base z)) ∈ B.basicOpen (c.u (Fin.cast hr i)) := h2
    rwa [hπb] at h3
  have hmono : ∀ q' : c₁.Q, q' ≠ 0 → ¬ ExactCriterionAux.NV c₁ (eU.inv.base z) q' := by
    intro q' hq' hnv
    have hq : ι₁.symm q' ≠ 0 := fun h => hq' (by rw [← ι₁.apply_symm_apply q', h, map_zero])
    have h1 : ExactCriterionAux.NV c₁ (eU.inv.base z) (ι₁ (ι₁.symm q')) := by
      rwa [ι₁.apply_symm_apply]
    have h2 := (ExactCriterionAux.nv_of_comp_eq c.toToroidalChartOverBase c₁ q₁ (ι₁.symm q')
      (ι₁ (ι₁.symm q')) 1 (by rw [Units.val_one, one_mul]; exact hchi _) (eU.inv.base z)).1 h1
    rw [hq₁x] at h2
    exact c.not_mem_basicOpen_monomial _ hq h2
  let c₂ : SharpChartOverBase (π ≫ sB) (Mori.preimageDivisor π DB.supp) f₁ DW₁ (Θ.base z) :=
    { toToroidalChartOverBase := c₁
      x := eU.inv.base z
      φ_x := hφx
      isSharpAddMonoid := hsharp
      not_mem_basicOpen_u := hnu
      not_mem_basicOpen_monomial := fun q' hq' hnv => hmono q' hq' hnv }
  let εe : ULift.{u} (Fin c.r) ≃ ULift.{u} (Fin c₁.r) :=
    Equiv.ulift.trans ((finCongr hr.symm).trans Equiv.ulift.symm)
  have hrel : ∀ a, ι₁ (c.θ a) = c₁.θ (Finsupp.domCongr εe a) :=
    equiv_gen c.θ c₁.θ ι₁ εe (fun j => hθ j.down)
  have hexact : c.IsExact → c₂.IsExact := fun hex =>
    isExact_transfer c.θ c₁.θ ι₁ εe hrel hex
  have hres : IsIso ((c₁.φ ≫ f₁).residueFieldMap (eU.inv.base z)) := by
    have e1 : c₁.φ ≫ f₁ = eU.hom ≫ pullback.snd (c.φ ≫ f) π := hφf'
    rw [Scheme.Hom.residueFieldMap_congr e1, Scheme.residueFieldMap_comp]
    have h3 : ∀ z' : (pullback (c.φ ≫ f) π : Scheme.{u}), z' = z →
        IsIso ((pullback.snd (c.φ ≫ f) π).residueFieldMap z') := by
      rintro _ rfl; exact hiso
    haveI h4 := h3 _ hx₂
    haveI h5 : IsIso (Scheme.Hom.residueFieldMap eU.hom (eU.inv.base z)) :=
      Scheme.instIsIsoCommRingCatResidueFieldMapOfIsOpenImmersion eU.hom _
    haveI h6 : IsIso (Scheme.residueFieldCongr (congrArg (fun m => m.base (eU.inv.base z)) e1)).hom :=
      inferInstance
    have hAB : IsIso (Scheme.Hom.residueFieldMap (pullback.snd (c.φ ≫ f) π)
        (eU.hom.base (eU.inv.base z)) ≫ Scheme.Hom.residueFieldMap eU.hom (eU.inv.base z)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ h4 h5
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h6 hAB
  exact ⟨Θ.base z, c₂, hgw, hfw, hexact, hres⟩

/-! ### Non-monomial loci along étale morphisms -/

/-- If `D` is a reduced closed subscheme and `g` is smooth, then the scheme-theoretic preimage
`g⁻¹(D)` is already reduced, i.e. equal to its radical. -/
private theorem radical_comap_eq_comap_of_smooth {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- Monomiality over two bases whose structure morphisms to `k` agree. -/
private theorem isMonomialIdeal_iff_of_eq {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B B' X : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB' : B' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {DB' : Mori.Divisor B'} {f : X ⟶ B} {f' : X ⟶ B'}
    {DX : X.IdealSheafData} (N : X.IdealSheafData)
    (hf : f ≫ sB = f' ≫ sB') (hX : IsLogSmoothOver sB DB f DX)
    (hX' : IsLogSmoothOver sB' DB' f' DX) :
    IsMonomialIdeal sB DB f DX N ↔ IsMonomialIdeal sB' DB' f' DX N := by
  rw [hX.isMonomialIdeal_iff, hX'.isMonomialIdeal_iff]
  have key : ∀ (a b : X ⟶ Spec (.of k)), a = b →
      ((∀ V : X.affineOpens, letI := Mori.sectionAlgebra a V.1;
        ∀ δ ∈ Resolution.logDerivations a DX V, ∀ x ∈ N.ideal V, δ x ∈ N.ideal V) ↔
      (∀ V : X.affineOpens, letI := Mori.sectionAlgebra b V.1;
        ∀ δ ∈ Resolution.logDerivations b DX V, ∀ x ∈ N.ideal V, δ x ∈ N.ideal V)) := by
    rintro a b rfl; exact Iff.rfl
  exact key _ _ hf

/-- A point of an étale `W'` over `W₀` whose image lies outside the non-monomial locus of `N₀`
lies outside the non-monomial locus of the pulled-back ideal. -/
private theorem notMem_nonMonomialLocus_comap_etale {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B₀ W₀ B' W' : Scheme.{u}} {sB₀ : B₀ ⟶ Spec (.of k)} {D₀ : Mori.Divisor B₀}
    {f₀ : W₀ ⟶ B₀} {DW₀ : W₀.IdealSheafData} {s' : B' ⟶ Spec (.of k)} {D' : Mori.Divisor B'}
    {f' : W' ⟶ B'} (hW₀ : IsLogSmoothOver sB₀ D₀ f₀ DW₀) (h : W' ⟶ W₀) [Etale h]
    (hW' : IsLogSmoothOver s' D' f' (DW₀.comap h).radical)
    (hs : f' ≫ s' = (h ≫ f₀) ≫ sB₀) (N₀ : W₀.IdealSheafData) (w'' : W')
    (hw : h.base w'' ∉ nonMonomialLocus sB₀ D₀ f₀ DW₀ N₀) :
    w'' ∉ nonMonomialLocus s' D' f' (DW₀.comap h).radical (N₀.comap h) := by
  classical
  haveI : IsReduced DW₀.subscheme := hW₀.isReduced
  simp only [nonMonomialLocus, Set.mem_setOf_eq, not_forall, not_not] at hw
  obtain ⟨O, hOw, hO⟩ := hw
  intro hN
  let O' : W'.Opens := h ⁻¹ᵁ O
  have hw' : w'' ∈ O' := hOw
  refine hN O' hw' ?_
  let e : O'.toScheme ⟶ W₀ := O'.ι ≫ h
  let O₂ : W₀.Opens := ⟨Set.range e.base, (isOpenMap_of_etale e).isOpen_range⟩
  have hO₂ : O₂ ≤ O := by
    rintro _ ⟨z, rfl⟩
    exact z.2
  have h2 : IsMonomialIdeal sB₀ D₀ (O₂.ι ≫ f₀) (DW₀.comap O₂.ι) (N₀.comap O₂.ι) :=
    isMonomialIdeal_of_cover (G := fun _ : Unit => O) O₂
      (fun x hx => TopologicalSpace.Opens.mem_iSup.2 ⟨(), hO₂ hx⟩) (fun _ => hO)
  have h3 := (isMonomialIdeal_comap_iff_of_etale hW₀ e O₂ rfl N₀).2 h2
  have hradE : (DW₀.comap e).radical = DW₀.comap e := radical_comap_eq_comap_of_smooth DW₀ e
  have hradH : (DW₀.comap h).radical = DW₀.comap h := radical_comap_eq_comap_of_smooth DW₀ h
  have hD : ((DW₀.comap h).comap O'.ι) = DW₀.comap e :=
    (Scheme.IdealSheafData.comap_comp DW₀ O'.ι h).symm
  have hN₀ : ((N₀.comap h).comap O'.ι) = N₀.comap e :=
    (Scheme.IdealSheafData.comap_comp N₀ O'.ι h).symm
  have hW_e : IsLogSmoothOver sB₀ D₀ (e ≫ f₀) (DW₀.comap e) := by
    have := hW₀.comp_of_smooth e
    rwa [hradE] at this
  have hW'' : IsLogSmoothOver s' D' (O'.ι ≫ f') (DW₀.comap e) := by
    have := hW'.comp_of_smooth O'.ι
    rw [hradH, hD] at this
    rwa [hradE] at this
  rw [hradH, hD, hN₀]
  rw [hradE] at h3
  refine (isMonomialIdeal_iff_of_eq _ ?_ hW_e hW'').1 h3
  show ((O'.ι ≫ h) ≫ f₀) ≫ sB₀ = (O'.ι ≫ f') ≫ s'
  rw [Category.assoc O'.ι f' s', hs]
  simp only [Category.assoc]

/-- Étale morphisms are locally quasi-finite. -/
private theorem locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h := HasRingHomProperty.appLE (P := @Etale) f (inferInstance : Etale f) U V e
  letI := (f.appLE U V e).hom.toAlgebra
  haveI : Algebra.Etale Γ(Y, U) Γ(X, V) := h
  haveI : Algebra.FormallyUnramified Γ(Y, U) Γ(X, V) := inferInstance
  haveI : Algebra.EssFiniteType Γ(Y, U) Γ(X, V) := inferInstance
  haveI : Algebra.QuasiFinite Γ(Y, U) Γ(X, V) := inferInstance
  exact this

/-- The fibres of an étale morphism contain no proper specialization. -/
private theorem etale_fibre_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x x' : X)
    (h : f.base x = f.base x') (hs : x ⤳ x') : x = x' := by
  haveI := locallyQuasiFinite_of_etale f
  have hd := f.isDiscrete_preimage_singleton (f.base x')
  haveI h1 : DiscreteTopology (f.base ⁻¹' {f.base x'}) := hd.1
  have hx : x ∈ f.base ⁻¹' {f.base x'} := h
  have hx' : x' ∈ f.base ⁻¹' {f.base x'} := rfl
  have h2 : (⟨x, hx⟩ : f.base ⁻¹' {f.base x'}) ⤳ ⟨x', hx'⟩ :=
    (Topology.IsInducing.subtypeVal.specializes_iff).1 hs
  have h3 : (⟨x', hx'⟩ : f.base ⁻¹' {f.base x'}) ∈
      closure {(⟨x, hx⟩ : f.base ⁻¹' {f.base x'})} := specializes_iff_mem_closure.1 h2
  rw [(isClosed_discrete _).closure_eq] at h3
  exact (congrArg Subtype.val (Set.mem_singleton_iff.1 h3)).symm

/-! ### Tameness at the points of the fibre -/

private theorem paste_aux {B W B₀ W₀ B₁ W₁ W' : Scheme.{u}} (f : W ⟶ B) (π : B₁ ⟶ B)
    (β₀ : B₀ ⟶ B) (g₀ : W₀ ⟶ W) (f₀ : W₀ ⟶ B₀)
    (g : W₁ ⟶ W) (f₁ : W₁ ⟶ B₁) (hbc₁ : IsPullback g f₁ f π)
    (hcomm : g₀ ≫ f = f₀ ≫ β₀)
    (h : W' ⟶ W₀) (g' : W' ⟶ W₁) (hW' : IsPullback h g' g₀ g) (f' : W' ⟶ pullback β₀ π)
    (hf'₁ : f' ≫ pullback.fst β₀ π = h ≫ f₀)
    (hf'₂ : f' ≫ pullback.snd β₀ π = g' ≫ f₁) :
    IsPullback h f' f₀ (pullback.fst β₀ π) := by
  have H1 : IsPullback (g' ≫ f₁) h π (g₀ ≫ f) := hW'.flip.paste_horiz hbc₁.flip
  have H2 : IsPullback (f' ≫ pullback.snd β₀ π) h π (f₀ ≫ β₀) := by
    rw [hf'₂, ← hcomm]; exact H1
  exact (IsPullback.of_right H2 hf'₁ (IsPullback.of_hasPullback β₀ π).flip).flip

private theorem isSeparable_aux {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] : Algebra.IsSeparable K L := by
  haveI : PerfectField K := PerfectField.ofCharZero
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- A point of the fibre over `b` over which there is an exact sharp chart whose point has a
residue field finite over `κ(b)` is tame for `𝒦 𝒪_{W₀}`. -/
private theorem isTameAt_of_good {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B₀ W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB₀ : B₀ ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {f : W ⟶ B}
    [QuasiCompact f] {DW : W.IdealSheafData} {β₀ : B₀ ⟶ B} {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀}
    {DW₀ : W₀.IdealSheafData} {K : W.IdealSheafData}
    (hK : IsLogDSaturated f DW K) (hW : IsLogSmoothOver sB DB f DW)
    (hβ₀ : IsBaseModification sB sB₀ DB D₀ β₀)
    (hbc₀ : IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀) (b : B)
    (hb : ∀ w₀ ∈ nonMonomialLocus sB₀ D₀ f₀ DW₀ (K.comap g₀),
      (f₀ ≫ β₀).base w₀ ⤳ b → (f₀ ≫ β₀).base w₀ = b)
    (w₀ : W₀) (hw₀ : (f₀ ≫ β₀).base w₀ = b)
    (c : SharpChartOverBase sB DB f DW (g₀.base w₀)) (hc : c.IsExact)
    (hfin : ((c.φ ≫ f).residueFieldMap c.x).hom.Finite) :
    IsTameAt f₀ DW₀ (K.comap g₀) w₀ := by
  classical
  have hcomm : g₀ ≫ f = f₀ ≫ β₀ := comm_of_isNormalizedBaseChange hbc₀
  have hB := hβ₀.isSNCBase
  have hB₀ := hβ₀.isSNCBase_source
  haveI : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  set p := c.φ ≫ f with hp
  have hpx : p.base c.x = b := by
    show f.base (c.φ.base c.x) = b
    rw [c.φ_x]
    exact (congrArg (fun m => m.base w₀) hcomm).trans hw₀
  haveI hchar : CharZero (B.residueField (p.base c.x)) := by
    let φk : CommRingCat.of k ⟶ B.residueField (p.base c.x) :=
      (Scheme.Spec.residueFieldIsoOfField (sB.base (p.base c.x))).inv ≫
        sB.residueFieldMap (p.base c.x)
    letI : Algebra k (B.residueField (p.base c.x)) := φk.hom.toAlgebra
    exact charZero_of_injective_algebraMap (RingHom.injective φk.hom)
  letI : Algebra (B.residueField (p.base c.x)) (c.U.residueField c.x) :=
    (p.residueFieldMap c.x).hom.toAlgebra
  haveI : FiniteDimensional (B.residueField (p.base c.x)) (c.U.residueField c.x) := hfin
  haveI : Algebra.IsSeparable (B.residueField (p.base c.x)) (c.U.residueField c.x) :=
    isSeparable_aux
  obtain ⟨B₁, π, b₁, hπb, hét, haff, hconn, e, he⟩ :=
    exists_etale_isAffine_connectedSpace_residueField_ringEquiv (B := B) (p.base c.x)
      (c.U.residueField c.x)
  haveI := hét
  haveI := haff
  haveI := hconn
  obtain ⟨z, hz1, hz2, hiso1, hiso2⟩ := exists_pullback_point p π c.x b₁ hπb e (fun a => he a)
  have hbc₁ : IsEtaleBaseChange f DW π (pullback.fst f π) (pullback.snd f π)
      (DW.comap (pullback.fst f π)).radical := ⟨IsPullback.of_hasPullback f π, rfl⟩
  obtain ⟨w₁, c₁, hgw₁, hfw₁, hex₁, hκ₁⟩ :=
    exists_sharpChart_etale hB hW.isReduced hbc₁ c z hz1 hiso2
  have hW₁ := hbc₁.isLogSmoothOver hB hW
  have hK₁ := hbc₁.isLogDSaturated_comap hB hW hK
  have hβ₁ := hβ₀.pullback_snd_of_etale π
  have hcond' : (pullback.fst g₀ (pullback.fst f π) ≫ f₀) ≫ β₀ =
      (pullback.snd g₀ (pullback.fst f π) ≫ pullback.snd f π) ≫ π := by
    rw [Category.assoc, Category.assoc, ← hcomm, ← Category.assoc, pullback.condition,
      Category.assoc, hbc₁.isPullback.w]
  let f' : (pullback g₀ (pullback.fst f π) : Scheme.{u}) ⟶ pullback β₀ π :=
    pullback.lift (pullback.fst g₀ (pullback.fst f π) ≫ f₀)
      (pullback.snd g₀ (pullback.fst f π) ≫ pullback.snd f π) hcond'
  have hf'₁ : f' ≫ pullback.fst β₀ π = pullback.fst g₀ (pullback.fst f π) ≫ f₀ :=
    pullback.lift_fst _ _ _
  have hf'₂ : f' ≫ pullback.snd β₀ π = pullback.snd g₀ (pullback.fst f π) ≫ pullback.snd f π :=
    pullback.lift_snd _ _ _
  have hbc' := IsNormalizedBaseChange.of_isEtaleBaseChange hβ₀ hbc₁ hbc₀
    (IsPullback.of_hasPullback g₀ (pullback.fst f π)) hf'₁ hf'₂
  have hW₀ : IsLogSmoothOver sB₀ D₀ f₀ DW₀ := hbc₀.isLogSmoothOver hW hβ₀
  have hW' := hbc'.isLogSmoothOver hW₁ hβ₁
  have hKeq : (K.comap g₀).comap (pullback.fst g₀ (pullback.fst f π)) =
      (K.comap (pullback.fst f π)).comap (pullback.snd g₀ (pullback.fst f π)) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  have hb₁ : (pullback.snd f π).base w₁ = b₁ := hfw₁.trans hz2
  have hπb₁ : π.base b₁ = b := hπb.trans hpx
  have hN₁ : ∀ w'' ∈ nonMonomialLocus (pullback.snd β₀ π ≫ π ≫ sB)
      (Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp) f'
      (DW₀.comap (pullback.fst g₀ (pullback.fst f π))).radical
      ((K.comap (pullback.fst f π)).comap (pullback.snd g₀ (pullback.fst f π))),
      (pullback.snd f π).base ((pullback.snd g₀ (pullback.fst f π)).base w'') ⤳
        (pullback.snd f π).base w₁ →
      (pullback.snd f π).base ((pullback.snd g₀ (pullback.fst f π)).base w'') =
        (pullback.snd f π).base w₁ := by
    intro w'' hN hspec
    by_contra hne
    have hpt : (f₀ ≫ β₀).base ((pullback.fst g₀ (pullback.fst f π)).base w'') =
        π.base ((pullback.snd f π).base ((pullback.snd g₀ (pullback.fst f π)).base w'')) := by
      rw [← hcomm]
      have h1 := congrArg (fun m => m.base w'')
        (pullback.condition (f := g₀) (g := pullback.fst f π))
      have h2 := congrArg (fun m => m.base ((pullback.snd g₀ (pullback.fst f π)).base w''))
        hbc₁.isPullback.w
      simp only [Scheme.Hom.comp_apply] at h1 h2 ⊢
      rw [h1, h2]
    have hπeq : π.base ((pullback.snd f π).base ((pullback.snd g₀ (pullback.fst f π)).base w'')) ≠
        b := by
      intro heq
      apply hne
      refine etale_fibre_eq π _ _ ?_ hspec
      rw [heq, hb₁, hπb₁]
    have hspec' := hspec.map π.continuous
    rw [hb₁, hπb₁] at hspec'
    have hnotN : (pullback.fst g₀ (pullback.fst f π)).base w'' ∉
        nonMonomialLocus sB₀ D₀ f₀ DW₀ (K.comap g₀) := fun hmem =>
      hπeq (hpt.symm.trans (hb _ hmem (by rw [hpt]; exact hspec')))
    have hs : f' ≫ (pullback.snd β₀ π ≫ π ≫ sB) =
        (pullback.fst g₀ (pullback.fst f π) ≫ f₀) ≫ sB₀ := by
      have key := congrArg (fun m => m ≫ sB) hcond'
      simp only [Category.assoc] at key
      rw [← hβ₀.comp_eq, ← Category.assoc, hf'₂]
      simp only [Category.assoc]
      exact key.symm
    have := notMem_nonMonomialLocus_comap_etale hW₀ (pullback.fst g₀ (pullback.fst f π)) hW' hs
      (K.comap g₀) w'' hnotN
    rw [hKeq] at this
    exact this hN
  obtain ⟨w₀', hw₀'1, hw₀'2⟩ := Scheme.Pullback.exists_preimage_pullback (f := g₀)
    (g := pullback.fst f π) w₀ w₁ hgw₁.symm
  have htame := IsLogDSaturated.isTameAt_comap_of_isNormalizedBaseChange hW₁ hK₁ hβ₁ hbc' hN₁
    c₁ (hex₁ hc) hκ₁ w₀' hw₀'2
  haveI : Etale (pullback.fst β₀ π) := inferInstance
  haveI : IsIntegral (pullback β₀ π : Scheme.{u}) := hβ₁.isSNCBase_source.isVariety.toIsIntegral
  haveI : ConnectedSpace (pullback β₀ π : Scheme.{u}) := inferInstance
  have hbcd : IsEtaleBaseChange f₀ DW₀ (pullback.fst β₀ π) (pullback.fst g₀ (pullback.fst f π)) f'
      (DW₀.comap (pullback.fst g₀ (pullback.fst f π))).radical :=
    ⟨paste_aux f π β₀ g₀ f₀ (pullback.fst f π) (pullback.snd f π) hbc₁.isPullback hcomm
      (pullback.fst g₀ (pullback.fst f π)) (pullback.snd g₀ (pullback.fst f π))
      (IsPullback.of_hasPullback g₀ (pullback.fst f π)) f' hf'₁ hf'₂, rfl⟩
  rw [← hKeq] at htame
  have := hbcd.isTameAt_of_isTameAt_comap hB₀ htame
  rwa [hw₀'1] at this

/-! ### Tame neighbourhoods of the points of the fibre -/

/-- Every point of the fibre over `b` has an open neighbourhood on which `𝒦 𝒪_{W₁}` becomes
monomial after every base modification swallowing a proper closed subset of `B₀`. -/
private theorem exists_open_monomial_of_fibre_point {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B₀ W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB₀ : B₀ ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {f : W ⟶ B}
    [QuasiCompact f] {DW : W.IdealSheafData} {β₀ : B₀ ⟶ B} {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀}
    {DW₀ : W₀.IdealSheafData} {K : W.IdealSheafData}
    (hK : IsLogDSaturated f DW K) (hW : IsLogSmoothOver sB DB f DW)
    (hexact : ∀ w : W, IsExactAt sB DB f DW w) (hβ₀ : IsBaseModification sB sB₀ DB D₀ β₀)
    (hbc₀ : IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀) (b : B)
    (hb : ∀ w₀ ∈ nonMonomialLocus sB₀ D₀ f₀ DW₀ (K.comap g₀),
      (f₀ ≫ β₀).base w₀ ⤳ b → (f₀ ≫ β₀).base w₀ = b)
    (y : W₀) (hy : (f₀ ≫ β₀).base y = b) :
    ∃ (O : W₀.Opens) (Z : Set B₀), y ∈ O ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (B₁ : Scheme.{u}) (sB₁ : B₁ ⟶ Spec (.of k)) (D₁ : Mori.Divisor B₁) (β₁ : B₁ ⟶ B₀),
        IsBaseModification sB₀ sB₁ D₀ D₁ β₁ → β₁.base ⁻¹' Z ⊆ (D₁.supp : Set B₁) →
        ∀ (W₁ : Scheme.{u}) (g₁ : W₁ ⟶ W₀) (f₁ : W₁ ⟶ B₁) (DW₁ : W₁.IdealSheafData),
          IsNormalizedBaseChange f₀ DW₀ β₁ D₁ g₁ f₁ DW₁ →
            IsMonomialIdeal sB₁ D₁ ((g₁ ⁻¹ᵁ O).ι ≫ f₁) (DW₁.comap (g₁ ⁻¹ᵁ O).ι)
              (((K.comap g₀).comap g₁).comap (g₁ ⁻¹ᵁ O).ι) := by
  obtain ⟨y', hyy', hy', c, hc, hfin⟩ := exists_good_point hW hexact hβ₀ hbc₀ b y hy
  have htame := isTameAt_of_good hK hW hβ₀ hbc₀ b hb y' hy' c hc hfin
  obtain ⟨O₁, e, he, ⟨o, ho⟩, Z, hZc, hZne, n, gs, hgen, hgs⟩ := htame
  haveI := he
  have hW₀ : IsLogSmoothOver sB₀ D₀ f₀ DW₀ := hbc₀.isLogSmoothOver hW hβ₀
  let O : W₀.Opens := ⟨Set.range e.base, (isOpenMap_of_etale e).isOpen_range⟩
  refine ⟨O, Z, ?_, hZc, hZne, ?_⟩
  · exact hyy'.mem_open O.isOpen ⟨o, ho⟩
  · intro B₁ sB₁ D₁ β₁ hβ₁ hZ W₁ g₁ f₁ DW₁ hbc₁
    exact IsMonomialIdeal.of_isTameData_of_isNormalizedBaseChange hW₀ hβ₁ hbc₁ e Z gs hgen hgs hZ
      O rfl

end LocalStepAux

end LocalStepAux

/-- **The local step of monomialization at a point of the base.** Let `(W, D_W, f)` be a log
smooth `B`-scheme over an algebraically closed field of characteristic `0`, exact at every point,
with `f` quasi-compact, and `𝒦` a `𝒟`-saturated ideal on `W`. Let `β₀ : (B₀, D₀) ⟶ (B, D_B)` be a
base modification with base change `(W₀, D_{W₀}, f₀)`, `g₀ : W₀ ⟶ W`, and let `b ∈ B` be such that
no point of `N(𝒦 𝒪_{W₀})` lies over a generization `b' ≠ b` of `b`. Then there are an open
neighbourhood `V` of `b` and a proper closed subset `Z ⊊ B₀` such that for every base modification
`β₁ : (B₁, D₁) ⟶ (B₀, D₀)` with `β₁⁻¹(Z) ⊆ D₁` and every base change `(W₁, D_{W₁}, f₁)`,
`g₁ : W₁ ⟶ W₀` of `W₀` along `β₁`, the ideal `𝒦 𝒪_{W₁}` is monomial on the preimage of `V`
in `W₁`. -/
@[mmp "lem_tzn1_or_local_step"]
public theorem IsLogDSaturated.exists_forall_isMonomialIdeal_preimage {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B₀ W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB₀ : B₀ ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {f : W ⟶ B}
    [QuasiCompact f] {DW : W.IdealSheafData} {β₀ : B₀ ⟶ B} {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀}
    {DW₀ : W₀.IdealSheafData} {K : W.IdealSheafData}
    (hK : IsLogDSaturated f DW K) (hW : IsLogSmoothOver sB DB f DW)
    (hexact : ∀ w : W, IsExactAt sB DB f DW w) (hβ₀ : IsBaseModification sB sB₀ DB D₀ β₀)
    (hbc₀ : IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀) (b : B)
    (hb : ∀ w₀ ∈ nonMonomialLocus sB₀ D₀ f₀ DW₀ (K.comap g₀),
      (f₀ ≫ β₀).base w₀ ⤳ b → (f₀ ≫ β₀).base w₀ = b) :
    ∃ (V : B.Opens) (Z : Set B₀), b ∈ V ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (B₁ : Scheme.{u}) (sB₁ : B₁ ⟶ Spec (.of k)) (D₁ : Mori.Divisor B₁) (β₁ : B₁ ⟶ B₀),
        IsBaseModification sB₀ sB₁ D₀ D₁ β₁ → β₁.base ⁻¹' Z ⊆ (D₁.supp : Set B₁) →
        ∀ (W₁ : Scheme.{u}) (g₁ : W₁ ⟶ W₀) (f₁ : W₁ ⟶ B₁) (DW₁ : W₁.IdealSheafData),
          IsNormalizedBaseChange f₀ DW₀ β₁ D₁ g₁ f₁ DW₁ →
            IsMonomialIdeal sB₁ D₁ (((f₁ ≫ β₁ ≫ β₀) ⁻¹ᵁ V).ι ≫ f₁)
              (DW₁.comap ((f₁ ≫ β₁ ≫ β₀) ⁻¹ᵁ V).ι)
              (((K.comap g₀).comap g₁).comap ((f₁ ≫ β₁ ≫ β₀) ⁻¹ᵁ V).ι) := by
  classical
  have hcomm : g₀ ≫ f = f₀ ≫ β₀ := LocalStepAux.comm_of_isNormalizedBaseChange hbc₀
  obtain ⟨hqcg, -⟩ := LocalStepAux.isClosedMap_of_isNormalizedBaseChange hβ₀ hbc₀
  haveI : QuasiCompact (f₀ ≫ β₀) := by rw [← hcomm]; infer_instance
  have hfib : IsCompact ((f₀ ≫ β₀).base ⁻¹' {b}) :=
    Scheme.Hom.isCompact_preimage_singleton _ b
  have hloc := LocalStepAux.exists_open_monomial_of_fibre_point hK hW hexact hβ₀ hbc₀ b hb
  choose! O Z hyO hZc hZne hmono using hloc
  obtain ⟨t, htsub, htfin, htcov⟩ := hfib.elim_finite_subcover_image
    (b := (f₀ ≫ β₀).base ⁻¹' {b}) (c := fun y => (O y : Set W₀)) (fun y _ => (O y).isOpen)
    (fun y hy => Set.mem_iUnion₂.2 ⟨y, hy, hyO y hy⟩)
  haveI : IsIntegral B₀ := hβ₀.isSNCBase_source.isVariety.toIsIntegral
  have hZbc : IsClosed (⋃ y ∈ t, Z y) :=
    htfin.isClosed_biUnion fun y hy => hZc y (htsub hy)
  have hZbne : (⋃ y ∈ t, Z y) ≠ Set.univ :=
    LocalStepAux.biUnion_ne_univ t htfin Z (fun y hy => hZc y (htsub hy))
      (fun y hy => hZne y (htsub hy))
  have hW₀ : IsLogSmoothOver sB₀ D₀ f₀ DW₀ := hbc₀.isLogSmoothOver hW hβ₀
  obtain ⟨O0, hO0, hO0mono⟩ :=
    exists_opens_eq_compl_nonMonomialLocus_isMonomialIdeal sB₀ D₀ f₀ DW₀ (K.comap g₀)
  set F : Set W₀ := ((O0 : Set W₀) ∪ ⋃ y ∈ t, (O y : Set W₀))ᶜ with hF
  have hFc : IsClosed F :=
    (O0.isOpen.union (isOpen_biUnion fun y _ => (O y).isOpen)).isClosed_compl
  have hbV : b ∉ closure ((f₀ ≫ β₀) '' F) := by
    refine notMem_closure_image_of_forall_specializes (f₀ ≫ β₀) hFc fun b' hb' hmem => ?_
    obtain ⟨w, hwF, hwb'⟩ := hmem
    by_cases hbb : b' = b
    · subst hbb
      have : w ∈ (f₀ ≫ β₀).base ⁻¹' {b'} := hwb'
      obtain ⟨y, hy, hwy⟩ := Set.mem_iUnion₂.1 (htcov this)
      exact hwF (Or.inr (Set.mem_iUnion₂.2 ⟨y, hy, hwy⟩))
    · have hwN : w ∉ nonMonomialLocus sB₀ D₀ f₀ DW₀ (K.comap g₀) := fun hN =>
        hbb ((hwb' ▸ hb w hN (hwb' ▸ hb')))
      apply hwF
      left
      have : w ∈ (nonMonomialLocus sB₀ D₀ f₀ DW₀ (K.comap g₀))ᶜ := hwN
      rw [← hO0] at this
      exact this
  let V : B.Opens := ⟨(closure ((f₀ ≫ β₀) '' F))ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨V, ⋃ y ∈ t, Z y, hbV, hZbc, hZbne, ?_⟩
  intro B₁ sB₁ D₁ β₁ hβ₁ hZ W₁ g₁ f₁ DW₁ hbc₁
  have hcomm₁ : g₁ ≫ f₀ = f₁ ≫ β₁ := LocalStepAux.comm_of_isNormalizedBaseChange hbc₁
  let G : Option t → W₁.Opens
    | none => g₁ ⁻¹ᵁ O0
    | some y => g₁ ⁻¹ᵁ O y.1
  refine LocalStepAux.isMonomialIdeal_of_cover G _ ?_ ?_
  · intro w hw
    have hw' : (f₁ ≫ β₁ ≫ β₀).base w ∈ V := hw
    have h1 : f₁ ≫ β₁ ≫ β₀ = g₁ ≫ f₀ ≫ β₀ := by
      rw [← Category.assoc, ← hcomm₁, Category.assoc]
    rw [h1] at hw'
    have hwF : g₁.base w ∉ F := by
      intro hwF
      exact hw' (subset_closure ⟨g₁.base w, hwF, rfl⟩)
    rw [hF, Set.mem_compl_iff, not_not] at hwF
    rcases hwF with h | h
    · exact (TopologicalSpace.Opens.mem_iSup).2 ⟨none, h⟩
    · obtain ⟨y, hy, hwy⟩ := Set.mem_iUnion₂.1 h
      exact (TopologicalSpace.Opens.mem_iSup).2 ⟨some ⟨y, hy⟩, hwy⟩
  · intro i
    rcases i with _ | ⟨y, hy⟩
    · exact IsMonomialIdeal.comap_preimage_of_isNormalizedBaseChange hO0mono hW₀ hβ₁ hbc₁
    · exact hmono y (htsub hy) B₁ sB₁ D₁ β₁ hβ₁
        (fun z hz => hZ (Set.mem_iUnion₂.2 ⟨y, hy, hz⟩)) W₁ g₁ f₁ DW₁ hbc₁

end MMP
