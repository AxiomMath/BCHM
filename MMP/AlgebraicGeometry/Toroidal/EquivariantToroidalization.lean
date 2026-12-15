module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.IsToroidal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.BaseBoundary
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.BoundaryCodimOne
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.DenseComplBoundary
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjectiveComp
public import MMP.AlgebraicGeometry.Resolution.Principalization.ResolutionPrincipalization
public import MMP.AlgebraicGeometry.Resolution.DivisorTuple.TransformationSequence
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverQuasiProjective
public import MMP.AlgebraicGeometry.Pullbacks.MainComponentIso
public import MMP.AlgebraicGeometry.Pullbacks.MainComponentVariety
public import MMP.AlgebraicGeometry.Pullbacks.MainComponentProjective
public import MMP.AlgebraicGeometry.Pullbacks.MainComponentDominant
public import MMP.AlgebraicGeometry.Toroidal.MainComponentAutomorphismInvariance
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.ProjectiveSpace.PglEquivariantEmbedding
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModificationComp
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.CoarseDatumExists
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.MainComponent
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReductionAutInvariant
import all MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStep
public import MMP.AlgebraicGeometry.ProjectiveSpace.ProjComparison
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartCoordWeight
import all MMP.AlgebraicGeometry.Toroidal.Chart.Rank
import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartIndependence
import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionAux
public import MMP.AlgebraicGeometry.Toroidal.Torification.CommutingGroupAction
public import MMP.AlgebraicGeometry.GoodQuotient.GroupActionDescends
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Equivariant
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.EquivariantBoundary
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
import all MMP.AlgebraicGeometry.Toroidal.Action.StableSubmanifoldSimple
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Existence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.CentresOverSupport
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.FreeOffCentres
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Irreducible
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.UntouchedOpen
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.NormalQuasiProjective
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Projective
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Birational
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Boundary
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Projective
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.SurjectiveProjection
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Divisor.IdealSheafRestrictOpen
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.RelativeParameters
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.SmoothOverSncBase
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.StrictSmooth
public import MMP.AlgebraicGeometry.ProjectiveSpace.ProjComparison

/-!
# Equivariant toroidalization of morphisms

Let `g : Z → B` be a surjective projective morphism of projective varieties over an algebraically
closed field `k` of characteristic zero, let a finite group `G` act on `Z` by automorphisms `γ`
with `g ∘ γ = g`, let `Δ ⊊ Z` be a `G`-stable closed subset and `Z_B ⊊ B` a closed subset.
Then there are

* an SNC base `(B', D_{B'})` with `B'` projective and a projective birational
  `β : B' → B` with `β⁻¹(Z_B) ⊆ D_{B'}` and `Ex(β) ⊆ D_{B'}`;
* a normal projective variety `Z'` with an action of `G`, a `G`-equivariant projective
  birational `ζ : Z' → Z` and a `G`-invariant `g' : Z' → B'` with `g ∘ ζ = β ∘ g'`;
* a `G`-stable reduced divisor `D_{Z'} ⊊ Z'` containing `ζ⁻¹(Δ)` and `g'⁻¹(D_{B'})`,

such that `(Z', D_{Z'}, g')` is a log smooth `B'`-scheme and `g'` is toroidal with respect to
`(D_{Z'}, D_{B'})`.

## Main results

* `exists_equivariant_toroidalization`: a surjective projective morphism of projective varieties
  over an algebraically closed field of characteristic zero, invariant under a finite group
  acting on its source, becomes a toroidal log smooth morphism invariant under the group after a
  projective birational modification of the target to an SNC base and an equivariant projective
  birational modification of the source.

## Implementation notes

* The varieties are `k`-schemes: `B` has structure morphism `sB`, and `Z`, `B'`, `Z'` are
  `k`-schemes through `g ≫ sB`, `β ≫ sB` and `g' ≫ β ≫ sB`. All morphisms are then morphisms
  over `k`; in particular the automorphisms of `Z` over `B` are automorphisms over `k`.
  The base field is any algebraically closed field of characteristic zero, not only `ℂ`.
* An action of `G` on a scheme `V` is a group homomorphism `G →* Aut V`. Equivariance of
  `ζ` is `(ρ' γ) ≫ ζ = ζ ≫ (ρ γ)` and invariance of `g'` is `(ρ' γ) ≫ g' = g'`.
* Projectivity of morphisms is `AlgebraicGeometry.IsProjective`; projective varieties are
  `Mori.IsProjectiveVariety`, birational morphisms `Mori.IsBirationalMorphism`, and the
  exceptional set is `Mori.exceptionalSet`.
* The reduced divisor `D_{Z'}` is a Weil divisor with all coefficients `0` or `1`; it is then
  of pure codimension one, its support being a finite union of prime divisors. The boundary of
  the log smooth `B'`-scheme is the reduced closed subscheme on its support,
  `Mori.DivisorWithCoeffs.suppIdeal`. `G`-stability of closed subsets is stated through
  preimages, which for a group action is the same as through images.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00], Theorem 2.1
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace MMP

/-! ### Birational composites -/

/-- A dominant morphism which is an open immersion on a dense open is birational. -/
private theorem tzeq_isBirationalMorphism_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] (U : X.Opens) (hU : Dense (U : Set X)) [IsOpenImmersion (U.ι ≫ f)] :
    Mori.IsBirationalMorphism f := by
  have hd : Dense ((U.ι ≫ f).opensRange : Set Y) := by
    rw [Scheme.Hom.coe_opensRange, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.Opens.range_ι]
    exact f.denseRange.dense_image f.continuous hU
  let e : X.PartialIso Y :=
    { source := U
      dense_source := hU
      target := (U.ι ≫ f).opensRange
      dense_target := hd
      iso := (U.ι ≫ f).isoOpensRange }
  refine ⟨e, ?_⟩
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨U, hU, le_rfl, le_top, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, e, Scheme.Hom.isoOpensRange_hom_ι]
  exact (Scheme.homOfLE_ι_assoc _ _ _).trans
    (by rw [Scheme.topIso_hom]; exact (Scheme.homOfLE_ι_assoc _ _ _).symm)

/-- A birational morphism is an open immersion on a dense open. -/
private theorem tzeq_exists_isOpenImmersion_of_isBirationalMorphism {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : Mori.IsBirationalMorphism f) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsOpenImmersion (U.ι ≫ f) := by
  obtain ⟨e, he⟩ := hf
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  simp only [Scheme.PartialMap.restrict_hom] at h
  have he' : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  refine ⟨W, hW, ?_⟩
  have : W.ι ≫ f = X.homOfLE hWf ≫ f.toPartialMap.hom := by
    change W.ι ≫ f = (X.homOfLE (le_top : W ≤ ⊤) ≫ X.topIso.hom) ≫ f
    simp only [Scheme.topIso_hom, Scheme.homOfLE_ι]
  rw [this, ← h]
  infer_instance

/-- A composite of birational morphisms out of an irreducible scheme is birational. -/
private theorem tzeq_isBirationalMorphism_comp {X Y Z : Scheme.{u}} [IrreducibleSpace X]
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Mori.IsBirationalMorphism f) (hg : Mori.IsBirationalMorphism g) :
    Mori.IsBirationalMorphism (f ≫ g) := by
  have := hf.isDominant
  have := hg.isDominant
  obtain ⟨U₁, hU₁, h₁⟩ := tzeq_exists_isOpenImmersion_of_isBirationalMorphism hf
  obtain ⟨U₂, hU₂, h₂⟩ := tzeq_exists_isOpenImmersion_of_isBirationalMorphism hg
  let U : X.Opens := U₁ ⊓ f ⁻¹ᵁ U₂
  have hne : (U : Set X).Nonempty := by
    obtain ⟨x₀⟩ := (IrreducibleSpace.isIrreducible_univ X).nonempty
    have : Nonempty Y := ⟨f x₀⟩
    have hd : Dense (f '' U₁) := f.denseRange.dense_image f.continuous hU₁
    obtain ⟨y, hy₂, x, hx₁, rfl⟩ := (hU₂.inter_of_isOpen_left hd U₂.2).nonempty
    exact ⟨x, hx₁, hy₂⟩
  have hU : Dense (U : Set X) := U.2.dense hne
  have hle : U ≤ f ⁻¹ᵁ U₂ := inf_le_right
  have hle₁ : U ≤ U₁ := inf_le_left
  have hres : IsOpenImmersion (f.resLE U₂ U hle) := by
    have : f.resLE U₂ U hle ≫ U₂.ι = X.homOfLE hle₁ ≫ (U₁.ι ≫ f) := by
      rw [Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
    have : IsOpenImmersion (f.resLE U₂ U hle ≫ U₂.ι) := by rw [this]; infer_instance
    exact IsOpenImmersion.of_comp _ U₂.ι
  have : IsOpenImmersion (U.ι ≫ f ≫ g) := by
    rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι f hle, Category.assoc]
    infer_instance
  exact tzeq_isBirationalMorphism_of_isOpenImmersion (f ≫ g) U hU

/-! ### The exceptional set of the composite base modification -/

/-- If `β₁` is an isomorphism over `O` and `βm` is an isomorphism over the open `βm(B₃ ∖ A)`, which
lies in `β₁⁻¹(O)`, then the exceptional set of `βm ≫ β₁` lies in `A`. -/
private theorem tzeq_exceptionalSet_subset {B₃ B₁ B : Scheme.{u}} (βm : B₃ ⟶ B₁) (β₁ : B₁ ⟶ B)
    (A : Set B₃) (hA : IsOpen (βm '' Aᶜ)) (hβm : IsIso (βm ∣_ ⟨βm '' Aᶜ, hA⟩))
    (O : B.Opens) (hO : IsIso (β₁ ∣_ O)) (hsub : βm '' Aᶜ ⊆ (β₁ ⁻¹ᵁ O : Set B₁)) :
    (Mori.exceptionalSet (βm ≫ β₁) : Set B₃) ⊆ A := by
  have hemb : Topology.IsOpenEmbedding (β₁ ∣_ O) := (β₁ ∣_ O).isOpenEmbedding
  have key (y : (β₁ ⁻¹ᵁ O).toScheme) : ((β₁ ∣_ O) y).1 = β₁ y.1 := by
    have h := morphismRestrict_ι β₁ O
    calc ((β₁ ∣_ O) y).1 = O.ι ((β₁ ∣_ O) y) := rfl
      _ = ((β₁ ∣_ O) ≫ O.ι) y := (Scheme.Hom.comp_apply _ _ _).symm
      _ = ((β₁ ⁻¹ᵁ O).ι ≫ β₁) y := by rw [h]
      _ = β₁ y.1 := Scheme.Hom.comp_apply _ _ _
  set V : Set B := β₁ '' (βm '' Aᶜ) with hVdef
  have hVeq : V = Subtype.val '' ((β₁ ∣_ O) '' (Subtype.val ⁻¹' (βm '' Aᶜ))) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(β₁ ∣_ O) ⟨y, hsub hy⟩, ⟨⟨y, hsub hy⟩, hy, rfl⟩, key _⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y.1, hy, (key y).symm⟩
  have hV : IsOpen V := by
    rw [hVeq]
    exact O.2.isOpenMap_subtype_val _ (hemb.isOpenMap _ (hA.preimage continuous_subtype_val))
  let V' : B.Opens := ⟨V, hV⟩
  have hle : V' ≤ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact hsub hy
  have hpre : β₁ ⁻¹ᵁ V' = ⟨βm '' Aᶜ, hA⟩ := by
    ext x
    change β₁ x ∈ V ↔ x ∈ βm '' Aᶜ
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hx : x ∈ (β₁ ⁻¹ᵁ O : Set B₁) := by
        change β₁ x ∈ (O : Set B)
        rw [← hxy]
        exact hsub hy
      have : (⟨y, hsub hy⟩ : (β₁ ⁻¹ᵁ O).toScheme) = ⟨x, hx⟩ := by
        apply hemb.injective
        exact Subtype.ext ((key ⟨y, hsub hy⟩).trans (hxy.trans (key ⟨x, hx⟩).symm))
      have hyx : y = x := congrArg Subtype.val this
      rw [← hyx]
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  haveI : IsIso (β₁ ∣_ V') := Resolution.TupleResolutionAux.isIso_restrict_of_le β₁ hle
  haveI : IsIso (βm ∣_ β₁ ⁻¹ᵁ V') := by rw [hpre]; exact hβm
  haveI : IsIso ((βm ≫ β₁) ∣_ V') := Resolution.isIso_restrict_comp βm β₁ V'
  intro x hx
  by_contra hxA
  have hmem : (βm ≫ β₁) x ∈ V' := by
    rw [Scheme.Hom.comp_apply]
    exact ⟨βm x, ⟨x, hxA, rfl⟩, rfl⟩
  exact (Mori.mem_exceptionalSet.mp hx) (Mori.le_biregularLocus (f := βm ≫ β₁) this hmem)

/-! ### The reduced boundary divisor -/

/-- The support of a prime divisor is the closure of its generic point. -/
private theorem tzeq_coe_support_eq_closure {X : Scheme.{u}} (E : Mori.PrimeDivisor X) :
    (E.idealSheaf.support : Set X) = closure {E.genericPoint} := by
  haveI : IsIntegral E.idealSheaf.subscheme := E.integral
  have hc : IsClosed (Set.range E.idealSheaf.subschemeι) := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact E.idealSheaf.support.isClosed
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have : genericPoint E.idealSheaf.subscheme ⤳ y :=
      (genericPoint_spec _).specializes (Set.mem_univ _)
    exact (specializes_iff_mem_closure).1 (this.map E.idealSheaf.subschemeι.continuous)
  · exact closure_minimal (Set.singleton_subset_iff.2 ⟨genericPoint _, rfl⟩) hc

/-- The boundary of a log smooth `B`-scheme over a noetherian `W` is the support of a reduced
divisor. -/
private theorem tzeq_reducedDivisor {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (h : IsLogSmoothOver sB DB f DW) [IsNoetherian W] :
    ∃ D : Mori.Divisor W, (∀ E, D.coeff E = 0 ∨ D.coeff E = 1) ∧ D.supp = DW.support := by
  classical
  obtain ⟨T, hTirr, hT⟩ := TopologicalSpace.NoetherianSpace.exists_finset_irreducible DW.support
  have hTsub : ∀ K ∈ T, (K : Set W) ⊆ DW.support := by
    intro K hK
    rw [hT]
    exact Finset.le_sup (f := id) hK
  have hirr : ∀ K ∈ T, IsIrreducible (K : Set W) := fun K hK => hTirr ⟨K, hK⟩
  have hsuppU : (DW.support : Set W) = ⋃ K ∈ T, (K : Set W) := by
    rw [hT, TopologicalSpace.Closeds.coe_finset_sup, Finset.sup_eq_iSup]; rfl
  let T' : Finset (TopologicalSpace.Closeds W) := T.filter fun Z => Maximal (· ∈ T) Z
  have hT'T : ∀ Z ∈ T', Z ∈ T := fun Z hZ => (Finset.mem_filter.mp hZ).1
  let irr : T' → TopologicalSpace.IrreducibleCloseds W := fun Z =>
    ⟨Z.1, hirr _ (hT'T _ Z.2), Z.1.isClosed⟩
  have hmax : ∀ Z : T', Maximal (fun Y : TopologicalSpace.IrreducibleCloseds W ↦
      (Y : Set W) ⊆ DW.support) (irr Z) := by
    intro Z
    refine ⟨hTsub _ (hT'T _ Z.2), fun Y hY hZY => ?_⟩
    have hYT : (Y : Set W) ⊆ ⋃₀ ((T.image (fun K : TopologicalSpace.Closeds W => (K : Set W))) :
        Set (Set W)) := by
      intro y hy
      have := hY hy
      rw [hsuppU, Set.mem_iUnion₂] at this
      obtain ⟨K, hK, hyK⟩ := this
      exact ⟨K, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨K, hK, rfl⟩), hyK⟩
    obtain ⟨K', hK', hYK⟩ := (isIrreducible_iff_sUnion_isClosed.mp Y.isIrreducible)
      (T.image (fun K : TopologicalSpace.Closeds W => (K : Set W)))
      (by intro z hz; obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp hz; exact K.isClosed) hYT
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
    have hZK : Z.1 ≤ K := fun z hz => hYK (hZY hz)
    have hKZ : K ≤ Z.1 := (Finset.mem_filter.mp Z.2).2.2 hK hZK
    exact fun y hy => hKZ (hYK hy)
  have hcoh : ∀ Z : T', Order.coheight (irreducibleSetEquivPoints (irr Z)) = 1 := by
    intro Z
    rw [Order.coheight_orderIso]
    exact h.coheight_eq_one_of_maximal_subset_support _ (hmax Z)
  let P : T' → Mori.PrimeDivisor W := fun Z =>
    AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ (hcoh Z)
  have hPsupp : ∀ Z : T', (P Z).support = (Z.1 : Set W) := by
    intro Z
    show ((P Z).idealSheaf.support : Set W) = _
    rw [tzeq_coe_support_eq_closure]
    dsimp only [P]
    show closure {AlgebraicGeometry.PrimeDivisor.genericPoint _} = _
    rw [AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne,
      ← coe_irreducibleEquivPoints_symm_apply, OrderIso.symm_apply_apply]
    rfl
  let F : Finset (Mori.PrimeDivisor W) := T'.attach.image P
  let D : Mori.Divisor W := ∑ E ∈ F, Finsupp.single E (1 : ℤ)
  have hcoeff : ∀ E, D.coeff E = if E ∈ F then 1 else 0 := by
    intro E
    rw [Mori.DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  refine ⟨D, fun E => ?_, ?_⟩
  · rw [hcoeff]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · ext x
    rw [SetLike.mem_coe, Mori.DivisorWithCoeffs.mem_supp_iff]
    simp only [hcoeff, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    constructor
    · rintro ⟨E, hE, hxE⟩
      obtain ⟨Z, -, rfl⟩ := Finset.mem_image.mp hE
      rw [hPsupp] at hxE
      exact hTsub _ (hT'T _ Z.2) hxE
    · intro hx
      have hx' : x ∈ (DW.support : Set W) := hx
      rw [hsuppU, Set.mem_iUnion₂] at hx'
      obtain ⟨K, hK, hxK⟩ := hx'
      obtain ⟨Z, hKZ, hZ⟩ := Finset.exists_le_maximal T hK
      have hZT' : Z ∈ T' := Finset.mem_filter.mpr ⟨hZ.1, hZ⟩
      refine ⟨P ⟨Z, hZT'⟩, Finset.mem_image.mpr ⟨⟨Z, hZT'⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      rw [hPsupp]
      exact hKZ hxK

/-! ### Step 1: the base -/

/-- An snc subset of a smooth variety is the support of a reduced snc divisor. -/
private theorem tzeq_exists_isSNCDivisor_supp_eq {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [LocallyOfFinitePresentation sY] (hsm : Mori.IsSmoothScheme sY)
    {S : TopologicalSpace.Closeds Y} (hS : Mori.IsSNCSubset sY S) :
    ∃ G : Mori.Divisor Y, MMP.Flips.IsSNCDivisor sY G ∧ G.supp = S := by
  classical
  have coeff_sum_single : ∀ (s : Finset (Mori.PrimeDivisor Y)) (P : Mori.PrimeDivisor Y),
      (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Mori.Divisor Y).coeff P = if P ∈ s then 1 else 0 := by
    intro s P
    simp [Mori.DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  obtain ⟨s, hs, hsnc⟩ : ∃ s : Finset (Mori.PrimeDivisor Y),
      (⋃ E ∈ s, E.support) = (S : Set Y) ∧
      Mori.DivisorWithCoeffs.IsSNC sY (∑ E ∈ s, Finsupp.single E (1 : ℤ)) := by
    rcases hS with rfl | ⟨s, hs, hsnc⟩
    · refine ⟨∅, by simp, ?_⟩
      rw [Finset.sum_empty]
      exact Mori.DivisorWithCoeffs.isSNC_zero_of_isSmoothScheme sY hsm
    · exact ⟨s, hs, hsnc⟩
  refine ⟨∑ E ∈ s, Finsupp.single E (1 : ℤ), ⟨fun P => ?_, hsnc.1, fun p _ => hsnc.2 p⟩, ?_⟩
  · rw [coeff_sum_single]
    split_ifs <;> simp
  · refine SetLike.ext fun x => ?_
    rw [Mori.DivisorWithCoeffs.mem_supp_iff, ← SetLike.mem_coe (x := x) (p := S), ← hs,
      Set.mem_iUnion₂]
    simp only [coeff_sum_single, ne_eq]
    constructor
    · rintro ⟨E, hE, hx⟩
      refine ⟨E, ?_, hx⟩
      by_contra hEs
      simp [hEs] at hE
    · rintro ⟨E, hE, hx⟩
      exact ⟨E, by simp [hE], hx⟩

/-- **Step 1 (the base).** A projective variety `B` with a proper closed subset `Z_B` has a
projective birational modification `β₁ : B₁ ⟶ B` from an SNC base `(B₁, D₁)` with `B₁`
projective, `β₁⁻¹(Z_B) ⊆ D₁`, which is an isomorphism over a nonempty open `O` with
`β₁⁻¹(O) = B₁ ∖ D₁`. -/
private theorem tzeq_base {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (hB : Mori.IsProjectiveVariety k sB)
    (ZB : TopologicalSpace.Closeds B) (hZB : ZB ≠ ⊤) :
    ∃ (B₁ : Scheme.{u}) (D₁ : Mori.Divisor B₁) (β₁ : B₁ ⟶ B) (O : B.Opens),
      IsSNCBase (β₁ ≫ sB) D₁ ∧ Mori.IsProjectiveVariety k (β₁ ≫ sB) ∧ IsProjective β₁ ∧
      β₁ ⁻¹' (ZB : Set B) ⊆ D₁.supp ∧ (β₁ ⁻¹ᵁ O : Set B₁) = (D₁.supp : Set B₁)ᶜ ∧
      IsIso (β₁ ∣_ O) ∧ (O : Set B).Nonempty := by
  classical
  haveI hBv : AlgebraicGeometry.IsVariety k sB := hB.toIsVariety
  haveI : IsIntegral B := hBv.toIsIntegral
  haveI : LocallyOfFiniteType sB := hBv.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation sB :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sB)).mpr inferInstance
  set Sg : TopologicalSpace.Closeds B := (Mori.smoothLocus sB).compl with hSg
  set I : B.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (ZB ⊔ Sg) with hIdef
  have hIsupp : (I.support : Set B) = (ZB : Set B) ∪ (Mori.smoothLocus sB : Set B)ᶜ := by
    rw [hIdef, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      TopologicalSpace.Closeds.coe_sup]
    rfl
  have hsmne : ((Mori.smoothLocus sB : B.Opens) : Set B).Nonempty := by
    rw [Mori.smoothLocus_eq_smoothLocus]
    exact (Scheme.Hom.dense_smoothLocus_of_perfectField sB).nonempty
  have hgensm : genericPoint B ∈ (Mori.smoothLocus sB : Set B) :=
    ((genericPoint_spec B).mem_open_set_iff (Mori.smoothLocus sB).isOpen).2 (by simpa using hsmne)
  have hgenZ : genericPoint B ∉ (ZB : Set B) := by
    intro h
    exact hZB (eq_top_iff.mpr fun x _ =>
      ((genericPoint_spec B).mem_closed_set_iff ZB.isClosed).mp h (Set.mem_univ x))
  have hgen : genericPoint B ∉ (I.support : Set B) := by
    rw [hIsupp]
    rintro (h | h)
    · exact hgenZ h
    · exact h hgensm
  have hI : I ≠ ⊥ := by
    intro h
    apply hgen
    rw [h, Scheme.IdealSheafData.support_bot]
    trivial
  obtain ⟨Y, f, hYv, hproj, hbir, hsm, hiso, -, hsnc, -⟩ :=
    MMP.Resolution.exists_isResolutionOfVariety_isEffectiveCartierDivisor_comap sB hBv I hI
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sB) := hYv.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation (f ≫ sB) :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := f ≫ sB)).mpr inferInstance
  obtain ⟨G, hGsnc, hGsupp⟩ := tzeq_exists_isSNCDivisor_supp_eq hsm hsnc
  set U₀ : B.Opens := Mori.smoothLocus sB ⊓ I.support.compl with hU₀
  have hmemU₀ : ∀ x : B, x ∈ U₀ ↔ x ∉ (I.support : Set B) := by
    intro x
    rw [hU₀, TopologicalSpace.Opens.mem_inf]
    constructor
    · exact fun h => h.2
    · intro hx
      refine ⟨?_, hx⟩
      by_contra hns
      exact hx (by rw [hIsupp]; exact Or.inr hns)
  have hbi : Mori.IsBiregular f U₀ := hiso
  have hExc : (Mori.exceptionalSet f : Set Y) ⊆ f ⁻¹' (I.support : Set B) := by
    intro y hy
    by_contra hy'
    exact hy (Mori.le_biregularLocus hbi ((hmemU₀ _).2 hy'))
  have hGS : (G.supp : Set Y) = f ⁻¹' (I.support : Set B) := by
    rw [hGsupp, TopologicalSpace.Closeds.coe_sup, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage]
    exact Set.union_eq_right.mpr hExc |>.trans rfl
  have hQP : Mori.IsQuasiProjectiveVariety k (f ≫ sB) :=
    Mori.IsQuasiProjectiveVariety.of_isGrothendieckProjective
      (IsProjectiveVariety.isQuasiProjectiveVariety k sB) hproj rfl
  have hPsB : IsProjective sB := ((isProjectiveVariety_iff_isProjective' k sB).mp hB).2
  have hPY : Mori.IsProjectiveVariety k (f ≫ sB) :=
    (isProjectiveVariety_iff_isProjective' k (f ≫ sB)).mpr ⟨hYv,
      isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hproj) hPsB⟩
  refine ⟨Y, G, f, U₀, ⟨⟨hYv, hsm, hGsnc⟩, hQP⟩, hPY, hproj, ?_, ?_, hiso,
    ⟨genericPoint B, (hmemU₀ _).2 hgen⟩⟩
  · intro y hy
    rw [hGS]
    show f y ∈ (I.support : Set B)
    rw [hIsupp]
    exact Or.inl hy
  · rw [hGS]
    ext y
    exact (hmemU₀ (f y))

/-! ### Step 1: the main component -/

/-- **Step 1 (the main component).** For `β₁ : B₁ ⟶ B` an isomorphism over a nonempty open, the
main component `Z₁` of `Z ×_B B₁` is a projective variety, surjective and projective over `B₁`,
with a `G`-action over `B₁` making the projective birational `ζ₀ : Z₁ ⟶ Z` equivariant; the
preimage `Δ₁` of `Δ` is a proper `G`-stable closed subset. -/
private theorem tzeq_mainComponent {k : Type u} [Field k] {Z B B₁ : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (g : Z ⟶ B)
    (hB : Mori.IsProjectiveVariety k sB) (hZ : Mori.IsProjectiveVariety k (g ≫ sB))
    (hg : Surjective g) (hgp : IsProjective g)
    {G : Type v} [Group G] (ρ : G →* Aut Z) (hρ : ∀ γ : G, (ρ γ).asIso.hom ≫ g = g)
    (Δ : TopologicalSpace.Closeds Z) (hΔ : Δ ≠ ⊤)
    (hΔG : ∀ γ : G, (ρ γ).asIso.hom ⁻¹' (Δ : Set Z) = Δ)
    (β₁ : B₁ ⟶ B) (hB₁ : Mori.IsProjectiveVariety k (β₁ ≫ sB)) (hβ₁ : IsProjective β₁)
    (O : B.Opens) (hO : IsIso (β₁ ∣_ O)) (hOne : (O : Set B).Nonempty) :
    ∃ (Z₁ : Scheme.{u}) (g₁ : Z₁ ⟶ B₁) (ρ₁ : G →* Aut Z₁) (ζ₀ : Z₁ ⟶ Z)
      (Δ₁ : TopologicalSpace.Closeds Z₁),
      Mori.IsProjectiveVariety k (g₁ ≫ β₁ ≫ sB) ∧ Surjective g₁ ∧ IsProjective g₁ ∧
      (∀ γ : G, (ρ₁ γ).asIso.hom ≫ g₁ = g₁) ∧
      (∀ γ : G, (ρ₁ γ).asIso.hom ≫ ζ₀ = ζ₀ ≫ (ρ γ).asIso.hom) ∧
      IsProjective ζ₀ ∧ Mori.IsBirationalMorphism ζ₀ ∧ ζ₀ ≫ g = g₁ ≫ β₁ ∧
      (Δ₁ : Set Z₁) = ζ₀ ⁻¹' (Δ : Set Z) ∧ Δ₁ ≠ ⊤ ∧
      (∀ γ : G, (ρ₁ γ).asIso.hom ⁻¹' (Δ₁ : Set Z₁) = Δ₁) := by
  classical
  haveI : AlgebraicGeometry.IsVariety k sB := hB.toIsVariety
  haveI hZv : AlgebraicGeometry.IsVariety k (g ≫ sB) := hZ.toIsVariety
  haveI hB₁v : AlgebraicGeometry.IsVariety k (β₁ ≫ sB) := hB₁.toIsVariety
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsIntegral B := (inferInstance : AlgebraicGeometry.IsVariety k sB).toIsIntegral
  haveI : IsIntegral B₁ := hB₁v.toIsIntegral
  haveI : IsDominant g := inferInstance
  haveI : IsIso (β₁ ∣_ O) := hO
  have hOd : Dense (O : Set B) := O.isOpen.dense hOne
  have hβ₁b : Mori.IsBirationalMorphism β₁ :=
    Resolution.isBirationalMorphism_of_isIso_restrict β₁ O hOne
  haveI : IsDominant β₁ := hβ₁b.isDominant
  set M := genericFiberMainComponent g β₁ with hMdef
  obtain ⟨-, -, hiso⟩ := genericFiberMainComponent_support_and_isIso g β₁ O hOd hO
  have hvar : AlgebraicGeometry.IsVariety k (M.subschemeι ≫ pullback.snd g β₁ ≫ β₁ ≫ sB) :=
    isVariety_genericFiberMainComponent (k := k) (sZ := g ≫ sB) (sB := sB) (sB' := β₁ ≫ sB)
      g β₁ rfl O hOd hO
  haveI : IsIntegral M.subscheme := hvar.toIsIntegral
  set ζ₀ : M.subscheme ⟶ Z := M.subschemeι ≫ pullback.fst g β₁ with hζ₀
  set g₁ : M.subscheme ⟶ B₁ := M.subschemeι ≫ pullback.snd g β₁ with hg₁
  have hcomm : ζ₀ ≫ g = g₁ ≫ β₁ := by
    simp only [hζ₀, hg₁, Category.assoc, pullback.condition]
  have hζ₀p : IsProjective ζ₀ :=
    isGrothendieckProjective_genericFiberMainComponent_subschemeι_comp_fst g β₁ hβ₁
  have hPgs : IsProjective (g ≫ sB) := ((isProjectiveVariety_iff_isProjective' k _).mp hZ).2
  have hvar' : AlgebraicGeometry.IsVariety k (g₁ ≫ β₁ ≫ sB) := by
    simpa only [hg₁, Category.assoc] using hvar
  have hproj : IsProjective (g₁ ≫ β₁ ≫ sB) := by
    have : g₁ ≫ β₁ ≫ sB = ζ₀ ≫ g ≫ sB := by rw [← Category.assoc, ← hcomm, Category.assoc]
    rw [this]
    exact isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hζ₀p) hPgs
  have hZ₁p : Mori.IsProjectiveVariety k (g₁ ≫ β₁ ≫ sB) :=
    (isProjectiveVariety_iff_isProjective' k _).mpr ⟨hvar', hproj⟩
  haveI : IsSeparated (β₁ ≫ sB) := hB₁v.toIsSeparated
  have hg₁p : IsProjective g₁ := IsProjective.of_comp g₁ (β₁ ≫ sB) hproj
  haveI : IsDominant g₁ := isDominant_genericFiberMainComponent_snd g β₁
  haveI : IsProper g₁ := hg₁p.isProper
  have hg₁s : Surjective g₁ :=
    surjective_of_isDominant_of_isClosed_range g₁ g₁.isClosedMap.isClosed_range
  -- the action of `G` on the main component
  let φ : G → (pullback g β₁ ⟶ pullback g β₁) := fun γ =>
    pullback.map g β₁ g β₁ (ρ γ).asIso.hom (𝟙 B₁) (𝟙 B) (by simp [hρ γ]) (by simp)
  have hφmul : ∀ γ δ, φ (γ * δ) = φ δ ≫ φ γ := by
    intro γ δ
    simp only [φ, map_mul, Aut.mul_asIso, Iso.trans_hom]
    rw [pullback.map_comp]
    simp
  have hφone : φ 1 = 𝟙 _ := by
    simp only [φ, map_one, Aut.one_asIso, Iso.refl_hom]
    exact pullback.map_id
  have hM : ∀ γ, M ≤ M.map (φ γ) := by
    intro γ
    rw [Scheme.IdealSheafData.le_map_iff_comap_le]
    exact (genericFiberMainComponent_comap_pullbackMap g β₁ (ρ γ).asIso (hρ γ)).le
  let m : G → (M.subscheme ⟶ M.subscheme) := fun γ => M.subschemeMap M (φ γ) (hM γ)
  have hm : ∀ γ, m γ ≫ M.subschemeι = M.subschemeι ≫ φ γ := fun γ =>
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hmmul : ∀ γ δ, m (γ * δ) = m δ ≫ m γ := by
    intro γ δ
    rw [← cancel_mono M.subschemeι, hm, hφmul, Category.assoc, hm, ← Category.assoc (m δ), hm,
      Category.assoc]
  have hmone : m 1 = 𝟙 _ := by
    rw [← cancel_mono M.subschemeι, hm, hφone, Category.comp_id, Category.id_comp]
  let ρ₁ : G →* Aut M.subscheme :=
    { toFun := fun γ => .of ⟨m γ, m γ⁻¹, by rw [← hmmul, inv_mul_cancel, hmone],
        by rw [← hmmul, mul_inv_cancel, hmone]⟩
      map_one' := Aut.ext (Iso.ext hmone)
      map_mul' := fun γ δ => Aut.ext (Iso.ext (hmmul γ δ)) }
  have hρ₁ : ∀ γ, (ρ₁ γ).asIso.hom = m γ := fun γ => rfl
  have hρ₁g : ∀ γ : G, (ρ₁ γ).asIso.hom ≫ g₁ = g₁ := by
    intro γ
    rw [hρ₁, hg₁, ← Category.assoc, hm, Category.assoc]
    simp [φ]
  have hρ₁ζ : ∀ γ : G, (ρ₁ γ).asIso.hom ≫ ζ₀ = ζ₀ ≫ (ρ γ).asIso.hom := by
    intro γ
    rw [hρ₁, hζ₀, ← Category.assoc, hm, Category.assoc, Category.assoc]
    simp [φ]
  -- the preimage of `Δ`
  let Δ₁ : TopologicalSpace.Closeds M.subscheme := Δ.preimage ζ₀.continuous
  have hΔ₁ : (Δ₁ : Set M.subscheme) = ζ₀ ⁻¹' (Δ : Set Z) := rfl
  have hζ₀iso : IsIso (ζ₀ ∣_ g ⁻¹ᵁ O) := hiso
  have hne : ((g ⁻¹ᵁ O : Z.Opens) : Set Z).Nonempty := by
    obtain ⟨b, hb⟩ := hOne
    obtain ⟨z, hz⟩ := g.surjective b
    exact ⟨z, by change g z ∈ O; rw [hz]; exact hb⟩
  have hζ₀b : Mori.IsBirationalMorphism ζ₀ :=
    Resolution.isBirationalMorphism_of_isIso_restrict ζ₀ (g ⁻¹ᵁ O) hne
  have hΔ₁ne : Δ₁ ≠ ⊤ := by
    have hΔc : ((Δ : Set Z)ᶜ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      exact hΔ (TopologicalSpace.Closeds.ext (by rw [h]; rfl))
    obtain ⟨z, hzΔ, hzO⟩ := ((g ⁻¹ᵁ O).isOpen.dense hne).inter_open_nonempty _
      Δ.isClosed.isOpen_compl hΔc
    obtain ⟨y, hy⟩ := (ζ₀ ∣_ g ⁻¹ᵁ O).surjective ⟨z, hzO⟩
    have hζy : ζ₀ y.1 = z := by
      rw [← morphismRestrict_base_coe]
      exact congrArg Subtype.val hy
    intro htop
    have : y.1 ∈ (Δ₁ : Set M.subscheme) := by rw [htop]; trivial
    rw [hΔ₁, Set.mem_preimage, hζy] at this
    exact hzΔ this
  have hΔ₁G : ∀ γ : G, (ρ₁ γ).asIso.hom ⁻¹' (Δ₁ : Set M.subscheme) = Δ₁ := by
    intro γ
    ext x
    rw [Set.mem_preimage, hΔ₁, Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply,
      hρ₁ζ, Scheme.Hom.comp_apply, ← Set.mem_preimage, hΔG γ]
  exact ⟨M.subscheme, g₁, ρ₁, ζ₀, Δ₁, hZ₁p, hg₁s, hg₁p, hρ₁g, hρ₁ζ, hζ₀p, hζ₀b, hcomm, hΔ₁,
    hΔ₁ne, hΔ₁G⟩

/-! ### Missing pieces for Steps 2 and 3 -/

open MonoidalCategory LaurentPolynomial in
/-- **Item 1a (split tori).** For every `n` there is a free abelian group `M` of finite rank
whose group algebra gives a group scheme `Spec k[M]` isomorphic, as a monoid object over `k`, to
the torus `T_n = 𝔾ₘ^n` (`T_0 = 1`, `T_{i+1} = T_i ⊗ 𝔾ₘ`) acting on the stages of cobordant
sequences. -/
private theorem tzeq1_exists_torusIso (k : Type u) [Field k] (n : ℕ) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module.Free ℤ M) (_ : Module.Finite ℤ M),
      Nonempty (Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
        Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n) := by
  exact exists_free_presentation k n

open MonoidalCategory in
/-- **Item 1b (restriction of an action along a monoid morphism).** An action of the monoid
object `T` on `X` restricts along a morphism `φ : A ⟶ T` of monoid objects to an action of `A`
with `smul = (φ ▷ X) ≫ smul`. -/
private theorem tzeq1_exists_modObj_restrict {k : Type u} [Field k]
    {A T : Mon (Over (Spec (.of k)))} (φ : A ⟶ T) (X : Over (Spec (.of k))) [act : ModObj T.X X] :
    ∃ actA : ModObj A.X X, actA.smul = (φ.hom ▷ X) ≫ act.smul :=
  ⟨Mod.scalarRestriction φ.hom X, rfl⟩

open MonoidalCategory CartesianMonoidalCategory in
/-- The composite of the inclusion of a stable closed subscheme with the action map vanishes on
the ideal of the subscheme. -/
private theorem tzeq2x_le_ker {S X : Scheme.{u}} (G : Over S) [MonObj G]
    (f : X ⟶ S) [act : ModObj G (Over.mk f)] (H : X.IdealSheafData)
    (hH : H.comap act.smul.left = H.comap (snd G (Over.mk f)).left) :
    H.subschemeι.ker ≤ ((G ◁ (Over.homMk H.subschemeι rfl :
      Over.mk (H.subschemeι ≫ f) ⟶ Over.mk f)) ≫ act.smul).left.ker := by
  set ιh : Over.mk (H.subschemeι ≫ f) ⟶ Over.mk f := Over.homMk H.subschemeι rfl
  have hj : ((G ◁ ιh) ≫ snd G (Over.mk f)).left = (snd G _).left ≫ H.subschemeι := by
    rw [whiskerLeft_snd]; rfl
  rw [Scheme.IdealSheafData.ker_subschemeι, Over.comp_left, ← Scheme.IdealSheafData.map_ker,
    Scheme.IdealSheafData.le_map_iff_comap_le, hH, ← Scheme.IdealSheafData.le_map_iff_comap_le,
    Scheme.IdealSheafData.map_ker, ← Over.comp_left, hj]
  calc H = H.subschemeι.ker := H.ker_subschemeι.symm
    _ ≤ _ := Scheme.Hom.le_ker_comp _ _

open MonoidalCategory CartesianMonoidalCategory in
/-- **Item 2 (restriction of an action to a stable closed subscheme).** If the closed subscheme
`H` of `X` is stable under the action of the monoid object `G` (its preimages under the action
and under the projection agree), then `G` acts on `H` so that the inclusion is equivariant. -/
private theorem tzeq2_exists_modObj_subscheme {S X : Scheme.{u}} (G : Over S) [MonObj G]
    (f : X ⟶ S) [act : ModObj G (Over.mk f)] (H : X.IdealSheafData)
    (hH : H.comap act.smul.left = H.comap (snd G (Over.mk f)).left) :
    ∃ _ : ModObj G (Over.mk (H.subschemeι ≫ f)),
      IsModHom G (Over.homMk H.subschemeι rfl : Over.mk (H.subschemeι ≫ f) ⟶ Over.mk f) := by
  set ιh : Over.mk (H.subschemeι ≫ f) ⟶ Over.mk f := Over.homMk H.subschemeι rfl
  have hle := tzeq2x_le_ker G f H hH
  let smulH : G ⊗ Over.mk (H.subschemeι ≫ f) ⟶ Over.mk (H.subschemeι ≫ f) :=
    Over.homMk (IsClosedImmersion.lift H.subschemeι _ hle) (by
      simp only [Over.mk_hom, IsClosedImmersion.lift_fac_assoc]
      exact Over.w ((G ◁ ιh) ≫ act.smul))
  have hfac : smulH ≫ ιh = (G ◁ ιh) ≫ act.smul := by
    ext1; exact IsClosedImmersion.lift_fac _ _ _
  have e1 : MonObj.one ▷ Over.mk f ≫ act.smul = (λ_ _).hom := ModObj.one_smul (M := G) _
  have e2 : MonObj.mul ▷ Over.mk f ≫ act.smul =
      (α_ G G _).hom ≫ G ◁ act.smul ≫ act.smul := ModObj.mul_smul (M := G) _
  have h1 : MonObj.one ▷ _ ≫ smulH = (λ_ _).hom := by
    rw [← cancel_mono ιh, Category.assoc, hfac, ← whisker_exchange_assoc,
      e1, leftUnitor_naturality]
  have h2 : MonObj.mul ▷ _ ≫ smulH = (α_ G G _).hom ≫ G ◁ smulH ≫ smulH := by
    rw [← cancel_mono ιh, Category.assoc, Category.assoc, Category.assoc, hfac,
      ← whiskerLeft_comp_assoc, hfac, whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← e2]
  letI inst : ModObj G (Over.mk (H.subschemeι ≫ f)) :=
    { smul := smulH, one_smul := h1, mul_smul := h2 }
  exact ⟨inst, ⟨hfac⟩⟩

section tzeq3x

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The linear substitution `xᵢ ↦ ∑ⱼ Aᵢⱼ xⱼ`, a graded endomorphism of `k[xᵢ]`. -/
private noncomputable def tzeq3x_linSubst {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    (A : Matrix ι ι k) :
    MvPolynomial.homogeneousSubmodule ι k →+*ᵍ MvPolynomial.homogeneousSubmodule ι k where
  toRingHom := (MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k).toRingHom
  map_mem {n x} hx := by
    have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hx).aeval
      (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) (n := 1) (fun i =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
          (MvPolynomial.isHomogeneous_X k j).C_mul _)
    rw [one_mul] at h
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 h

private theorem tzeq3x_linSubst_apply {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    (A : Matrix ι ι k) (p : MvPolynomial ι k) :
    tzeq3x_linSubst A p =
      MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) p :=
  rfl

private theorem tzeq3x_linSubst_C {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    (A : Matrix ι ι k) (a : k) : tzeq3x_linSubst A (MvPolynomial.C a) = MvPolynomial.C a := by
  rw [tzeq3x_linSubst_apply, MvPolynomial.aeval_C]
  rfl

private theorem tzeq3x_linSubst_comp {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    (A B : Matrix ι ι k) :
    (tzeq3x_linSubst A).comp (tzeq3x_linSubst B) = tzeq3x_linSubst (B * A) := by
  refine GradedRingHom.ext fun p => ?_
  rw [GradedRingHom.comp_apply, tzeq3x_linSubst_apply, tzeq3x_linSubst_apply,
    tzeq3x_linSubst_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem tzeq3x_linSubst_one {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] : tzeq3x_linSubst (1 : Matrix ι ι k) = GradedRingHom.id _ := by
  refine GradedRingHom.ext fun p => ?_
  change MvPolynomial.aeval _ p = p
  have : (fun i => ∑ j, MvPolynomial.C ((1 : Matrix ι ι k) i j) * MvPolynomial.X j) =
      (MvPolynomial.X : ι → MvPolynomial ι k) := by
    funext i
    simp [Matrix.one_apply]
  rw [this, MvPolynomial.aeval_X_left_apply]

/-- A graded endomorphism of `k[xᵢ]` fixing constants and sending each `xⱼ` to `∑ₗ Aⱼₗ xₗ` is the
linear substitution of `A`. -/
private theorem tzeq3x_eq_linSubst {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    (A : Matrix ι ι k)
    (φ : MvPolynomial.homogeneousSubmodule ι k →+*ᵍ MvPolynomial.homogeneousSubmodule ι k)
    (hC : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a)
    (hX : ∀ j, φ (MvPolynomial.X j) = ∑ l, MvPolynomial.C (A j l) * MvPolynomial.X l) :
    φ = tzeq3x_linSubst A := by
  have h : φ.toRingHom = (tzeq3x_linSubst A).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by
      change φ (MvPolynomial.C a) = tzeq3x_linSubst A (MvPolynomial.C a)
      rw [hC, tzeq3x_linSubst_C])
      (fun j => by
      change φ (MvPolynomial.X j) = tzeq3x_linSubst A (MvPolynomial.X j)
      rw [hX, tzeq3x_linSubst_apply, MvPolynomial.aeval_X])
  exact GradedRingHom.ext fun p => RingHom.congr_fun h p

private theorem tzeq3x_irrelevant_le {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] (A : GL ι k) :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι k) ≤
      HomogeneousIdeal.map (tzeq3x_linSubst A.1)
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι k)) :=
  Stacks.ProjectiveCohomology.irrelevant_le_map_of_gradedRightInverse _
    (tzeq3x_linSubst (A⁻¹).1)
    (by rw [tzeq3x_linSubst_comp, Units.inv_mul, tzeq3x_linSubst_one])

private theorem tzeq3x_projMap_toSpec {k : Type u} [Field k] {ι : Type u}
    (φ : MvPolynomial.homogeneousSubmodule ι k →+*ᵍ MvPolynomial.homogeneousSubmodule ι k)
    (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι k) ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι k)))
    (hC : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) :
    Proj.map φ hφ ≫ Intersection.ProjSpace.toSpec k ι = Intersection.ProjSpace.toSpec k ι := by
  unfold Intersection.ProjSpace.toSpec
  rw [Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  refine RingHom.ext fun a => Subtype.ext ?_
  exact hC a

/-- The automorphism `Proj.map φ_A × 𝟙_B` of `ℙ_k ×_k B` for an invertible matrix `A`. -/
private noncomputable def tzeq3x_sig {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (A : GL ι k) :
    pullback (Intersection.ProjSpace.toSpec k ι) sB ⟶
      pullback (Intersection.ProjSpace.toSpec k ι) sB :=
  pullback.lift (pullback.fst _ _ ≫ Proj.map (tzeq3x_linSubst A.1) (tzeq3x_irrelevant_le A))
    (pullback.snd _ _) (by
      rw [Category.assoc, tzeq3x_projMap_toSpec _ _ (tzeq3x_linSubst_C A.1), pullback.condition])

private theorem tzeq3x_sig_fst {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (A : GL ι k) :
    tzeq3x_sig sB A ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ Proj.map (tzeq3x_linSubst A.1) (tzeq3x_irrelevant_le A) :=
  pullback.lift_fst _ _ _

private theorem tzeq3x_sig_snd {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (A : GL ι k) :
    tzeq3x_sig sB A ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

private theorem tzeq3x_sig_eq_id {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (A : GL ι k)
    (h : Proj.map (tzeq3x_linSubst A.1) (tzeq3x_irrelevant_le A) = 𝟙 _) :
    tzeq3x_sig sB A = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [tzeq3x_sig_fst, h, Category.comp_id, Category.id_comp]
  · rw [tzeq3x_sig_snd, Category.id_comp]

private theorem tzeq3x_sig_one {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) :
    tzeq3x_sig sB (1 : GL ι k) = 𝟙 _ := by
  refine tzeq3x_sig_eq_id sB 1 ((Intersection.projMap_congr _ _ _ (by simp) ?_).trans Proj.map_id)
  rw [Units.val_one, tzeq3x_linSubst_one]

private theorem tzeq3x_sig_mul {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (A A' : GL ι k) :
    tzeq3x_sig sB (A * A') = tzeq3x_sig sB A' ≫ tzeq3x_sig sB A := by
  have hP : Proj.map (tzeq3x_linSubst (A * A').1) (tzeq3x_irrelevant_le (A * A')) =
      Proj.map (tzeq3x_linSubst A'.1) (tzeq3x_irrelevant_le A') ≫
        Proj.map (tzeq3x_linSubst A.1) (tzeq3x_irrelevant_le A) := by
    rw [← Proj.map_comp]
    refine Intersection.projMap_congr _ _ _ _ ?_
    rw [tzeq3x_linSubst_comp, Units.val_mul]
  apply pullback.hom_ext
  · rw [tzeq3x_sig_fst, Category.assoc, tzeq3x_sig_fst, ← Category.assoc, tzeq3x_sig_fst,
      Category.assoc, hP]
  · rw [tzeq3x_sig_snd, Category.assoc, tzeq3x_sig_snd, tzeq3x_sig_snd]

private theorem tzeq3x_sig_scalar {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (c : kˣ) :
    tzeq3x_sig sB (Matrix.GeneralLinearGroup.scalar ι c) = 𝟙 _ := by
  refine tzeq3x_sig_eq_id sB _ ?_
  have h1 : Proj.map (tzeq3x_linSubst (1 : GL ι k).1) (tzeq3x_irrelevant_le 1) = 𝟙 _ := by
    refine (Intersection.projMap_congr _ _ _ (by simp) ?_).trans Proj.map_id
    rw [Units.val_one, tzeq3x_linSubst_one]
  rw [← h1]
  refine (Mori.proj_map_eq_of_units_smul_matrix (1 : Matrix ι ι k) c _ _ _ _
    (tzeq3x_linSubst_C _) (fun j => ?_) (tzeq3x_linSubst_C _) (fun j => ?_)).symm
  · rw [tzeq3x_linSubst_apply, MvPolynomial.aeval_X, Units.val_one]
  · rw [tzeq3x_linSubst_apply, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs <;> simp

/-- The action of `GL_ι(k)` on `ℙ_k ×_k B` through the first factor. -/
private noncomputable def tzeq3x_aut {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) :
    GL ι k →* Aut (pullback (Intersection.ProjSpace.toSpec k ι) sB) where
  toFun A := Aut.of
    { hom := tzeq3x_sig sB A
      inv := tzeq3x_sig sB A⁻¹
      hom_inv_id := by rw [← tzeq3x_sig_mul, inv_mul_cancel, tzeq3x_sig_one]
      inv_hom_id := by rw [← tzeq3x_sig_mul, mul_inv_cancel, tzeq3x_sig_one] }
  map_one' := Aut.ext (Iso.ext (tzeq3x_sig_one sB))
  map_mul' A A' := Aut.ext (Iso.ext (tzeq3x_sig_mul sB A A'))

private theorem tzeq3x_aut_hom {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (A : GL ι k) :
    (tzeq3x_aut sB A).asIso.hom = tzeq3x_sig sB A :=
  rfl

private theorem tzeq3x_aut_comp_scalar {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) :
    (tzeq3x_aut sB (ι := ι)).comp (Matrix.GeneralLinearGroup.scalar ι) = 1 :=
  MonoidHom.ext fun c => Aut.ext (Iso.ext (tzeq3x_sig_scalar sB c))

/-- A morphism of `ℙ_k ×_k B` over `B` acting on the first factor by `Proj.map φ` for a graded
endomorphism `φ` that fixes constants and sends `xⱼ` to `∑ₗ Aⱼₗ xₗ` is `tzeq3x_sig sB A`. -/
private theorem tzeq3x_eq_sig {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    [DecidableEq ι] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (A : GL ι k)
    (φ : MvPolynomial.homogeneousSubmodule ι k →+*ᵍ MvPolynomial.homogeneousSubmodule ι k)
    (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι k) ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι k)))
    (hC : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a)
    (hX : ∀ j, φ (MvPolynomial.X j) = ∑ l, MvPolynomial.C (A.1 j l) * MvPolynomial.X l)
    (σ : pullback (Intersection.ProjSpace.toSpec k ι) sB ⟶
      pullback (Intersection.ProjSpace.toSpec k ι) sB)
    (h1 : σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Proj.map φ hφ)
    (h2 : σ ≫ pullback.snd _ _ = pullback.snd _ _) :
    σ = tzeq3x_sig sB A := by
  apply pullback.hom_ext
  · rw [h1, tzeq3x_sig_fst]
    exact congrArg _ (Intersection.projMap_congr _ _ _ _ (tzeq3x_eq_linSubst A.1 φ hC hX))
  · rw [h2, tzeq3x_sig_snd]

end tzeq3x

/-- **Item 3 (equivariant embedding with an action of `G`).** A projective variety `Z` over the
projective variety `B`, with a finite group `G` acting on `Z` over `B`, embeds by a closed
immersion over `B` into `ℙᴺ ×_k B`, equivariantly for an action of `G` on `ℙᴺ ×_k B` over `B`. -/
private theorem tzeq3_exists_equivariant_closedImmersion {k : Type u} [Field k]
    {Z B : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} {sB : B ⟶ Spec (.of k)}
    (hZ : Mori.IsProjectiveVariety k sZ) (hB : Mori.IsProjectiveVariety k sB) (g : Z ⟶ B)
    (hg : g ≫ sB = sZ) {G : Type v} [Group G] [Finite G] (α : G →* Aut Z)
    (hα : ∀ γ : G, (α γ).asIso.hom ≫ g = g) :
    ∃ (N : ℕ) (i : Z ⟶ pullback (Intersection.ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) sB)
      (Φ : G →* Aut (pullback (Intersection.ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) sB)),
      IsClosedImmersion i ∧ i ≫ pullback.snd _ _ = g ∧
      (∀ γ : G, (Φ γ).asIso.hom ≫ pullback.snd _ _ = pullback.snd _ _) ∧
      ∀ γ : G, (α γ).asIso.hom ≫ i = i ≫ (Φ γ).asIso.hom := by
  obtain ⟨N, ρ, i, hi, hig, hσ⟩ := Mori.exists_pgl_equivariant_closedImmersion hZ hB g hg α hα
  let F := Matrix.ProjGenLinGroup.lift (tzeq3x_aut sB (ι := ULift.{u} (Fin (N + 1))))
    (tzeq3x_aut_comp_scalar sB)
  have hF : ∀ (γ : G) (A : GL (ULift.{u} (Fin (N + 1))) k), Matrix.ProjGenLinGroup.mk A = ρ γ →
      (F (ρ γ)).asIso.hom = tzeq3x_sig sB A := by
    intro γ A hA
    rw [← hA, Matrix.ProjGenLinGroup.lift_mk, tzeq3x_aut_hom]
  refine ⟨N, i, F.comp ρ, hi, hig, fun γ => ?_, fun γ => ?_⟩
  · obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (ρ γ)
    rw [MonoidHom.comp_apply, hF γ A hA, tzeq3x_sig_snd]
  · obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (ρ γ)
    obtain ⟨φ, hφ, σ, hC, hX, h1, h2, h3⟩ := hσ γ A hA
    rw [h3, MonoidHom.comp_apply, hF γ A hA]
    rw [tzeq3x_eq_sig sB A φ hφ hC hX σ h1 h2]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The renaming isomorphism `ℙ^{ULift (Fin (N + 1))}_k ≅ Proj k[T₀, …, T_N]` lies over
`Spec k`. -/
private theorem tzeq4x_isoPolyGrading_inv_comp_toSpec (k : Type u) [Field k] (N : ℕ) :
    (Intersection.ProjSpace.isoPolyGrading k N).inv ≫
        Intersection.ProjSpace.toSpec k (ULift.{u} (Fin (N + 1))) =
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k N := by
  change AlgebraicGeometry.Proj.map _ _ ≫ _ = _
  unfold Intersection.ProjSpace.toSpec Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  rw [AlgebraicGeometry.Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  apply Subtype.ext
  have h : (MvPolynomial.C r : MvPolynomial (Fin (N + 1)) k) ∈
      Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N 0 :=
    MvPolynomial.isHomogeneous_C _ r
  simp [Intersection.renameGradedHom_apply, DirectSum.decompose_of_mem_same _ h]

/-- **Item 4 (projective space is smooth).** `ℙᴺ_k ⟶ Spec k` is smooth. -/
private theorem tzeq4_smooth_projSpace_toSpec (k : Type u) [Field k] (N : ℕ) :
    Smooth (Intersection.ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) := by
  have : Smooth (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k N) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k N
  rw [(Iso.inv_comp_eq _).1 (tzeq4x_isoPolyGrading_inv_comp_toSpec k N)]
  infer_instance

/-- Linearly independent derivations of an étale algebra `T` over a finite type `R`-algebra `A`,
killing `R`, are at most as many as generators of `A` over `R`. -/
private theorem tzeq5x_card_le_of_etale {R A T : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing T] [Nontrivial T] (α : A →+* T) (hα : α.Etale) (s : Finset A)
    (hs : Algebra.adjoin R (s : Set A) = ⊤) {ι : Type*} [Fintype ι]
    (D : ι → Derivation ℤ T T) (hD : ∀ i r, D i (α (algebraMap R A r)) = 0)
    (hind : ∀ a : ι → T, (∀ x, ∑ i, a i * D i x = 0) → a = 0) :
    Fintype.card ι ≤ s.card := by
  classical
  let L : (ι → T) →ₗ[T] (s → T) :=
    { toFun := fun a j => ∑ i, a i * D i (α j)
      map_add' := fun a b => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    let E : Derivation ℤ T T := ∑ i, a i • D i
    have hE : ∀ x, E x = ∑ i, a i * D i x := fun x => by
      simp [E]
    have hzero : ∀ y ∈ Algebra.adjoin R (s : Set A), E (α y) = 0 := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx =>
        rw [hE]
        exact congrFun ha ⟨x, hx⟩
      | algebraMap r => rw [hE]; simp [hD]
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | mul x y _ _ hx hy =>
        rw [map_mul, Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    have hE0 : E = 0 := Helpers_lem_tzn1_etale_derivations.derivation_eq_of_etale α hα E 0
      (fun y => by rw [hzero y (hs ▸ Algebra.mem_top)]; rfl)
    exact hind a (fun x => by rw [← hE, hE0]; rfl)
  have := LinearMap.finrank_le_finrank_of_injective hL
  simpa [Module.finrank_fintype_fun_eq_card] using this

/-- Enough linearly independent weights `Qᵍᵖ / θᵍᵖ(ℤ^r) → k` over any field `k`. -/
private theorem tzeq5x_exists_weights (k : Type u) [Field k] {Q : Type u} [AddCommMonoid Q]
    [IsToricAddMonoid Q] {r : ℕ} (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (hθ : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ))) :
    ∃ (ι : Type u) (_ : Fintype ι) (ℓ : ι → ((Algebra.GrothendieckAddGroup Q ⧸
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)).range) →+ k)),
      LinearIndependent k ℓ ∧
        Module.finrank ℤ (Algebra.GrothendieckAddGroup Q) - r ≤ Fintype.card ι := by
  classical
  obtain ⟨hfin, hfree⟩ := free_finite_grothendieck Q
  set φ := Algebra.GrothendieckAddGroup.lift
    ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ) with hφ
  let S : Submodule ℤ (Algebra.GrothendieckAddGroup Q) := LinearMap.range φ.toIntLinearMap
  let b := Module.Free.chooseBasis ℤ (Algebra.GrothendieckAddGroup Q)
  obtain ⟨n, snf⟩ := S.smithNormalForm b
  have hn : n = r := by
    have h1 : Module.finrank ℤ S = n := by
      rw [Module.finrank_eq_card_basis snf.bN, Fintype.card_fin]
    have h2 : Module.finrank ℤ S = r := by
      rw [← (LinearEquiv.ofInjective φ.toIntLinearMap hθ).finrank_eq,
        finrank_grothendieck_finsupp_nat]
      simp
    omega
  have hcoord : ∀ (j) (x : Algebra.GrothendieckAddGroup Q), j ∉ Set.range snf.f → x ∈ φ.range →
      snf.bM.coord j x = 0 := by
    intro j x hj hx
    have hxS : x ∈ S := by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y, rfl⟩
    have hz : (snf.bM.coord j).comp S.subtype = 0 := by
      refine snf.bN.ext fun i => ?_
      rw [LinearMap.comp_apply, Submodule.subtype_apply, snf.snf, LinearMap.map_smul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        if_neg (fun h => hj ⟨i, h⟩)]
      simp
    exact LinearMap.congr_fun hz ⟨x, hxS⟩
  let ι := {j // j ∉ Set.range snf.f}
  let ℓ : ι → ((Algebra.GrothendieckAddGroup Q ⧸ φ.range) →+ k) := fun j =>
    QuotientAddGroup.lift φ.range ((Int.castAddHom k).comp (snf.bM.coord j.1).toAddMonoidHom)
      (fun x hx => by simp [hcoord j.1 x j.2 hx])
  refine ⟨ι, inferInstance, ℓ, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun F : (Algebra.GrothendieckAddGroup Q ⧸ φ.range) →+ k =>
      F (QuotientAddGroup.mk (snf.bM i.1))) hg
    simp only [AddMonoidHom.finset_sum_apply, AddMonoidHom.smul_apply, AddMonoidHom.zero_apply,
      ℓ, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hji
      rw [if_neg (fun h => hji (Subtype.ext h.symm))]
      simp
    · simp
  · have h1 : Fintype.card ι = Fintype.card
        (Module.Free.ChooseBasisIndex ℤ (Algebra.GrothendieckAddGroup Q)) -
          Fintype.card {j // j ∈ Set.range snf.f} :=
      Fintype.card_subtype_compl (fun j => j ∈ Set.range snf.f)
    have h2 : Fintype.card {j // j ∈ Set.range snf.f} = n := by
      rw [show Fintype.card {j // j ∈ Set.range snf.f} = Fintype.card (Set.range snf.f) from rfl,
        Set.card_range_of_injective snf.f.injective, Fintype.card_fin]
    rw [Module.finrank_eq_card_chooseBasisIndex]
    omega

open ChartExistence Opposite in
/-- The coordinate and weight derivations on an étale neighbourhood of the model, over any
field (`ChartExistence.exists_derivations_of_etale` without the boundary). -/
private theorem tzeq5x_exists_derivations_of_etale {k : Type u} [Field k] {Q : Type u}
    [AddCommMonoid Q] {N : Type u} [AddCommMonoid N] (θ : N →+ Q) {σ : Type u} [DecidableEq σ]
    {S T U : Scheme.{u}}
    (g : S ⟶ Spec (.of (AddMonoidAlgebra k N))) (ι : S ⟶ T) (t : T ⟶ Spec (.of k))
    (hgt : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N))) = ι ≫ t)
    (ψ : U ⟶ 𝔸(σ; pullback g
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
    (hψ : Etale ψ) (f' : U ⟶ T)
    (hf' : ψ ≫ (𝔸(σ; pullback g
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
      pullback.fst g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) ≫
        ι = f') :
    ∃ (dz : σ → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c)
      (dℓ : (ℓ : Q →+ k) → (∀ n, ℓ (θ n) = 0) →
        (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c),
      (∀ j l, (dz j).d (X := op ⊤) (ψ.appTop (AffineSpace.coord _ l)) =
        if j = l then (1 : Γ(U, ⊤)) else 0) ∧
      (∀ j q, (dz j).d (X := op ⊤)
        ((ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q))) = 0) ∧
      (∀ ℓ hℓ q, (dℓ ℓ hℓ).d (X := op ⊤)
        ((ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q))) =
        (f' ≫ t).appTop ((Scheme.ΓSpecIso (.of k)).inv (ℓ q)) *
          ((ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q)))) ∧
      (∀ ℓ hℓ j, (dℓ ℓ hℓ).d (X := op ⊤) (ψ.appTop (AffineSpace.coord _ j)) = 0) := by
  obtain ⟨e, he_fst, he_C, he_X⟩ :=
    exists_iso_affineSpace_pullback (AddMonoidAlgebra.mapDomainRingHom k θ) σ g
  letI inst : Algebra (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q)) :=
    (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ).toAlgebra
  have hA : ∀ a : AddMonoidAlgebra k N,
      algebraMap (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q)) a =
        MvPolynomial.C (AddMonoidAlgebra.mapDomainRingHom k θ a) := fun a => rfl
  let Eh : MvPolynomial σ (AddMonoidAlgebra k Q) →+* Γ(U, ⊤) :=
    (ψ.appTop.hom).comp (((e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
      (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop.hom).comp
        (Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv.hom)
  have hz : ∀ l, ψ.appTop (AffineSpace.coord _ l) = Eh (MvPolynomial.X l) := fun l => by
    show _ = ψ.appTop ((e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
      (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop _)
    rw [he_X]
  have hχ : ∀ x : AddMonoidAlgebra k Q,
      (ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x) =
        Eh (MvPolynomial.C x) := fun x => by
    show ψ.appTop (((𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x)) =
      ψ.appTop ((e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
      (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop _)
    rw [he_C]
  haveI : IsIso e.hom := inferInstance
  haveI : Etale (ψ ≫ e.hom) := inferInstance
  have ext : ∀ d : Derivation (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q))
      (MvPolynomial σ (AddMonoidAlgebra k Q)),
      ∃ δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c,
        ∀ x, δ.d (X := op ⊤) (Eh x) = Eh (d x) := by
    intro d
    obtain ⟨D, hD⟩ := exists_derivation_pullback_snd_appTop d g
    obtain ⟨δU, hδU, -⟩ := MMP.Etale.existsUnique_derivation_extension (ψ ≫ e.hom)
      (pullback.fst g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))) D
    obtain ⟨δ, hδ⟩ := exists_derivation_comp
      ((ψ ≫ e.hom) ≫ pullback.fst g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))) ι f' (by
      rw [Category.assoc, Category.assoc, ← Category.assoc e.hom, he_fst]
      simpa using hf') δU
    refine ⟨δ, fun x => ?_⟩
    have h2 : D.d (X := op ⊤) ((pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv x)) =
        (pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv (d x)) := hD x
    have h1 := hδU ⊤ ((pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv x))
    rw [h2] at h1
    rw [hδ ⊤ (Eh x)]
    exact h1
  have hconst : ∀ c : k, Eh (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)) c) =
      (f' ≫ t).appTop ((Scheme.ΓSpecIso (.of k)).inv c) := by
    intro c
    have hk : algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)) =
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ).comp
          (algebraMap k (AddMonoidAlgebra k N)) := by
      ext c
      simp [MvPolynomial.algebraMap_apply]
    have hk' : Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)))) =
        Spec.map (CommRingCat.ofHom (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N))) := by
      rw [← Spec.map_comp, hk]
      rfl
    have hfι : ψ ≫ e.hom ≫ pullback.fst g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ))) ≫ ι = f' := by
      rw [← Category.assoc e.hom, he_fst]
      simpa using hf'
    have hmor : ψ ≫ e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ))) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)))) = f' ≫ t := by
      rw [hk', ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc, hgt]
      rw [← hfι]
      simp
    have h1 : (Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv
        (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)) c) =
        (Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q))))).appTop
          ((Scheme.ΓSpecIso (.of k)).inv c) := (specMap_appTop_inv _ c).symm
    show ψ.appTop ((e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv
          (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)) c))) = _
    rw [h1, ← hmor]
    rfl
  have Hz : ∀ j : σ, ∃ δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c,
      (∀ l, δ.d (X := op ⊤) (Eh (MvPolynomial.X l)) = if j = l then (1 : Γ(U, ⊤)) else 0) ∧
      (∀ x, δ.d (X := op ⊤) (Eh (MvPolynomial.C x)) = 0) := by
    intro j
    obtain ⟨d, hdX, hdC, -⟩ := exists_pderiv θ hA j
    obtain ⟨δ, hδ⟩ := ext d
    refine ⟨δ, fun l => ?_, fun x => ?_⟩
    · rw [hδ, hdX]
      split_ifs
      · exact map_one Eh
      · exact map_zero Eh
    · rw [hδ, hdC]
      exact map_zero Eh
  have Hw : ∀ ℓ : Q →+ k, (∀ n, ℓ (θ n) = 0) →
      ∃ δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c,
      (∀ j, δ.d (X := op ⊤) (Eh (MvPolynomial.X j)) = 0) ∧
      (∀ x, δ.d (X := op ⊤) (Eh (MvPolynomial.C x)) = Eh (MvPolynomial.C (wQ ℓ x))) ∧
      (∀ q, δ.d (X := op ⊤) (Eh (MvPolynomial.C (AddMonoidAlgebra.of' k Q q))) =
        (f' ≫ t).appTop ((Scheme.ΓSpecIso (.of k)).inv (ℓ q)) *
          Eh (MvPolynomial.C (AddMonoidAlgebra.of' k Q q))) := by
    intro ℓ hℓ
    obtain ⟨d, hdX, hdq, hdC, -⟩ := exists_weight θ hA ℓ hℓ
    obtain ⟨δ, hδ⟩ := ext d
    refine ⟨δ, fun j => ?_, fun x => ?_, fun q => ?_⟩
    · rw [hδ, hdX]
      exact map_zero Eh
    · rw [hδ, hdC]
    · rw [hδ, hdq, Algebra.smul_def, map_mul, hconst]
  choose dz hdz using Hz
  choose dℓ hdℓ using Hw
  refine ⟨dz, dℓ, fun j l => ?_, fun j q => ?_, fun ℓ hℓ q => ?_, fun ℓ hℓ j => ?_⟩
  · rw [hz, (hdz j).1]
  · rw [hχ, (hdz j).2]
  · rw [hχ, (hdℓ ℓ hℓ).2.2]
  · rw [hz, (hdℓ ℓ hℓ).1]


open Opposite in
/-- The coordinate and weight derivations of a toroidal chart over any field
(`ToroidalChartOverBase.exists_coordDerivation_weightDerivation` without the boundary). -/
private theorem tzeq5x_exists_coordDerivation_weightDerivation {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    let z : Fin c.m → Γ(c.U, ⊤) := fun j ↦ c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
    let const : k → Γ(c.U, ⊤) := fun a ↦ (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
    let G := Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range
    let ev : (G →+ k) → c.Q → k := fun ℓ q ↦
      ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))
    ∃ (dz : Fin c.m → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
      (dℓ : (G →+ k) → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c),
      (∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) ∧
      (∀ j q, (dz j).d (X := op ⊤) (χ q) = 0) ∧
      (∀ ℓ q, (dℓ ℓ).d (X := op ⊤) (χ q) = const (ev ℓ q) * χ q) ∧
      (∀ ℓ j, (dℓ ℓ).d (X := op ⊤) (z j) = 0) := by
  intro χ z const G ev
  haveI := c.etale_ψ
  have hgt := ChartExistence.uV_comp (c.V.ι ≫ sB)
    (fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down))
  let ℓ' : (G →+ k) → (c.Q →+ k) := fun ℓ =>
    ℓ.comp ((QuotientAddGroup.mk' _).comp Algebra.GrothendieckAddGroup.of)
  have hℓ' : ∀ (ℓ : G →+ k) (n : ULift.{u} (Fin c.r) →₀ ℕ), ℓ' ℓ (c.θ n) = 0 := by
    intro ℓ n
    have h0 : (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (c.θ n)) : G) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨Algebra.GrothendieckAddGroup.of n, ?_⟩
      exact DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) n
    show ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (c.θ n))) = 0
    rw [h0, map_zero]
  obtain ⟨dz, dℓ, h3, h4, h5, h6⟩ := tzeq5x_exists_derivations_of_etale c.θ
    (σ := ULift.{u} (Fin c.m)) _ c.V.ι sB hgt c.ψ c.etale_ψ (c.φ ≫ f) c.pr_comp_ψ
  refine ⟨fun j => dz ⟨j⟩, fun ℓ => dℓ (ℓ' ℓ) (hℓ' ℓ), fun j l => ?_,
    fun j q => ?_, fun ℓ q => ?_, fun ℓ j => ?_⟩
  · have := h3 ⟨j⟩ ⟨l⟩
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl] at this
      rw [if_pos rfl]
      exact this
    · have hne : (⟨j⟩ : ULift.{u} (Fin c.m)) ≠ ⟨l⟩ := fun h => hjl (ULift.up.inj h)
      rw [if_neg hne] at this
      rw [if_neg hjl]
      exact this
  · exact h4 ⟨j⟩ q
  · have := h5 (ℓ' ℓ) (hℓ' ℓ) q
    rw [Category.assoc] at this
    exact this
  · exact h6 (ℓ' ℓ) (hℓ' ℓ) ⟨j⟩


/-- The derivation of `Γ(U, V)` given by a derivation of `𝒪_U`. -/
private noncomputable def tzeq5x_derAt {U S : Scheme.{u}} {g : U ⟶ S}
    (δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c) (V : U.Opens) :
    Derivation ℤ Γ(U, V) Γ(U, V) :=
  Derivation.mk' (δ.d (X := Opposite.op V)).toIntLinearMap (fun a b => δ.d_mul a b)

/-- A derivation of `𝒪_U` relative to `B` kills the sections coming from `B`. -/
private theorem tzeq5x_d_appLE_eq_zero {U W B : Scheme.{u}} (φ : U ⟶ W) (f : W ⟶ B)
    (δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation (φ ≫ f).c)
    {R : B.Opens} {A : W.Opens} {A' : U.Opens} (hA : A ≤ f ⁻¹ᵁ R) (hA' : A' ≤ φ ⁻¹ᵁ A)
    (r : Γ(B, R)) :
    δ.d (X := Opposite.op A') (φ.appLE A A' hA' (f.appLE R A hA r)) = 0 := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE,
    CommRingCat.comp_apply, δ.d_map]
  have : δ.d (X := Opposite.op ((φ ≫ f) ⁻¹ᵁ R)) ((φ ≫ f).app R r) = 0 := δ.d_app r
  rw [this]
  exact map_zero _

/-- On a chart at a point of an affine open `A` over an affine open `R` of the base, the
relative logarithmic dimension is at most the number of generators of `Γ(A)` over `Γ(R)`. -/
private theorem tzeq5x_le_card_of_mem {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (R : B.affineOpens) (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) (s : Finset Γ(W, A.1))
    (hs : letI := (f.appLE R.1 A.1 hA).hom.toAlgebra
      Algebra.adjoin Γ(B, R.1) (s : Set Γ(W, A.1)) = ⊤)
    {w : W} (hw : w ∈ A.1) (c : ToroidalChartOverBase sB DB f DW w) :
    c.relativeLogDimension ≤ s.card := by
  classical
  obtain ⟨x, hx⟩ := c.mem_range
  have hxA : x ∈ c.φ ⁻¹ᵁ A.1 := by
    show c.φ.base x ∈ A.1
    rw [hx]; exact hw
  obtain ⟨A', hA'aff, hxA', hA'le⟩ := exists_isAffineOpen_mem_and_subset hxA
  haveI : Nonempty A' := ⟨⟨x, hxA'⟩⟩
  haveI := Scheme.component_nontrivial c.U A'
  haveI := c.etale_φ
  have hα := Helpers_lem_tzn1_etale_derivations.etale_appLE c.φ A.2 hA'aff hA'le
  obtain ⟨ι, _, ℓ, hli, hcard⟩ := tzeq5x_exists_weights k c.θ c.injective_gp
  obtain ⟨dz, dℓ, h1, h2, h3, h4⟩ := tzeq5x_exists_coordDerivation_weightDerivation c
  let D : Fin c.m ⊕ ι → Derivation ℤ Γ(c.U, A') Γ(c.U, A') :=
    Sum.elim (fun j => tzeq5x_derAt (dz j) A') (fun i => tzeq5x_derAt (dℓ (ℓ i)) A')
  letI := (f.appLE R.1 A.1 hA).hom.toAlgebra
  have hD : ∀ i r, D i ((c.φ.appLE A.1 A' hA'le).hom (algebraMap Γ(B, R.1) Γ(W, A.1) r)) = 0 := by
    intro i r
    rcases i with j | i
    · exact tzeq5x_d_appLE_eq_zero c.φ f (dz j) hA hA'le r
    · exact tzeq5x_d_appLE_eq_zero c.φ f (dℓ (ℓ i)) hA hA'le r
  have hind : ∀ a : Fin c.m ⊕ ι → Γ(c.U, A'), (∀ y, ∑ i, a i * D i y = 0) → a = 0 := by
    intro a ha
    obtain ⟨h5, h6⟩ := c.eq_zero_of_sum_smul_derivation_eq_zero (c.φ ≫ f) ℓ hli dz
      (fun i => dℓ (ℓ i)) h1 h2 (fun i q => h3 (ℓ i) q) (fun i j => h4 (ℓ i) j) A'
      (fun j => a (Sum.inl j)) (fun i => a (Sum.inr i)) (fun y => by
        have := ha y
        rw [Fintype.sum_sum_type] at this
        exact this)
    funext i
    rcases i with j | i
    · exact congrFun h5 j
    · exact congrFun h6 i
  have := tzeq5x_card_le_of_etale _ hα s hs D hD hind
  rw [Fintype.card_sum, Fintype.card_fin] at this
  unfold ToroidalChartOverBase.relativeLogDimension
  omega

/-- **Item 5 (bounded relative logarithmic dimension).** On a `B`-scheme `W` of finite type over
`k`, over an SNC base, the relative logarithmic dimensions of all toroidal charts are bounded
(by `dim W`). -/
private theorem tzeq5_exists_relativeLogDimension_le {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hB : IsSNCBase sB DB) [LocallyOfFiniteType (f ≫ sB)] [CompactSpace W] :
    ∃ n : ℤ, ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w),
      (c.relativeLogDimension : ℤ) ≤ n := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  have hloc : ∀ w : W, ∃ A : W.Opens, w ∈ A ∧ ∃ N : ℕ, ∀ w' : W, w' ∈ A →
      ∀ c : ToroidalChartOverBase sB DB f DW w', c.relativeLogDimension ≤ N := by
    intro w
    obtain ⟨R, hR, hfw, -⟩ := exists_isAffineOpen_mem_and_subset (X := B) (U := ⊤)
      (x := f.base w) trivial
    obtain ⟨A, hA, hwA, hAle⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ R) (x := w) hfw
    have hft := HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨R, hR⟩ ⟨A, hA⟩ hAle
    letI := (f.appLE R A hAle).hom.toAlgebra
    obtain ⟨s, hs⟩ := hft.out
    exact ⟨A, hwA, s.card, fun w' hw' c =>
      tzeq5x_le_card_of_mem ⟨R, hR⟩ ⟨A, hA⟩ hAle s hs hw' c⟩
  choose A hwA N hN using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun w => (A w : Set W))
    (fun w => (A w).isOpen) (fun w _ => Set.mem_iUnion.2 ⟨w, hwA w⟩)
  refine ⟨(t.sup N : ℕ), fun w c => ?_⟩
  obtain ⟨w0, hw0t, hw0⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
  have h1 := hN w0 w hw0 c
  have h2 : N w0 ≤ t.sup N := Finset.le_sup hw0t
  exact_mod_cast h1.trans h2

/-- An endomorphism of the relative normalization lying over `b` (on the target) and over a lift
`c` of `b` (on the source). The identity lies over the identity. -/
private theorem tzeq6x_norm_id {P U : Scheme.{u}} (j : U ⟶ P) [QuasiCompact j]
    [QuasiSeparated j] :
    𝟙 j.normalization ≫ j.fromNormalization = j.fromNormalization ≫ 𝟙 P ∧
      ∃ c : U ⟶ U, c ≫ j = j ≫ 𝟙 P ∧ j.toNormalization ≫ 𝟙 _ = c ≫ j.toNormalization :=
  ⟨by simp, 𝟙 U, by simp, by simp⟩

/-- Endomorphisms of the relative normalization lying over `b₁` and `b₂` compose to one lying
over `b₁ ≫ b₂`. -/
private theorem tzeq6x_norm_comp {P U : Scheme.{u}} (j : U ⟶ P) [QuasiCompact j]
    [QuasiSeparated j] {b₁ b₂ : P ⟶ P} {ψ₁ ψ₂ : j.normalization ⟶ j.normalization}
    (h₁ : ψ₁ ≫ j.fromNormalization = j.fromNormalization ≫ b₁ ∧
      ∃ c : U ⟶ U, c ≫ j = j ≫ b₁ ∧ j.toNormalization ≫ ψ₁ = c ≫ j.toNormalization)
    (h₂ : ψ₂ ≫ j.fromNormalization = j.fromNormalization ≫ b₂ ∧
      ∃ c : U ⟶ U, c ≫ j = j ≫ b₂ ∧ j.toNormalization ≫ ψ₂ = c ≫ j.toNormalization) :
    (ψ₁ ≫ ψ₂) ≫ j.fromNormalization = j.fromNormalization ≫ (b₁ ≫ b₂) ∧
      ∃ c : U ⟶ U, c ≫ j = j ≫ (b₁ ≫ b₂) ∧
        j.toNormalization ≫ (ψ₁ ≫ ψ₂) = c ≫ j.toNormalization := by
  obtain ⟨h₁, c₁, hc₁, h₁'⟩ := h₁
  obtain ⟨h₂, c₂, hc₂, h₂'⟩ := h₂
  refine ⟨by rw [Category.assoc, h₂, reassoc_of% h₁], c₁ ≫ c₂, ?_, ?_⟩
  · rw [Category.assoc, hc₂, reassoc_of% hc₁]
  · rw [reassoc_of% h₁', h₂', Category.assoc]

/-- Uniqueness of the endomorphism of the relative normalization lying over an isomorphism. -/
private theorem tzeq6x_norm_unique {P U : Scheme.{u}} (j : U ⟶ P) [Mono j] [QuasiCompact j]
    [QuasiSeparated j] {b b' : P ⟶ P} (hb : b ≫ b' = 𝟙 P) (hb' : b' ≫ b = 𝟙 P)
    {ψ₁ ψ₂ : j.normalization ⟶ j.normalization}
    (h₁ : ψ₁ ≫ j.fromNormalization = j.fromNormalization ≫ b ∧
      ∃ c : U ⟶ U, c ≫ j = j ≫ b ∧ j.toNormalization ≫ ψ₁ = c ≫ j.toNormalization)
    (h₂ : ψ₂ ≫ j.fromNormalization = j.fromNormalization ≫ b ∧
      ∃ c : U ⟶ U, c ≫ j = j ≫ b ∧ j.toNormalization ≫ ψ₂ = c ≫ j.toNormalization) :
    ψ₁ = ψ₂ := by
  obtain ⟨h₁, c₁, hc₁, h₁'⟩ := h₁
  obtain ⟨h₂, c₂, hc₂, h₂'⟩ := h₂
  have hc : c₁ = c₂ := by rw [← cancel_mono j, hc₁, hc₂]
  haveI : IsIso b' := ⟨b, hb', hb⟩
  refine Scheme.Hom.normalization.hom_ext j ψ₁ ψ₂ (j.fromNormalization ≫ b')
    (by rw [h₁', h₂', hc]) ?_ ?_
  · rw [reassoc_of% h₁, hb, Category.comp_id]
  · rw [reassoc_of% h₂, hb, Category.comp_id]

/-- Existence of an endomorphism of the relative normalization of an open immersion lying over an
isomorphism `b` which preserves the open. -/
private theorem tzeq6x_norm_exists {P U : Scheme.{u}} (j : U ⟶ P) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] {b b' : P ⟶ P} (hb : b ≫ b' = 𝟙 P) (hb' : b' ≫ b = 𝟙 P)
    (hV : Set.range (j ≫ b) ⊆ Set.range j) :
    ∃ ψ : j.normalization ⟶ j.normalization,
      ψ ≫ j.fromNormalization = j.fromNormalization ≫ b ∧
        ∃ c : U ⟶ U, c ≫ j = j ≫ b ∧ j.toNormalization ≫ ψ = c ≫ j.toNormalization := by
  haveI : IsIso b' := ⟨b, hb', hb⟩
  let c : U ⟶ U := IsOpenImmersion.lift j (j ≫ b) hV
  have hc : c ≫ j = j ≫ b := IsOpenImmersion.lift_fac _ _ _
  have H : j = (c ≫ j.toNormalization) ≫ (j.fromNormalization ≫ b') := by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization_assoc, reassoc_of% hc, hb,
      Category.comp_id]
  refine ⟨j.normalizationDesc _ _ H, ?_, c, hc, ?_⟩
  · have := j.normalizationDesc_comp _ _ H
    calc j.normalizationDesc _ _ H ≫ j.fromNormalization
        = (j.normalizationDesc _ _ H ≫ j.fromNormalization ≫ b') ≫ b := by
          rw [Category.assoc, Category.assoc, hb', Category.comp_id]
      _ = j.fromNormalization ≫ b := by rw [this]
  · exact j.toNormalization_normalizationDesc _ _ H

/-- A family of endomorphisms, multiplicative in the order of `Function.comp`, is a group
homomorphism to the automorphisms. -/
private theorem tzeq6x_exists_monoidHom {X : Scheme.{u}} {G : Type v} [Group G]
    (F : G → (X ⟶ X)) (h1 : F 1 = 𝟙 X) (hmul : ∀ γ δ : G, F (γ * δ) = F δ ≫ F γ) :
    ∃ φ : G →* Aut X, ∀ γ : G, (φ γ).asIso.hom = F γ := by
  have hinv : ∀ γ : G, F γ ≫ F γ⁻¹ = 𝟙 X := fun γ ↦ by rw [← hmul, inv_mul_cancel, h1]
  have hinv' : ∀ γ : G, F γ⁻¹ ≫ F γ = 𝟙 X := fun γ ↦ by rw [← hmul, mul_inv_cancel, h1]
  refine ⟨{ toFun := fun γ ↦ .of ⟨F γ, F γ⁻¹, hinv γ, hinv' γ⟩
            map_one' := ?_
            map_mul' := ?_ }, fun γ ↦ rfl⟩
  · ext1; ext1; exact h1
  · intro γ δ; ext1; ext1; exact hmul γ δ

/-- The vanishing ideal of a closed subset stable under an automorphism is stable. -/
private theorem tzeq6x_comap_vanishingIdeal {X : Scheme.{u}} {φ ψ : X ⟶ X}
    (h₁ : φ ≫ ψ = 𝟙 X) (h₂ : ψ ≫ φ = 𝟙 X) (Z : TopologicalSpace.Closeds X)
    (hZ : φ.base ⁻¹' (Z : Set X) = Z) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap φ = Scheme.IdealSheafData.vanishingIdeal Z := by
  have hφψ : ∀ x, φ (ψ x) = x := fun x ↦ by rw [← Scheme.Hom.comp_apply, h₂]; rfl
  have himφ : φ.base '' (Z : Set X) = Z := by
    conv_lhs => rw [← hZ]
    exact Set.image_preimage_eq _ (fun x ↦ ⟨ψ x, hφψ x⟩)
  have hψ : ψ.base ⁻¹' (Z : Set X) = Z := by
    ext x
    constructor
    · intro hx
      have : φ (ψ x) ∈ (Z : Set X) := by rw [← Set.mem_preimage, hZ]; exact hx
      rwa [hφψ] at this
    · intro hx
      have hψφ : ∀ x, ψ (φ x) = x := fun x ↦ by rw [← Scheme.Hom.comp_apply, h₁]; rfl
      obtain ⟨y, hy, rfl⟩ : x ∈ φ.base '' (Z : Set X) := by rwa [himφ]
      show ψ (φ y) ∈ (Z : Set X)
      rwa [hψφ]
  have himψ : ψ.base '' (Z : Set X) = Z := by
    conv_lhs => rw [← hψ]
    exact Set.image_preimage_eq _ (fun x ↦ ⟨φ x, by rw [← Scheme.Hom.comp_apply, h₁]; rfl⟩)
  have key : ∀ (θ : X ⟶ X), θ.base '' (Z : Set X) = Z →
      (Scheme.IdealSheafData.vanishingIdeal Z).comap θ ≤
        Scheme.IdealSheafData.vanishingIdeal Z := by
    intro θ hθ
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_vanishingIdeal]
    refine le_of_eq (congrArg _ ?_)
    ext1
    rw [TopologicalSpace.Closeds.coe_closure, hθ, Z.isClosed.closure_eq]
  refine le_antisymm (key φ himφ) ?_
  calc Scheme.IdealSheafData.vanishingIdeal Z
      = ((Scheme.IdealSheafData.vanishingIdeal Z).comap ψ).comap φ := by
        rw [← Scheme.IdealSheafData.comap_comp, h₁, Scheme.IdealSheafData.comap_id]
    _ ≤ (Scheme.IdealSheafData.vanishingIdeal Z).comap φ :=
        Scheme.IdealSheafData.comap_mono φ (key ψ himψ)

/-- **Item 6 (group actions on normalized base changes).** An action of `G` on `W` over `B`
preserving `D_W` lifts to the base change `(W'', D_{W''}, f'')` of `(W, D_W, f)` along
`β : (B'', D'') ⟶ B`: an action over `B''`, compatible with the projection `g : W'' ⟶ W` and
preserving `D_{W''}`. -/
private theorem tzeq6_exists_monoidHom_aut_normalizedBaseChange {B W B'' W'' : Scheme.{u}}
    {f : W ⟶ B} {DW : W.IdealSheafData} {β : B'' ⟶ B} {D'' : Mori.Divisor B''}
    {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (h : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    {G : Type v} [Group G] (ρ : G →* Aut W) (hρf : ∀ γ : G, (ρ γ).asIso.hom ≫ f = f)
    (hρD : ∀ γ : G, DW.comap (ρ γ).asIso.hom = DW) :
    ∃ ρ'' : G →* Aut W'', ∀ γ : G,
      (ρ'' γ).asIso.hom ≫ g = g ≫ (ρ γ).asIso.hom ∧ (ρ'' γ).asIso.hom ≫ f'' = f'' ∧
        DW''.comap (ρ'' γ).asIso.hom = DW'' := by
  obtain ⟨hqc, e, hg, hf'', hD⟩ := h
  let V := pullback.snd f β ⁻¹ᵁ D''.supp.compl
  haveI : QuasiSeparated V.ι := instQuasiSeparatedOfMonoScheme _
  let b : G → (pullback f β ⟶ pullback f β) := fun γ ↦
    pullback.map f β f β (ρ γ).asIso.hom (𝟙 _) (𝟙 _) (by simp [hρf γ]) (by simp)
  have hbfst : ∀ γ, b γ ≫ pullback.fst f β = pullback.fst f β ≫ (ρ γ).asIso.hom := fun γ ↦
    pullback.lift_fst _ _ _
  have hbsnd : ∀ γ, b γ ≫ pullback.snd f β = pullback.snd f β := fun γ ↦ by
    simp [b]
  have hb1 : b 1 = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [b]
  have hbmul : ∀ γ δ, b (γ * δ) = b δ ≫ b γ := fun γ δ ↦ by
    apply pullback.hom_ext <;> simp [b]
  have hbinv : ∀ γ, b γ ≫ b γ⁻¹ = 𝟙 _ := fun γ ↦ by rw [← hbmul, inv_mul_cancel, hb1]
  have hbinv' : ∀ γ, b γ⁻¹ ≫ b γ = 𝟙 _ := fun γ ↦ by rw [← hbmul, mul_inv_cancel, hb1]
  have hV : ∀ γ, Set.range (V.ι ≫ b γ) ⊆ Set.range V.ι := fun γ ↦ by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show pullback.snd f β ((V.ι ≫ b γ) x) ∈ (D''.supp.compl : Set B'')
    rw [← Scheme.Hom.comp_apply, Category.assoc, hbsnd]
    exact x.2
  have hex := fun γ ↦ tzeq6x_norm_exists V.ι (hbinv γ) (hbinv' γ) (hV γ)
  let ψ : G → (V.ι.normalization ⟶ V.ι.normalization) := fun γ ↦ (hex γ).choose
  have hψ := fun γ ↦ (hex γ).choose_spec
  have hψ1 : ψ 1 = 𝟙 _ :=
    tzeq6x_norm_unique V.ι (hbinv 1) (hbinv' 1) (hψ 1) (hb1 ▸ tzeq6x_norm_id V.ι)
  have hψmul : ∀ γ δ, ψ (γ * δ) = ψ δ ≫ ψ γ := fun γ δ ↦
    tzeq6x_norm_unique V.ι (hbinv _) (hbinv' _) (hψ _)
      ((hbmul γ δ) ▸ tzeq6x_norm_comp V.ι (hψ δ) (hψ γ))
  obtain ⟨ρ'', hρ''⟩ := tzeq6x_exists_monoidHom (fun γ ↦ e.hom ≫ ψ γ ≫ e.inv)
    (by simp only [hψ1, Category.id_comp]; exact e.hom_inv_id) (fun γ δ ↦ by simp [hψmul])
  have hcg : ∀ γ, (ρ'' γ).asIso.hom ≫ g = g ≫ (ρ γ).asIso.hom := fun γ ↦ by
    rw [hρ'', ← hg, Category.assoc, Category.assoc, e.inv_hom_id_assoc, reassoc_of% (hψ γ).1,
      hbfst]
    simp only [Category.assoc]
    rfl
  have hcf : ∀ γ, (ρ'' γ).asIso.hom ≫ f'' = f'' := fun γ ↦ by
    rw [hρ'', ← hf'', Category.assoc, Category.assoc, e.inv_hom_id_assoc, reassoc_of% (hψ γ).1,
      hbsnd]
  refine ⟨ρ'', fun γ ↦ ⟨hcg γ, hcf γ, ?_⟩⟩
  have hDsupp : ⇑(ρ γ).asIso.hom ⁻¹' (DW.support : Set W) = DW.support := by
    have := congrArg (fun I : W.IdealSheafData ↦ (I.support : Set W)) (hρD γ)
    simpa only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
      using this
  rw [hD]
  refine tzeq6x_comap_vanishingIdeal (ρ'' γ).asIso.hom_inv_id (ρ'' γ).asIso.inv_hom_id _ ?_
  rw [TopologicalSpace.Closeds.coe_sup, Set.preimage_union, TopologicalSpace.Closeds.coe_preimage,
    TopologicalSpace.Closeds.coe_preimage, ← Set.preimage_comp, ← Set.preimage_comp]
  have e₁ : ⇑g ∘ ⇑(ρ'' γ).asIso.hom = ⇑(ρ γ).asIso.hom ∘ ⇑g := funext fun x ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← Scheme.Hom.comp_apply, hcg,
      Scheme.Hom.comp_apply]
  have e₂ : ⇑f'' ∘ ⇑(ρ'' γ).asIso.hom = ⇑f'' := funext fun x ↦ by
    rw [Function.comp_apply, ← Scheme.Hom.comp_apply, hcf]
  rw [e₁, e₂, Set.preimage_comp, hDsupp]

open MonoidalCategory CartesianMonoidalCategory LaurentPolynomial in
/-- The first component of the paired recursion of `tzeq7a_exists_stage_monoidHom_aut` is the
composite `W_n ⟶ W`. -/
private theorem tzeq7ax_fst_eq {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (P : ∀ (i : ℕ) (Y : Scheme.{u}) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
      (actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
        (Over.mk (fY ≫ sB))) (t : Fin i → Γ(Y, ⊤)),
      CobordantSequence sB DB f DW i Y fY DY actY t → (Y ⟶ W) → Prop)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, False))
      (fun {i Y fY DY actY t} S' _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∨ P i Y fY DY actY t S' ih.1)) S).1 =
      CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S := by
  induction S with
  | nil => rfl
  | snoc _ _ _ _ _ _ σ _ _ _ _ _ _ _ ih => exact congrArg (σ ≫ ·) ih

open MonoidalCategory CartesianMonoidalCategory LaurentPolynomial in
/-- The action of `G` given by the recursion in `tzeq7a_exists_stage_monoidHom_aut` on the last
stage of a cobordant sequence is compatible with the composite, over `B`, preserves the boundary
and commutes with the torus action. -/
private theorem tzeq7ax_props {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {G : Type v} [Group G] (ρ : G →* Aut W) (hρf : ∀ γ : G, (ρ γ).asIso.hom ≫ f = f)
    (hρD : ∀ γ : G, DW.comap (ρ γ).asIso.hom = DW)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) (Φ : G →* Aut X)
    (hΦ : CobordantSequence.rec
        (motive := fun _ X₁ _ _ _ _ _ ↦ (G →* Aut X₁) → Prop)
        (fun _ Φ₀ ↦ Φ₀ = ρ)
        (fun {n₁ X₁ fX₁ DX₁ _ _} _ K d _ _ _ {X₂} σ s₂ act₂ _ _ _ _ _ ih Φ₂ ↦
          ∃ Φ₁ : G →* Aut X₁, ih Φ₁ ∧ ∀ g : G,
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap (Φ₁ g).asIso.hom =
              weightedSectionIdeal K d e) ∧
            (Φ₂ g).asIso.hom ≫ σ = σ ≫ (Φ₁ g).asIso.hom ∧
            (Φ₂ g).asIso.hom.appTop s₂ = s₂ ∧
            (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical.comap
                (Φ₂ g).asIso.hom =
              (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical ∧
            ∃ φ : Over.mk ((σ ≫ fX₁) ≫ sB) ⟶ Over.mk ((σ ≫ fX₁) ≫ sB),
              φ.left = (Φ₂ g).asIso.hom ∧
                act₂.smul ≫ φ =
                  ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                    (n₁ + 1)).X ◁ φ) ≫ act₂.smul)
        S Φ) :
      (∀ γ : G, (Φ γ).asIso.hom ≫
          CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
            (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S =
        CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
            (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S ≫
          (ρ γ).asIso.hom) ∧
      (∀ γ : G, (Φ γ).asIso.hom ≫ fX = fX) ∧
      (∀ γ : G, DX.comap (Φ γ).asIso.hom = DX) ∧
      ∀ γ : G, ∃ ψ : Over.mk (fX ≫ sB) ⟶ Over.mk (fX ≫ sB), ψ.left = (Φ γ).asIso.hom ∧
        act.smul ≫ ψ =
          ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ◁ ψ) ≫
            act.smul := by
  induction S with
  | nil =>
    have hΦρ : Φ = ρ := hΦ
    subst hΦρ
    refine ⟨fun γ => by simp, hρf, hρD, fun γ => ⟨Over.homMk (Φ γ).asIso.hom
      (by
        change (Φ γ).asIso.hom ≫ f ≫ sB = f ≫ sB
        rw [← Category.assoc, hρf γ]), rfl, ?_⟩⟩
    exact (leftUnitor_naturality _).symm
  | snoc S' _ _ _ _ _ σ _ _ _ _ _ _ _ ih =>
    obtain ⟨Φ₁, hΦ₁, hstep⟩ := hΦ
    obtain ⟨ih₁, ih₂, -, -⟩ := ih Φ₁ hΦ₁
    refine ⟨fun γ => ?_, fun γ => ?_, fun γ => (hstep γ).2.2.2.1, fun γ => (hstep γ).2.2.2.2⟩
    · change (Φ γ).asIso.hom ≫ σ ≫ _ = (σ ≫ _) ≫ _
      rw [← Category.assoc, (hstep γ).2.1, Category.assoc, ih₁ γ, Category.assoc]
    · rw [← Category.assoc, (hstep γ).2.1, Category.assoc, ih₂ γ]

open MonoidalCategory CartesianMonoidalCategory LaurentPolynomial in
/-- **Item 7a (a marked stage with its group action).** Let `S` be a cobordant sequence on `W`
and `P` a property of the stages `(W_i, f_i, D_i, act_i)` with their composite `W_i ⟶ W`. If some
stage before the last has `P` (the `CobordantSequence.rec` form in which
`MarkedIdeal.IsOrderReduction.exists_stage_isSubmanifoldOverBase` states its conclusion, with
`P` applied to the prefix ending at the stage and its composite), and `G`
acts on all stages as in the conclusion of
`IsLogOrderReductionFunctor.exists_monoidHom_aut_of_eq_some`, starting from an action `ρ` on `W`
over `B` preserving `D_W`, then there is a prefix `S'` of `S` whose last stage has `P`, together
with the action of `G` on that stage: compatible with the composite, over `B`, preserving the
boundary and commuting with the torus action. -/
private theorem tzeq7a_exists_stage_monoidHom_aut {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (P : ∀ (i : ℕ) (Y : Scheme.{u}) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
      (actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
        (Over.mk (fY ≫ sB))) (t : Fin i → Γ(Y, ⊤)),
      CobordantSequence sB DB f DW i Y fY DY actY t → (Y ⟶ W) → Prop)
    (hP : (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, False))
      (fun {i Y fY DY actY t} S' _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∨ P i Y fY DY actY t S' ih.1)) S).2)
    {G : Type v} [Group G] (ρ : G →* Aut W) (hρf : ∀ γ : G, (ρ γ).asIso.hom ≫ f = f)
    (hρD : ∀ γ : G, DW.comap (ρ γ).asIso.hom = DW) (Φ : G →* Aut X)
    (hΦ : CobordantSequence.rec
        (motive := fun _ X₁ _ _ _ _ _ ↦ (G →* Aut X₁) → Prop)
        (fun _ Φ₀ ↦ Φ₀ = ρ)
        (fun {n₁ X₁ fX₁ DX₁ _ _} _ K d _ _ _ {X₂} σ s₂ act₂ _ _ _ _ _ ih Φ₂ ↦
          ∃ Φ₁ : G →* Aut X₁, ih Φ₁ ∧ ∀ g : G,
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap (Φ₁ g).asIso.hom =
              weightedSectionIdeal K d e) ∧
            (Φ₂ g).asIso.hom ≫ σ = σ ≫ (Φ₁ g).asIso.hom ∧
            (Φ₂ g).asIso.hom.appTop s₂ = s₂ ∧
            (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical.comap
                (Φ₂ g).asIso.hom =
              (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical ∧
            ∃ φ : Over.mk ((σ ≫ fX₁) ≫ sB) ⟶ Over.mk ((σ ≫ fX₁) ≫ sB),
              φ.left = (Φ₂ g).asIso.hom ∧
                act₂.smul ≫ φ =
                  ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                    (n₁ + 1)).X ◁ φ) ≫ act₂.smul)
        S Φ) :
    ∃ (i : ℕ) (Y : Scheme.{u}) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
      (actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
        (Over.mk (fY ≫ sB)))
      (t : Fin i → Γ(Y, ⊤)) (S' : CobordantSequence sB DB f DW i Y fY DY actY t)
      (ΦY : G →* Aut Y),
      P i Y fY DY actY t S' (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S') ∧
      (∀ γ : G, (ΦY γ).asIso.hom ≫
          CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
            (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S' =
        CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
            (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S' ≫
          (ρ γ).asIso.hom) ∧
      (∀ γ : G, (ΦY γ).asIso.hom ≫ fY = fY) ∧
      (∀ γ : G, DY.comap (ΦY γ).asIso.hom = DY) ∧
      ∀ γ : G, ∃ ψ : Over.mk (fY ≫ sB) ⟶ Over.mk (fY ≫ sB), ψ.left = (ΦY γ).asIso.hom ∧
        actY.smul ≫ ψ =
          ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X ◁ ψ) ≫
            actY.smul := by
  induction S with
  | nil => exact (hP : False).elim
  | snoc S' _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨Φ₁, hΦ₁, -⟩ := hΦ
    rcases hP with h | h
    · exact ih h Φ₁ hΦ₁
    · rw [tzeq7ax_fst_eq P S'] at h
      exact ⟨_, _, _, _, _, _, S', Φ₁, h, tzeq7ax_props ρ hρf hρD S' Φ₁ hΦ₁⟩

/-- A group action on a scheme preserving the closed subscheme `H` restricts to `H`. -/
private theorem tzeq7bx_exists_restrict {X : Scheme.{u}} (H : X.IdealSheafData)
    {G : Type v} [Group G] (ρn : G →* Aut X) (hHG : ∀ γ : G, H.comap (ρn γ).asIso.hom = H) :
    ∃ ρZ : G →* Aut H.subscheme, ∀ γ : G,
      (ρZ γ).asIso.hom ≫ H.subschemeι = H.subschemeι ≫ (ρn γ).asIso.hom := by
  have hM : ∀ γ, H ≤ H.map (ρn γ).asIso.hom := fun γ => by
    rw [Scheme.IdealSheafData.le_map_iff_comap_le]
    exact (hHG γ).le
  let m : G → (H.subscheme ⟶ H.subscheme) := fun γ => H.subschemeMap H (ρn γ).asIso.hom (hM γ)
  have hm : ∀ γ, m γ ≫ H.subschemeι = H.subschemeι ≫ (ρn γ).asIso.hom := fun γ =>
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hmmul : ∀ γ δ, m (γ * δ) = m δ ≫ m γ := by
    intro γ δ
    rw [← cancel_mono H.subschemeι, hm, Category.assoc, hm, ← Category.assoc (m δ), hm,
      map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  have hmone : m 1 = 𝟙 _ := by
    rw [← cancel_mono H.subschemeι, hm, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id,
      Category.id_comp]
  let ρZ : G →* Aut H.subscheme :=
    { toFun := fun γ => .of ⟨m γ, m γ⁻¹, by rw [← hmmul, inv_mul_cancel, hmone],
        by rw [← hmmul, mul_inv_cancel, hmone]⟩
      map_one' := Aut.ext (Iso.ext hmone)
      map_mul' := fun γ δ => Aut.ext (Iso.ext (hmmul γ δ)) }
  exact ⟨ρZ, hm⟩

/-- A group action on the underlying scheme of an object of `Over S` by automorphisms over `S` is
an action on the object. -/
private theorem tzeq7bx_exists_overAut {S : Scheme.{u}} (Y : Over S) {G : Type v} [Group G]
    (ρ : G →* Aut Y.left) (hρ : ∀ γ : G, (ρ γ).asIso.hom ≫ Y.hom = Y.hom) :
    ∃ ρo : G →* Aut Y, ∀ γ : G, (ρo γ).asIso.hom.left = (ρ γ).asIso.hom := by
  let e : G → (Y ≅ Y) := fun γ => Over.isoMk (ρ γ).asIso (hρ γ)
  refine ⟨{ toFun := fun γ => .of (e γ), map_one' := ?_, map_mul' := ?_ }, fun γ => rfl⟩
  · apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    simp [e]
  · intro γ δ
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    simp [e, Aut.mul_asIso]

open MonoidalCategory in
/-- An automorphism `χ` of `Z` restricting an automorphism `ψ` of `X` along an equivariant
monomorphism `j : Z ⟶ X` commutes with the action of `Spec k[M]` on `Z`, when `ψ` commutes with
the action of `T` on `X` through which `Spec k[M]` acts. -/
private theorem tzeq7bx_smul_comm {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {T : Mon (Over (Spec (.of k)))} {X Z : Over (Spec (.of k))}
    (actX : ModObj T.X X) [actMX : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver
      (Spec (.of k))) X]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ T)
    (hφ : actMX.smul = (φ.hom.hom ▷ X) ≫ actX.smul)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z]
    (j : Z ⟶ X) [Mono j] [hj : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver
      (Spec (.of k))) j]
    (ψ : X ⟶ X) (hψ : actX.smul ≫ ψ = (T.X ◁ ψ) ≫ actX.smul)
    (χ : Z ⟶ Z) (hχ : χ ≫ j = j ≫ ψ) :
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ χ) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := Z) =
      ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := Z) ≫
        χ := by
  have hMψ : actMX.smul ≫ ψ =
      ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ ψ) ≫ actMX.smul := by
    rw [hφ, Category.assoc, hψ, ← Category.assoc (φ.hom.hom ▷ X), ← whisker_exchange,
      Category.assoc]
  have hj' : ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (X := Z) ≫ j =
      ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ j) ≫ actMX.smul :=
    hj.smul_hom
  rw [← cancel_mono j]
  calc _ = ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ χ) ≫
        ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ j) ≫ actMX.smul := by
        rw [Category.assoc, hj']
    _ = ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ j) ≫
        ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ ψ) ≫ actMX.smul := by
        rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hχ,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ j) ≫ actMX.smul ≫ ψ := by
        rw [hMψ]
    _ = _ := by
        rw [← Category.assoc, ← hj']
        simp only [Category.assoc]
        rw [hχ]

open MonoidalCategory CartesianMonoidalCategory LaurentPolynomial in
/-- **Item 7b (the group on the log smooth coarse model).** In the situation of the coarse model
theorem `CobordantSequence.nonempty_coarseDatum`, let `G` act on `W` over `B` and on the last
stage `X`, compatibly with the composite `σ_{n,0}`, preserving `D_X` and the `T_n`-stable
submanifold `H`, and commuting with the action of `T_n`. Then for every coarse datum `G` acts on
the log smooth coarse model `Y^tor`, so that `q : Y^tor ⟶ W` is equivariant, `Y^tor ⟶ B` is
invariant and the boundary is stable. -/
private theorem tzeq7b_exists_equivariant_logSmoothCoarseModel {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    (hW : IsQuasiProjective (f ≫ sB)) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n}
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul}
    {H : X.IdealSheafData} {m : ℕ} (hH : IsSubmanifoldOverBase sB DB fX DX H m)
    [IrreducibleSpace H.subscheme]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (d : S.CoarseDatum M φ hφ H)
    {G : Type v} [Group G] (ρ0 : G →* Aut W) (hρ0 : ∀ γ : G, (ρ0 γ).asIso.hom ≫ f = f)
    (ρn : G →* Aut X)
    (hσ : ∀ γ : G, (ρn γ).asIso.hom ≫
        CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S =
      CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S ≫
        (ρ0 γ).asIso.hom)
    (hDX : ∀ γ : G, DX.comap (ρn γ).asIso.hom = DX)
    (hHG : ∀ γ : G, H.comap (ρn γ).asIso.hom = H)
    (hT : ∀ γ : G, ∃ ψ : Over.mk (fX ≫ sB) ⟶ Over.mk (fX ≫ sB), ψ.left = (ρn γ).asIso.hom ∧
      act.smul ≫ ψ =
        ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ◁ ψ) ≫
          act.smul) :
    ∃ ρY : G →* Aut d.Ytor, ∀ γ : G,
      (ρY γ).asIso.hom ≫ d.logSmoothCoarseModel.2.2 =
          d.logSmoothCoarseModel.2.2 ≫ (ρ0 γ).asIso.hom ∧
        (ρY γ).asIso.hom ≫ d.logSmoothCoarseModel.2.1 = d.logSmoothCoarseModel.2.1 ∧
        d.logSmoothCoarseModel.1.comap (ρY γ).asIso.hom = d.logSmoothCoarseModel.1 := by
  classical
  -- normality and finite type of `Z = H.subscheme`
  have hlogX : IsLogSmoothOver sB DB fX DX := isLogSmoothOver_of_seq S
  haveI hlftX : LocallyOfFiniteType (fX ≫ sB) := locallyOfFiniteType_of_logSmooth_sm hlogX
  have hlogZ := hlogX.subscheme_of_isSubmanifoldOverBase hH
  haveI hnormZ : IsNormal (Over.mk (H.subschemeι ≫ fX ≫ sB)).left := hlogZ.isNormal
  haveI hlftZ : LocallyOfFiniteType (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom :=
    inferInstanceAs (LocallyOfFiniteType (H.subschemeι ≫ fX ≫ sB))
  -- the automorphisms of `X` are over `k`
  have hρk : ∀ γ : G, (ρn γ).asIso.hom ≫ fX ≫ sB = fX ≫ sB := by
    intro γ
    obtain ⟨ψ, hψ, -⟩ := hT γ
    rw [← hψ]
    exact Over.w ψ
  -- the restricted action on `Z`
  obtain ⟨ρZ, hZ⟩ := tzeq7bx_exists_restrict H ρn hHG
  have hρZk : ∀ γ : G, (ρZ γ).asIso.hom ≫ (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom =
      (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom := by
    intro γ
    change (ρZ γ).asIso.hom ≫ H.subschemeι ≫ fX ≫ sB = H.subschemeι ≫ fX ≫ sB
    rw [← Category.assoc, hZ, Category.assoc, hρk]
  obtain ⟨ρZo, hρZo⟩ := tzeq7bx_exists_overAut (Over.mk (H.subschemeι ≫ fX ≫ sB)) ρZ hρZk
  have hZo : ∀ γ : G, (ρZo γ).asIso.hom.left ≫ H.subschemeι =
      H.subschemeι ≫ (ρn γ).asIso.hom := fun γ => by rw [hρZo]; exact hZ γ
  have hTZ : ∀ γ : G,
      ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ (ρZo γ).asIso.hom) ≫
          ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := Over.mk (H.subschemeι ≫ fX ≫ sB)) =
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := Over.mk (H.subschemeι ≫ fX ≫ sB)) ≫ (ρZo γ).asIso.hom := by
    intro γ
    obtain ⟨ψ, hψ, hψT⟩ := hT γ
    exact tzeq7bx_smul_comm act φ hφ
      (Over.homMk H.subschemeι rfl : Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))
      ψ hψT (ρZo γ).asIso.hom (by
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left, hψ]
        exact hZo γ)
  -- the action on the torific blow-up `Z^tor`
  letI := d.actTor
  letI : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
        d.finite_irreducibleComponents ≫ (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom)) := d.actTor
  obtain ⟨ρ', hρ'⟩ := IsGoodQuotient.exists_torificBlowUp_groupAction
    (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.isGoodQuotient_πZ d.isTorificFamily.sum_eq_zero
    d.finite_irreducibleComponents d.isModHom_b ρZo (fun γ => ⟨(hTZ γ).symm⟩)
  -- the action on `Y^tor`
  obtain ⟨σ, hσπ, -⟩ := IsGoodQuotient.existsUnique_monoidHom_aut d.isGoodQuotient_πtor ρ'
    (fun γ => ((hρ' γ).1.smul_hom).symm)
  let ρtor : G →* Aut (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l))
      d.finite_irreducibleComponents) :=
    ((Over.forget (Spec (.of k))).mapAut _).comp ρ'
  have hb : ∀ γ : G, (ρtor γ).asIso.hom ≫
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
        d.finite_irreducibleComponents =
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
        d.finite_irreducibleComponents ≫ (ρZo γ).asIso.hom.left := fun γ =>
    congrArg Over.Hom.left (hρ' γ).2
  have hb' : ∀ γ : G, (ρtor γ).asIso.hom ≫
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
        d.finite_irreducibleComponents =
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
        d.finite_irreducibleComponents ≫ (ρZ γ).asIso.hom := fun γ => by
    rw [hb, hρZo]
  have hπtor : ∀ γ : G, (ρtor γ).asIso.hom ≫ d.πtor = d.πtor ≫ (σ γ).asIso.hom := hσπ
  have hD : ∀ γ : G, (ρn γ).asIso.hom.base '' (DX.support : Set X) = DX.support := by
    intro γ
    have h := congrArg (fun I : X.IdealSheafData => (I.support : Set X)) (hDX γ)
    simp only [Scheme.IdealSheafData.support_comap] at h
    have h' : (ρn γ).asIso.hom ⁻¹' (DX.support : Set X) = DX.support := h
    calc _ = (ρn γ).asIso.hom.base '' ((ρn γ).asIso.hom ⁻¹' (DX.support : Set X)) := by
          rw [h']
      _ = _ := Set.image_preimage_eq _ (ρn γ).asIso.hom.surjective
  refine ⟨σ, fun γ => ?_⟩
  have h1 := d.logSmoothCoarseModel_snd_snd_equivariant ρ0 ρn hσ ρZ hZ ρtor hb' σ hπtor γ
  have e : d.logSmoothCoarseModel.2.1 = d.logSmoothCoarseModel.2.2 ≫ f := by
    change d.p ≫ d.ι ≫ d.ρn ≫ f = (d.p ≫ d.ι ≫ d.ρn) ≫ f
    simp only [Category.assoc]
  refine ⟨h1, ?_, d.logSmoothCoarseModel_fst_comap_eq_self ρn hD ρZo hZo hTZ ρtor hb σ hπtor γ⟩
  rw [e, ← Category.assoc, h1, Category.assoc, hρ0]

/-! ### Step 2 and Step 3 -/

/-! ### Step 2: helper lemmas -/

section tzeqS2x

open MonoidalCategory CartesianMonoidalCategory LaurentPolynomial

/-- The torus `T_n`. -/
private noncomputable abbrev tzeqS2x_T (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The composite `W_n ⟶ W_0` of the blow-ups of a cobordant sequence. -/
private noncomputable abbrev tzeqS2x_comp {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}}
    {fX : X ⟶ B} {DX : X.IdealSheafData} {act : ModObj (tzeqS2x_T k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

/-- The group actions on the stages, along the recursor (the conclusion of
`IsLogOrderReductionFunctor.exists_monoidHom_aut_of_eq_some`). -/
private abbrev tzeqS2x_Inv {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {G : Type v} [Group G]
    (ρ : G →* Aut W) {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (tzeqS2x_T k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) (Φ : G →* Aut X) : Prop :=
  CobordantSequence.rec
        (motive := fun _ X₁ _ _ _ _ _ ↦ (G →* Aut X₁) → Prop)
        (fun _ Φ₀ ↦ Φ₀ = ρ)
        (fun {n₁ X₁ fX₁ DX₁ _ _} _ K d _ _ _ {X₂} σ s₂ act₂ _ _ _ _ _ ih Φ₂ ↦
          ∃ Φ₁ : G →* Aut X₁, ih Φ₁ ∧ ∀ g : G,
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap (Φ₁ g).asIso.hom =
              weightedSectionIdeal K d e) ∧
            (Φ₂ g).asIso.hom ≫ σ = σ ≫ (Φ₁ g).asIso.hom ∧
            (Φ₂ g).asIso.hom.appTop s₂ = s₂ ∧
            (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical.comap
                (Φ₂ g).asIso.hom =
              (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical ∧
            ∃ φ : Over.mk ((σ ≫ fX₁) ≫ sB) ⟶ Over.mk ((σ ≫ fX₁) ≫ sB),
              φ.left = (Φ₂ g).asIso.hom ∧
                act₂.smul ≫ φ =
                  ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                    (n₁ + 1)).X ◁ φ) ≫ act₂.smul)
        S Φ

private lemma tzeqS2x_le_weightedSectionIdeal_one {X : Scheme.{u}} (L : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) : L ≤ weightedSectionIdeal L d 1 := by
  unfold weightedSectionIdeal
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U g hg
  refine Ideal.subset_span ⟨Polynomial.X - Polynomial.C (g ^ d), Polynomial.monic_X_sub_C _,
    by simp, ?_⟩
  intro i
  simp only [Int.toNat_one, pow_one, Scheme.IdealSheafData.ideal_pow]
  rcases subsingleton_or_nontrivial Γ(X, U.1) with hs | hnt
  · rw [Subsingleton.elim (Polynomial.coeff _ i) 0]; exact Ideal.zero_mem _
  by_cases h : 1 < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
    · exact Ideal.zero_mem _
    · rw [Polynomial.natDegree_X_sub_C]; exact h
  · have h' : i = 0 ∨ i = 1 := by omega
    rcases h' with rfl | rfl
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
        zero_sub, Polynomial.natDegree_X_sub_C, tsub_zero, pow_one]
      exact (Ideal.neg_mem_iff _).2 (Ideal.pow_mem_of_mem _ hg d hd)
    · rw [Polynomial.natDegree_X_sub_C, Nat.sub_self, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top

private lemma tzeqS2x_weightedSectionIdeal_one_le_radical {X : Scheme.{u}} (L : X.IdealSheafData)
    {d : ℕ} (hd : 0 < d) : weightedSectionIdeal L d 1 ≤ L.radical := by
  unfold weightedSectionIdeal
  intro U
  refine (Scheme.IdealSheafData.ideal_ofIdeals_le _ U).trans ?_
  rw [Ideal.span_le]
  rintro g ⟨p, hp, hev, hco⟩
  show g ∈ (L.ideal U).radical
  simp only [Int.toNat_one, pow_one, Scheme.IdealSheafData.ideal_pow] at hco
  have hmem : (g ^ d) ^ p.natDegree ∈ L.ideal U := by
    have h2 := hev
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h2
    have hl : p.coeff p.natDegree = 1 := hp
    rw [hl, one_mul] at h2
    have : (g ^ d) ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * (g ^ d) ^ i := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
    rw [this]
    refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun i hi => ?_)
    refine Ideal.mul_mem_right _ _ ?_
    have hi' := Finset.mem_range.1 hi
    exact Ideal.pow_le_self (by omega) (hco i)
  exact ⟨d * p.natDegree, by rw [pow_mul]; exact hmem⟩

/-- The support of the ideal of sections of weight one of `L` is the support of `L`. -/
private lemma tzeqS2x_support_weightedSectionIdeal_one {X : Scheme.{u}} (L : X.IdealSheafData)
    {d : ℕ} (hd : 0 < d) : (weightedSectionIdeal L d 1).support = L.support := by
  refine le_antisymm ?_ ?_
  · exact Scheme.IdealSheafData.support_antitone (tzeqS2x_le_weightedSectionIdeal_one L hd)
  · calc L.support = L.radical.support := (Scheme.IdealSheafData.support_radical L).symm
      _ ≤ (weightedSectionIdeal L d 1).support :=
          Scheme.IdealSheafData.support_antitone
            (tzeqS2x_weightedSectionIdeal_one_le_radical L hd)

/-- The stage invariants of the group actions on the stages of a cobordant sequence: the action
on the last stage lies over the action on `W` through the composite, over `B`, preserves the
boundary, commutes with the torus action and preserves the untouched open. -/
private theorem tzeqS2x_inv {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {G : Type v} [Group G]
    (ρ : G →* Aut W) (hρB : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (hρD : ∀ g, DW.comap (ρ g).asIso.hom = DW)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (tzeqS2x_T k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) (Φ : G →* Aut X)
    (hΦ : tzeqS2x_Inv ρ S Φ) (g : G) :
    (Φ g).asIso.hom ≫ tzeqS2x_comp S = tzeqS2x_comp S ≫ (ρ g).asIso.hom ∧
      (Φ g).asIso.hom ≫ fX = fX ∧ DX.comap (Φ g).asIso.hom = DX ∧
      (∃ φ : Over.mk (fX ≫ sB) ⟶ Over.mk (fX ≫ sB), φ.left = (Φ g).asIso.hom ∧
        act.smul ≫ φ = ((tzeqS2x_T k n).X ◁ φ) ≫ act.smul) ∧
      (Φ g).asIso.hom ⁻¹ᵁ S.untouchedOpen = S.untouchedOpen := by
  induction S with
  | nil hW =>
    have hΦρ : Φ = ρ := hΦ
    subst hΦρ
    refine ⟨by simp [tzeqS2x_comp], hρB g, hρD g,
      ⟨Over.homMk (Φ g).asIso.hom (by dsimp; rw [← Category.assoc, hρB g]), rfl, ?_⟩, ?_⟩
    · exact (leftUnitor_naturality _).symm
    · rfl
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wSI X' σ s act' isCB smul_comp smul_s hX' hact'
      ih =>
    obtain ⟨Φ₁, h₁, hg⟩ := hΦ
    obtain ⟨hJ, hσ, -, hD, hT⟩ := hg g
    obtain ⟨ih1, ih2, -, -, ih5⟩ := ih Φ₁ h₁
    have hKs : ∀ x, (Φ₁ g).asIso.hom x ∈ (K.support : Set X) ↔ x ∈ (K.support : Set X) := by
      have h1 := congrArg (fun I : X.IdealSheafData => (I.support : Set X)) (hJ 1)
      simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
        tzeqS2x_support_weightedSectionIdeal_one K hK.pos] at h1
      intro x
      exact Set.ext_iff.mp h1 x
    refine ⟨?_, ?_, hD, hT, ?_⟩
    · change (Φ g).asIso.hom ≫ σ ≫ tzeqS2x_comp S = (σ ≫ tzeqS2x_comp S) ≫ (ρ g).asIso.hom
      rw [← Category.assoc, hσ, Category.assoc, ih1, Category.assoc]
    · rw [← Category.assoc, hσ, Category.assoc, ih2]
    · change (Φ g).asIso.hom ⁻¹ᵁ (σ ⁻¹ᵁ (S.untouchedOpen ⊓ K.support.compl)) =
        σ ⁻¹ᵁ (S.untouchedOpen ⊓ K.support.compl)
      rw [← Scheme.Hom.comp_preimage, hσ, Scheme.Hom.comp_preimage]
      congr 1
      ext x
      change (Φ₁ g).asIso.hom x ∈ S.untouchedOpen ∧ (Φ₁ g).asIso.hom x ∉ (K.support : Set X) ↔
        x ∈ S.untouchedOpen ∧ x ∉ (K.support : Set X)
      rw [hKs x]
      exact and_congr_left' (SetLike.ext_iff.mp ih5 x)

/-- The first component of a marked recursor is the composite of the blow-ups. -/
private theorem tzeqS2x_rec_fst {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (b : Prop)
    (Q : ∀ (i : ℕ) (Y : Scheme.{u}) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
      (actY : ModObj (tzeqS2x_T k i).X (Over.mk (fY ≫ sB))) (t : Fin i → Γ(Y, ⊤)),
      CobordantSequence sB DB f DW i Y fY DY actY t → Y.IdealSheafData → (Y ⟶ W) → Prop → Prop)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (tzeqS2x_T k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, b))
      (fun {i Y fY DY actY t} S' K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, Q i Y fY DY actY t S' K ih.1 ih.2)) S).1 = tzeqS2x_comp S := by
  induction S with
  | nil hW => rfl
  | snoc S K d hK comap_K comap_wSI σ s act' isCB smul_comp smul_s hX' hact' ih =>
    change σ ≫ _ = σ ≫ tzeqS2x_comp S
    rw [ih]

/-- **Extracting a marked stage with its group action.** If some stage before the last of `S`
has the property `P`, there is a prefix of `S` ending at such a stage, with the group action on
it along the recursor. -/
private theorem tzeqS2x_extract {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {G : Type v} [Group G] (ρ : G →* Aut W)
    (P : ∀ (i : ℕ) (Y : Scheme.{u}) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
      (actY : ModObj (tzeqS2x_T k i).X (Over.mk (fY ≫ sB))) (t : Fin i → Γ(Y, ⊤)),
      CobordantSequence sB DB f DW i Y fY DY actY t → (Y ⟶ W) → Prop)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (tzeqS2x_T k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s)
    (hP : (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, False))
      (fun {i Y fY DY actY t} S' _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∨ P i Y fY DY actY t S' ih.1)) S).2)
    (Φ : G →* Aut X) (hΦ : tzeqS2x_Inv ρ S Φ) :
    ∃ (i : ℕ) (Y : Scheme.{u}) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
      (actY : ModObj (tzeqS2x_T k i).X (Over.mk (fY ≫ sB))) (t : Fin i → Γ(Y, ⊤))
      (S' : CobordantSequence sB DB f DW i Y fY DY actY t) (ΦY : G →* Aut Y),
      P i Y fY DY actY t S' (tzeqS2x_comp S') ∧ tzeqS2x_Inv ρ S' ΦY := by
  induction S with
  | nil hW => exact hP.elim
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wSI X' σ s act' isCB smul_comp smul_s hX' hact'
      ih =>
    obtain ⟨Φ₁, h₁, -⟩ := hΦ
    rcases hP with hP | hP
    · exact ih hP Φ₁ h₁
    · have e := tzeqS2x_rec_fst (k := k) (sB := sB) (DB := DB) (f := f) (DW := DW) False
        (fun i Y fY DY actY t S' _ π b ↦ b ∨ P i Y fY DY actY t S' π) S
      refine ⟨n, X, fX, DX, act, s₀, S, Φ₁, ?_, h₁⟩
      rw [← e]
      exact hP

/-- The image condition on the centres, along the recursor, is monotone in the target set. -/
private theorem tzeqS2x_rec_centres_mono {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {A A' : Set W} (hA : A ⊆ A')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (tzeqS2x_T k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s)
    (h : (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ (X ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, True))
      (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ A)) S).2) :
    (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ (X ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, True))
      (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ A')) S).2 := by
  induction S with
  | nil hW => trivial
  | snoc S K d hK comap_K comap_wSI σ s act' isCB smul_comp smul_s hX' hact' ih =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨ih h1, ?_⟩
    have e := tzeqS2x_rec_fst (k := k) (sB := sB) (DB := DB) (f := f) (DW := DW) True
      (fun _ _ _ _ _ _ _ K π b ↦ b ∧ π.base '' (K.support : Set _) ⊆ A) S
    have e' := tzeqS2x_rec_fst (k := k) (sB := sB) (DB := DB) (f := f) (DW := DW) True
      (fun _ _ _ _ _ _ _ K π b ↦ b ∧ π.base '' (K.support : Set _) ⊆ A') S
    rw [e] at h2
    rw [e']
    exact h2.trans hA

/-- The logarithmic support of `(ℐ, 1)` lies in the support of `ℐ`. -/
private theorem tzeqS2x_logSupport_subset {W B : Scheme.{u}} (f : W ⟶ B) (DW I : W.IdealSheafData) :
    MarkedIdeal.logSupport f DW ⟨I, 1⟩ ⊆ (I.support : Set W) := by
  have h := setOf_le_logOrder_eq_support f DW I (a := 1) le_rfl
  have hle : I ≤ logDerivativeIdeal f DW 0 I := by
    unfold logDerivativeIdeal
    refine le_sInf fun J hJ => ?_
    haveI : IsIso (⊤ : W.Opens).ι := by rw [← Scheme.topIso_hom]; infer_instance
    have h1 : I.comap (⊤ : W.Opens).ι ≤ J.comap (⊤ : W.Opens).ι :=
      Scheme.IdealSheafData.le_def.2 fun V g hg => hJ ⊤ [] (Nat.zero_le _) (by intro δ hδ; cases hδ) V g hg
    calc I = I.comap (inv (⊤ : W.Opens).ι ≫ (⊤ : W.Opens).ι) := by
            rw [IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
      _ = (I.comap (⊤ : W.Opens).ι).comap (inv (⊤ : W.Opens).ι) :=
            Scheme.IdealSheafData.comap_comp _ _ _
      _ ≤ (J.comap (⊤ : W.Opens).ι).comap (inv (⊤ : W.Opens).ι) :=
            Scheme.IdealSheafData.comap_mono _ h1
      _ = J := by
            rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
              Scheme.IdealSheafData.comap_id]
  intro w hw
  have : w ∈ ((logDerivativeIdeal f DW 0 I).support : Set W) := by
    rw [← h]; exact hw
  exact Scheme.IdealSheafData.support_antitone hle this

/-- Projective space over a field is projective. -/
private theorem tzeqS2x_isProjective_toSpec (k : Type u) [Field k] (N : ℕ) :
    IsProjective (Intersection.ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) := by
  have hbase : IsProjective (projectiveSpaceOver N (Spec (.of k)) ↘ Spec (.of k)) :=
    IsProjectiveMorphism.isProjective ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
  rw [← Intersection.ProjSpace.isoProjectiveSpaceOver_hom_fst]
  exact IsProjective.comp_iso _ hbase

/-- A morphism from a reduced scheme whose range lies in the range of a closed immersion factors
through it. -/
private theorem tzeqS2x_exists_lift {X Y Z : Scheme.{u}} [IsReduced Y] (i : X ⟶ Z)
    [IsClosedImmersion i] (h : Y ⟶ Z) (hr : Set.range h ⊆ Set.range i) :
    ∃ l : Y ⟶ X, l ≫ i = h := by
  have hker : h.ker = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (h '' (⊤ : TopologicalSpace.Closeds Y))) := by
    rw [← Scheme.IdealSheafData.map_vanishingIdeal, Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.nilradical_eq_bot, Scheme.IdealSheafData.map_bot]
  have H : i.ker ≤ h.ker := by
    rw [hker, ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal,
      ← SetLike.coe_subset_coe, Scheme.Hom.support_ker, TopologicalSpace.Closeds.coe_closure]
    refine closure_mono ?_
    rintro _ ⟨y, -, rfl⟩
    exact hr ⟨y, rfl⟩
  exact ⟨IsClosedImmersion.lift i h H, IsClosedImmersion.lift_fac i h H⟩

/-- The reduced closed subscheme on an irreducible closed subset is irreducible. -/
private theorem tzeqS2x_irreducibleSpace_subscheme {X : Scheme.{u}}
    (Z : TopologicalSpace.Closeds X) (hZ : IsIrreducible (Z : Set X)) :
    IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  have hemb := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.isClosedEmbedding.isEmbedding
  have hr : Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (Z : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  haveI : IrreducibleSpace (Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) := by
    rw [hr]; exact Subtype.irreducibleSpace hZ
  exact (Homeomorph.irreducibleSpace_iff hemb.toHomeomorph).2 inferInstance

/-- The reduced closed subscheme on an irreducible closed subset is integral. -/
private theorem tzeqS2x_isIntegral_subscheme {X : Scheme.{u}}
    (Z : TopologicalSpace.Closeds X) (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  haveI := tzeqS2x_irreducibleSpace_subscheme Z hZ
  haveI := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- A group action on `P` over `B₁` induces one on the base change `P ×_{B₁} B₂`. -/
private theorem tzeqS2x_pullbackAction {P B₁ B₂ : Scheme.{u}} (p : P ⟶ B₁) (β : B₂ ⟶ B₁)
    {G : Type v} [Group G] (Φ : G →* Aut P) (hΦ : ∀ γ, (Φ γ).asIso.hom ≫ p = p) :
    ∃ ρ0 : G →* Aut (pullback p β), ∀ γ,
      (ρ0 γ).asIso.hom ≫ pullback.fst p β = pullback.fst p β ≫ (Φ γ).asIso.hom ∧
        (ρ0 γ).asIso.hom ≫ pullback.snd p β = pullback.snd p β := by
  let φ : G → (pullback p β ⟶ pullback p β) := fun γ =>
    pullback.map p β p β (Φ γ).asIso.hom (𝟙 B₂) (𝟙 B₁) (by simp [hΦ γ]) (by simp)
  have hφmul : ∀ γ δ, φ (γ * δ) = φ δ ≫ φ γ := by
    intro γ δ
    simp only [φ, map_mul, Aut.mul_asIso, Iso.trans_hom]
    rw [pullback.map_comp]
    simp
  have hφone : φ 1 = 𝟙 _ := by
    simp only [φ, map_one, Aut.one_asIso, Iso.refl_hom]
    exact pullback.map_id
  let ρ0 : G →* Aut (pullback p β) :=
    { toFun := fun γ => .of ⟨φ γ, φ γ⁻¹, by rw [← hφmul, inv_mul_cancel, hφone],
        by rw [← hφmul, mul_inv_cancel, hφone]⟩
      map_one' := Aut.ext (Iso.ext hφone)
      map_mul' := fun γ δ => Aut.ext (Iso.ext (hφmul γ δ)) }
  refine ⟨ρ0, fun γ => ⟨?_, ?_⟩⟩
  · exact pullback.lift_fst _ _ _
  · show φ γ ≫ _ = _
    simp [φ]

/-- The base change of `β ∣_ U` along `g ∣_ U`, as the restriction of `fst` over `g ⁻¹ᵁ U`. -/
private lemma tzeqS2x_isPullback_fst_restrict {Z B B' : Scheme.{u}} (g : Z ⟶ B) (β : B' ⟶ B)
    (U : B.Opens) :
    ∃ ℓ : (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).toScheme ⟶ (β ⁻¹ᵁ U).toScheme,
      IsPullback (pullback.fst g β ∣_ g ⁻¹ᵁ U) ℓ (g ∣_ U) (β ∣_ U) ∧
        ℓ ≫ (β ⁻¹ᵁ U).ι = (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ pullback.snd g β := by
  have h1 := (isPullback_morphismRestrict (pullback.fst g β) (g ⁻¹ᵁ U)).paste_vert
    (IsPullback.of_hasPullback g β)
  have h2 := isPullback_morphismRestrict β U
  have h3 := isPullback_morphismRestrict g U
  have hw : ((pullback.fst g β ∣_ g ⁻¹ᵁ U) ≫ (g ∣_ U)) ≫ U.ι =
      ((pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ pullback.snd g β) ≫ β := by
    rw [Category.assoc, h3.w]
    exact h1.w
  refine ⟨h2.lift ((pullback.fst g β ∣_ g ⁻¹ᵁ U) ≫ (g ∣_ U))
    ((pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ pullback.snd g β) hw, ?_, h2.lift_snd _ _ _⟩
  refine IsPullback.of_bot ?_ (h2.lift_fst _ _ hw).symm h2
  rw [h2.lift_snd, h3.w]
  exact h1

/-- The base change of an isomorphism over `U` is an isomorphism over the preimage of `U`. -/
private lemma tzeqS2x_isIso_fst_restrict {Z B B' : Scheme.{u}} (g : Z ⟶ B) (β : B' ⟶ B)
    (U : B.Opens) [IsIso (β ∣_ U)] : IsIso (pullback.fst g β ∣_ g ⁻¹ᵁ U) := by
  obtain ⟨ℓ, hℓ, -⟩ := tzeqS2x_isPullback_fst_restrict g β U
  exact hℓ.isIso_fst_of_isIso
/-- **Birationality onto the main component.** A morphism `q : Zn ⟶ P ×_{B₁} B₂` onto the closure
`C` of the part of the preimage of `Z₁ ⊆ P` over the open `V` where `β` is an isomorphism, which
is birational onto `C`, factors through a birational `ζ : Zn ⟶ Z₁`. -/
private theorem tzeqS2x_birational {P B₁ B₂ Z₁ Zn : Scheme.{u}} (p : P ⟶ B₁) (β : B₂ ⟶ B₁)
    (V : B₁.Opens) [IsIso (β ∣_ V)] (hV : (V : Set B₁).Nonempty)
    [IsIntegral Z₁] (i : Z₁ ⟶ P) [IsClosedImmersion i] (hs : Surjective (i ≫ p))
    [IsIntegral Zn] (q : Zn ⟶ pullback p β)
    (C : TopologicalSpace.Closeds (pullback p β : Scheme.{u}))
    (hC : (C : Set (pullback p β : Scheme.{u})) =
      closure ((pullback.fst p β).base ⁻¹' (Set.range i ∩ p.base ⁻¹' (V : Set B₁))))
    (hCirr : IsIrreducible (C : Set (pullback p β : Scheme.{u})))
    (q' : Zn ⟶ (Scheme.IdealSheafData.vanishingIdeal C).subscheme)
    (hq' : q' ≫ (Scheme.IdealSheafData.vanishingIdeal C).subschemeι = q)
    (O₂ : (Scheme.IdealSheafData.vanishingIdeal C).subscheme.Opens)
    (hO₂ : Dense (O₂ : Set (Scheme.IdealSheafData.vanishingIdeal C).subscheme))
    [IsIso (q' ∣_ O₂)] :
    ∃ ζ : Zn ⟶ Z₁, ζ ≫ i = q ≫ pullback.fst p β ∧ Mori.IsBirationalMorphism ζ := by
  classical
  set ι := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι with hιdef
  haveI : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    tzeqS2x_irreducibleSpace_subscheme C hCirr
  haveI : IsReduced (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal C
  have hrι : Set.range ι = (C : Set (pullback p β : Scheme.{u})) := by
    rw [hιdef, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hCsub : (C : Set (pullback p β : Scheme.{u})) ⊆ (pullback.fst p β).base ⁻¹' Set.range i := by
    rw [hC]
    exact closure_minimal (fun x hx => hx.1)
      (i.isClosedEmbedding.isClosed_range.preimage (pullback.fst p β).continuous)
  obtain ⟨ζ₂, hζ₂⟩ := tzeqS2x_exists_lift i (ι ≫ pullback.fst p β) (by
    rintro _ ⟨y, rfl⟩
    have : ι y ∈ (C : Set (pullback p β : Scheme.{u})) := hrι ▸ ⟨y, rfl⟩
    exact hCsub this)
  -- the open `O₁ = Z₁ ∩ p⁻¹(V)` and the isomorphism over it
  haveI hfstQ : IsIso (pullback.fst p β ∣_ (p ⁻¹ᵁ V)) := tzeqS2x_isIso_fst_restrict p β V
  have htrans : ∀ (f g : (Scheme.IdealSheafData.vanishingIdeal C).subscheme ⟶ P), f = g →
      IsClosedImmersion (g ∣_ (p ⁻¹ᵁ V)) → IsClosedImmersion (f ∣_ (p ⁻¹ᵁ V)) := by
    rintro f g rfl h; exact h
  haveI hιc : IsClosedImmersion ι := by rw [hιdef]; infer_instance
  haveI hcl1 : IsClosedImmersion ((ζ₂ ≫ i) ∣_ (p ⁻¹ᵁ V)) := by
    refine htrans _ _ hζ₂ ?_
    rw [morphismRestrict_comp]
    exact @IsClosedImmersion.comp _ _ _ _ _
      (IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) hιc _) inferInstance
  haveI : IsClosedImmersion (ζ₂ ∣_ (i ⁻¹ᵁ (p ⁻¹ᵁ V)) ≫ i ∣_ (p ⁻¹ᵁ V)) := by
    rw [← morphismRestrict_comp]; exact hcl1
  haveI : IsClosedImmersion (ζ₂ ∣_ (i ⁻¹ᵁ (p ⁻¹ᵁ V))) :=
    IsClosedImmersion.of_comp_isClosedImmersion _ (i ∣_ (p ⁻¹ᵁ V))
  haveI : Surjective (ζ₂ ∣_ (i ⁻¹ᵁ (p ⁻¹ᵁ V))) := by
    refine ⟨fun y => ?_⟩
    have hyQ : i y.1 ∈ ((p ⁻¹ᵁ V : P.Opens) : Set P) := y.2
    have hsur : Function.Surjective (pullback.fst p β ∣_ (p ⁻¹ᵁ V)) :=
      (asIso (pullback.fst p β ∣_ (p ⁻¹ᵁ V))).hom.homeomorph.surjective
    obtain ⟨w, hw⟩ := hsur (⟨i y.1, hyQ⟩ : (p ⁻¹ᵁ V).toScheme)
    have hw1 : pullback.fst p β w.1 = i y.1 := by
      rw [← morphismRestrict_base_coe]; exact congrArg Subtype.val hw
    have hwC : w.1 ∈ (C : Set (pullback p β : Scheme.{u})) := by
      rw [hC]
      refine subset_closure ⟨⟨y.1, hw1.symm⟩, ?_⟩
      show p (pullback.fst p β w.1) ∈ (V : Set B₁)
      rw [hw1]; exact hyQ
    obtain ⟨x₀, hx₀⟩ := hrι.symm ▸ hwC
    have hζx : ζ₂ x₀ = y.1 := by
      apply i.isClosedEmbedding.injective
      show (ζ₂ ≫ i) x₀ = i y.1
      rw [hζ₂, Scheme.Hom.comp_apply, hx₀, hw1]
    have hx₀O : x₀ ∈ ζ₂ ⁻¹ᵁ (i ⁻¹ᵁ (p ⁻¹ᵁ V)) := by
      show ζ₂ x₀ ∈ ((i ⁻¹ᵁ (p ⁻¹ᵁ V) : Z₁.Opens) : Set Z₁)
      rw [hζx]; exact y.2
    let a : (ζ₂ ⁻¹ᵁ (i ⁻¹ᵁ (p ⁻¹ᵁ V))).toScheme := ⟨x₀, hx₀O⟩
    refine ⟨a, Subtype.ext ?_⟩
    rw [morphismRestrict_base_coe]
    exact hζx
  haveI : IsIso (ζ₂ ∣_ (i ⁻¹ᵁ (p ⁻¹ᵁ V))) := isIso_of_isClosedImmersion_of_surjective _
  have hO₁ : ((i ⁻¹ᵁ (p ⁻¹ᵁ V) : Z₁.Opens) : Set Z₁).Nonempty := by
    obtain ⟨b, hb⟩ := hV
    obtain ⟨z, hz⟩ := (i ≫ p).surjective b
    refine ⟨z, ?_⟩
    show p (i z) ∈ (V : Set B₁)
    rw [← Scheme.Hom.comp_apply, hz]; exact hb
  have hζ₂b : Mori.IsBirationalMorphism ζ₂ :=
    Resolution.isBirationalMorphism_of_isIso_restrict ζ₂ _ hO₁
  haveI : Nonempty (Scheme.IdealSheafData.vanishingIdeal C).subscheme := by
    obtain ⟨z⟩ : Nonempty Zn := inferInstance
    exact ⟨q' z⟩
  have hq'b : Mori.IsBirationalMorphism q' :=
    Resolution.isBirationalMorphism_of_isIso_restrict q' O₂ hO₂.nonempty
  refine ⟨q' ≫ ζ₂, ?_, tzeq_isBirationalMorphism_comp hq'b hζ₂b⟩
  rw [Category.assoc, hζ₂, ← Category.assoc, hq']

/-- **Surjectivity over the base.** If `q` hits the part of the preimage of `Z₁` over `V`, whose
preimage in `B₂` is dense, and `q ≫ snd` has closed range, then `q ≫ snd` is surjective. -/
private theorem tzeqS2x_surjective {P B₁ B₂ Z₁ Zn : Scheme.{u}} (p : P ⟶ B₁) (β : B₂ ⟶ B₁)
    (i : Z₁ ⟶ P) (hs : Surjective (i ≫ p)) (V : Set B₁) (hdense : Dense (β.base ⁻¹' V))
    (q : Zn ⟶ pullback p β)
    (hq : (pullback.fst p β).base ⁻¹' (Set.range i ∩ p.base ⁻¹' V) ⊆ Set.range q)
    (hcl : IsClosed (Set.range (q ≫ pullback.snd p β))) :
    Surjective (q ≫ pullback.snd p β) := by
  have hsub : β.base ⁻¹' V ⊆ Set.range (q ≫ pullback.snd p β) := by
    intro b hb
    obtain ⟨z, hz⟩ := (i ≫ p).surjective (β b)
    obtain ⟨x, hx1, hx2⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := β) (i z) b
      (by rw [← Scheme.Hom.comp_apply, hz])
    obtain ⟨y, hy⟩ := hq ⟨⟨z, hx1.symm⟩, by
      show p (pullback.fst p β x) ∈ V
      rw [hx1, ← Scheme.Hom.comp_apply, hz]; exact hb⟩
    exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, hx2]⟩
  have : Set.range (q ≫ pullback.snd p β) = Set.univ :=
    Set.eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_minimal hsub hcl)
  refine ⟨fun b => ?_⟩
  have hb : b ∈ Set.range (q ≫ pullback.snd p β) := by rw [this]; trivial
  exact hb

/-- The preimage of a closure under an isomorphism of schemes. -/
private theorem tzeqS2x_preimage_closure {X Y : Scheme.{u}} (φ : X ⟶ Y) [IsIso φ] (A : Set Y) :
    φ.base ⁻¹' closure A = closure (φ.base ⁻¹' A) :=
  φ.homeomorph.preimage_closure A

/-- The reduced structure on a closed subset is pulled back along an isomorphism to the reduced
structure on its preimage. -/
private theorem tzeqS2x_comap_vanishingIdeal {X Y : Scheme.{u}} (φ : X ⟶ Y) [IsIso φ]
    (Z : TopologicalSpace.Closeds Y) (Z' : TopologicalSpace.Closeds X)
    (h : φ.base ⁻¹' (Z : Set Y) = Z') :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap φ = Scheme.IdealSheafData.vanishingIdeal Z' := by
  rw [FourfoldProofs.FractionalLogComplexProof.comap_vanishingIdeal_eq φ Z]
  congr 1
  exact TopologicalSpace.Closeds.ext h

/-- `G`-stability of the closure of `π⁻¹(Z₂) ∩ O`, for `G` compatible with `π`, `Z₂` and `O`. -/
private theorem tzeqS2x_comap_stable {Y X₂ : Scheme.{u}} (π : Y ⟶ X₂) (O : Y.Opens)
    (Z₂ : Set X₂) (φ : Y ⟶ Y) [IsIso φ] (ψ : X₂ ⟶ X₂) (hφπ : φ ≫ π = π ≫ ψ)
    (hZ : ψ.base ⁻¹' Z₂ = Z₂) (hO : φ ⁻¹ᵁ O = O) :
    (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure (π.base ⁻¹' Z₂ ∩ (O : Set Y)), isClosed_closure⟩).comap φ =
      Scheme.IdealSheafData.vanishingIdeal
        ⟨closure (π.base ⁻¹' Z₂ ∩ (O : Set Y)), isClosed_closure⟩ := by
  refine tzeqS2x_comap_vanishingIdeal φ _ _ ?_
  change φ.base ⁻¹' closure (π.base ⁻¹' Z₂ ∩ (O : Set Y)) = closure (π.base ⁻¹' Z₂ ∩ (O : Set Y))
  rw [tzeqS2x_preimage_closure]
  congr 1
  ext x
  have hx : π (φ x) = ψ (π x) := by
    rw [← Scheme.Hom.comp_apply, hφπ, Scheme.Hom.comp_apply]
  have hOx : φ x ∈ O ↔ x ∈ O := SetLike.ext_iff.mp hO x
  change π (φ x) ∈ Z₂ ∧ φ x ∈ O ↔ π x ∈ Z₂ ∧ x ∈ O
  rw [hx, hOx]
  exact and_congr_left' (Set.ext_iff.mp hZ (π x))

/-- An automorphism compatible, through a closed immersion, with a group action preserves its
range. -/
private theorem tzeqS2x_preimage_range {Z₁ P : Scheme.{u}} {G : Type v} [Group G]
    (ρ₁ : G →* Aut Z₁) (Φ : G →* Aut P) (i : Z₁ ⟶ P)
    (h : ∀ γ : G, (ρ₁ γ).asIso.hom ≫ i = i ≫ (Φ γ).asIso.hom) (γ : G) :
    (Φ γ).asIso.hom.base ⁻¹' Set.range i = Set.range i := by
  ext x
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(ρ₁ γ⁻¹).asIso.hom z, ?_⟩
    have e : (Φ γ).asIso.hom ≫ (Φ γ⁻¹).asIso.hom = 𝟙 P := by
      rw [← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, e]
    rfl
  · rintro ⟨z, rfl⟩
    exact ⟨(ρ₁ γ).asIso.hom z, by rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]⟩



/-- The property of a stage given by the local desingularization: `Z_l`, the closure of
`π⁻¹(Z₂) ∩ O_l`, is an irreducible torus-stable submanifold with a free orbit on a dense open
and with closure of image `Z₂`. -/
private def tzeqS2x_LD {k : Type u} [Field k] {B₂ X₂ : Scheme.{u}} (s₂ : B₂ ⟶ Spec (.of k))
    (D₂ : Mori.Divisor B₂) (f₂ : X₂ ⟶ B₂) (DX₂ : X₂.IdealSheafData) (Z₂ : Set X₂) (i : ℕ)
    (Y : Scheme.{u}) (fY : Y ⟶ B₂) (DY : Y.IdealSheafData)
    (actY : ModObj (tzeqS2x_T k i).X (Over.mk (fY ≫ s₂))) (t : Fin i → Γ(Y, ⊤))
    (S' : CobordantSequence s₂ D₂ f₂ DX₂ i Y fY DY actY t) (π : Y ⟶ X₂) : Prop :=
  let Zl : TopologicalSpace.Closeds Y :=
    ⟨closure (π.base ⁻¹' Z₂ ∩ (S'.untouchedOpen : Set Y)), isClosed_closure⟩
  let H : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zl
  IsIrreducible (Zl : Set Y) ∧
    (∃ c : ℕ, IsSubmanifoldOverBase s₂ D₂ fY DY H c) ∧
    H.comap actY.smul.left = H.comap (snd _ (Over.mk (fY ≫ s₂))).left ∧
    (∃ U : H.subscheme.Opens, Dense (U : Set H.subscheme) ∧
      Mono (pullback.fst
          (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
            (Over.mk (fY ≫ s₂))).left
          (U.ι ≫ H.subschemeι) ≫
        (lift actY.smul (snd _ (Over.mk (fY ≫ s₂)))).left)) ∧
    closure (π.base '' (Zl : Set Y)) = Z₂

/-- **Step 2, first part: the canonical order reduction and its stage.** For `P` smooth and
quasi-projective over the SNC base `(B₁, D₁)`, an integral closed subscheme `IZ` dominating `B₁`
and a group action on `P` over `B₁` preserving `IZ`, there are a base modification
`β₂ : (B₂, D₂) ⟶ (B₁, D₁)`, the induced action on `X₂ = P ×_{B₁} B₂`, and a stage of the order
reduction of `IZ 𝒪_{X₂}` with the local desingularization property and the group action on it. -/
private theorem tzeqS2x_stage {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B₁ P : Scheme.{u}} (s₁ : B₁ ⟶ Spec (.of k)) (D₁ : Mori.Divisor B₁) (hB₁ : IsSNCBase s₁ D₁)
    (p : P ⟶ B₁) [Smooth p] (hpq : IsQuasiProjective (p ≫ s₁)) [CompactSpace P]
    (IZ : P.IdealSheafData) [IsIntegral IZ.subscheme] [IsDominant (IZ.subschemeι ≫ p)]
    {G : Type v} [Group G] (Φ : G →* Aut P) (hΦp : ∀ γ, (Φ γ).asIso.hom ≫ p = p)
    (hΦI : ∀ γ, IZ.comap (Φ γ).asIso.hom = IZ) :
    ∃ (B₂ : Scheme.{u}) (s₂ : B₂ ⟶ Spec (.of k)) (D₂ : Mori.Divisor B₂) (β₂ : B₂ ⟶ B₁),
      IsBaseModification s₁ s₂ D₁ D₂ β₂ ∧
      IsLogSmoothOver s₂ D₂ (pullback.snd p β₂)
        (Scheme.IdealSheafData.vanishingIdeal (D₂.supp.preimage (pullback.snd p β₂).continuous)) ∧
      ∃ ρ0 : G →* Aut (pullback p β₂),
        (∀ γ, (ρ0 γ).asIso.hom ≫ pullback.fst p β₂ = pullback.fst p β₂ ≫ (Φ γ).asIso.hom ∧
          (ρ0 γ).asIso.hom ≫ pullback.snd p β₂ = pullback.snd p β₂) ∧
        ∃ (i : ℕ) (Y : Scheme.{u}) (fY : Y ⟶ B₂) (DY : Y.IdealSheafData)
          (actY : ModObj (tzeqS2x_T k i).X (Over.mk (fY ≫ s₂))) (t : Fin i → Γ(Y, ⊤))
          (S' : CobordantSequence s₂ D₂ (pullback.snd p β₂)
            (Scheme.IdealSheafData.vanishingIdeal
              (D₂.supp.preimage (pullback.snd p β₂).continuous)) i Y fY DY actY t)
          (ΦY : G →* Aut Y),
          tzeqS2x_LD s₂ D₂ (pullback.snd p β₂)
            (Scheme.IdealSheafData.vanishingIdeal
              (D₂.supp.preimage (pullback.snd p β₂).continuous))
            (closure ((pullback.fst p β₂).base ⁻¹' ((IZ.support : Set P) ∩
              p.base ⁻¹' (β₂.base '' (D₂.supp : Set B₂)ᶜ))))
            i Y fY DY actY t S' (tzeqS2x_comp S') ∧
          tzeqS2x_Inv ρ0 S' ΦY := by
  classical
  -- the log smooth `B₁`-scheme `P`
  set DP : P.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal (D₁.supp.preimage p.continuous) with hDP
  have hPls : IsLogSmoothOver s₁ D₁ p DP := by
    have h := hB₁.isLogSmoothOver_of_smooth p
    have e : (D₁.suppIdeal.comap p).radical = DP := by
      rw [← Scheme.IdealSheafData.vanishingIdeal_support, hDP]
      congr 1
      ext x
      rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
        TopologicalSpace.Closeds.coe_preimage, Mori.DivisorWithCoeffs.suppIdeal,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rw [e] at h
    exact h
  haveI : LocallyOfFiniteType (p ≫ s₁) := hpq.locallyOfFiniteType
  obtain ⟨n, hn⟩ := tzeq5_exists_relativeLogDimension_le (f := p) (DW := DP) hB₁
  obtain ⟨F, hF, hFc⟩ := exists_isLogOrderReductionFunctor_isCurable k n
  have hnm : (false = true → MMP.MarkedIdeal.HasMaximalLogOrder p DP (⟨IZ, 1⟩ : MMP.MarkedIdeal P)) :=
    fun h => (Bool.false_ne_true h).elim
  obtain ⟨B₂, s₂, D₂, β₂, hβ₂, hall⟩ :=
    hFc s₁ D₁ p DP ⟨IZ, 1⟩ ⟨hB₁, hPls, hn, le_rfl, hnm⟩ hpq
  have hbc : IsNormalizedBaseChange p DP β₂ D₂ (pullback.fst p β₂) (pullback.snd p β₂)
      (Scheme.IdealSheafData.vanishingIdeal (D₂.supp.preimage (pullback.snd p β₂).continuous)) :=
    isNormalizedBaseChange_pullback_of_smooth hβ₂ p rfl
  obtain ⟨hC, hFne⟩ := hall _ _ _ _ hbc
  obtain ⟨hB₂, hX₂, hdim, -, -⟩ := hC
  obtain ⟨⟨m, X, fX, DX, act, s, ⟨⟨S, l⟩, hl⟩⟩, heq⟩ := Option.ne_none_iff_exists'.mp hFne
  obtain ⟨hOR0, hOR1, hOR2, hOR3⟩ := hF
  have hnm2 : (false = true → MMP.MarkedIdeal.HasMaximalLogOrder
      (pullback.snd p β₂) (Scheme.IdealSheafData.vanishingIdeal
        (D₂.supp.preimage (pullback.snd p β₂).continuous))
      (⟨IZ.comap (pullback.fst p β₂), 1⟩ : MMP.MarkedIdeal _)) :=
    fun h => (Bool.false_ne_true h).elim
  have hS := hOR1 _ _ _ _ ⟨IZ.comap (pullback.fst p β₂), 1⟩ ⟨hB₂, hX₂, hdim, le_rfl, hnm2⟩ S l hl
    heq
  have hcen := IsLogOrderReductionFunctor.image_support_subset_logSupport
    ⟨hOR0, hOR1, hOR2, hOR3⟩ hB₂ hX₂ hdim le_rfl hnm2 S l hl heq
  have hK := tzeqS2x_rec_centres_mono
    (tzeqS2x_logSupport_subset (pullback.snd p β₂) _ (IZ.comap (pullback.fst p β₂))) S hcen
  have hloc := MarkedIdeal.IsOrderReduction.exists_stage_isSubmanifoldOverBase (f := p) rfl hβ₂
    hbc hS hK
  -- the group action on `X₂`
  obtain ⟨ρ0, hρ0⟩ := tzeqS2x_pullbackAction p β₂ Φ hΦp
  have hρ0D : ∀ γ, (Scheme.IdealSheafData.vanishingIdeal
      (D₂.supp.preimage (pullback.snd p β₂).continuous)).comap (ρ0 γ).asIso.hom =
        Scheme.IdealSheafData.vanishingIdeal
          (D₂.supp.preimage (pullback.snd p β₂).continuous) := by
    intro γ
    refine tzeqS2x_comap_vanishingIdeal _ _ _ ?_
    ext x
    change pullback.snd p β₂ ((ρ0 γ).asIso.hom x) ∈ (D₂.supp : Set B₂) ↔
      pullback.snd p β₂ x ∈ (D₂.supp : Set B₂)
    rw [← Scheme.Hom.comp_apply, (hρ0 γ).2]
  have hρ0I : ∀ γ, (IZ.comap (pullback.fst p β₂)).comap (ρ0 γ).asIso.hom =
      IZ.comap (pullback.fst p β₂) := by
    intro γ
    rw [← Scheme.IdealSheafData.comap_comp, (hρ0 γ).1, Scheme.IdealSheafData.comap_comp, hΦI]
  obtain ⟨Φn, hΦn⟩ := IsLogOrderReductionFunctor.exists_monoidHom_aut_of_eq_some
    ⟨hOR0, hOR1, hOR2, hOR3⟩ hB₂ hX₂ hdim ⟨IZ.comap (pullback.fst p β₂), 1⟩ le_rfl hnm2 heq ρ0
    (fun γ => (hρ0 γ).2) hρ0D hρ0I
  obtain ⟨i, Y, fY, DY, actY, t, S', ΦY, hP, hInv⟩ := tzeqS2x_extract ρ0
    (tzeqS2x_LD s₂ D₂ (pullback.snd p β₂) (Scheme.IdealSheafData.vanishingIdeal
        (D₂.supp.preimage (pullback.snd p β₂).continuous))
      (closure ((pullback.fst p β₂).base ⁻¹' ((IZ.support : Set P) ∩
        p.base ⁻¹' (β₂.base '' (D₂.supp : Set B₂)ᶜ))))) S hloc Φn hΦn
  exact ⟨B₂, s₂, D₂, β₂, hβ₂, hX₂, ρ0, hρ0, i, Y, fY, DY, actY, t, S', ΦY, hP, hInv⟩

/-- **Step 2, last part: the morphism to `Z₁`.** A projective `q : Zn ⟶ P ×_{B₁} B₂` onto the
closure `C` of the part over `V` of the preimage of `Z₁ ⊆ P`, birational onto `C` and compatible
with group actions, gives an equivariant projective birational `ζ : Zn ⟶ Z₁` over `β₂`, and
`q ≫ snd` is surjective. -/
private theorem tzeqS2x_finish {Z₁ B₁ B₂ P Zn : Scheme.{u}} (g₁ : Z₁ ⟶ B₁) (hg₁ : Surjective g₁)
    [IsIntegral Z₁] {G : Type v} [Group G] (ρ₁ : G →* Aut Z₁)
    (p : P ⟶ B₁) (i : Z₁ ⟶ P) [IsClosedImmersion i] (hig : i ≫ p = g₁) (Φ : G →* Aut P)
    (hΦi : ∀ γ : G, (ρ₁ γ).asIso.hom ≫ i = i ≫ (Φ γ).asIso.hom) (β₂ : B₂ ⟶ B₁)
    [CompactSpace P] [QuasiSeparatedSpace P] [CompactSpace B₂] [QuasiSeparatedSpace B₂]
    (hfstP : IsProjective (pullback.fst p β₂)) (hsndP : IsProjective (pullback.snd p β₂))
    (ρ0 : G →* Aut (pullback p β₂))
    (hρ0 : ∀ γ, (ρ0 γ).asIso.hom ≫ pullback.fst p β₂ = pullback.fst p β₂ ≫ (Φ γ).asIso.hom)
    (V : B₁.Opens) [IsIso (β₂ ∣_ V)] (hVne : (V : Set B₁).Nonempty)
    (hdense : Dense (β₂.base ⁻¹' (V : Set B₁)))
    [IsIntegral Zn] (q : Zn ⟶ pullback p β₂) (hqP : IsProjective q)
    (C : TopologicalSpace.Closeds (pullback p β₂ : Scheme.{u}))
    (hC : (C : Set (pullback p β₂ : Scheme.{u})) =
      closure ((pullback.fst p β₂).base ⁻¹' (Set.range i ∩ p.base ⁻¹' (V : Set B₁))))
    (hCirr : IsIrreducible (C : Set (pullback p β₂ : Scheme.{u})))
    (hrq : Set.range q = (C : Set (pullback p β₂ : Scheme.{u})))
    (q' : Zn ⟶ (Scheme.IdealSheafData.vanishingIdeal C).subscheme)
    (hq' : q' ≫ (Scheme.IdealSheafData.vanishingIdeal C).subschemeι = q)
    (O₂ : (Scheme.IdealSheafData.vanishingIdeal C).subscheme.Opens)
    (hO₂ : Dense (O₂ : Set (Scheme.IdealSheafData.vanishingIdeal C).subscheme))
    [IsIso (q' ∣_ O₂)] (ρY : G →* Aut Zn)
    (hρY : ∀ γ, (ρY γ).asIso.hom ≫ q = q ≫ (ρ0 γ).asIso.hom) :
    ∃ ζ : Zn ⟶ Z₁, Surjective (q ≫ pullback.snd p β₂) ∧
      (∀ γ : G, (ρY γ).asIso.hom ≫ ζ = ζ ≫ (ρ₁ γ).asIso.hom) ∧
      IsProjective ζ ∧ Mori.IsBirationalMorphism ζ ∧ ζ ≫ g₁ = (q ≫ pullback.snd p β₂) ≫ β₂ := by
  have hs : Surjective (i ≫ p) := by rw [hig]; exact hg₁
  obtain ⟨ζ, hζi, hζb⟩ := tzeqS2x_birational p β₂ V hVne i hs q C hC hCirr q' hq' O₂ hO₂
  have hqsP : IsProjective (q ≫ pullback.snd p β₂) :=
    isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hqP) hsndP
  haveI : IsProper (q ≫ pullback.snd p β₂) := hqsP.isProper
  have hgs : Surjective (q ≫ pullback.snd p β₂) := by
    refine tzeqS2x_surjective p β₂ i hs (V : Set B₁) hdense q ?_ ?_
    · rw [hrq, hC]
      exact subset_closure
    · exact (q ≫ pullback.snd p β₂).isClosedMap.isClosed_range
  have hζρ : ∀ γ, (ρY γ).asIso.hom ≫ ζ = ζ ≫ (ρ₁ γ).asIso.hom := by
    intro γ
    rw [← cancel_mono i, Category.assoc, Category.assoc, hζi, hΦi, ← Category.assoc ζ, hζi,
      ← Category.assoc, hρY, Category.assoc, hρ0, Category.assoc]
  have hζP : IsProjective ζ := by
    refine IsProjective.of_comp ζ i ?_
    rw [hζi]
    exact isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hqP) hfstP
  have hζg : ζ ≫ g₁ = (q ≫ pullback.snd p β₂) ≫ β₂ := by
    rw [← hig, ← Category.assoc, hζi, Category.assoc, pullback.condition, Category.assoc]
  exact ⟨ζ, hgs, hζρ, hζP, hζb, hζg⟩

/-- **Step 2 in a projective frame.** The conclusion of Step 2, given a closed immersion
`i : Z₁ ⟶ P` over `B₁` into a smooth projective `P ⟶ B₁` and a compatible group action on `P`. -/
private theorem tzeqS2x_main {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Z₁ B₁ P : Scheme.{u}} (s₁ : B₁ ⟶ Spec (.of k)) (D₁ : Mori.Divisor B₁)
    (hB₁ : IsSNCBase s₁ D₁) (hB₁p : Mori.IsProjectiveVariety k s₁)
    (g₁ : Z₁ ⟶ B₁) (hZ₁ : Mori.IsProjectiveVariety k (g₁ ≫ s₁)) (hg₁ : Surjective g₁)
    {G : Type v} [Group G] (ρ₁ : G →* Aut Z₁)
    (p : P ⟶ B₁) [Smooth p] (hpP : IsProjective p) (i : Z₁ ⟶ P) [IsClosedImmersion i]
    (hig : i ≫ p = g₁) (Φ : G →* Aut P) (hΦp : ∀ γ : G, (Φ γ).asIso.hom ≫ p = p)
    (hΦi : ∀ γ : G, (ρ₁ γ).asIso.hom ≫ i = i ≫ (Φ γ).asIso.hom) :
    ∃ (B₂ : Scheme.{u}) (s₂ : B₂ ⟶ Spec (.of k)) (D₂ : Mori.Divisor B₂) (β₂ : B₂ ⟶ B₁),
      IsBaseModification s₁ s₂ D₁ D₂ β₂ ∧ Mori.IsProjectiveVariety k s₂ ∧
      ∃ (Zn : Scheme.{u}) (gn : Zn ⟶ B₂) (ρn : G →* Aut Zn) (ζn : Zn ⟶ Z₁)
        (Dn : Zn.IdealSheafData),
        Mori.IsNormalVariety k (gn ≫ s₂) ∧ Mori.IsProjectiveVariety k (gn ≫ s₂) ∧
        Surjective gn ∧
        (∀ γ : G, (ρn γ).asIso.hom ≫ ζn = ζn ≫ (ρ₁ γ).asIso.hom) ∧
        IsProjective ζn ∧ Mori.IsBirationalMorphism ζn ∧
        (∀ γ : G, (ρn γ).asIso.hom ≫ gn = gn) ∧ ζn ≫ g₁ = gn ≫ β₂ ∧
        (∀ γ : G, Dn.comap (ρn γ).asIso.hom = Dn) ∧
        IsLogSmoothOver s₂ D₂ gn Dn := by
  classical
  haveI hB₁v : AlgebraicGeometry.IsVariety k s₁ := hB₁p.toIsVariety
  haveI hZ₁v : AlgebraicGeometry.IsVariety k (g₁ ≫ s₁) := hZ₁.toIsVariety
  haveI : IsIntegral Z₁ := hZ₁v.toIsIntegral
  haveI : IsIntegral B₁ := hB₁v.toIsIntegral
  have hs₁P : IsProjective s₁ := ((isProjectiveVariety_iff_isProjective' k s₁).mp hB₁p).2
  have hpsP : IsProjective (p ≫ s₁) :=
    isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hpP) hs₁P
  have hpq := isQuasiProjective_of_isProjective hpsP
  haveI : IsProper (p ≫ s₁) := hpsP.isProper
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (p ≫ s₁)
  haveI : IsSeparated (p ≫ s₁) := hpsP.isSeparated
  haveI : QuasiSeparated (p ≫ s₁) := IsSeparated.instQuasiSeparated _
  haveI : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated (p ≫ s₁)
  -- the ideal of `Z₁`
  have hirr : IsIrreducible (Set.range i) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ Z₁).image _ i.continuous.continuousOn
  set Zc : TopologicalSpace.Closeds P := ⟨Set.range i, i.isClosedEmbedding.isClosed_range⟩ with hZc
  haveI : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme :=
    tzeqS2x_isIntegral_subscheme Zc hirr
  have hIZs : ((Scheme.IdealSheafData.vanishingIdeal Zc).support : Set P) = Set.range i :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal Zc
  haveI : Surjective ((Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι ≫ p) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨z, hz⟩ := g₁.surjective b
    have : i z ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, hIZs]; exact ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := this
    exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, hig, hz]⟩
  have hΦI : ∀ γ, (Scheme.IdealSheafData.vanishingIdeal Zc).comap (Φ γ).asIso.hom =
      Scheme.IdealSheafData.vanishingIdeal Zc := fun γ =>
    tzeqS2x_comap_vanishingIdeal _ _ _ (tzeqS2x_preimage_range ρ₁ Φ i hΦi γ)
  obtain ⟨B₂, s₂, D₂, β₂, hβ₂, hX₂, ρ0, hρ0, n, Y, fY, DY, actY, t, S', ΦY, hP, hInv⟩ :=
    tzeqS2x_stage s₁ D₁ hB₁ p hpq (Scheme.IdealSheafData.vanishingIdeal Zc) Φ hΦp hΦI
  have hB₂ := hβ₂.isSNCBase_source
  haveI hB₂v : AlgebraicGeometry.IsVariety k s₂ := hB₂.isVariety
  haveI : IsIntegral B₂ := hB₂v.toIsIntegral
  set Z₂ : Set (pullback p β₂ : Scheme.{u}) := closure ((pullback.fst p β₂).base ⁻¹'
    (((Scheme.IdealSheafData.vanishingIdeal Zc).support : Set P) ∩
      p.base ⁻¹' (β₂.base '' (D₂.supp : Set B₂)ᶜ))) with hZ₂
  obtain ⟨hZirr, ⟨c, hH⟩, hHT, hfree, hcl⟩ := hP
  set Zl : TopologicalSpace.Closeds Y :=
    ⟨closure ((tzeqS2x_comp S').base ⁻¹' Z₂ ∩ (S'.untouchedOpen : Set Y)), isClosed_closure⟩
    with hZl
  set H : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zl with hHdef
  -- projectivity of `X₂ = P ×_{B₁} B₂`
  have hsndP : IsProjective (pullback.snd p β₂) :=
    IsProjective.of_isPullback (IsPullback.of_hasPullback p β₂).flip hpP
  have hfstP : IsProjective (pullback.fst p β₂) :=
    IsProjective.of_isPullback (IsPullback.of_hasPullback p β₂) hβ₂.isGrothendieckProjective
  have hs₂P : IsProjective s₂ := by
    rw [← hβ₂.comp_eq]
    exact isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective
      (Or.inr hβ₂.isGrothendieckProjective) hs₁P
  have hX₂P : IsProjective (pullback.snd p β₂ ≫ s₂) :=
    isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hsndP) hs₂P
  have hW := isQuasiProjective_of_isProjective hX₂P
  haveI : IsProper (pullback.snd p β₂ ≫ s₂) := hX₂P.isProper
  haveI : IsSeparated (pullback.snd p β₂ ≫ s₂) := hX₂P.isSeparated
  haveI : QuasiSeparated (pullback.snd p β₂ ≫ s₂) := IsSeparated.instQuasiSeparated _
  haveI : CompactSpace (pullback p β₂ : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd p β₂ ≫ s₂)
  haveI : QuasiSeparatedSpace (pullback p β₂ : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd p β₂ ≫ s₂)
  -- the torus `Spec k[M]` and its actions
  obtain ⟨M, hM1, hM2, hM3, ⟨φ⟩⟩ := tzeq1_exists_torusIso k n
  letI := hM1
  haveI := hM2
  haveI := hM3
  obtain ⟨actM, hφ⟩ := tzeq1_exists_modObj_restrict (act := actY) φ.hom (Over.mk (fY ≫ s₂))
  have hHM : H.comap actM.smul.left = H.comap
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (fY ≫ s₂))).left := by
    rw [hφ, Over.comp_left, Scheme.IdealSheafData.comap_comp, hHT,
      ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, whiskerRight_snd]
  obtain ⟨instH, hModH⟩ := tzeq2_exists_modObj_subscheme
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (fY ≫ s₂) (act := actM) H hHM
  letI := actM
  letI := instH
  haveI := hModH
  haveI : IrreducibleSpace H.subscheme := tzeqS2x_irreducibleSpace_subscheme Zl hZirr
  obtain ⟨d⟩ := CobordantSequence.nonempty_coarseDatum hB₂ hW S' M φ hφ H hH hfree
  -- the group on the stage and on the coarse model
  have hρ0D : ∀ γ, (Scheme.IdealSheafData.vanishingIdeal
      (D₂.supp.preimage (pullback.snd p β₂).continuous)).comap (ρ0 γ).asIso.hom =
        Scheme.IdealSheafData.vanishingIdeal
          (D₂.supp.preimage (pullback.snd p β₂).continuous) := by
    intro γ
    refine tzeqS2x_comap_vanishingIdeal _ _ _ ?_
    ext x
    change pullback.snd p β₂ ((ρ0 γ).asIso.hom x) ∈ (D₂.supp : Set B₂) ↔
      pullback.snd p β₂ x ∈ (D₂.supp : Set B₂)
    rw [← Scheme.Hom.comp_apply, (hρ0 γ).2]
  have hinv := fun γ => tzeqS2x_inv ρ0 (fun γ => (hρ0 γ).2) hρ0D S' ΦY hInv γ
  have hZ₂G : ∀ γ, (ρ0 γ).asIso.hom.base ⁻¹' Z₂ = Z₂ := by
    intro γ
    rw [hZ₂, tzeqS2x_preimage_closure]
    congr 1
    ext x
    have h1 : pullback.fst p β₂ ((ρ0 γ).asIso.hom x) =
        (Φ γ).asIso.hom (pullback.fst p β₂ x) := by
      rw [← Scheme.Hom.comp_apply, (hρ0 γ).1, Scheme.Hom.comp_apply]
    have h2 : p ((Φ γ).asIso.hom (pullback.fst p β₂ x)) = p (pullback.fst p β₂ x) := by
      rw [← Scheme.Hom.comp_apply, hΦp]
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    rw [h1, h2, hIZs]
    exact and_congr_left' (Set.ext_iff.mp (tzeqS2x_preimage_range ρ₁ Φ i hΦi γ) _)
  have hHG : ∀ γ, H.comap (ΦY γ).asIso.hom = H := fun γ =>
    tzeqS2x_comap_stable (tzeqS2x_comp S') S'.untouchedOpen Z₂ _ _ (hinv γ).1 (hZ₂G γ)
      (hinv γ).2.2.2.2
  obtain ⟨ρY, hρY⟩ := tzeq7b_exists_equivariant_logSmoothCoarseModel hB₂ hW hH d ρ0
    (fun γ => (hρ0 γ).2) ΦY (fun γ => (hinv γ).1) (fun γ => (hinv γ).2.2.1) hHG
    (fun γ => (hinv γ).2.2.2.1)
  -- the log smooth coarse model
  have hls := d.isLogSmoothOver_logSmoothCoarseModel hB₂ hW hH
  obtain ⟨hNV, -⟩ := d.isNormalVariety_and_isQuasiProjectiveVariety_logSmoothCoarseModel hB₂ hW hH
  have hqP := d.isGrothendieckProjective_logSmoothCoarseModel
  have himg := d.range_logSmoothCoarseModel_snd_snd
  obtain ⟨q', hq', O₂, hO₂, hiso⟩ := d.exists_isIso_logSmoothCoarseModel_restrict hH
  haveI hZnv : AlgebraicGeometry.IsVariety k (d.logSmoothCoarseModel.2.1 ≫ s₂) := hNV.1
  haveI : IsIntegral d.Ytor := hZnv.toIsIntegral
  have hgq : d.logSmoothCoarseModel.2.1 = d.logSmoothCoarseModel.2.2 ≫ pullback.snd p β₂ := by
    simp only [CobordantSequence.CoarseDatum.logSmoothCoarseModel, Category.assoc]
  have hsuppH : (H.support : Set Y) = Zl := Scheme.IdealSheafData.coe_support_vanishingIdeal Zl
  haveI : IsProper d.logSmoothCoarseModel.2.2 := hqP.isProper
  have hrq : Set.range d.logSmoothCoarseModel.2.2 = Z₂ := by
    have h1 : Set.range d.logSmoothCoarseModel.2.2 = (tzeqS2x_comp S').base '' Zl := by
      rw [himg, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Scheme.IdealSheafData.range_subschemeι, hsuppH]
    rw [← hcl, ← h1]
    exact (d.logSmoothCoarseModel.2.2.isClosedMap.isClosed_range).closure_eq.symm
  -- the open of `B₁` over which `β₂` is an isomorphism
  obtain ⟨V, hVdef, hVi⟩ : ∃ V : B₁.Opens, (V : Set B₁) = β₂.base '' (D₂.supp : Set B₂)ᶜ ∧
      IsIso (β₂ ∣_ V) := ⟨⟨_, hβ₂.isOpen_image_compl_supp⟩, rfl, hβ₂.isBiregular⟩
  obtain ⟨y₀, -⟩ := hZirr.nonempty
  haveI : Nonempty (pullback p β₂ : Scheme.{u}) := ⟨tzeqS2x_comp S' y₀⟩
  obtain ⟨x₀, hx₀⟩ := hX₂.dense_compl_support.nonempty
  have hD₂c : ((D₂.supp : Set B₂)ᶜ).Nonempty := by
    refine ⟨pullback.snd p β₂ x₀, fun h => hx₀ ?_⟩
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact h
  have hVne : (V : Set B₁).Nonempty := hVdef ▸ hD₂c.image _
  have hdense : Dense (β₂.base ⁻¹' (V : Set B₁)) :=
    (D₂.supp.isClosed.isOpen_compl.dense hD₂c).mono fun b hb => by
      rw [Set.mem_preimage, hVdef]; exact ⟨b, hb, rfl⟩
  haveI : IsProper s₂ := hs₂P.isProper
  haveI : IsSeparated s₂ := hs₂P.isSeparated
  haveI : QuasiSeparated s₂ := IsSeparated.instQuasiSeparated _
  haveI : CompactSpace B₂ := QuasiCompact.compactSpace_of_compactSpace s₂
  haveI : QuasiSeparatedSpace B₂ := quasiSeparatedSpace_of_quasiSeparated s₂
  haveI := hiso
  obtain ⟨ζ, hgs, hζρ, hζP, hζb, hζg⟩ := tzeqS2x_finish g₁ hg₁ ρ₁ p i hig Φ hΦi β₂ hfstP hsndP
    ρ0 (fun γ => (hρ0 γ).1) V hVne hdense d.logSmoothCoarseModel.2.2 hqP _
    (by
      rw [TopologicalSpace.Closeds.coe_closure, hsuppH]
      exact (hcl.trans (by rw [hZ₂, hIZs, hVdef])))
    (by
      rw [TopologicalSpace.Closeds.coe_closure, hsuppH]
      exact (hZirr.image _ (tzeqS2x_comp S').continuous.continuousOn).closure)
    (by rw [hrq, TopologicalSpace.Closeds.coe_closure, hsuppH, hcl])
    q' hq' O₂ hO₂ ρY (fun γ => (hρY γ).1)
  have hs₂PV : Mori.IsProjectiveVariety k s₂ :=
    (isProjectiveVariety_iff_isProjective' k s₂).mpr ⟨hB₂v, hs₂P⟩
  have hgPV : Mori.IsProjectiveVariety k (d.logSmoothCoarseModel.2.1 ≫ s₂) := by
    refine (isProjectiveVariety_iff_isProjective' k _).mpr ⟨hZnv, ?_⟩
    rw [hgq, Category.assoc]
    exact isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hqP) hX₂P
  have hgs' : Surjective d.logSmoothCoarseModel.2.1 := by rw [hgq]; exact hgs
  have hζg' : ζ ≫ g₁ = d.logSmoothCoarseModel.2.1 ≫ β₂ := by rw [hgq]; exact hζg
  exact ⟨B₂, s₂, D₂, β₂, hβ₂, hs₂PV, d.Ytor, d.logSmoothCoarseModel.2.1, ρY, ζ,
    d.logSmoothCoarseModel.1, hNV, hgPV, hgs', hζρ, hζP, hζb, fun γ => (hρY γ).2.1, hζg',
    fun γ => (hρY γ).2.2, hls⟩

end tzeqS2x

/-- **Step 2 (the canonical order reduction of the main component and its coarse model).** Over
a projective SNC base `(B₁, D₁)`, a surjective projective `g₁ : Z₁ ⟶ B₁` from a projective
variety with a finite group `G` acting over `B₁` admits a base modification
`β₂ : (B₂, D₂) ⟶ (B₁, D₁)` with `B₂` projective and a normal projective variety `Z♮`, surjective
over `B₂`, with a `G`-action, a `G`-equivariant projective birational `ζ♮ : Z♮ ⟶ Z₁` over `β₂`,
and a `G`-stable boundary `D♮` making `(Z♮, D♮, g♮)` a log smooth `B₂`-scheme. -/
private theorem tzeqS2_exists_logSmoothModel {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Z₁ B₁ : Scheme.{u}} (s₁ : B₁ ⟶ Spec (.of k)) (D₁ : Mori.Divisor B₁)
    (hB₁ : IsSNCBase s₁ D₁) (hB₁p : Mori.IsProjectiveVariety k s₁)
    (g₁ : Z₁ ⟶ B₁) (hZ₁ : Mori.IsProjectiveVariety k (g₁ ≫ s₁)) (hg₁ : Surjective g₁)
    (hg₁p : IsProjective g₁)
    {G : Type v} [Group G] [Finite G] (ρ₁ : G →* Aut Z₁)
    (hρ₁ : ∀ γ : G, (ρ₁ γ).asIso.hom ≫ g₁ = g₁) :
    ∃ (B₂ : Scheme.{u}) (s₂ : B₂ ⟶ Spec (.of k)) (D₂ : Mori.Divisor B₂) (β₂ : B₂ ⟶ B₁),
      IsBaseModification s₁ s₂ D₁ D₂ β₂ ∧ Mori.IsProjectiveVariety k s₂ ∧
      ∃ (Zn : Scheme.{u}) (gn : Zn ⟶ B₂) (ρn : G →* Aut Zn) (ζn : Zn ⟶ Z₁)
        (Dn : Zn.IdealSheafData),
        Mori.IsNormalVariety k (gn ≫ s₂) ∧ Mori.IsProjectiveVariety k (gn ≫ s₂) ∧
        Surjective gn ∧
        (∀ γ : G, (ρn γ).asIso.hom ≫ ζn = ζn ≫ (ρ₁ γ).asIso.hom) ∧
        IsProjective ζn ∧ Mori.IsBirationalMorphism ζn ∧
        (∀ γ : G, (ρn γ).asIso.hom ≫ gn = gn) ∧ ζn ≫ g₁ = gn ≫ β₂ ∧
        (∀ γ : G, Dn.comap (ρn γ).asIso.hom = Dn) ∧
        IsLogSmoothOver s₂ D₂ gn Dn := by
  obtain ⟨N, i, Φ, hi, hig, hΦp, hΦi⟩ :=
    tzeq3_exists_equivariant_closedImmersion hZ₁ hB₁p g₁ rfl ρ₁ hρ₁
  haveI := hi
  haveI : Smooth (Intersection.ProjSpace.toSpec k (ULift.{u} (Fin (N + 1)))) :=
    tzeq4_smooth_projSpace_toSpec k N
  exact tzeqS2x_main s₁ D₁ hB₁ hB₁p g₁ hZ₁ hg₁ ρ₁ _
    (IsProjective.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (tzeqS2x_isProjective_toSpec k N)) i hig Φ hΦp hΦi

section tzeqS3x

open MonoidalCategory CartesianMonoidalCategory LaurentPolynomial

/-! ### Step 3: supports, derivative ideals and transforms -/

/-- The derivative ideal of order `0` is the ideal itself. -/
private theorem tzeqS3x_logDerivativeIdeal_zero {W B : Scheme.{u}} (f : W ⟶ B)
    (DW I : W.IdealSheafData) : logDerivativeIdeal f DW 0 I = I := by
  apply le_antisymm
  · unfold logDerivativeIdeal
    refine sInf_le ?_
    intro W₀ l hl _ V g hg
    have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    subst this
    exact hg
  · refine le_sInf fun J hJ => ?_
    have h : I.comap (⊤ : W.Opens).ι ≤ J.comap (⊤ : W.Opens).ι :=
      Scheme.IdealSheafData.le_def.2 fun V g hg => hJ ⊤ [] le_rfl (fun _ h => by cases h) V g hg
    have key : ∀ K : W.IdealSheafData, (K.comap (⊤ : W.Opens).ι).comap W.topIso.inv = K := by
      intro K
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.topIso_hom, Iso.inv_hom_id,
        Scheme.IdealSheafData.comap_id]
    rw [← key I, ← key J]
    exact Scheme.IdealSheafData.comap_mono _ h

/-- The support of a marked ideal with marking `1` is the support of its ideal. -/
private theorem tzeqS3x_logSupport_one {W B : Scheme.{u}} (f : W ⟶ B) (DW I : W.IdealSheafData) :
    MarkedIdeal.logSupport f DW ⟨I, 1⟩ = (I.support : Set W) := by
  have h := setOf_le_logOrder_eq_support f DW I (a := 1) le_rfl
  rw [tzeqS3x_logDerivativeIdeal_zero] at h
  exact h

/-- `V(A) ⊆ V((A : B)) ∪ V(B)`. -/
private theorem tzeqS3x_support_subset_colon {X : Scheme.{u}} (A B : X.IdealSheafData) :
    (A.support : Set X) ⊆ (Resolution.idealColon A B).support ∪ B.support := by
  have h := Scheme.IdealSheafData.support_antitone
    (Resolution.TupleResolutionAux.idealColon_mul_le A B)
  intro x hx
  have := h hx
  rw [Scheme.IdealSheafData.support_mul] at this
  exact this

/-- The composite of a cobordant sequence, computed with a recursion carrying a proposition, is
the composite. -/
private theorem tzeqS3x_rec_fst {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (b : Prop) (P : ∀ (Y : Scheme.{u}), Y.IdealSheafData → (Y ⟶ W) → Prop) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, b))
      (fun {_ Y _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ P Y K ih.1)) S).1 =
    CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S := by
  induction S with
  | nil hW => rfl
  | snoc S K d hK _ _ σ t act' _ _ _ _ _ ih => exact congrArg (σ ≫ ·) ih

/-- Along a cobordant sequence with marking `1`, the preimage of the support of `ℐ` lies in the
support of the transform and the boundary. -/
private theorem tzeqS3x_preimage_support_subset {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (I : W.IdealSheafData) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S).base ⁻¹'
        (I.support : Set W) ⊆ (S.transform I 1).support ∪ DX.support := by
  induction S with
  | nil hW =>
    intro x hx
    exact Or.inl hx
  | snoc S K d hK _ _ σ t act' _ _ _ _ _ ih =>
    intro x hx
    change σ x ∈ _ ⁻¹' _ at hx
    rcases ih hx with h | h
    · have h1 : x ∈ ((S.transform I 1).comap σ).support := by
        rw [Scheme.IdealSheafData.support_comap]; exact h
      rcases tzeqS3x_support_subset_colon _
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t ^ 1})) h1 with h2 | h2
      · left
        exact h2
      · right
        rw [Scheme.IdealSheafData.support_radical]
        refine Scheme.IdealSheafData.support_antitone inf_le_right ?_
        rw [pow_one] at h2; exact h2
    · right
      rw [Scheme.IdealSheafData.support_radical]
      refine Scheme.IdealSheafData.support_antitone inf_le_left ?_
      rw [Scheme.IdealSheafData.support_comap]
      exact h

/-- Off the centre, a cobordant blow-up is surjective. -/
private theorem tzeqS3x_cobordantBlowup_surj {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d) (y : W) (hy : y ∉ K.support) :
    ∃ x : W', σ x = y := by
  obtain ⟨e, he1, -, -⟩ := hσ.exists_iso_pullback_off_support hd (⊥ : W.IdealSheafData)
  set Wo : W.Opens := K.support.compl with hWo
  haveI : Surjective (σ ∣_ Wo) := by
    rw [← he1]
    infer_instance
  obtain ⟨x', hx'⟩ := (σ ∣_ Wo).surjective (⟨y, hy⟩ : Wo.toScheme)
  refine ⟨x'.1, ?_⟩
  calc σ x'.1 = ((σ ⁻¹ᵁ Wo).ι ≫ σ) x' := rfl
    _ = (σ ∣_ Wo ≫ Wo.ι) x' := by rw [morphismRestrict_ι]
    _ = Wo.ι ((σ ∣_ Wo) x') := rfl
    _ = y := by rw [hx']; rfl

/-- If the images of the centres of a cobordant sequence lie in `C`, then the composite is
onto the complement of `C`. -/
private theorem tzeqS3x_compl_subset_range {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (C : Set W) {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (hC : (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ (X ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, True))
      (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ C)) S).2) :
    Cᶜ ⊆ Set.range (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S).base := by
  induction S with
  | nil hW =>
    intro y _
    exact ⟨y, rfl⟩
  | snoc S K d hK _ _ σ t act' hbl _ _ _ _ ih =>
    obtain ⟨hC1, hC2⟩ := hC
    rw [tzeqS3x_rec_fst True (fun Y K c ↦ c.base '' (K.support : Set Y) ⊆ C) S] at hC2
    intro y hy
    obtain ⟨x, rfl⟩ := ih hC1 hy
    have hxK : x ∉ K.support := fun hxK => hy (hC2 ⟨x, hxK, rfl⟩)
    obtain ⟨_, -, hσ⟩ := hbl
    obtain ⟨x', rfl⟩ := tzeqS3x_cobordantBlowup_surj hσ hK.pos x hxK
    exact ⟨x', rfl⟩

/-- If the images of the centres of a cobordant sequence lie in a closed set `C` with nonempty
complement, then no centre is the whole of an irreducible stage. -/
private theorem tzeqS3x_centres_ne_univ {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (C : Set W) (hCne : (Cᶜ).Nonempty) {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (hC : (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ (X ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, True))
      (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ C)) S).2) :
    CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop)
      (fun _ ↦ True)
      (fun {_ Y _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦
        ih ∧ (IrreducibleSpace Y → (K.support : Set Y) ≠ Set.univ)) S := by
  induction S with
  | nil hW => trivial
  | snoc S K d hK _ _ σ t act' hbl _ _ _ _ ih =>
    obtain ⟨hC1, hC2⟩ := hC
    refine ⟨ih hC1, fun _ hKu => ?_⟩
    have hrange := tzeqS3x_compl_subset_range C S hC1
    rw [tzeqS3x_rec_fst True (fun Y K c ↦ c.base '' (K.support : Set Y) ⊆ C) S, hKu,
      Set.image_univ] at hC2
    obtain ⟨y, hy⟩ := hCne
    exact hy (hC2 (hrange hy))

/-- The action of a group on the last stage of a cobordant sequence, in the recursive form of
`IsLogOrderReductionFunctor.exists_monoidHom_aut_of_eq_some`, is compatible with the composite,
lies over the base, preserves the boundary and commutes with the torus. -/
private theorem tzeqS3x_stage_action {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {G : Type v} [Group G] (ρ : G →* Aut W) (hρf : ∀ γ : G, (ρ γ).asIso.hom ≫ f = f)
    (hρD : ∀ γ : G, DW.comap (ρ γ).asIso.hom = DW)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (Φ : G →* Aut X)
    (hΦ : CobordantSequence.rec
        (motive := fun _ X₁ _ _ _ _ _ ↦ (G →* Aut X₁) → Prop)
        (fun _ Φ₀ ↦ Φ₀ = ρ)
        (fun {n₁ X₁ fX₁ DX₁ _ _} _ K d _ _ _ {X₂} σ s₂ act₂ _ _ _ _ _ ih Φ₂ ↦
          ∃ Φ₁ : G →* Aut X₁, ih Φ₁ ∧ ∀ g : G,
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap (Φ₁ g).asIso.hom =
              weightedSectionIdeal K d e) ∧
            (Φ₂ g).asIso.hom ≫ σ = σ ≫ (Φ₁ g).asIso.hom ∧
            (Φ₂ g).asIso.hom.appTop s₂ = s₂ ∧
            (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical.comap
                (Φ₂ g).asIso.hom =
              (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical ∧
            ∃ φ : Over.mk ((σ ≫ fX₁) ≫ sB) ⟶ Over.mk ((σ ≫ fX₁) ≫ sB),
              φ.left = (Φ₂ g).asIso.hom ∧
                act₂.smul ≫ φ =
                  ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                    (n₁ + 1)).X ◁ φ) ≫ act₂.smul)
        S Φ) :
    (∀ γ : G, (Φ γ).asIso.hom ≫
        CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S =
      CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S ≫
        (ρ γ).asIso.hom) ∧
    (∀ γ : G, (Φ γ).asIso.hom ≫ fX = fX) ∧
    (∀ γ : G, DX.comap (Φ γ).asIso.hom = DX) ∧
    ∀ γ : G, ∃ ψ : Over.mk (fX ≫ sB) ⟶ Over.mk (fX ≫ sB), ψ.left = (Φ γ).asIso.hom ∧
      act.smul ≫ ψ =
        ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ◁ ψ) ≫
          act.smul := by
  induction S with
  | nil hW =>
    change Φ = ρ at hΦ
    subst hΦ
    refine ⟨fun γ => ?_, hρf, hρD, fun γ => ?_⟩
    · change _ ≫ 𝟙 W = 𝟙 W ≫ _
      simp
    · refine ⟨Over.homMk (Φ γ).asIso.hom (by simp [reassoc_of% hρf γ]), rfl, ?_⟩
      exact (leftUnitor_naturality _).symm
  | snoc S K d hK _ _ σ t act' hbl _ _ _ _ ih =>
    obtain ⟨Φ₁, h1, h2⟩ := hΦ
    obtain ⟨ihc, ihf, -, -⟩ := ih Φ₁ h1
    refine ⟨fun γ => ?_, fun γ => ?_, fun γ => (h2 γ).2.2.2.1, fun γ => (h2 γ).2.2.2.2⟩
    · change _ ≫ σ ≫ _ = (σ ≫ _) ≫ _
      rw [← Category.assoc, (h2 γ).2.1, Category.assoc, ihc, Category.assoc]
    · rw [← Category.assoc, (h2 γ).2.1, Category.assoc, ihf]

/-! ### Step 3: the base change -/

/-- The generic point of an integral scheme lies on no divisor. -/
private theorem tzeqS3x_genericPoint_notMem_supp {X : Scheme.{u}} [IsIntegral X]
    (D : Mori.Divisor X) : genericPoint X ∉ (D.supp : Set X) := by
  intro hx
  obtain ⟨E, -, hE⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp hx
  apply Helpers_lem_tsr_tor_snc_product.support_ne_univ E
  have hcl : IsClosed (E.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  have := hcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hE)
  rw [(genericPoint_spec X).def] at this
  exact Set.univ_subset_iff.mp this

private theorem tzeqS3x_injOn_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [IsIso (f ∣_ U)] {a b : X} (ha : a ∈ f ⁻¹ᵁ U) (hb : b ∈ f ⁻¹ᵁ U) (h : f a = f b) :
    a = b := by
  have key : ∀ w : (f ⁻¹ᵁ U).toScheme, f ((f ⁻¹ᵁ U).ι w) = U.ι ((f ∣_ U) w) := by
    intro w
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
  let a' : (f ⁻¹ᵁ U).toScheme := ⟨a, ha⟩
  let b' : (f ⁻¹ᵁ U).toScheme := ⟨b, hb⟩
  have h1 : U.ι ((f ∣_ U) a') = U.ι ((f ∣_ U) b') := by
    rw [← key, ← key]; exact h
  have h2 := (f ∣_ U).isOpenEmbedding.injective (U.ι.isOpenEmbedding.injective h1)
  exact congrArg Subtype.val h2

private theorem tzeqS3x_preimage_fst_eq_preimage_snd {Z B B' : Scheme.{u}} (g : Z ⟶ B)
    (β : B' ⟶ B) (U : B.Opens) :
    (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U : (pullback g β).Opens) = pullback.snd g β ⁻¹ᵁ β ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition]

private theorem tzeqS3x_isPullback_fst_restrict {Z B B' : Scheme.{u}} (g : Z ⟶ B)
    (β : B' ⟶ B) (U : B.Opens) :
    ∃ ℓ : (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).toScheme ⟶ (β ⁻¹ᵁ U).toScheme,
      IsPullback (pullback.fst g β ∣_ g ⁻¹ᵁ U) ℓ (g ∣_ U) (β ∣_ U) := by
  have h1 := (isPullback_morphismRestrict (pullback.fst g β) (g ⁻¹ᵁ U)).paste_vert
    (IsPullback.of_hasPullback g β)
  have h2 := isPullback_morphismRestrict β U
  have h3 := isPullback_morphismRestrict g U
  have hw : ((pullback.fst g β ∣_ g ⁻¹ᵁ U) ≫ (g ∣_ U)) ≫ U.ι =
      ((pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ pullback.snd g β) ≫ β := by
    rw [Category.assoc, h3.w]
    exact h1.w
  refine ⟨h2.lift ((pullback.fst g β ∣_ g ⁻¹ᵁ U) ≫ (g ∣_ U))
    ((pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ pullback.snd g β) hw, ?_⟩
  refine IsPullback.of_bot ?_ (h2.lift_fst _ _ hw).symm h2
  rw [h2.lift_snd, h3.w]
  exact h1

/-- A base modification `β` is an isomorphism exactly over `β(B'' ∖ D'')`, whose preimage is
`B'' ∖ D''`. -/
private theorem tzeqS3x_preimage_image_compl {k : Type u} [Field k] {B B'' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D'' : Mori.Divisor B''} {β : B'' ⟶ B} (hβ : IsBaseModification sB sB'' DB D'' β) :
    β ⁻¹ᵁ (⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩ : B.Opens) =
      D''.supp.compl := by
  haveI : IsIso (β ∣_ (⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩ : B.Opens)) :=
    hβ.isBiregular
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hy' : y ∈ β ⁻¹ᵁ (⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩ : B.Opens) :=
      ⟨y, hy, rfl⟩
    have := tzeqS3x_injOn_of_isIso_restrict β _ hy' ⟨y, hy, hxy⟩ hxy
    subst this
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The relative normalization of the inclusion of an open is an isomorphism over that open. -/
private theorem tzeqS3x_isIso_fromNormalization_restrict {P : Scheme.{u}} (V : P.Opens)
    [QuasiCompact V.ι] [QuasiSeparated V.ι] : IsIso (V.ι.fromNormalization ∣_ V) := by
  haveI h2' : IsIso (pullback.snd V.ι V.ι) := inferInstance
  haveI : QuasiCompact (pullback.snd V.ι V.ι) := inferInstance
  haveI : QuasiSeparated (pullback.snd V.ι V.ι) := instQuasiSeparatedOfMonoScheme _
  haveI h1 : IsIso (V.ι.normalizationPullback V.ι) := inferInstance
  haveI h2 : IsIso (pullback.snd V.ι V.ι) := inferInstance
  haveI h3 : IsIso (pullback.snd V.ι V.ι).fromNormalization := by
    have h := (pullback.snd V.ι V.ι).toNormalization_fromNormalization
    haveI : IsIso ((pullback.snd V.ι V.ι).toNormalization ≫
        (pullback.snd V.ι V.ι).fromNormalization) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (pullback.snd V.ι V.ι).toNormalization _
  haveI h4 : IsIso (pullback.snd V.ι.fromNormalization V.ι) := by
    have h := V.ι.normalizationPullback_snd V.ι
    haveI : IsIso (V.ι.normalizationPullback V.ι ≫ pullback.snd V.ι.fromNormalization V.ι) := by
      rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (V.ι.normalizationPullback V.ι) _
  have h := pullbackRestrictIsoRestrict_hom_morphismRestrict V.ι.fromNormalization V
  haveI : IsIso ((pullbackRestrictIsoRestrict V.ι.fromNormalization V).hom ≫
      V.ι.fromNormalization ∣_ V) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict V.ι.fromNormalization V).hom _

/-- The base change of an integral scheme surjective over the base along a base modification is
integral, lies over the base modification, and its projection is an isomorphism over a nonempty
open. -/
private theorem tzeqS3x_baseChange_props {k : Type u} [Field k] {B B'' W W'' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D'' : Mori.Divisor B''} {β : B'' ⟶ B} {f : W ⟶ B} {DW : W.IdealSheafData} {g : W'' ⟶ W}
    {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData} (hβ : IsBaseModification sB sB'' DB D'' β)
    [IsIntegral W] (hf : Surjective f) (h : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
    IsIntegral W'' ∧ g ≫ f = f'' ≫ β ∧
      ∃ O : W.Opens, (O : Set W).Nonempty ∧ IsIso (g ∣_ O) := by
  obtain ⟨hqc, e, hg, hf'', -⟩ := h
  haveI hvB'' : AlgebraicGeometry.IsVariety k sB'' := hβ.isSNCBase_source.isVariety
  haveI : IsIntegral B'' := hvB''.toIsIntegral
  set Ob : B.Opens := ⟨β '' (D''.supp : Set B'')ᶜ, hβ.isOpen_image_compl_supp⟩ with hObdef
  haveI : IsIso (β ∣_ Ob) := hβ.isBiregular
  have hpre : β ⁻¹ᵁ Ob = D''.supp.compl := tzeqS3x_preimage_image_compl hβ
  have hV : (pullback.snd f β ⁻¹ᵁ D''.supp.compl : (pullback f β).Opens) =
      pullback.fst f β ⁻¹ᵁ f ⁻¹ᵁ Ob := by
    rw [tzeqS3x_preimage_fst_eq_preimage_snd, hpre]
  obtain ⟨ℓ, hℓ⟩ := tzeqS3x_isPullback_fst_restrict f β Ob
  haveI hfst : IsIso (pullback.fst f β ∣_ f ⁻¹ᵁ Ob) := hℓ.isIso_fst_of_isIso
  have hObne : (Ob : Set B).Nonempty :=
    ⟨β (genericPoint B''), genericPoint B'', tzeqS3x_genericPoint_notMem_supp D'', rfl⟩
  have hfOne : ((f ⁻¹ᵁ Ob : W.Opens) : Set W).Nonempty := by
    obtain ⟨b, hb⟩ := hObne
    obtain ⟨w, hw⟩ := f.surjective b
    exact ⟨w, by change f w ∈ Ob; rw [hw]; exact hb⟩
  haveI hVint : IsIntegral (pullback.snd f β ⁻¹ᵁ D''.supp.compl).toScheme := by
    rw [hV]
    obtain ⟨w, hw⟩ := hfOne
    haveI : Nonempty (pullback.fst f β ⁻¹ᵁ f ⁻¹ᵁ Ob).toScheme :=
      ⟨(inv (pullback.fst f β ∣_ f ⁻¹ᵁ Ob)) ⟨w, hw⟩⟩
    exact isIntegral_of_isOpenImmersion ((pullback.fst f β ∣_ f ⁻¹ᵁ Ob) ≫ (f ⁻¹ᵁ Ob).ι)
  haveI hNint : IsIntegral (@Scheme.Hom.normalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) :=
    inferInstance
  haveI : Nonempty W'' := by
    obtain ⟨x⟩ : Nonempty (@Scheme.Hom.normalization _ _
      (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _)) :=
      inferInstance
    exact ⟨e.inv x⟩
  haveI : IsIntegral W'' := isIntegral_of_isOpenImmersion e.hom
  refine ⟨this, ?_, f ⁻¹ᵁ Ob, hfOne, ?_⟩
  · rw [← hg, ← hf'']
    simp [pullback.condition]
  · rw [← hg]
    haveI : IsIso (@Scheme.Hom.fromNormalization _ _
        (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _) ∣_
          (pullback.fst f β ⁻¹ᵁ f ⁻¹ᵁ Ob)) := by
      rw [← hV]
      exact @tzeqS3x_isIso_fromNormalization_restrict _ _ hqc (instQuasiSeparatedOfMonoScheme _)
    haveI : IsIso ((@Scheme.Hom.fromNormalization _ _
        (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _) ≫
          pullback.fst f β) ∣_ f ⁻¹ᵁ Ob) := Resolution.isIso_restrict_comp _ _ _
    exact Resolution.isIso_restrict_comp _ _ _

/-- Every log smooth scheme admits a base change along a base modification. -/
private theorem tzeqS3x_exists_isNormalizedBaseChange {k : Type u} [Field k]
    {B W B'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {s'' : B'' ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β : B'' ⟶ B} [IsLocallyNoetherian W]
    (hβ : IsBaseModification sB s'' DB D'' β) :
    ∃ (W'' : Scheme.{u}) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData),
      IsNormalizedBaseChange f DW β D'' g f'' DW'' := by
  have hvar : AlgebraicGeometry.IsVariety k s'' := hβ.isSNCBase_source.isVariety
  haveI : LocallyOfFiniteType s'' := hvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (β ≫ sB) := by rw [hβ.comp_eq]; infer_instance
  haveI : LocallyOfFiniteType β := locallyOfFiniteType_of_comp β sB
  haveI : IsLocallyNoetherian (pullback f β) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f β)
  haveI hqc : QuasiCompact (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι := inferInstance
  refine ⟨@Scheme.Hom.normalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
    (instQuasiSeparatedOfMonoScheme _),
    @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.fst f β,
    @Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
      (instQuasiSeparatedOfMonoScheme _) ≫ pullback.snd f β, _, hqc, Iso.refl _, ?_, ?_, rfl⟩
  · simp
  · simp

/-! ### Step 3: the whole last stage as a submanifold -/

/-- The last stage of a cobordant sequence is log smooth. -/
private theorem tzeqS3x_isLogSmoothOver_last {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  induction S with
  | nil hW => exact hW
  | snoc S K d hK _ _ σ t act' hbl _ _ hX' _ ih => exact hX'

/-- The whole of a log smooth scheme is a submanifold of codimension `0`. -/
private theorem tzeqS3x_isSubmanifoldOverBase_bot {k : Type u} [Field k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fX : X ⟶ B} {DX : X.IdealSheafData}
    (h : IsLogSmoothOver sB DB fX DX) :
    IsSubmanifoldOverBase sB DB fX DX (⊥ : X.IdealSheafData) 0 := by
  unfold IsSubmanifoldOverBase
  intro w _
  obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase w
  obtain ⟨x, hx⟩ := c.mem_range
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  refine ⟨⟨U, hU⟩, hwU, Fin.elim0, ⟨c, x, hx, Nat.zero_le _, fun i => i.elim0⟩, ?_⟩
  rw [Set.range_eq_empty, Ideal.span_empty]
  rfl

/-- On a reduced scheme the closed subscheme of the zero ideal is the scheme itself. -/
private theorem tzeqS3x_isIso_bot_subschemeι {X : Scheme.{u}} [IsReduced X] :
    IsIso (⊥ : X.IdealSheafData).subschemeι := by
  haveI : Surjective (⊥ : X.IdealSheafData).subschemeι := by
    refine ⟨fun x => ?_⟩
    have : x ∈ Set.range (⊥ : X.IdealSheafData).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_bot]
      trivial
    exact this
  exact isIso_of_isClosedImmersion_of_surjective _

/-- Freeness on a dense open transfers along an isomorphism `e : Y ⟶ X`. -/
private theorem tzeqS3x_mono_transfer {P X Q Y : Scheme.{u}} (p : P ⟶ X) (L : P ⟶ Q)
    (e : Y ⟶ X) [IsIso e] (U : X.Opens) (hU : Dense (U : Set X))
    (hm : Mono (pullback.fst p U.ι ≫ L)) :
    ∃ U' : Y.Opens, Dense (U' : Set Y) ∧ Mono (pullback.fst p (U'.ι ≫ e) ≫ L) := by
  refine ⟨e ⁻¹ᵁ U, hU.preimage e.isOpenEmbedding.isOpenMap, ?_⟩
  have hr : (e ⁻¹ᵁ U).ι ≫ e = (e ∣_ U) ≫ U.ι := (morphismRestrict_ι e U).symm
  rw [hr]
  have hfst : pullback.fst p ((e ∣_ U) ≫ U.ι) =
      pullback.map p ((e ∣_ U) ≫ U.ι) p U.ι (𝟙 _) (e ∣_ U) (𝟙 _) (by simp) (by simp) ≫
        pullback.fst p U.ι := by
    simp
  rw [hfst, Category.assoc]
  exact mono_comp _ _



/-- A morphism of integral schemes factoring through a closed subscheme with full support by a
morphism which is an isomorphism over a dense open is birational. -/
private theorem tzeqS3x_isBirationalMorphism_of_factor {Y Z : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Z] (J : Z.IdealSheafData) (hJ : (J.support : Set Z) = Set.univ) (q : Y ⟶ Z)
    (q' : Y ⟶ J.subscheme) (hq : q' ≫ J.subschemeι = q) (O₂ : J.subscheme.Opens)
    (hO₂ : Dense (O₂ : Set J.subscheme)) [IsIso (q' ∣_ O₂)] : Mori.IsBirationalMorphism q := by
  haveI hJiso : IsIso J.subschemeι := by
    haveI : Surjective J.subschemeι := by
      refine ⟨fun x => ?_⟩
      have : x ∈ Set.range J.subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι, hJ]
        trivial
      exact this
    exact isIso_of_isClosedImmersion_of_surjective _
  haveI : IrreducibleSpace J.subscheme :=
    Function.Surjective.irreducibleSpace (inv J.subschemeι).continuous
      (inv J.subschemeι).surjective
  haveI : Nonempty J.subscheme := ⟨(inv J.subschemeι) (Classical.arbitrary Z)⟩
  have h1 : Mori.IsBirationalMorphism q' :=
    Resolution.isBirationalMorphism_of_isIso_restrict q' O₂ hO₂.nonempty
  have h2 : Mori.IsBirationalMorphism J.subschemeι :=
    Resolution.isBirationalMorphism_of_isIso_restrict J.subschemeι ⊤
      ⟨Classical.arbitrary Z, trivial⟩
  rw [← hq]
  exact tzeq_isBirationalMorphism_comp h1 h2

end tzeqS3x

/-- **Step 3 (putting `Δ` into the boundary).** Over a projective SNC base `(B₂, D₂)`, let
`(Z♮, D♮, g♮)` be a log smooth `B₂`-scheme with `Z♮` a normal projective variety surjective over
`B₂`, a finite group `G` acting on `Z♮` over `B₂` preserving `D♮`, and `Δ♮` a proper `G`-stable
closed subset. Then there are a base modification `β₃ : (B₃, D₃) ⟶ (B₂, D₂)` with `B₃`
projective and a normal projective variety `Z'` with a `G`-action, a `G`-equivariant projective
birational `ζ' : Z' ⟶ Z♮` and a `G`-invariant `g' : Z' ⟶ B₃` over `β₃`, together with a
`G`-stable boundary `D_{Z'}` containing `ζ'⁻¹(Δ♮)` making `(Z', D_{Z'}, g')` a log smooth
`B₃`-scheme. -/
private theorem tzeqS3_exists_logSmoothModel_preimage_subset {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {Zn B₂ : Scheme.{u}} (s₂ : B₂ ⟶ Spec (.of k))
    (D₂ : Mori.Divisor B₂) (hB₂ : IsSNCBase s₂ D₂) (hB₂p : Mori.IsProjectiveVariety k s₂)
    (gn : Zn ⟶ B₂) (hZnN : Mori.IsNormalVariety k (gn ≫ s₂))
    (hZnP : Mori.IsProjectiveVariety k (gn ≫ s₂)) (hgn : Surjective gn)
    (Dn : Zn.IdealSheafData) (hls : IsLogSmoothOver s₂ D₂ gn Dn)
    {G : Type v} [Group G] [Finite G] (ρn : G →* Aut Zn)
    (hρn : ∀ γ : G, (ρn γ).asIso.hom ≫ gn = gn)
    (hDn : ∀ γ : G, Dn.comap (ρn γ).asIso.hom = Dn)
    (Δn : TopologicalSpace.Closeds Zn) (hΔn : Δn ≠ ⊤)
    (hΔnG : ∀ γ : G, (ρn γ).asIso.hom ⁻¹' (Δn : Set Zn) = Δn) :
    ∃ (B₃ : Scheme.{u}) (s₃ : B₃ ⟶ Spec (.of k)) (D₃ : Mori.Divisor B₃) (β₃ : B₃ ⟶ B₂),
      IsBaseModification s₂ s₃ D₂ D₃ β₃ ∧ Mori.IsProjectiveVariety k s₃ ∧
      ∃ (Z' : Scheme.{u}) (g' : Z' ⟶ B₃) (ρ' : G →* Aut Z') (ζ : Z' ⟶ Zn)
        (DZ : Z'.IdealSheafData),
        Mori.IsNormalVariety k (g' ≫ s₃) ∧ Mori.IsProjectiveVariety k (g' ≫ s₃) ∧
        (∀ γ : G, (ρ' γ).asIso.hom ≫ ζ = ζ ≫ (ρn γ).asIso.hom) ∧
        IsProjective ζ ∧ Mori.IsBirationalMorphism ζ ∧
        (∀ γ : G, (ρ' γ).asIso.hom ≫ g' = g') ∧ ζ ≫ gn = g' ≫ β₃ ∧
        (∀ γ : G, (ρ' γ).asIso.hom ⁻¹' (DZ.support : Set Z') = DZ.support) ∧
        ζ ⁻¹' (Δn : Set Zn) ⊆ DZ.support ∧
        IsLogSmoothOver s₃ D₃ g' DZ := by
  classical
  -- `Z♮` is a projective variety
  haveI hZnv : AlgebraicGeometry.IsVariety k (gn ≫ s₂) := hZnP.toIsVariety
  haveI : IsIntegral Zn := hZnv.toIsIntegral
  haveI : LocallyOfFiniteType (gn ≫ s₂) := hZnv.toLocallyOfFiniteType
  haveI : QuasiCompact (gn ≫ s₂) := hZnv.toQuasiCompact
  haveI : IsSeparated (gn ≫ s₂) := hZnv.toIsSeparated
  haveI : QuasiSeparated (gn ≫ s₂) := IsSeparated.instQuasiSeparated (gn ≫ s₂)
  haveI : CompactSpace Zn := QuasiCompact.compactSpace_of_compactSpace (gn ≫ s₂)
  haveI : QuasiSeparatedSpace Zn := quasiSeparatedSpace_of_quasiSeparated (gn ≫ s₂)
  haveI : IsLocallyNoetherian Zn := LocallyOfFiniteType.isLocallyNoetherian (gn ≫ s₂)
  have hqpZn : IsQuasiProjective (gn ≫ s₂) :=
    (IsProjectiveVariety.isQuasiProjectiveVariety (h := hZnP) k (gn ≫ s₂)).isQuasiProjective
  have hPZn : IsProjective (gn ≫ s₂) := ((isProjectiveVariety_iff_isProjective' k _).mp hZnP).2
  -- the ideal of `Δ♮`
  set I : Zn.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Δn with hIdef
  have hIsupp : (I.support : Set Zn) = Δn := by
    rw [hIdef, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hIG : ∀ γ : G, I.comap (ρn γ).asIso.hom = I := by
    intro γ
    rw [hIdef, FourfoldProofs.FractionalLogComplexProof.comap_vanishingIdeal_eq]
    congr 1
    exact TopologicalSpace.Closeds.ext (hΔnG γ)
  -- a curable order reduction functor in relative log dimension `≤ N`
  obtain ⟨N, hN⟩ := tzeq5_exists_relativeLogDimension_le (k := k) (f := gn) (DW := Dn) hB₂
  obtain ⟨F, hF, hFc⟩ := exists_isLogOrderReductionFunctor_isCurable k N
  obtain ⟨B₃, s₃, D₃, β₃, hβ₃, hcure⟩ := hFc s₂ D₂ gn Dn ⟨I, 1⟩
    ⟨hB₂, hls, hN, le_rfl, fun h => absurd h (by decide)⟩ hqpZn
  obtain ⟨Z₃, g, f₃, DZ₃, hbc⟩ := tzeqS3x_exists_isNormalizedBaseChange (DW := Dn) hβ₃
  obtain ⟨⟨hB₃, hls₃, hN₃, -, -⟩, hFne⟩ := hcure Z₃ g f₃ DZ₃ hbc
  obtain ⟨hZ₃int, hgcomp, O, hOne, hOiso⟩ := tzeqS3x_baseChange_props hβ₃ hgn hbc
  haveI := hZ₃int
  haveI := hOiso
  have hgsurj : Surjective g := hbc.surjective hβ₃ hls
  have hgproj : IsGrothendieckProjective g := hbc.isGrothendieckProjective hβ₃ hls
  have hgbir : Mori.IsBirationalMorphism g :=
    Resolution.isBirationalMorphism_of_isIso_restrict g O hOne
  -- `B₃` and `Z₃` are projective
  have hs₃ : β₃ ≫ s₂ = s₃ := hβ₃.comp_eq
  have hB₃v : AlgebraicGeometry.IsVariety k s₃ := hβ₃.isSNCBase_source.isVariety
  have hPB₂ : IsProjective s₂ := ((isProjectiveVariety_iff_isProjective' k _).mp hB₂p).2
  have hB₃p : Mori.IsProjectiveVariety k s₃ := by
    refine (isProjectiveVariety_iff_isProjective' k _).mpr ⟨hB₃v, ?_⟩
    rw [← hs₃]
    exact isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective
      (Or.inr hβ₃.isGrothendieckProjective) hPB₂
  have hf₃s : f₃ ≫ s₃ = g ≫ gn ≫ s₂ := by
    rw [← hs₃, ← Category.assoc, ← hgcomp, Category.assoc]
  have hqp₃ : IsQuasiProjective (f₃ ≫ s₃) := by
    rw [hf₃s]
    exact IsQuasiProjective.comp _ _ (isQuasiProjective_of_isProjective hgproj) hqpZn
  -- the group on `Z₃`
  obtain ⟨ρ₃, hρ₃⟩ := tzeq6_exists_monoidHom_aut_normalizedBaseChange hbc ρn hρn hDn
  have hI₃G : ∀ γ : G, (I.comap g).comap (ρ₃ γ).asIso.hom = I.comap g := by
    intro γ
    rw [← Scheme.IdealSheafData.comap_comp, (hρ₃ γ).1, Scheme.IdealSheafData.comap_comp, hIG]
  -- the order reduction `σ'` of `ℐ 𝒪_{Z₃}`
  obtain ⟨⟨m, X, fX, DX, act, t, ⟨⟨S, l⟩, hl⟩⟩, hval⟩ := Option.ne_none_iff_exists'.mp hFne
  have hval' := hval
  obtain ⟨Φ, hΦ⟩ := hF.exists_monoidHom_aut_of_eq_some hB₃ hls₃ hN₃ ⟨I.comap g, 1⟩ le_rfl
    (fun h => absurd h (by decide)) hval ρ₃ (fun γ => (hρ₃ γ).2.1) (fun γ => (hρ₃ γ).2.2) hI₃G
  obtain ⟨hΦc, hΦf, hΦD, hΦT⟩ :=
    tzeqS3x_stage_action ρ₃ (fun γ => (hρ₃ γ).2.1) (fun γ => (hρ₃ γ).2.2) S Φ hΦ
  have hcent := hF.image_support_subset_logSupport hB₃ hls₃ hN₃ (𝔞 := ⟨I.comap g, 1⟩) le_rfl
    (fun h => absurd h (by decide)) S l hl hval'
  have hC : MarkedIdeal.logSupport f₃ DZ₃ ⟨I.comap g, 1⟩ = g ⁻¹' (Δn : Set Zn) := by
    rw [tzeqS3x_logSupport_one, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage, hIsupp]
  have hCne : (MarkedIdeal.logSupport f₃ DZ₃ ⟨I.comap g, 1⟩)ᶜ.Nonempty := by
    rw [hC]
    have : ((Δn : Set Zn)ᶜ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      exact hΔn (TopologicalSpace.Closeds.ext (by rw [h]; rfl))
    obtain ⟨z, hz⟩ := this
    obtain ⟨w, hw⟩ := g.surjective z
    refine ⟨w, fun h => hz ?_⟩
    rw [Set.mem_preimage, hw] at h
    exact h
  have hrange := tzeqS3x_compl_subset_range _ S hcent
  have hK := tzeqS3x_centres_ne_univ _ hCne S hcent
  haveI hXirr : IrreducibleSpace X := S.irreducibleSpace hK
  obtain ⟨U, hUd, hUmono⟩ := S.exists_dense_opens_mono_action hK
  -- the preimage of `Δ♮` lies in the boundary of `V_m`
  have hOR := hF.2.1 s₃ D₃ f₃ DZ₃ ⟨I.comap g, 1⟩
    ⟨hB₃, hls₃, hN₃, le_rfl, fun h => absurd h (by decide)⟩ S l hl hval'
  have hDXsub : (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Z₃)
      (fun _ ↦ 𝟙 Z₃) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S).base ⁻¹'
        (g ⁻¹' (Δn : Set Zn)) ⊆ DX.support := by
    have h1 := tzeqS3x_preimage_support_subset (I.comap g) S
    have h2 : ((S.transform (I.comap g) 1).support : Set X) = ∅ := by
      have := hOR.2
      rw [← tzeqS3x_logSupport_one fX DX]
      exact this
    rw [h2, Set.empty_union, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage, hIsupp] at h1
    exact h1
  -- the torus `T'_m ≅ Spec k[M]` and the whole of `V_m` as a `T'_m`-stable submanifold
  obtain ⟨M, _, _, _, ⟨φ⟩⟩ := tzeq1_exists_torusIso k m
  obtain ⟨actM, hφ⟩ := tzeq1_exists_modObj_restrict (act := act) φ.hom (Over.mk (fX ≫ s₃))
  letI := actM
  have hlogX : IsLogSmoothOver s₃ D₃ fX DX := tzeqS3x_isLogSmoothOver_last S
  haveI : IsNormal X := hlogX.isNormal
  haveI : IsReduced X := inferInstance
  haveI hbotiso : IsIso (⊥ : X.IdealSheafData).subschemeι := tzeqS3x_isIso_bot_subschemeι
  obtain ⟨actH, hmodH⟩ := tzeq2_exists_modObj_subscheme
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (fX ≫ s₃)
    (⊥ : X.IdealSheafData) (by simp)
  letI := actH
  haveI := hmodH
  have hH : IsSubmanifoldOverBase s₃ D₃ fX DX (⊥ : X.IdealSheafData) 0 :=
    tzeqS3x_isSubmanifoldOverBase_bot hlogX
  haveI : IrreducibleSpace (⊥ : X.IdealSheafData).subscheme :=
    Function.Surjective.irreducibleSpace (inv (⊥ : X.IdealSheafData).subschemeι).continuous
      (inv (⊥ : X.IdealSheafData).subschemeι).surjective
  have hfree := tzeqS3x_mono_transfer _ _ (⊥ : X.IdealSheafData).subschemeι U hUd hUmono
  -- the coarse model
  obtain ⟨d⟩ := S.nonempty_coarseDatum hB₃ hqp₃ M φ hφ ⊥ hH hfree
  -- the group on the coarse model
  obtain ⟨ρY, hρY⟩ := tzeq7b_exists_equivariant_logSmoothCoarseModel hB₃ hqp₃ hH d ρ₃
    (fun γ => (hρ₃ γ).2.1) Φ hΦc hΦD (fun γ => by simp) hΦT
  have hlsY := d.isLogSmoothOver_logSmoothCoarseModel hB₃ hqp₃ hH
  obtain ⟨hnY, -⟩ := d.isNormalVariety_and_isQuasiProjectiveVariety_logSmoothCoarseModel hB₃ hqp₃ hH
  haveI : IsProper g := hgproj.isProper
  haveI : CompactSpace Z₃ := QuasiCompact.compactSpace_of_compactSpace (g ≫ gn ≫ s₂)
  haveI : QuasiSeparatedSpace Z₃ := quasiSeparatedSpace_of_quasiSeparated (g ≫ gn ≫ s₂)
  have hqproj := d.isGrothendieckProjective_logSmoothCoarseModel
  haveI : IsIntegral d.Ytor := d.isIntegral_Ytor
  have hbd := d.preimage_logSmoothCoarseModel_subset_support
    (F := g ⁻¹' (Δn : Set Zn)) (fun x hx => hDXsub hx.1)
  have hq : d.logSmoothCoarseModel.2.1 = d.logSmoothCoarseModel.2.2 ≫ f₃ := rfl
  have hqbir : Mori.IsBirationalMorphism d.logSmoothCoarseModel.2.2 := by
    obtain ⟨q', hq', O₂, hO₂d, hO₂⟩ := d.exists_isIso_logSmoothCoarseModel_restrict hH
    haveI := hO₂
    have hopen : IsOpen (MarkedIdeal.logSupport f₃ DZ₃ ⟨I.comap g, 1⟩)ᶜ := by
      rw [hC]
      exact (Δn.isClosed.preimage g.continuous).isOpen_compl
    have hdense : Dense (Set.range (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Z₃)
        (fun _ ↦ 𝟙 Z₃) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S).base) :=
      Dense.mono hrange (hopen.dense hCne)
    refine tzeqS3x_isBirationalMorphism_of_factor _ ?_ _ q' hq' O₂ hO₂d
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal,
      TopologicalSpace.Closeds.coe_closure, Scheme.IdealSheafData.support_bot,
      TopologicalSpace.Closeds.coe_top, Set.image_univ, hdense.closure_eq]
  refine ⟨B₃, s₃, D₃, β₃, hβ₃, hB₃p, d.Ytor, d.logSmoothCoarseModel.2.1, ρY,
    d.logSmoothCoarseModel.2.2 ≫ g, d.logSmoothCoarseModel.1, hnY, ?_, ?_, ?_,
    tzeq_isBirationalMorphism_comp hqbir hgbir, fun γ => (hρY γ).2.1, ?_, ?_, ?_, hlsY⟩
  · -- `Z'` is projective
    refine (isProjectiveVariety_iff_isProjective' k _).mpr ⟨hnY.1, ?_⟩
    rw [hq, Category.assoc, hf₃s]
    exact isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hqproj)
      (isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hgproj) hPZn)
  · intro γ
    rw [← Category.assoc, (hρY γ).1, Category.assoc, (hρ₃ γ).1, Category.assoc]
  · exact isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hqproj)
      hgproj
  · rw [hq, Category.assoc, Category.assoc, hgcomp]
  · intro γ
    have h2 : ((d.logSmoothCoarseModel.1.comap (ρY γ).asIso.hom).support : Set d.Ytor) =
        d.logSmoothCoarseModel.1.support := by rw [(hρY γ).2.2]
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage] at h2
    exact h2
  · intro x hx
    exact hbd hx

/-! ### Steps 2 and 3: the log smooth model over an SNC base -/

/-- **Steps 2–3 (the log smooth model).** Over a projective SNC base `(B₁, D₁)`, a surjective
projective `g₁ : Z₁ ⟶ B₁` from a projective variety with a finite group `G` acting over `B₁` and
a proper `G`-stable closed `Δ₁` admits a base modification `β : (B₃, D₃) ⟶ (B₁, D₁)` with `B₃`
projective and a normal projective variety `Z'` with a `G`-action, a `G`-equivariant projective
birational `ζ : Z' ⟶ Z₁` and a `G`-invariant `g' : Z' ⟶ B₃` over `β`, together with a
`G`-stable boundary `D_{Z'}` containing `ζ⁻¹(Δ₁)` making `(Z', D_{Z'}, g')` a log smooth
`B₃`-scheme. -/
private theorem tzeq_model {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Z₁ B₁ : Scheme.{u}} (s₁ : B₁ ⟶ Spec (.of k)) (D₁ : Mori.Divisor B₁)
    (hB₁ : IsSNCBase s₁ D₁) (hB₁p : Mori.IsProjectiveVariety k s₁)
    (g₁ : Z₁ ⟶ B₁) (hZ₁ : Mori.IsProjectiveVariety k (g₁ ≫ s₁)) (hg₁ : Surjective g₁)
    (hg₁p : IsProjective g₁)
    {G : Type v} [Group G] [Finite G] (ρ₁ : G →* Aut Z₁)
    (hρ₁ : ∀ γ : G, (ρ₁ γ).asIso.hom ≫ g₁ = g₁)
    (Δ₁ : TopologicalSpace.Closeds Z₁) (hΔ₁ : Δ₁ ≠ ⊤)
    (hΔ₁G : ∀ γ : G, (ρ₁ γ).asIso.hom ⁻¹' (Δ₁ : Set Z₁) = Δ₁) :
    ∃ (B₃ : Scheme.{u}) (s₃ : B₃ ⟶ Spec (.of k)) (D₃ : Mori.Divisor B₃) (β : B₃ ⟶ B₁),
      IsBaseModification s₁ s₃ D₁ D₃ β ∧ Mori.IsProjectiveVariety k s₃ ∧
      ∃ (Z' : Scheme.{u}) (g' : Z' ⟶ B₃) (ρ' : G →* Aut Z') (ζ : Z' ⟶ Z₁)
        (DZ : Z'.IdealSheafData),
        Mori.IsNormalVariety k (g' ≫ s₃) ∧ Mori.IsProjectiveVariety k (g' ≫ s₃) ∧
        (∀ γ : G, (ρ' γ).asIso.hom ≫ ζ = ζ ≫ (ρ₁ γ).asIso.hom) ∧
        IsProjective ζ ∧ Mori.IsBirationalMorphism ζ ∧
        (∀ γ : G, (ρ' γ).asIso.hom ≫ g' = g') ∧ ζ ≫ g₁ = g' ≫ β ∧
        (∀ γ : G, (ρ' γ).asIso.hom ⁻¹' (DZ.support : Set Z') = DZ.support) ∧
        ζ ⁻¹' (Δ₁ : Set Z₁) ⊆ DZ.support ∧
        IsLogSmoothOver s₃ D₃ g' DZ := by
  obtain ⟨B₂, s₂, D₂, β₂, hβ₂, hB₂p, Zn, gn, ρn, ζn, Dn, hZnN, hZnP, hgn, hζnρ, hζnp, hζnb,
    hgnρ, hζng, hDnG, hlsn⟩ :=
    tzeqS2_exists_logSmoothModel s₁ D₁ hB₁ hB₁p g₁ hZ₁ hg₁ hg₁p ρ₁ hρ₁
  let Δn : TopologicalSpace.Closeds Zn := Δ₁.preimage ζn.continuous
  have hΔn : (Δn : Set Zn) = ζn ⁻¹' (Δ₁ : Set Z₁) := rfl
  have hΔnne : Δn ≠ ⊤ := by
    intro htop
    haveI := hζnb.isDominant
    have hrange : Set.range ζn ⊆ (Δ₁ : Set Z₁) := by
      rintro _ ⟨x, rfl⟩
      have : x ∈ (Δn : Set Zn) := by rw [htop]; trivial
      exact this
    have hcl : closure (Set.range ζn) ⊆ (Δ₁ : Set Z₁) := closure_minimal hrange Δ₁.isClosed
    rw [ζn.denseRange.closure_range] at hcl
    exact hΔ₁ (eq_top_iff.mpr fun x _ => hcl (Set.mem_univ x))
  have hΔnG : ∀ γ : G, (ρn γ).asIso.hom ⁻¹' (Δn : Set Zn) = Δn := by
    intro γ
    ext x
    rw [Set.mem_preimage, hΔn, Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply,
      hζnρ, Scheme.Hom.comp_apply, ← Set.mem_preimage, hΔ₁G γ]
  obtain ⟨B₃, s₃, D₃, β₃, hβ₃, hB₃p, Z', g', ρ', ζ', DZ, hZ'N, hZ'P, hζ'ρ, hζ'p, hζ'b, hg'ρ,
    hζ'g, hDZG, hΔZ, hls⟩ :=
    tzeqS3_exists_logSmoothModel_preimage_subset s₂ D₂ hβ₂.isSNCBase_source hB₂p gn hZnN hZnP
      hgn Dn hlsn ρn hgnρ hDnG Δn hΔnne hΔnG
  haveI hZ₁v : AlgebraicGeometry.IsVariety k (g₁ ≫ s₁) := hZ₁.toIsVariety
  haveI : QuasiCompact (g₁ ≫ s₁) := hZ₁v.toQuasiCompact
  haveI : IsSeparated (g₁ ≫ s₁) := hZ₁v.toIsSeparated
  haveI : QuasiSeparated (g₁ ≫ s₁) := IsSeparated.instQuasiSeparated (g₁ ≫ s₁)
  haveI : CompactSpace Z₁ := QuasiCompact.compactSpace_of_compactSpace (g₁ ≫ s₁)
  haveI : QuasiSeparatedSpace Z₁ := quasiSeparatedSpace_of_quasiSeparated (g₁ ≫ s₁)
  haveI : IsIntegral Z' := hZ'N.1.toIsIntegral
  refine ⟨B₃, s₃, D₃, β₃ ≫ β₂, hβ₂.comp hβ₃, hB₃p, Z', g', ρ', ζ' ≫ ζn, DZ, hZ'N, hZ'P, ?_,
    isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hζ'p) hζnp,
    tzeq_isBirationalMorphism_comp hζ'b hζnb, hg'ρ, ?_, hDZG, ?_, hls⟩
  · intro γ
    rw [← Category.assoc, hζ'ρ, Category.assoc, hζnρ, Category.assoc]
  · rw [Category.assoc, hζng, ← Category.assoc, hζ'g, Category.assoc]
  · intro x hx
    apply hΔZ
    show ζn (ζ' x) ∈ (Δ₁ : Set Z₁)
    simpa [Scheme.Hom.comp_apply] using hx

/-- **Equivariant toroidalization of morphisms.** Let `g : Z ⟶ B` be a surjective projective
morphism of projective varieties over `k`, with `Z` a `k`-scheme through `g ≫ sB`; let a finite
group `G` act on `Z` by `ρ` over `B`, let `Δ ⊊ Z` be a `G`-stable closed subset and `Z_B ⊊ B` a
closed subset. Then there are an SNC base `(B', D_{B'})` with `B'` projective, a projective
birational `β : B' ⟶ B` with `β⁻¹(Z_B) ⊆ D_{B'}` and `Ex(β) ⊆ D_{B'}`, a normal projective
variety `Z'` with a `G`-action `ρ'`, a `G`-equivariant projective birational `ζ : Z' ⟶ Z`, a
`G`-invariant `g' : Z' ⟶ B'` with `ζ ≫ g = g' ≫ β`, and a `G`-stable reduced divisor
`D_{Z'}` with `Supp D_{Z'} ≠ Z'`, containing `ζ⁻¹(Δ)` and `g'⁻¹(D_{B'})`, such that
`(Z', D_{Z'}, g')` is a log smooth `B'`-scheme and `g'` is toroidal with respect to
`(D_{Z'}, D_{B'})`. -/
@[mmp "thm_tzn1_toroidalization_equivariant"]
public theorem exists_equivariant_toroidalization {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {Z B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (g : Z ⟶ B)
    (hB : Mori.IsProjectiveVariety k sB) (hZ : Mori.IsProjectiveVariety k (g ≫ sB))
    (hg : Surjective g) (hgp : IsProjective g)
    {G : Type v} [Group G] [Finite G] (ρ : G →* Aut Z)
    (hρ : ∀ γ : G, (ρ γ).asIso.hom ≫ g = g)
    (Δ : TopologicalSpace.Closeds Z) (hΔ : Δ ≠ ⊤)
    (hΔG : ∀ γ : G, (ρ γ).asIso.hom ⁻¹' (Δ : Set Z) = Δ)
    (ZB : TopologicalSpace.Closeds B) (hZB : ZB ≠ ⊤) :
    ∃ (B' : Scheme.{u}) (DB' : Mori.Divisor B') (β : B' ⟶ B),
      IsSNCBase (β ≫ sB) DB' ∧ Mori.IsProjectiveVariety k (β ≫ sB) ∧
      IsProjective β ∧ Mori.IsBirationalMorphism β ∧
      β ⁻¹' (ZB : Set B) ⊆ DB'.supp ∧
      (Mori.exceptionalSet β : Set B') ⊆ DB'.supp ∧
      ∃ (Z' : Scheme.{u}) (g' : Z' ⟶ B') (ρ' : G →* Aut Z') (ζ : Z' ⟶ Z)
        (DZ' : Mori.Divisor Z'),
        Mori.IsNormalVariety k (g' ≫ β ≫ sB) ∧
        Mori.IsProjectiveVariety k (g' ≫ β ≫ sB) ∧
        (∀ γ : G, (ρ' γ).asIso.hom ≫ ζ = ζ ≫ (ρ γ).asIso.hom) ∧
        IsProjective ζ ∧ Mori.IsBirationalMorphism ζ ∧
        (∀ γ : G, (ρ' γ).asIso.hom ≫ g' = g') ∧
        ζ ≫ g = g' ≫ β ∧
        (∀ E, DZ'.coeff E = 0 ∨ DZ'.coeff E = 1) ∧
        DZ'.supp ≠ ⊤ ∧
        (∀ γ : G, (ρ' γ).asIso.hom ⁻¹' (DZ'.supp : Set Z') = DZ'.supp) ∧
        ζ ⁻¹' (Δ : Set Z) ⊆ DZ'.supp ∧
        g' ⁻¹' (DB'.supp : Set B') ⊆ DZ'.supp ∧
        IsLogSmoothOver (β ≫ sB) DB' g' DZ'.suppIdeal ∧
        IsToroidal (β ≫ sB) DB' g' DZ' := by
  haveI : AlgebraicGeometry.IsVariety k sB := hB.toIsVariety
  haveI : AlgebraicGeometry.IsVariety k (g ≫ sB) := hZ.toIsVariety
  obtain ⟨B₁, D₁, β₁, O, hB₁, hB₁p, hβ₁, hZB₁, hO, hOiso, hOne⟩ := tzeq_base sB hB ZB hZB
  obtain ⟨Z₁, g₁, ρ₁, ζ₀, Δ₁, hZ₁, hg₁, hg₁p, hρ₁, hζ₀ρ, hζ₀p, hζ₀b, hζ₀g, hΔ₁, hΔ₁ne,
    hΔ₁G⟩ := tzeq_mainComponent sB g hB hZ hg hgp ρ hρ Δ hΔ hΔG β₁ hB₁p hβ₁ O hOiso hOne
  obtain ⟨B₃, s₃, D₃, βm, hβm, hB₃p, Z', g', ρ', ζm, DZ, hZ'n, hZ'p, hζmρ, hζmp, hζmb, hg'ρ,
    hζmg, hDZG, hΔZ, hls⟩ :=
    tzeq_model (β₁ ≫ sB) D₁ hB₁ hB₁p g₁ hZ₁ hg₁ hg₁p ρ₁ hρ₁ Δ₁ hΔ₁ne hΔ₁G
  have hs₃ : s₃ = (βm ≫ β₁) ≫ sB := by rw [← hβm.comp_eq, Category.assoc]
  subst hs₃
  haveI : AlgebraicGeometry.IsVariety k (β₁ ≫ sB) := hB₁p.toIsVariety
  haveI : AlgebraicGeometry.IsVariety k ((βm ≫ β₁) ≫ sB) := hB₃p.toIsVariety
  haveI hZ'v : AlgebraicGeometry.IsVariety k (g' ≫ (βm ≫ β₁) ≫ sB) := hZ'n.1
  haveI : LocallyOfFiniteType (g' ≫ (βm ≫ β₁) ≫ sB) := hZ'v.toLocallyOfFiniteType
  haveI : QuasiCompact (g' ≫ (βm ≫ β₁) ≫ sB) := hZ'v.toQuasiCompact
  haveI : QuasiCompact sB := hB.toIsVariety.toQuasiCompact
  haveI : QuasiCompact (g ≫ sB) := hZ.toIsVariety.toQuasiCompact
  haveI : IsSeparated sB := hB.toIsVariety.toIsSeparated
  haveI : IsSeparated (g ≫ sB) := hZ.toIsVariety.toIsSeparated
  haveI : QuasiSeparated (g ≫ sB) := IsSeparated.instQuasiSeparated (g ≫ sB)
  haveI : QuasiSeparated sB := IsSeparated.instQuasiSeparated sB
  haveI : IsLocallyNoetherian Z' := LocallyOfFiniteType.isLocallyNoetherian (g' ≫ (βm ≫ β₁) ≫ sB)
  haveI : CompactSpace Z' := QuasiCompact.compactSpace_of_compactSpace (g' ≫ (βm ≫ β₁) ≫ sB)
  haveI : IsNoetherian Z' := {}
  haveI : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (g ≫ sB)
  haveI : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated sB
  haveI : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated (g ≫ sB)
  obtain ⟨DZ', hcoeff, hsupp⟩ := tzeq_reducedDivisor hls
  have hDZ : DZ'.suppIdeal = DZ := by
    haveI := hls.isReduced
    rw [Mori.DivisorWithCoeffs.suppIdeal, hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    refine le_antisymm ?_ DZ.le_radical
    rw [Scheme.IdealSheafData.le_def]
    intro U
    rw [Scheme.IdealSheafData.radical_ideal, ← Scheme.IdealSheafData.ker_subschemeι_app]
    intro x ⟨n, hn⟩
    rw [RingHom.mem_ker] at hn ⊢
    have : IsReduced Γ(DZ.subscheme, DZ.subschemeι ⁻¹ᵁ U.1) := inferInstance
    exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow]; exact hn⟩
  have hβ₁b : Mori.IsBirationalMorphism β₁ :=
    Resolution.isBirationalMorphism_of_isIso_restrict β₁ O hOne
  refine ⟨B₃, D₃, βm ≫ β₁, hβm.isSNCBase_source, hB₃p,
    isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective
      (Or.inr hβm.isGrothendieckProjective) hβ₁,
    tzeq_isBirationalMorphism_comp hβm.isBirationalMorphism hβ₁b, ?_, ?_, Z', g', ρ',
    ζm ≫ ζ₀, DZ', hZ'n, hZ'p, ?_,
    isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hζmp) hζ₀p,
    tzeq_isBirationalMorphism_comp hζmb hζ₀b, hg'ρ, ?_, hcoeff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hβm.preimage_supp_subset (hZB₁ (by simpa [Scheme.Hom.comp_apply] using hx))
  · refine tzeq_exceptionalSet_subset βm β₁ _ hβm.isOpen_image_compl_supp hβm.isBiregular O
      hOiso ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hO]
    exact fun hD => hx (hβm.preimage_supp_subset hD)
  · intro γ
    rw [← Category.assoc, hζmρ, Category.assoc, hζ₀ρ, Category.assoc]
  · rw [Category.assoc, hζ₀g, ← Category.assoc, hζmg, Category.assoc]
  · intro htop
    have hd := hls.dense_compl_support
    rw [← hsupp, htop] at hd
    obtain ⟨x⟩ : Nonempty Z' := inferInstance
    simpa using hd.nonempty
  · intro γ
    rw [hsupp]
    exact hDZG γ
  · intro x hx
    rw [hsupp]
    apply hΔZ
    show ζm x ∈ (Δ₁ : Set Z₁)
    rw [hΔ₁]
    simpa [Scheme.Hom.comp_apply] using hx
  · rw [hsupp]
    exact hls.preimage_supp_subset_support
  · rw [hDZ]
    exact hls
  · exact hls.isToroidal hβm.isSNCBase_source.toIsSNCPair hZ'v hsupp

end MMP

end
