module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.NoncontractedStrictTransform
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.MMP.Fourfold.Conductor.ExceptionalFamilyTriviality
public import MMP.AlgebraicGeometry.Resolution.Principalization.ResolutionPrincipalization
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Basic
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Morphisms.Birational.InverseCompHom
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# A smooth common resolution along a non-contracted prime divisor

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties over `ℂ`, with `U`
a projective variety, let `φ : X ⤏ Y` be a birational map over `U`, and let `S` be a prime
divisor of `X` such that `φ` is defined at the generic point of `S` and sends it to the generic
point of a prime divisor `T` of `Y`. Then `φ` has a common resolution `(W, p, q)` with `W` smooth
such that the strict transforms `p⁻¹_* S` and `q⁻¹_* T` are one and the same smooth prime divisor
`R` of `W`, and on `R` the restriction of `q` is the induced map `φ_S : S ⤏ T` after the
restriction of `p`.

## Main results

* `BCHM.RationalMap.exists_isCommonResolution_comp_inducedMap_eq`: the smooth common resolution
  `(W, p, q)` and the smooth prime divisor `R = p⁻¹_* S = q⁻¹_* T` of `W` with `q|_R = φ_S ∘ p|_R`.

## Implementation notes

That `φ` is defined at `η_S` with `φ(η_S) = η_T` is
`Mori.RationalMap.transformPrimeDivisor φ S = some T`. The strict transform `p⁻¹_* S` is the
birational transform of `S` under the inverse rational map of the birational morphism `p`, so
`R = p⁻¹_* S` is `transformPrimeDivisor p⁻¹ S = some R`, and likewise for `q`.

The prime divisors `R`, `S`, `T` are schemes through their reduced closed subscheme structures.
The restrictions `p|_R : R ⟶ S` and `q|_R : R ⟶ T` are the unique morphisms through which
`R ⟶ W ⟶ X` and `R ⟶ W ⟶ Y` factor over the closed immersions `S ⟶ X` and `T ⟶ Y`; their
existence is part of the conclusion. The composite `φ_S ∘ p|_R` of rational maps is defined since
`p|_R` is dominant, which is also part of the conclusion.

The instances `[IsReduced X]` and `[Y.IsSeparated]`, under which `φ_S` is constructed, follow
from `X` and `Y` being varieties. No normality hypothesis on `U` is needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- A prime divisor of a normal variety has a projective birational model on which its strict
transform is a prime divisor with smooth reduced subscheme, the model itself being smooth. -/
private theorem exists_smooth_strictTransform {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) (P : Mori.PrimeDivisor X) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (Q : Mori.PrimeDivisor Y), IsProper f ∧
      IsGrothendieckProjective f ∧
      IsNormalVariety ℂ (f ≫ sX) ∧ IsBirationalMorphism f ∧ IsSmoothScheme (f ≫ sX) ∧
      f Q.genericPoint = P.genericPoint ∧
      Smooth (Q.idealSheaf.subschemeι ≫ f ≫ sX) := by
  classical
  obtain ⟨Y, f, hres, -, hsnc, -⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX {P}
  haveI : MMP.Mori.IsVariety ℂ (f ≫ sX) := hres.isVariety_source
  haveI : LocallyOfFiniteType (f ≫ sX) := hres.isVariety_source.toLocallyOfFiniteType
  haveI : IsProper f := hres.isProjective.isProper
  have hsr : IsSmoothResolution sX f :=
    ⟨inferInstance, hres.isBirationalMorphism, hres.isSmoothScheme⟩
  haveI : IsIntegral Y := hsr.isIntegral
  haveI : IsNormal Y := hsr.isNormal
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  have hWn : IsNormalVariety ℂ (f ≫ sX) := (hsr.isNormalVariety hX).1
  have hb : IsBirationalMorphism f := hres.isBirationalMorphism
  have hsm : IsSmoothScheme (f ≫ sX) := hres.isSmoothScheme
  haveI : CompactSpace Y := haveI := hres.isVariety_source.toQuasiCompact
    QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  obtain ⟨E, hE, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hWn hb P
  refine ⟨Y, f, E, inferInstance, hres.isProjective, hWn, hb, hsm, hE, ?_⟩
  set Z : TopologicalSpace.Closeds Y := ⟨_, hsnc.1⟩ with hZ
  have hEZ : E.genericPoint ∈ (Z : Set Y) := by
    right
    change f E.genericPoint ∈
      (({P} : Finset (Mori.PrimeDivisor X)).sup fun E => (E.idealSheaf.support : Set X))
    rw [Finset.sup_singleton, hE]
    change P.genericPoint ∈ (P.support : Set X)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs, hsncs⟩ : ∃ s : Finset (Mori.PrimeDivisor Y),
      (⋃ E ∈ s, (E.support : Set Y)) = (Z : Set Y) ∧
        DivisorWithCoeffs.IsSNC (f ≫ sX) (∑ E ∈ s, Finsupp.single E (1 : ℤ)) := by
    rcases MMP.ProgramBaseChange.isSNCSubset_of_isSNCClosedSubset hsm (S := Z) hsnc with
      hbot | h'
    · exfalso
      have h' := hEZ
      rw [hbot] at h'
      exact h'
    · exact h'
  have hmem : E ∈ (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Mori.Divisor Y).support := by
    have hP := hEZ
    rw [← hs] at hP
    obtain ⟨F, hFs, hF⟩ := Set.mem_iUnion₂.1 hP
    obtain rfl := MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hF
    rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply, hFs]
  have h := MMP.Fourfold.smooth_iSup_idealSheaf_of_isSNC (f ≫ sX) hsncs {E}
    (Finset.singleton_subset_iff.2 hmem)
  rwa [show (⨆ F ∈ ({E} : Finset (Mori.PrimeDivisor Y)), F.idealSheaf) = E.idealSheaf by simp] at h

/-- The generic point of `A` lies over every dense open of `X`, for dominant `a : A ⟶ X`. -/
private theorem genericPoint_mem_preimage {A X : Scheme.{0}} [IsIntegral A] [IsIntegral X]
    (a : A ⟶ X) [IsDominant a] {U : X.Opens} (hU : Dense (U : Set X)) :
    genericPoint A ∈ a ⁻¹ᵁ U := by
  change a _ ∈ U
  rw [map_genericPoint_of_isDominant]
  exact Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense hU

/-- The transform of a prime divisor `P` under `φ`, when `φ` is defined at `η_P`, is the closure
of the image of `η_P`. -/
private theorem coe_transform_eq_closure_singleton {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    (Mori.RationalMap.transform φ P.idealSheaf.support : Set Y) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hZ : closure ((P.idealSheaf.support : Set X) ∩ g'.domain) = P.idealSheaf.support := by
    refine le_antisymm ?_ ?_
    · exact closure_minimal Set.inter_subset_left P.idealSheaf.support.isClosed
    · change P.support ⊆ _
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      refine closure_mono (Set.singleton_subset_iff.mpr ⟨?_, hP⟩)
      change P.genericPoint ∈ P.support
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
  rw [← MMP.Positivity.closure_image_eq_transform g' hg' _ hZ, TopologicalSpace.Closeds.coe_closure]
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro _ ⟨q, hq, rfl⟩
    have hq' : P.genericPoint ⤳ g'.domain.ι q := by
      have : g'.domain.ι q ∈ P.support := hq
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
      exact specializes_iff_mem_closure.mpr this
    have h1 := (g'.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
      (x := ⟨P.genericPoint, hP⟩)).mp (by rwa [Scheme.Opens.ι_apply])
    exact specializes_iff_mem_closure.mp (h1.map g'.hom.continuous)
  · rw [Set.singleton_subset_iff]
    refine ⟨⟨P.genericPoint, hP⟩, ?_, rfl⟩
    change g'.domain.ι ⟨P.genericPoint, hP⟩ ∈ P.support
    rw [Scheme.Opens.ι_apply, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl

/-- Two morphisms from an open `U ∋ η_W` of an integral scheme to a separated scheme agree if
they agree on `Spec k(W)`. -/
private theorem hom_eq_of_fromSpecStalkOfMem_eq {W Y : Scheme.{0}} [IsIntegral W]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (U : W.Opens) (hU : genericPoint W ∈ U)
    {f g : U.toScheme ⟶ Y}
    (H : U.fromSpecStalkOfMem (genericPoint W) hU ≫ f =
      U.fromSpecStalkOfMem (genericPoint W) hU ≫ g) : f = g := by
  have hd : Dense (U : Set W) := U.isOpen.dense ⟨_, hU⟩
  let P₁ : W.PartialMap Y := ⟨U, hd, f⟩
  let P₂ : W.PartialMap Y := ⟨U, hd, g⟩
  have heqv : P₁.equiv P₂ := Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq P₁ P₂ hU hU H
  have := (Scheme.PartialMap.equiv_iff_of_isSeparated_of_le (S := ⊤_ Scheme) (f := P₁) (g := P₂)
    hd le_rfl le_rfl).mp heqv
  rwa [Scheme.PartialMap.restrict_id_hom, Scheme.PartialMap.restrict_id_hom] at this

/-- If `q = φ ∘ p` at the generic point of `W`, then `q = g ∘ p` on `p⁻¹(dom g)` for every
representative `g` of `φ`. -/
private theorem preimage_ι_comp_eq_of_specMap_fromFunctionField_eq {W X Y : Scheme.{0}}
    [IsIntegral W] [IsIntegral X] [IsSeparated (Y ↘ ⊤_ Scheme)] (a : W ⟶ X) [IsDominant a]
    (b : W ⟶ Y) (χ : X.RationalMap Y)
    (H : Spec.map (CommRingCat.ofHom (functionFieldMap a)) ≫ χ.fromFunctionField =
      W.fromSpecStalk (genericPoint W) ≫ b)
    (g : X.PartialMap Y) (hg : g.toRationalMap = χ) :
    (a ⁻¹ᵁ g.domain).ι ≫ b = (a ∣_ g.domain) ≫ g.hom := by
  have hx : genericPoint X ∈ g.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense g.dense_domain
  have hA : genericPoint W ∈ a ⁻¹ᵁ g.domain := genericPoint_mem_preimage a g.dense_domain
  refine hom_eq_of_fromSpecStalkOfMem_eq _ hA ?_
  have c1 : Spec.map (CommRingCat.ofHom (functionFieldMap a)) ≫
      g.domain.fromSpecStalkOfMem (genericPoint X) hx =
      (a ⁻¹ᵁ g.domain).fromSpecStalkOfMem (genericPoint W) hA ≫ (a ∣_ g.domain) := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact functionFieldMap_fromSpecStalk a
  rw [← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, ← Category.assoc, ← c1,
    Category.assoc, ← Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' g hx,
    ← Scheme.RationalMap.fromFunctionField_toRationalMap, hg]
  exact H.symm

/-- If `φ_*P = E` and `g` is a representative of `φ` defined at `η_P`, then `η_E = g(η_P)`. -/
private theorem genericPoint_eq_of_transformPrimeDivisor_eq_some {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X}
    {E : Mori.PrimeDivisor Y} (h : Mori.RationalMap.transformPrimeDivisor φ P = some E)
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain) :
    E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩ := by
  have h1 := Mori.RationalMap.support_transformPrimeDivisor h
  rw [coe_transform_eq_closure_singleton g' hg' P hP,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  exact (inseparable_iff_closure_eq.2 h1).eq

/-- If `q = φ ∘ p` at the generic point of `W`, then for every representative `g` of `φ` defined
at `x = p(w)`, `q(w) = g(x)`. -/
private theorem apply_eq_hom_of_specMap_fromFunctionField_eq {W X Y : Scheme.{0}}
    [IsIntegral W] [IsIntegral X] [IsSeparated (Y ↘ ⊤_ Scheme)] {p : W ⟶ X} [IsDominant p]
    {q : W ⟶ Y} {φ : X.RationalMap Y}
    (H : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ φ.fromFunctionField =
      W.fromSpecStalk (genericPoint W) ≫ q)
    (g : X.PartialMap Y) (hg : g.toRationalMap = φ) {w : W} {x : X} (hx : x ∈ g.domain)
    (hp : p w = x) : q w = g.hom ⟨x, hx⟩ := by
  let w' : (p ⁻¹ᵁ g.domain).toScheme := ⟨w, show p w ∈ g.domain from hp ▸ hx⟩
  calc q w = ((p ⁻¹ᵁ g.domain).ι ≫ q) w' := rfl
    _ = g.hom ((p ∣_ g.domain) w') := by
      rw [preimage_ι_comp_eq_of_specMap_fromFunctionField_eq p q φ H g hg]
      rfl
    _ = g.hom ⟨x, hx⟩ :=
      congrArg g.hom (Subtype.ext ((morphismRestrict_base_coe p g.domain w').trans hp))

/-- If `q = φ ∘ p` at the generic point of `W` and `φ_*Q = Q'`, then every point of `W` over `η_Q`
lies over `η_{Q'}`. -/
private theorem apply_eq_genericPoint_of_transformPrimeDivisor_eq_some {W X Y : Scheme.{0}}
    [IsIntegral W] [IsIntegral X] [IsSeparated (Y ↘ ⊤_ Scheme)] {p : W ⟶ X} [IsDominant p]
    {q : W ⟶ Y} {φ : X.RationalMap Y}
    (H : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ φ.fromFunctionField =
      W.fromSpecStalk (genericPoint W) ≫ q)
    {Q : Mori.PrimeDivisor X} {Q' : Mori.PrimeDivisor Y}
    (hT : Mori.RationalMap.transformPrimeDivisor φ Q = some Q') {w : W}
    (hp : p w = Q.genericPoint) : q w = Q'.genericPoint := by
  obtain ⟨g, hQg, hg⟩ := Mori.RationalMap.definedAt_iff.mp
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hT).1
  exact (apply_eq_hom_of_specMap_fromFunctionField_eq H g hg hQg hp).trans
    (genericPoint_eq_of_transformPrimeDivisor_eq_some hT g hg hQg).symm

/-- The map of function fields of a composite is the composite of the maps of function fields. -/
private theorem specMap_functionFieldMap_comp {A B C : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    [IsIntegral C] (f : A ⟶ B) (g : B ⟶ C) [IsDominant f] [IsDominant g] :
    Spec.map (CommRingCat.ofHom (functionFieldMap (f ≫ g))) =
      Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫
        Spec.map (CommRingCat.ofHom (functionFieldMap g)) := by
  rw [← cancel_mono (C.fromSpecStalk (genericPoint C)), Category.assoc,
    functionFieldMap_fromSpecStalk g, functionFieldMap_fromSpecStalk (f ≫ g),
    ← Category.assoc (Spec.map (CommRingCat.ofHom (functionFieldMap f))),
    functionFieldMap_fromSpecStalk f, Category.assoc]

/-- The map `Spec K(A) ⟶ C` induced by the composite of a dominant morphism `a : A ⟶ B` with a
partial map `g : B ⤏ C` is `Spec (functionFieldMap a)` followed by the map induced by `g`. -/
private theorem fromFunctionField_comp_toPartialMap {A B C : Scheme.{0}} [IsIntegral A]
    [IsIntegral B] (a : A ⟶ B) [IsDominant a] (g : B.PartialMap C)
    [IsDominant (Scheme.Hom.toPartialMap a).hom] :
    ((Scheme.Hom.toPartialMap a).comp g).fromFunctionField =
      Spec.map (CommRingCat.ofHom (functionFieldMap a)) ≫ g.fromFunctionField := by
  have hB : genericPoint B ∈ g.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense g.dense_domain
  have hD : genericPoint A ∈ ((Scheme.Hom.toPartialMap a).comp g).domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense
      ((Scheme.Hom.toPartialMap a).comp g).dense_domain
  rw [Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' _ hD,
    Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' g hB]
  have key : ((Scheme.Hom.toPartialMap a).comp g).domain.fromSpecStalkOfMem (genericPoint A) hD ≫
      ((Scheme.Hom.toPartialMap a).domain.ι.isoImage
        ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain)).inv ≫
        (Scheme.Hom.toPartialMap a).hom ∣_ g.domain =
      Spec.map (CommRingCat.ofHom (functionFieldMap a)) ≫
        g.domain.fromSpecStalkOfMem (genericPoint B) hB := by
    rw [← cancel_mono g.domain.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [functionFieldMap_fromSpecStalk a]
    have e1 := Scheme.Hom.isoImage_inv_ι (Scheme.Hom.toPartialMap a).domain.ι
      ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain)
    have hF : (Scheme.Hom.toPartialMap a).hom = (Scheme.Hom.toPartialMap a).domain.ι ≫ a := by
      simp [Scheme.Hom.toPartialMap_hom]; rfl
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    rw [morphismRestrict_ι]
    have e2 : (Scheme.Hom.isoImage (Scheme.Hom.toPartialMap a).domain.ι
        ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain)).inv ≫
        (((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain).ι ≫ (Scheme.Hom.toPartialMap a).hom) =
        ((Scheme.Hom.toPartialMap a).domain.ι ''ᵁ
          (Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain).ι ≫ a := by
      refine (congrArg (fun m => (Scheme.Hom.isoImage (Scheme.Hom.toPartialMap a).domain.ι
        ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain)).inv ≫
        ((Scheme.Hom.toPartialMap a).hom ⁻¹ᵁ g.domain).ι ≫ m) hF).trans ?_
      simp only [← Category.assoc, e1]
    refine (congrArg (_ ≫ ·) e2).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ a) (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.hom) key).trans (Category.assoc _ _ _))

/-- Restriction of a common resolution to a divisor: if `q = g ∘ p` on `p⁻¹(dom g)`, the maps
`p|_R : R ⟶ S` and `q|_R : R ⟶ T` satisfy `q|_R = (g|_S) ∘ p|_R` as rational maps. -/
private theorem comp_toRationalMap_eq_of_isRestriction {W X Y : Scheme.{0}} [IsReduced X]
    [Y.IsSeparated] (g : X.PartialMap Y) {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (hS : S.genericPoint ∈ g.domain)
    (p : W ⟶ X) (q : W ⟶ Y) (H : (p ⁻¹ᵁ g.domain).ι ≫ q = (p ∣_ g.domain) ≫ g.hom)
    (R : Mori.PrimeDivisor W)
    (pR : R.idealSheaf.subscheme ⟶ S.idealSheaf.subscheme)
    (qR : R.idealSheaf.subscheme ⟶ T.idealSheaf.subscheme) [hdom : IsDominant pR]
    (hpR : pR ≫ S.idealSheaf.subschemeι = R.idealSheaf.subschemeι ≫ p)
    (hqR : qR ≫ T.idealSheaf.subschemeι = R.idealSheaf.subschemeι ≫ q)
    (hdense : Dense ((S.idealSheaf.subschemeι ⁻¹ᵁ g.domain : S.idealSheaf.subscheme.Opens) :
      Set S.idealSheaf.subscheme))
    (hom : (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain).toScheme ⟶ T.idealSheaf.subscheme)
    (hh : hom ≫ T.idealSheaf.subschemeι =
      S.idealSheaf.subschemeι.resLE g.domain _ le_rfl ≫ g.hom) :
    haveI := R.integral
    haveI := S.integral
    pR.toRationalMap.comp (Scheme.PartialMap.toRationalMap
      ⟨S.idealSheaf.subschemeι ⁻¹ᵁ g.domain, hdense, hom⟩) = qR.toRationalMap := by
  haveI := R.integral
  haveI := S.integral
  set ind : S.idealSheaf.subscheme.PartialMap T.idealSheaf.subscheme :=
    ⟨S.idealSheaf.subschemeι ⁻¹ᵁ g.domain, hdense, hom⟩ with hind
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  change ((Scheme.Hom.toPartialMap pR).toRationalMap.comp ind.toRationalMap).fromFunctionField = _
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.RationalMap.fromFunctionField_toRationalMap,
    fromFunctionField_comp_toPartialMap,
    Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom']
  have hU : genericPoint S.idealSheaf.subscheme ∈ S.idealSheaf.subschemeι ⁻¹ᵁ g.domain := hS
  have hV : genericPoint R.idealSheaf.subscheme ∈
      pR ⁻¹ᵁ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain) := by
    show pR (genericPoint R.idealSheaf.subscheme) ∈ S.idealSheaf.subschemeι ⁻¹ᵁ g.domain
    rw [map_genericPoint_of_isDominant]
    exact hU
  have c1 : Spec.map (CommRingCat.ofHom (functionFieldMap pR)) ≫
      (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain).fromSpecStalkOfMem
        (genericPoint S.idealSheaf.subscheme) hU =
      (pR ⁻¹ᵁ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain)).fromSpecStalkOfMem
        (genericPoint R.idealSheaf.subscheme) hV ≫ (pR ∣_ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain)) := by
    rw [← cancel_mono (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain).ι, Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι]
    exact functionFieldMap_fromSpecStalk pR
  have hle : pR ⁻¹ᵁ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain) ≤
      R.idealSheaf.subschemeι ⁻¹ᵁ (p ⁻¹ᵁ g.domain) := by
    intro x hx
    have h1 : (pR ≫ S.idealSheaf.subschemeι) x ∈ g.domain := hx
    rw [hpR] at h1
    exact h1
  have star : (pR ⁻¹ᵁ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain)).ι ≫ qR =
      (pR ∣_ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain)) ≫ hom := by
    rw [← cancel_mono T.idealSheaf.subschemeι, Category.assoc, hqR, Category.assoc, hh]
    have e1 : (R.idealSheaf.subschemeι.resLE (p ⁻¹ᵁ g.domain)
        (pR ⁻¹ᵁ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain)) hle) ≫ (p ⁻¹ᵁ g.domain).ι ≫ q =
        (pR ∣_ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain)) ≫
          S.idealSheaf.subschemeι.resLE g.domain _ le_rfl ≫ g.hom := by
      rw [H, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono g.domain.ι, Category.assoc, morphismRestrict_ι, Category.assoc,
        Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
        ← hpR, ← Category.assoc, ← Category.assoc, morphismRestrict_ι]
    have e0 : (pR ⁻¹ᵁ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain)).ι ≫ R.idealSheaf.subschemeι ≫ q =
        (R.idealSheaf.subschemeι.resLE (p ⁻¹ᵁ g.domain)
        (pR ⁻¹ᵁ (S.idealSheaf.subschemeι ⁻¹ᵁ g.domain)) hle) ≫ (p ⁻¹ᵁ g.domain).ι ≫ q := by
      rw [← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι]
    rw [e0]
    exact e1
  rw [Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' ind hU,
    ← Category.assoc, c1, Category.assoc]
  refine (congrArg (_ ≫ ·) star.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ qR) (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)

/-- A morphism from an integral scheme into `X` whose image lies in the image of a closed
immersion from an integral scheme factors through it. -/
private theorem exists_lift_of_range_subset {S T X : Scheme.{0}} [IsIntegral S] [IsIntegral T]
    (j : S ⟶ X) [IsClosedImmersion j] (h : T ⟶ X) (hh : Set.range h ⊆ Set.range j) :
    ∃ g : T ⟶ S, g ≫ j = h := by
  refine ⟨IsClosedImmersion.lift j h ?_, IsClosedImmersion.lift_fac j h _⟩
  rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
    Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
  refine Scheme.IdealSheafData.vanishingIdeal_antimono ?_
  rw [← SetLike.coe_subset_coe, TopologicalSpace.Closeds.coe_closure,
    TopologicalSpace.Closeds.coe_closure]
  exact closure_mono hh

/-- **A smooth common resolution along a non-contracted prime divisor.** Let `π : X ⟶ U`,
`π_Y : Y ⟶ U` be projective morphisms of normal varieties over `ℂ`, with `U` a projective variety,
`φ : X ⤏ Y` a birational map over `U`, and `S` a prime divisor of `X` with `φ_* S = T` a
prime divisor of `Y`. Then there are a common resolution `(W, p, q)` of `φ` with `W` smooth and a
smooth prime divisor `R` of `W` with `R = p⁻¹_* S = q⁻¹_* T`, such that the restrictions
`p|_R : R ⟶ S` and `q|_R : R ⟶ T` satisfy `q|_R = φ_S ∘ p|_R`. -/
@[mmp "lem_bsl_resolution_smooth_transform"]
public theorem exists_isCommonResolution_comp_inducedMap_eq
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} (hU : Mori.IsProjectiveVariety ℂ sU)
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : IsGrothendieckProjective π)
    (hπY : IsGrothendieckProjective πY) (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ)
    (hφU : Flips.RationalMap.IsOver π πY φ) [IsReduced X] [Y.IsSeparated]
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T) :
    ∃ (W : Scheme.{0}) (p : W ⟶ X) (q : W ⟶ Y) (hpq : IsCommonResolution sX sY φ p q)
      (R : Mori.PrimeDivisor W),
      IsSmoothScheme (p ≫ sX) ∧
      Mori.RationalMap.transformPrimeDivisor
        (Mori.RationalMap.IsBirational.inverse hpq.isBirationalMorphism_fst) S = some R ∧
      Mori.RationalMap.transformPrimeDivisor
        (Mori.RationalMap.IsBirational.inverse hpq.isBirationalMorphism_snd) T = some R ∧
      IsSmoothScheme (R.idealSheaf.subschemeι ≫ p ≫ sX) ∧
      ∃ (pR : R.idealSheaf.subscheme ⟶ S.idealSheaf.subscheme)
        (qR : R.idealSheaf.subscheme ⟶ T.idealSheaf.subscheme) (_ : IsDominant pR),
        pR ≫ S.idealSheaf.subschemeι = R.idealSheaf.subschemeι ≫ p ∧
        qR ≫ T.idealSheaf.subschemeι = R.idealSheaf.subschemeι ≫ q ∧
        haveI := R.integral
        haveI := S.integral
        pR.toRationalMap.comp (inducedMap φ hST) = qR.toRationalMap := by
  classical
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : QuasiCompact sY := hY.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : AlgebraicGeometry.IsNoetherian X := {}
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI := hU
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  -- a smooth common resolution `(W₀, p₀, q₀)`
  obtain ⟨W₀, p₀, q₀, hpq₀, hsm₀, hLN₀, hN₀, hC₀, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg
      sU hX hY hπ hπY hπs hπYs hφ hφU
  haveI := hLN₀
  haveI := hN₀
  haveI := hC₀
  have hW₀n : IsNormalVariety ℂ (p₀ ≫ sX) := hpq₀.isNormalVariety
  haveI : IsIntegral W₀ := hW₀n.1.toIsIntegral
  have hp₀b := hpq₀.isBirationalMorphism_fst
  have hq₀b := hpq₀.isBirationalMorphism_snd
  haveI : IsDominant p₀ := hp₀b.isDominant
  haveI : IsDominant q₀ := hq₀b.isDominant
  haveI : IsProper p₀ := hpq₀.isGrothendieckProjective_fst.isProper
  haveI : IsProper q₀ := hpq₀.isGrothendieckProjective_snd.isProper
  obtain ⟨h₀, hinv₀, hcomp₀⟩ := hpq₀.exists_isInverse_compHom
  have KF₀ := Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
    φ p₀ q₀ h₀ hinv₀ hcomp₀
  -- the strict transform `R₀` of `S` on `W₀`
  obtain ⟨R₀, hR₀⟩ := (BCHM.existsUnique_transformPrimeDivisor_eq_some hX hW₀n.1 hp₀b S).exists
  have hR₀p : p₀ R₀.genericPoint = S.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p₀ R₀ S).1 hR₀
  have hR₀q : q₀ R₀.genericPoint = T.genericPoint :=
    apply_eq_genericPoint_of_transformPrimeDivisor_eq_some KF₀ hST hR₀p
  -- an embedded resolution making the strict transform smooth
  obtain ⟨W, h, R, hhP, hhproj, hWn, hhb, hWsm, hhR, hRsm⟩ :=
    exists_smooth_strictTransform hW₀n R₀
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : IsNormal W := hWn.2
  haveI : IsProper h := hhP
  haveI : IsDominant h := hhb.isDominant
  have hpn : IsNormalVariety ℂ ((h ≫ p₀) ≫ sX) := by rw [Category.assoc]; exact hWn
  have hqs : (h ≫ q₀) ≫ sY = (h ≫ p₀) ≫ sX := by
    rw [Category.assoc, Category.assoc, hpq₀.comp_eq_comp]
  have hpb : IsBirationalMorphism (h ≫ p₀) :=
    MMP.Mori.isBirationalMorphism_comp_of_isBirational p₀ h
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hp₀b)
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hhb)
  have hqb : IsBirationalMorphism (h ≫ q₀) :=
    MMP.Mori.isBirationalMorphism_comp_of_isBirational q₀ h
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hq₀b)
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hhb)
  have hpP : IsGrothendieckProjective (h ≫ p₀) :=
    MMP.isProjective_comp hhproj hpq₀.isGrothendieckProjective_fst
  have hqP : IsGrothendieckProjective (h ≫ q₀) :=
    MMP.isProjective_comp hhproj hpq₀.isGrothendieckProjective_snd
  haveI : IsDominant (h ≫ p₀) := hpb.isDominant
  haveI : IsDominant (h ≫ q₀) := hqb.isDominant
  have hpη : (h ≫ p₀) R.genericPoint = S.genericPoint := by
    show p₀ (h R.genericPoint) = _
    rw [hhR]; exact hR₀p
  have hqη : (h ≫ q₀) R.genericPoint = T.genericPoint := by
    show q₀ (h R.genericPoint) = _
    rw [hhR]; exact hR₀q
  have KF : Spec.map (CommRingCat.ofHom (functionFieldMap (h ≫ p₀))) ≫ φ.fromFunctionField =
      W.fromSpecStalk (genericPoint W) ≫ (h ≫ q₀) := by
    rw [specMap_functionFieldMap_comp h p₀, Category.assoc, KF₀, ← Category.assoc,
      functionFieldMap_fromSpecStalk h, Category.assoc]
  have H := preimage_ι_comp_eq_of_specMap_fromFunctionField_eq (h ≫ p₀) (h ≫ q₀) φ KF
    φ.toPartialMap (Scheme.RationalMap.toRationalMap_toPartialMap φ)
  obtain ⟨h', hinv', hcomp'⟩ := hpb.exists_isInverse_compHom H
  have hpq : IsCommonResolution sX sY φ (h ≫ p₀) (h ≫ q₀) :=
    ⟨hpn, hpP, hpb, hqP, hqb, hqs, h', hinv', hcomp'.trans
      (Scheme.RationalMap.toRationalMap_toPartialMap φ)⟩
  haveI : IsProper (h ≫ p₀) := inferInstance
  haveI : IsProper (h ≫ q₀) := inferInstance
  -- the divisors `R ⟶ S`, `R ⟶ T`
  haveI := R.integral
  haveI := S.integral
  haveI := T.integral
  have hrange : ∀ {Z : Scheme.{0}} (f : W ⟶ Z) (D : Mori.PrimeDivisor Z),
      f R.genericPoint = D.genericPoint →
      Set.range (R.idealSheaf.subschemeι ≫ f) ⊆ Set.range D.idealSheaf.subschemeι := by
    intro Z f D hfD
    rintro _ ⟨x, rfl⟩
    have h1 : R.idealSheaf.subschemeι x ∈ (R.idealSheaf.support : Set W) := by
      rw [← R.idealSheaf.range_subschemeι]; exact ⟨x, rfl⟩
    have h1' : R.idealSheaf.subschemeι x ∈ closure {R.genericPoint} := by
      rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact h1
    have h2 : f (R.idealSheaf.subschemeι x) ∈ closure {D.genericPoint} := by
      rw [← hfD]
      refine map_mem_closure f.continuous h1' ?_
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]; exact rfl
    rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h2
    change f (R.idealSheaf.subschemeι x) ∈ Set.range D.idealSheaf.subschemeι
    rw [D.idealSheaf.range_subschemeι]
    exact h2
  obtain ⟨pR, hpR⟩ := exists_lift_of_range_subset S.idealSheaf.subschemeι
    (R.idealSheaf.subschemeι ≫ (h ≫ p₀)) (hrange _ S hpη)
  obtain ⟨qR, hqR⟩ := exists_lift_of_range_subset T.idealSheaf.subschemeι
    (R.idealSheaf.subschemeι ≫ (h ≫ q₀)) (hrange _ T hqη)
  have hpRη : pR (genericPoint R.idealSheaf.subscheme) = genericPoint S.idealSheaf.subscheme := by
    apply S.idealSheaf.subschemeι.isClosedEmbedding.injective
    have := congrArg (fun m => m (genericPoint R.idealSheaf.subscheme)) hpR
    simp only [Scheme.Hom.comp_apply] at this
    rw [this]
    exact hpη
  haveI hdom : IsDominant pR := by
    refine ⟨?_⟩
    have hmem : genericPoint S.idealSheaf.subscheme ∈ Set.range pR := ⟨_, hpRη⟩
    exact Dense.mono (Set.singleton_subset_iff.2 hmem)
      (dense_iff_closure_eq.2 (genericPoint_spec _).def)
  have hS : S.genericPoint ∈ φ.toPartialMap.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hST).1
  refine ⟨W, h ≫ p₀, h ≫ q₀, hpq, R, ?_, ?_, ?_, ?_, pR, qR, hdom, hpR, hqR, ?_⟩
  · rw [Category.assoc]; exact hWsm
  · exact Flips.transformPrimeDivisor_inverse_eq_some_of_transformPrimeDivisor_eq_some hX hpn.1
      hpb ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff _ R S).2 hpη)
  · exact Flips.transformPrimeDivisor_inverse_eq_some_of_transformPrimeDivisor_eq_some hY
      (hqs ▸ hpn.1) hqb ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff _ R T).2 hqη)
  · exact (MMP.Mori.isSmoothScheme_iff _).2 (by rw [Category.assoc]; exact hRsm)
  · exact comp_toRationalMap_eq_of_isRestriction φ.toPartialMap hS (h ≫ p₀) (h ≫ q₀) H R pR qR
      hpR hqR _ _ (IsClosedImmersion.lift_fac _ _ _)

end MMP.BCHM.RationalMap
