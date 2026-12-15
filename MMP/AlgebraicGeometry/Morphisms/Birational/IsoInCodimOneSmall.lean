module

public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# Isomorphisms in codimension one are small birational maps

Let `π : X ⟶ U` and `πY : Y ⟶ U` be projective morphisms and `φ : X ⤏ Y` a rational map with
`πY ∘ φ = π` as rational maps. Suppose there are closed subsets `V ⊆ X` and `V' ⊆ Y` of
codimension at least two such that `φ` is defined on `X ∖ V` and restricts there to an
isomorphism `ι : X ∖ V ≅ Y ∖ V'`. Then `φ` is a small birational map over `U`: both `φ` and its
inverse, represented by the inverse of `ι` on `Y ∖ V'`, are birational contractions over `U`.

## Main results

* `RationalMap.isSmallBirationalMapOver_of_iso_compl`: an isomorphism in codimension one over `U`
  is a small birational map over `U`.

## Implementation notes

The hypothesis that `φ` is defined on `X ∖ V` and restricts to `ι` is expressed by a
representative `g` of `φ` whose domain contains `X ∖ V` and whose restriction to `X ∖ V` is `ι`
followed by the inclusion `Y ∖ V' ⟶ Y`.

That `φ` is birational is not assumed: it follows, since `X ∖ V` and `Y ∖ V'` are dense (a closed
subset of codimension at least two contains no irreducible component). The schemes need not be
normal or integral. They are assumed separated, which is part of being a variety: the birational
transform of a prime divisor is the closure of its images under all representatives of the rational
map, and over a non-separated target two representatives can move the same divisor to different
divisors (the plane with a doubled line, `φ` the identity).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.BCHM.RationalMap

variable {X Y U : Scheme.{u}}

/-- Two partial maps to a separated scheme representing the same rational map agree at every
point of the intersection of their domains. -/
private theorem apply_eq_of_equiv {X Z : Scheme.{u}} [Z.IsSeparated] {g g' : X.PartialMap Z}
    (h : g.equiv g') {x : X} (hx : x ∈ g.domain) (hx' : x ∈ g'.domain) :
    g.hom ⟨x, hx⟩ = g'.hom ⟨x, hx'⟩ := by
  obtain ⟨W, hW, hWl, hWr, hWe⟩ := h
  let D : X.Opens := g.domain ⊓ g'.domain
  have hWD : W ≤ D := le_inf hWl hWr
  let a : D.toScheme ⟶ Z := X.homOfLE (inf_le_left : D ≤ g.domain) ≫ g.hom
  let b : D.toScheme ⟶ Z := X.homOfLE (inf_le_right : D ≤ g'.domain) ≫ g'.hom
  have hk : X.homOfLE hWD ≫ a = X.homOfLE hWD ≫ b := by
    simp only [a, b, ← Category.assoc, Scheme.homOfLE_homOfLE]
    rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom] at hWe
    exact hWe
  let l := Limits.equalizer.lift (f := a) (g := b) (X.homOfLE hWD) hk
  have hl : l ≫ Limits.equalizer.ι a b = X.homOfLE hWD := Limits.equalizer.lift_ι _ _
  have hclosed : IsClosed (Set.range (Limits.equalizer.ι a b)) :=
    (Scheme.Hom.isClosedEmbedding (Limits.equalizer.ι a b)).isClosed_range
  have hall : ∀ p : D.toScheme, p ∈ Set.range (Limits.equalizer.ι a b) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp⟩ := hcon
    have hopen : IsOpen (D.ι '' (Set.range (Limits.equalizer.ι a b))ᶜ) :=
      D.ι.isOpenEmbedding.isOpenMap _ hclosed.isOpen_compl
    obtain ⟨y, ⟨q, hq, hqy⟩, hyW⟩ := hW.inter_open_nonempty _ hopen ⟨D.ι p, p, hp, rfl⟩
    have : q ∈ Set.range (Limits.equalizer.ι a b) := by
      let w : W.toScheme := ⟨y, hyW⟩
      have hqe : q = X.homOfLE hWD w := by
        apply D.ι.isOpenEmbedding.injective
        rw [hqy]
        exact (Scheme.homOfLE_apply hWD w).symm
      rw [hqe, ← hl]
      exact ⟨l w, rfl⟩
    exact hq this
  obtain ⟨e, he⟩ := hall ⟨x, hx, hx'⟩
  have := congrArg (fun φ => φ e) (Limits.equalizer.condition a b)
  simp only [Scheme.Hom.comp_apply] at this
  rw [he] at this
  have e1 : X.homOfLE (inf_le_left : D ≤ g.domain) ⟨x, hx, hx'⟩ = ⟨x, hx⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  have e2 : X.homOfLE (inf_le_right : D ≤ g'.domain) ⟨x, hx, hx'⟩ = ⟨x, hx'⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  change g.hom (X.homOfLE (inf_le_left : D ≤ g.domain) ⟨x, hx, hx'⟩) =
    g'.hom (X.homOfLE (inf_le_right : D ≤ g'.domain) ⟨x, hx, hx'⟩) at this
  rwa [e1, e2] at this

/-- If a representative `g'` of `φ` is defined at the generic point of a prime divisor `P`, the
transform of `P` under `φ` is the closure of the image of that generic point. -/
private theorem coe_transform_eq_closure_singleton {X Y : Scheme.{u}} [Y.IsSeparated]
    {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    (Mori.RationalMap.transform φ P.idealSheaf.support : Set Y) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hη : P.genericPoint ∈ (P.idealSheaf.support : Set X) := by
    change P.genericPoint ∈ P.support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  refine le_antisymm ?_ ?_
  · have : Mori.RationalMap.transform φ P.idealSheaf.support ≤
        ⟨closure {g'.hom ⟨P.genericPoint, hP⟩}, isClosed_closure⟩ := by
      refine Mori.RationalMap.transform_le_iff.mpr fun g hg => ?_
      rintro _ ⟨q, hq, rfl⟩
      have hq' : P.genericPoint ⤳ g.domain.ι q := by
        have : g.domain.ι q ∈ P.support := hq
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
        exact specializes_iff_mem_closure.mpr this
      have hηg : P.genericPoint ∈ g.domain := hq'.mem_open g.domain.isOpen q.2
      have h1 := (g.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
        (x := ⟨P.genericPoint, hηg⟩)).mp (by rw [Scheme.Opens.ι_apply]; exact hq')
      have h2 := h1.map g.hom.continuous
      have h3 : g.hom ⟨P.genericPoint, hηg⟩ = g'.hom ⟨P.genericPoint, hP⟩ :=
        apply_eq_of_equiv (Scheme.PartialMap.toRationalMap_eq_iff.mp (hg.trans hg'.symm)) hηg hP
      rw [h3] at h2
      exact specializes_iff_mem_closure.mp h2
    exact this
  · refine closure_minimal ?_ (Mori.RationalMap.transform φ P.idealSheaf.support).isClosed
    rw [Set.singleton_subset_iff]
    exact Mori.RationalMap.image_subset_transform g' hg' _ ⟨⟨P.genericPoint, hP⟩, hη, rfl⟩

/-- If a representative `g'` of `φ` sends the generic point of `P` to that of `E`, the
transform of `P` under `φ` is `E`. -/
private theorem transformPrimeDivisor_eq_some_of_genericPoint_eq {X Y : Scheme.{u}}
    [Y.IsSeparated] {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain)
    (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [coe_transform_eq_closure_singleton g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

/-- The complement of a closed subset of codimension at least two is dense: otherwise the closed
subset contains an irreducible component, which has codimension zero. -/
private theorem dense_compl_of_two_le_closedsCodimension {T : Scheme.{u}} (V : Closeds T)
    (hV : 2 ≤ Mori.closedsCodimension V) : Dense (V.compl : Set T) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hx⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hUV : U ⊆ V := fun y hy => by
    by_contra hyV
    exact (Set.eq_empty_iff_forall_notMem.mp hne) y ⟨hy, hyV⟩
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  have hxC : x ∈ irreducibleComponent x := mem_irreducibleComponent
  have hηx : η ⤳ x := by
    rw [specializes_iff_mem_closure]
    change x ∈ closure {η}
    rw [hη]
    exact hxC
  have hηU : η ∈ U := hηx.mem_open hU hx
  have hCV : irreducibleComponent x ⊆ V := by
    rw [← show closure {η} = irreducibleComponent x from hη]
    exact closure_minimal (Set.singleton_subset_iff.mpr (hUV hηU)) V.isClosed
  let W : IrreducibleCloseds T :=
    ⟨irreducibleComponent x, isIrreducible_irreducibleComponent, isClosed_irreducibleComponent⟩
  have h2 := Mori.le_closedsCodimension_iff.mp hV W hCV
  have hmax : IsMax W := fun W' hW' => by
    change (W' : Set T) ⊆ irreducibleComponent x
    exact ((irreducibleComponent_property x).2.2 W' W'.isIrreducible.isPreirreducible hW').le
  have h0 : codimension W = 0 := Order.coheight_eq_zero.mpr hmax
  rw [h0] at h2
  exact absurd h2 (by norm_num)

private theorem homOfLE_refl' {X : Scheme.{u}} (O : X.Opens) (h : O ≤ O) :
    X.homOfLE h = 𝟙 _ := by
  rw [← cancel_mono (Scheme.Opens.ι O)]
  simp

/-- The partial isomorphism `X ∖ V ≅ Y ∖ V'` given by `ι`; the complements of the closed subsets of
codimension at least two are dense. -/
private def partialIsoOfIso {X Y : Scheme.{u}} {V : Closeds X} {V' : Closeds Y}
    (hV : 2 ≤ Mori.closedsCodimension V) (hV' : 2 ≤ Mori.closedsCodimension V')
    (ι : Scheme.Opens.toScheme (X := X) V.compl ≅ Scheme.Opens.toScheme (X := Y) V'.compl) :
    X.PartialIso Y :=
  ⟨V.compl, dense_compl_of_two_le_closedsCodimension V hV, V'.compl,
    dense_compl_of_two_le_closedsCodimension V' hV', ι⟩

/-- The partial isomorphism `partialIsoOfIso` represents every rational map that has a
representative restricting to `ι` on `X ∖ V`. -/
private theorem toRationalMap_partialIsoOfIso {X Y : Scheme.{u}} {V : Closeds X}
    {V' : Closeds Y} (hV : 2 ≤ Mori.closedsCodimension V) (hV' : 2 ≤ Mori.closedsCodimension V')
    (ι : Scheme.Opens.toScheme (X := X) V.compl ≅ Scheme.Opens.toScheme (X := Y) V'.compl)
    {φ : X.RationalMap Y}
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : V.compl ≤ g.domain,
        X.homOfLE hO ≫ g.hom = ι.hom ≫ Scheme.Opens.ι (X := Y) V'.compl) :
    (partialIsoOfIso hV hV' ι).toRationalMap = φ := by
  obtain ⟨g, hg, hO, hgO⟩ := hι
  rw [← hg, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨V.compl, dense_compl_of_two_le_closedsCodimension V hV, le_rfl, hO, ?_⟩
  change X.homOfLE (le_refl V.compl) ≫ (ι.hom ≫ Scheme.Opens.ι (X := Y) V'.compl) =
    X.homOfLE hO ≫ g.hom
  rw [hgO, homOfLE_refl', Category.id_comp]

/-- A rational map with a representative defined on the complement of a closed subset of
codimension at least two is a morphism in codimension one. -/
private theorem isMorphismInCodimOne_of_le {X Y : Scheme.{u}} {φ : X.RationalMap Y}
    {V : Closeds X} (hV : 2 ≤ Mori.closedsCodimension V) (g : X.PartialMap Y)
    (hg : g.toRationalMap = φ) (hO : V.compl ≤ g.domain) :
    Flips.RationalMap.IsMorphismInCodimOne φ := by
  refine Mori.le_closedsCodimension_iff.mpr fun W hW => Mori.le_closedsCodimension_iff.mp hV W ?_
  intro x hx
  by_contra hxV
  have hxO : x ∈ V.compl := hxV
  have : x ∈ Mori.RationalMap.dom φ := hg ▸ Mori.RationalMap.le_dom g (hO hxO)
  exact hW hx this

/-- If a representative of `φ` restricts to an isomorphism `X ∖ V ≅ Y ∖ V'` with `V'` of
codimension at least two, then every prime divisor of `Y` is the transform of a prime divisor
of `X`. -/
private theorem exists_transformPrimeDivisor_eq_some {X Y : Scheme.{u}} [Y.IsSeparated]
    {φ : X.RationalMap Y} {V : Closeds X} {V' : Closeds Y}
    (hV' : 2 ≤ Mori.closedsCodimension V')
    (ι : Scheme.Opens.toScheme (X := X) V.compl ≅ Scheme.Opens.toScheme (X := Y) V'.compl)
    (g : X.PartialMap Y) (hg : g.toRationalMap = φ) (hO : V.compl ≤ g.domain)
    (hgO : X.homOfLE hO ≫ g.hom = ι.hom ≫ Scheme.Opens.ι (X := Y) V'.compl)
    (F : Mori.PrimeDivisor Y) :
    ∃ P : Mori.PrimeDivisor X, Mori.RationalMap.transformPrimeDivisor φ P = some F := by
  have hη : F.genericPoint ∈ V'.compl := by
    by_contra hnot
    have hmem : F.genericPoint ∈ V' := not_not.mp hnot
    have hsub : ((IrreducibleCloseds.closureSingleton F.genericPoint : IrreducibleCloseds Y) :
        Set Y) ⊆ V' := closure_minimal (Set.singleton_subset_iff.2 hmem) V'.isClosed
    have := Mori.le_closedsCodimension_iff.mp hV' _ hsub
    rw [F.codimension_closureSingleton_genericPoint] at this
    norm_num at this
  let y' : Scheme.Opens.toScheme (X := Y) V'.compl := ⟨F.genericPoint, hη⟩
  let x' : Scheme.Opens.toScheme (X := X) V.compl := ι.inv y'
  have hιx : ι.hom x' = y' := by
    change ι.hom (ι.inv y') = y'
    rw [← Scheme.Hom.comp_apply, ι.inv_hom_id]
    rfl
  have hcoh : Order.coheight (Scheme.Opens.ι (X := X) V.compl x') = 1 := by
    rw [coheight_eq_of_isOpenImmersion (x := x') (Scheme.Opens.ι (X := X) V.compl),
      ← coheight_eq_of_isOpenImmersion (x := x') ι.hom, hιx,
      ← coheight_eq_of_isOpenImmersion (x := y') (Scheme.Opens.ι (X := Y) V'.compl)]
    exact F.coheight_genericPoint
  let P := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hcoh
  have hPx : P.genericPoint = Scheme.Opens.ι (X := X) V.compl x' :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hcoh
  have hxO : P.genericPoint ∈ V.compl := by rw [hPx]; exact x'.2
  have hxg : P.genericPoint ∈ g.domain := hO hxO
  refine ⟨P, transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hxg ?_⟩
  have hpt : (⟨P.genericPoint, hxg⟩ : g.domain) = X.homOfLE hO x' :=
    Subtype.ext (hPx.trans (Scheme.homOfLE_apply hO x').symm)
  rw [hpt, ← Scheme.Hom.comp_apply, hgO, Scheme.Hom.comp_apply, hιx]
  rfl

/-- Transport of an agreement of two morphisms to `U` along an isomorphism of open subschemes:
if `πY ∘ ι = π` on a dense open `W' ⊆ O`, then `π ∘ ι⁻¹ = πY` on a dense open of `O'`. -/
private theorem exists_dense_opens_eq_of_iso {X Y U : Scheme.{u}} {O : X.Opens} {O' : Y.Opens}
    (hO' : Dense (O' : Set Y)) (ι : O.toScheme ≅ O'.toScheme) {π : X ⟶ U} {πY : Y ⟶ U}
    {W' : X.Opens} (hW' : Dense (W' : Set X)) (hW'O : W' ≤ O)
    (h : X.homOfLE hW'O ≫ ι.hom ≫ O'.ι ≫ πY = W'.ι ≫ π) :
    ∃ T : Y.Opens, Dense (T : Set Y) ∧ ∃ hT : T ≤ O',
      Y.homOfLE hT ≫ ι.inv ≫ O.ι ≫ π = T.ι ≫ πY := by
  let f : W'.toScheme ⟶ Y := X.homOfLE hW'O ≫ ι.hom ≫ O'.ι
  haveI : IsOpenImmersion f := inferInstance
  have hT : f.opensRange ≤ O' := by
    rintro y ⟨p, rfl⟩
    exact (ι.hom (X.homOfLE hW'O p)).2
  refine ⟨f.opensRange, ?_, hT, ?_⟩
  · have hd1 : DenseRange (X.homOfLE hW'O) := by
      rw [DenseRange, dense_iff_inter_open]
      intro A hA ⟨a, ha⟩
      obtain ⟨p, ⟨a', ha', rfl⟩, hpW⟩ :=
        hW'.inter_open_nonempty _ (O.ι.isOpenEmbedding.isOpenMap _ hA) ⟨_, a, ha, rfl⟩
      exact ⟨a', ha', ⟨⟨O.ι a', hpW⟩, Subtype.ext (Scheme.homOfLE_apply hW'O _)⟩⟩
    have hd2 : DenseRange ι.hom := (Scheme.Hom.surjective ι.hom).denseRange
    have hd3 : DenseRange O'.ι := by
      rw [DenseRange, Scheme.Opens.range_ι]
      exact hO'
    have := hd3.comp (hd2.comp hd1 ι.hom.continuous) O'.ι.continuous
    rw [DenseRange] at this
    rw [Scheme.Hom.coe_opensRange]
    exact this
  · have he : (Scheme.Hom.isoOpensRange f).hom ≫ f.opensRange.ι = f := by
      rw [← Scheme.Hom.isoOpensRange_inv_comp, Iso.hom_inv_id_assoc]
    rw [← cancel_epi (Scheme.Hom.isoOpensRange f).hom]
    have h1 : (Scheme.Hom.isoOpensRange f).hom ≫ Y.homOfLE hT = X.homOfLE hW'O ≫ ι.hom := by
      rw [← cancel_mono O'.ι, Category.assoc, Scheme.homOfLE_ι, he]
      simp only [f, Category.assoc]
    calc (Scheme.Hom.isoOpensRange f).hom ≫ Y.homOfLE hT ≫ ι.inv ≫ O.ι ≫ π
        = ((Scheme.Hom.isoOpensRange f).hom ≫ Y.homOfLE hT) ≫ ι.inv ≫ O.ι ≫ π := by
          rw [Category.assoc]
      _ = X.homOfLE hW'O ≫ O.ι ≫ π := by
          rw [h1]
          simp
      _ = W'.ι ≫ π := by rw [← Category.assoc, Scheme.homOfLE_ι]
      _ = X.homOfLE hW'O ≫ ι.hom ≫ O'.ι ≫ πY := h.symm
      _ = f ≫ πY := by simp only [f, Category.assoc]
      _ = (Scheme.Hom.isoOpensRange f).hom ≫ f.opensRange.ι ≫ πY := by
          rw [← Category.assoc, he]

/-- The inverse of the partial isomorphism `partialIsoOfIso` is a map over `U` if `φ` is. -/
private theorem isOver_symm_partialIsoOfIso {X Y U : Scheme.{u}} {V : Closeds X}
    {V' : Closeds Y} (hV : 2 ≤ Mori.closedsCodimension V) (hV' : 2 ≤ Mori.closedsCodimension V')
    (ι : Scheme.Opens.toScheme (X := X) V.compl ≅ Scheme.Opens.toScheme (X := Y) V'.compl)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : Flips.RationalMap.IsOver π πY φ)
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : V.compl ≤ g.domain,
        X.homOfLE hO ≫ g.hom = ι.hom ≫ Scheme.Opens.ι (X := Y) V'.compl) :
    Flips.RationalMap.IsOver πY π (partialIsoOfIso hV hV' ι).symm.toRationalMap := by
  obtain ⟨g, hg, hO, hgO⟩ := hι
  have h1 : (g.compHom πY).toRationalMap = π.toPartialMap.toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hφ
  obtain ⟨W, hW, hWl, hWr, hWe⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp h1
  have hWl' : W ≤ g.domain := hWl
  have hW1 : X.homOfLE hWl' ≫ g.hom ≫ πY = W.ι ≫ π := by
    rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom,
      Scheme.PartialMap.compHom_hom, Scheme.Hom.toPartialMap_hom] at hWe
    have e2 : X.homOfLE (le_top : W ≤ ⊤) ≫ X.topIso.hom = W.ι := by
      rw [Scheme.topIso_hom, Scheme.homOfLE_ι]
    exact hWe.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) e2))
  let W' : X.Opens := W ⊓ V.compl
  have hW'd : Dense (W' : Set X) :=
    hW.inter_of_isOpen_left (dense_compl_of_two_le_closedsCodimension V hV) W.isOpen
  have hW'O : W' ≤ V.compl := inf_le_right
  have hW'W : W' ≤ W := inf_le_left
  have h : X.homOfLE hW'O ≫ ι.hom ≫ (Scheme.Opens.ι (X := Y) V'.compl) ≫ πY = W'.ι ≫ π := by
    rw [← Category.assoc ι.hom, ← hgO, ← Category.assoc, ← Category.assoc,
      Scheme.homOfLE_homOfLE]
    have : X.homOfLE (hW'O.trans hO) = X.homOfLE hW'W ≫ X.homOfLE hWl' := by
      rw [Scheme.homOfLE_homOfLE]
    rw [this, Category.assoc, Category.assoc, hW1, ← Category.assoc, Scheme.homOfLE_ι]
  obtain ⟨T, hTd, hT, hTe⟩ := exists_dense_opens_eq_of_iso
    (dense_compl_of_two_le_closedsCodimension V' hV') ι hW'd hW'O h
  change ((partialIsoOfIso hV hV' ι).symm.toPartialMap.toRationalMap).compHom π =
    πY.toPartialMap.toRationalMap
  rw [← Scheme.RationalMap.compHom_toRationalMap]
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨T, hTd, hT, le_top, ?_⟩
  change Y.homOfLE hT ≫ ((ι.symm.hom ≫ Scheme.Opens.ι (X := X) V.compl) ≫ π) =
    Y.homOfLE (le_top : T ≤ ⊤) ≫ (Y.topIso.hom ≫ πY)
  simp only [Category.assoc, Iso.symm_hom]
  rw [hTe, Scheme.topIso_hom, ← Category.assoc, Scheme.homOfLE_ι]

/-- Let `π : X ⟶ U` and `πY : Y ⟶ U` be projective morphisms and `φ : X ⤏ Y` a map over `U`.
If `φ` is defined on `X ∖ V` and restricts to an isomorphism `ι : X ∖ V ≅ Y ∖ V'`, for closed
subsets `V ⊆ X`, `V' ⊆ Y` of codimension at least two, then `φ` is a small birational map
over `U`. -/
@[mmp "lem_bcv_scaling_iso_codim_one_small"]
public theorem isSmallBirationalMapOver_of_iso_compl [X.IsSeparated] [Y.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : IsGrothendieckProjective π)
    (hπY : IsGrothendieckProjective πY) {φ : X.RationalMap Y}
    (hφ : Flips.RationalMap.IsOver π πY φ) {V : Closeds X} {V' : Closeds Y}
    (hV : 2 ≤ Mori.closedsCodimension V) (hV' : 2 ≤ Mori.closedsCodimension V')
    (ι : Scheme.Opens.toScheme (X := X) V.compl ≅ Scheme.Opens.toScheme (X := Y) V'.compl)
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : V.compl ≤ g.domain,
        X.homOfLE hO ≫ g.hom = ι.hom ≫ Scheme.Opens.ι (X := Y) V'.compl) :
    IsSmallBirationalMapOver π πY φ := by
  have he := toRationalMap_partialIsoOfIso hV hV' ι hι
  have hover := isOver_symm_partialIsoOfIso hV hV' ι hφ hι
  obtain ⟨g, hg, hO, hgO⟩ := hι
  set e := partialIsoOfIso hV hV' ι with he_def
  have hgO' : Y.homOfLE (le_refl V'.compl) ≫ e.symm.toPartialMap.hom =
      ι.symm.hom ≫ Scheme.Opens.ι (X := X) V.compl := by
    change Y.homOfLE (le_refl V'.compl) ≫ (ι.symm.hom ≫ Scheme.Opens.ι (X := X) V.compl) = _
    rw [homOfLE_refl', Category.id_comp]
  refine ⟨⟨hπ, hπY, ⟨e, he⟩, hφ, isMorphismInCodimOne_of_le hV g hg hO, fun F hF => ?_⟩,
    e.symm.toRationalMap, ⟨e, he, rfl⟩, ⟨hπY, hπ, ⟨e.symm, rfl⟩, hover,
      isMorphismInCodimOne_of_le hV' e.symm.toPartialMap rfl (le_refl _), fun F hF => ?_⟩⟩
  · obtain ⟨P, hP⟩ := exists_transformPrimeDivisor_eq_some hV' ι g hg hO hgO F
    exact hF P hP
  · obtain ⟨P, hP⟩ := exists_transformPrimeDivisor_eq_some hV ι.symm e.symm.toPartialMap rfl
      (le_refl _) hgO' F
    exact hF P hP

end MMP.BCHM.RationalMap

end
