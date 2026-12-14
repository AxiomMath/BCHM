module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Morphisms.Birational.TransformBasics

/-!
# Push-forward along an isomorphism in codimension one is invertible

Let `φ : X ⤏ Y` be a rational map of separated reduced schemes with inverse `ψ = φ⁻¹`, and let
`O ⊆ X` and `O' ⊆ Y` be opens such that `X ∖ O` has codimension at least two, `φ` is defined on
`O`, and `φ` restricts to an isomorphism `ι : O ≅ O'`. Then `ψ_*(φ_* D) = D` for every divisor
`D` on `X`, with coefficients in any additive monoid.

A prime divisor `P` of `X` is not contained in `X ∖ O`, so its generic point `η_P` lies in `O`;
the transform `φ_* P` is the closure `F` of `ι(η_P)`, a prime divisor of `Y` because `ι` is a
homeomorphism onto the open `O'`. The inverse `ψ` restricts to `ι⁻¹` on `O'`, so `ψ_* F` is the
closure of `ι⁻¹(ι(η_P)) = η_P`, which is `P`.

## Main results

* `RationalMap.IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso`: `ψ_*(φ_* D) = D`.

## Implementation notes

That `φ` is defined on `O` and restricts there to `ι` is the existence of a representative of `φ`
whose domain contains `O` and whose restriction to `O` is `ι` followed by the inclusion of `O'`.
The inverse `φ⁻¹` is any rational map `ψ` with `RationalMap.IsInverse φ ψ`; the inverse of a
birational map is unique.

[BCHM] states the equality `ψ_*(φ_* D) = D` for a birational map of normal varieties, with
`ℝ`-coefficients, and asks that both `X ∖ O` and `Y ∖ O'` have codimension at least two. The
equality holds as soon as `X` and `Y` are reduced and separated and `X ∖ O` has codimension at
least two: the generic point of `φ_* P` is `ι(η_P)`, which lies in `O'` whatever the codimension of
`Y ∖ O'`. Separatedness cannot be dropped: on the plane with a doubled line, the automorphism
swapping the two copies of the line represents the identity rational map, whose transform of either
copy is then not a prime divisor.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori.RationalMap

/-- Every nonempty open subset of a scheme contains a point of coheight zero (the generic point
of an irreducible component). -/
private lemma exists_coheight_eq_zero_mem {X : Scheme.{u}} {V : Set X} (hV : IsOpen V)
    (hne : V.Nonempty) : ∃ z ∈ V, Order.coheight z = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  have hηx : η ⤳ x :=
    specializes_iff_mem_closure.mpr (by rw [hη.def]; exact mem_irreducibleComponent)
  refine ⟨η, hηx.mem_open hV hx, Order.coheight_eq_zero.mpr fun b hb => ?_⟩
  have hb' : b ⤳ η := Scheme.le_iff_specializes.mp hb
  have hmax := irreducibleComponent_mem_irreducibleComponents x
  have hsub : irreducibleComponent x ⊆ closure {b} := by
    rw [← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hb'))
      isClosed_closure
  have hirr : IsIrreducible (closure ({b} : Set X)) := isIrreducible_singleton.closure
  have h1 : closure ({b} : Set X) ⊆ irreducibleComponent x := hmax.2 hirr hsub
  refine Scheme.le_iff_specializes.mpr ?_
  rw [specializes_iff_mem_closure, hη.def]
  exact h1 (subset_closure rfl)

/-- The codimension of the closure of a point is its coheight. -/
private lemma codimension_closureSingleton_eq {X : Scheme.{u}} (z : X) :
    codimension (IrreducibleCloseds.closureSingleton z) = Order.coheight z := by
  rw [codimension_eq_coheight, show IrreducibleCloseds.closureSingleton z =
    (irreducibleSetEquivPoints (α := X)).symm z from rfl, Order.coheight_orderIso]

/-- An open subset of a scheme whose complement has codimension at least one is dense. -/
private lemma dense_of_one_le_closedsCodimension {X : Scheme.{u}} {O : X.Opens}
    (hO : 1 ≤ closedsCodimension O.compl) : Dense (O : Set X) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨z, hzV, hz⟩ := exists_coheight_eq_zero_mem hV hne
  have hzc : z ∈ (O.compl : Set X) := by
    show z ∈ (O : Set X)ᶜ
    intro hzO
    have : z ∈ V ∩ (O : Set X) := ⟨hzV, hzO⟩
    rw [hempty] at this
    exact this
  have := le_closedsCodimension_iff.mp hO (IrreducibleCloseds.closureSingleton z)
    (by
      show closure {z} ⊆ _
      exact closure_minimal (Set.singleton_subset_iff.mpr hzc) O.compl.isClosed)
  rw [codimension_closureSingleton_eq, hz] at this
  exact absurd this (by norm_num)

/-- The generic point of a prime divisor lies in an open whose complement has codimension at least
two. -/
private lemma genericPoint_mem_of_two_le_closedsCodimension {X : Scheme.{u}} {O : X.Opens}
    (hO : 2 ≤ closedsCodimension O.compl) (P : PrimeDivisor X) : P.genericPoint ∈ O := by
  by_contra h
  have := le_closedsCodimension_iff.mp hO (IrreducibleCloseds.closureSingleton P.genericPoint)
    (closure_minimal (Set.singleton_subset_iff.mpr h) O.compl.isClosed)
  rw [P.codimension_closure_genericPoint] at this
  exact absurd this (by norm_num)

/-- If a representative `g` of `φ` is defined on `O` and restricts there to an isomorphism onto
`O'`, then the transform of a prime divisor `P` whose generic point lies in `O` is the prime
divisor with generic point the image of `η_P`. -/
private theorem exists_transformPrimeDivisor_eq_some {X Y : Scheme.{u}} [IsReduced X]
    [Y.IsSeparated] {φ : RationalMap X Y} {O : X.Opens} {O' : Y.Opens}
    (ι : O.toScheme ≅ O'.toScheme) {g : X.PartialMap Y} (hg : g.toRationalMap = φ)
    (hOg : O ≤ g.domain) (hι : X.homOfLE hOg ≫ g.hom = ι.hom ≫ O'.ι) (P : PrimeDivisor X)
    (hP : P.genericPoint ∈ O) :
    ∃ F : PrimeDivisor Y, φ.transformPrimeDivisor P = some F ∧
      F.genericPoint = O'.ι (ι.hom ⟨P.genericPoint, hP⟩) := by
  let p : O.toScheme := ⟨P.genericPoint, hP⟩
  have hηg : P.genericPoint ∈ g.domain := hOg hP
  have hgη : g.hom ⟨P.genericPoint, hηg⟩ = O'.ι (ι.hom p) := by
    have h1 : (X.homOfLE hOg) p = ⟨P.genericPoint, hηg⟩ :=
      Subtype.ext (Scheme.homOfLE_apply _ _)
    rw [← h1, ← Scheme.Hom.comp_apply, hι, Scheme.Hom.comp_apply]
  have hco : Order.coheight (O'.ι (ι.hom p)) = 1 := by
    rw [Topology.IsOpenEmbedding.coheight_eq _ O'.ι.isOpenEmbedding,
      Topology.IsOpenEmbedding.coheight_eq _ ι.hom.isOpenEmbedding,
      ← Topology.IsOpenEmbedding.coheight_eq _ O.ι.isOpenEmbedding]
    exact P.coheight_genericPoint
  let F : PrimeDivisor Y := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco
  have hFg : F.genericPoint = O'.ι (ι.hom p) :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco
  refine ⟨F, ?_, hFg⟩
  rw [transformPrimeDivisor_eq_some_iff]
  refine ⟨definedAt_iff.mpr ⟨g, hηg, hg⟩, ?_⟩
  have hZeq : (P.idealSheaf.support : Set X) = closure {P.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure P
  have hZ : closure ((P.idealSheaf.support : Set X) ∩ g.domain) = P.idealSheaf.support := by
    refine le_antisymm (closure_minimal Set.inter_subset_left P.idealSheaf.support.isClosed) ?_
    rw [hZeq]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨subset_closure rfl, hηg⟩)
  have htr := MMP.Positivity.closure_image_eq_transform g hg P.idealSheaf.support hZ
  have hS : closure (g.hom '' (g.domain.ι ⁻¹' (P.idealSheaf.support : Set X))) =
      closure {O'.ι (ι.hom p)} := by
    refine le_antisymm (closure_minimal ?_ isClosed_closure)
      (closure_minimal ?_ isClosed_closure)
    · rintro _ ⟨q, hq, rfl⟩
      rw [Set.mem_preimage, hZeq] at hq
      have hspec : P.genericPoint ⤳ g.domain.ι q := specializes_iff_mem_closure.mpr hq
      have hspec' : (⟨P.genericPoint, hηg⟩ : g.domain.toScheme) ⤳ q :=
        g.domain.ι.isOpenEmbedding.isInducing.specializes_iff.mp
          (by rwa [Scheme.Opens.ι_apply])
      have := hspec'.map g.hom.continuous
      rw [hgη] at this
      exact specializes_iff_mem_closure.mp this
    · rintro _ rfl
      have hηZ : P.genericPoint ∈ (P.idealSheaf.support : Set X) := by
        rw [hZeq]
        exact subset_closure rfl
      exact subset_closure ⟨⟨P.genericPoint, hηg⟩, hηZ, hgη⟩
  have hFred : F.idealSheaf = Scheme.IdealSheafData.vanishingIdeal F.idealSheaf.support := by
    have := F.integral
    exact Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl
  rw [transformIdeal, ← htr, hFred]
  congr 1
  refine Closeds.ext ?_
  rw [Closeds.coe_closure, hS]
  exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure F).trans
    (congrArg (fun y : Y => closure ({y} : Set Y)) hFg)

/-- If a representative `g` of a rational map restricts to an isomorphism `ι : O ≅ O'` on a dense
open `O`, then `O'` is dense, as soon as the rational map is also represented by a partial
isomorphism `e`. -/
public theorem dense_target_of_restrict_eq_iso {X Y : Scheme.{u}} [IsReduced X] [IsReduced Y]
    [X.IsSeparated] [Y.IsSeparated] {O : X.Opens} {O' : Y.Opens} (hOd : Dense (O : Set X))
    (ι : O.toScheme ≅ O'.toScheme) {g : X.PartialMap Y} (hOg : O ≤ g.domain)
    (hιg : X.homOfLE hOg ≫ g.hom = ι.hom ≫ O'.ι) (e : X.PartialIso Y)
    (he : e.toRationalMap = g.toRationalMap) : Dense (O' : Set Y) := by
  have hW : Dense ((e.source ⊓ O : X.Opens) : Set X) :=
    e.dense_source.inter_of_isOpen_left hOd e.source.isOpen
  have hle : e.source ⊓ O ≤ e.source := inf_le_left
  have : IsDominant (X.homOfLE hle) := Opens.isDominant_homOfLE hW hle
  have : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have hd : Dense (Set.range (X.homOfLE hle ≫ e.iso.hom ≫ e.target.ι)) :=
    (X.homOfLE hle ≫ e.iso.hom ≫ e.target.ι).denseRange
  refine hd.mono ?_
  rintro _ ⟨q, rfl⟩
  have hqe : q.1 ∈ e.source := q.2.1
  have hqO : q.1 ∈ O := q.2.2
  have hqg : q.1 ∈ g.domain := hOg hqO
  have h1 := MMP.Positivity.PartialMap.hom_apply_eq_of_toRationalMap_eq
    (g := e.toPartialMap) (g' := g) he hqe hqg
  let pO : O.toScheme := ⟨q.1, hqO⟩
  have h2 : g.hom ⟨q.1, hqg⟩ = O'.ι (ι.hom pO) := by
    have h3 : (X.homOfLE hOg) pO = ⟨q.1, hqg⟩ :=
      Subtype.ext (Scheme.homOfLE_apply _ _)
    rw [← h3, ← Scheme.Hom.comp_apply, hιg, Scheme.Hom.comp_apply]
  have h4 : (X.homOfLE hle ≫ e.iso.hom ≫ e.target.ι) q = e.toPartialMap.hom ⟨q.1, hqe⟩ := by
    have h5 : (X.homOfLE hle) q = ⟨q.1, hqe⟩ := Subtype.ext (Scheme.homOfLE_apply _ _)
    rw [Scheme.Hom.comp_apply, h5]
    rfl
  rw [h4, h1, h2]
  exact (ι.hom pO).2

/-- Under the hypotheses of `IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso`, the
transform of a prime divisor `P` is a prime divisor `F` whose transform under the inverse is
`P`. -/
public theorem exists_transformPrimeDivisor_eq_some_and_symm {X Y : Scheme.{u}} [IsReduced X]
    [IsReduced Y] [X.IsSeparated] [Y.IsSeparated] {φ : RationalMap X Y} {ψ : RationalMap Y X}
    {O : X.Opens} {O' : Y.Opens} (hO : 2 ≤ closedsCodimension O.compl)
    (ι : O.toScheme ≅ O'.toScheme) {g : X.PartialMap Y} (hg : g.toRationalMap = φ)
    (hOg : O ≤ g.domain) (hιg : X.homOfLE hOg ≫ g.hom = ι.hom ≫ O'.ι) (hOd : Dense (O : Set X))
    (hO'd : Dense (O' : Set Y))
    (hψ : (⟨O, hOd, O', hO'd, ι⟩ : X.PartialIso Y).symm.toRationalMap = ψ) (P : PrimeDivisor X) :
    ∃ F : PrimeDivisor Y, φ.transformPrimeDivisor P = some F ∧
      ψ.transformPrimeDivisor F = some P := by
  let e' : X.PartialIso Y := ⟨O, hOd, O', hO'd, ι⟩
  have hP := genericPoint_mem_of_two_le_closedsCodimension hO P
  obtain ⟨F, hF, hFg⟩ := exists_transformPrimeDivisor_eq_some ι hg hOg hιg P hP
  refine ⟨F, hF, ?_⟩
  let p : O.toScheme := ⟨P.genericPoint, hP⟩
  have hFO' : F.genericPoint ∈ O' := by
    rw [hFg]
    exact (ι.hom p).2
  obtain ⟨P', hP', hP'g⟩ := exists_transformPrimeDivisor_eq_some (φ := ψ) (X := Y) (Y := X)
    ι.symm (g := e'.symm.toPartialMap) hψ (le_refl O')
    (by
      change Y.homOfLE (le_refl O') ≫ (ι.symm.hom ≫ O.ι) = ι.symm.hom ≫ O.ι
      have : Y.homOfLE (le_refl O') = 𝟙 _ := by
        rw [← cancel_mono O'.ι]
        simp
      rw [this, Category.id_comp])
    F hFO'
  have : P' = P := by
    refine AlgebraicGeometry.PrimeDivisor.genericPoint_injective ?_
    have hpt : (⟨F.genericPoint, hFO'⟩ : O'.toScheme) = ι.hom p := Subtype.ext hFg
    change P'.genericPoint = P.genericPoint
    have hrt : ι.inv (ι.hom p) = p := by
      rw [← Scheme.Hom.comp_apply, ι.hom_inv_id]
      rfl
    rw [hP'g, hpt, Iso.symm_hom, hrt]
    exact Scheme.Opens.ι_apply O p
  rwa [this] at hP'

/-- **Push-forward along an isomorphism in codimension one is invertible.** Let `φ : X ⤏ Y` be a
rational map of reduced separated schemes and `ψ` an inverse of `φ`. Suppose a representative
of `φ` is defined on an open `O ⊆ X` whose complement has codimension at least two, and
restricts there to an isomorphism `ι : O ≅ O'` onto an open `O' ⊆ Y`. Then `ψ_*(φ_* D) = D` for
every divisor `D` on `X`. -/
@[mmp "lem_bcv_scaling_iso_codim_one_pushforward"]
public theorem IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso
    {X Y : Scheme.{u}} [IsReduced X] [IsReduced Y] [X.IsSeparated] [Y.IsSeparated]
    {φ : RationalMap X Y} {ψ : RationalMap Y X} (hψ : IsInverse φ ψ)
    {O : X.Opens} {O' : Y.Opens} (hO : 2 ≤ closedsCodimension O.compl)
    (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    ψ.transformDivisor (φ.transformDivisor D) = D := by
  obtain ⟨g, hg, hOg, hιg⟩ := hι
  obtain ⟨e, he, hψe⟩ := hψ
  have hOd : Dense (O : Set X) :=
    dense_of_one_le_closedsCodimension (le_trans (by norm_num) hO)
  have hO'd : Dense (O' : Set Y) :=
    dense_target_of_restrict_eq_iso hOd ι hOg hιg e (he.trans hg.symm)
  let e' : X.PartialIso Y := ⟨O, hOd, O', hO'd, ι⟩
  have he' : e'.toRationalMap = φ := by
    rw [← hg, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨O, hOd, le_rfl, hOg, ?_⟩
    have h0 : X.homOfLE (le_refl O) = 𝟙 _ := by
      rw [← cancel_mono O.ι]
      simp
    change X.homOfLE (le_refl O) ≫ ι.hom ≫ O'.ι = X.homOfLE hOg ≫ g.hom
    rw [hιg, h0, Category.id_comp]
  have hψ' : e'.symm.toRationalMap = ψ := by
    rw [← hψe]
    exact MMP.Positivity.PartialIso.symm_toRationalMap_eq (he'.trans he.symm)
  have key := exists_transformPrimeDivisor_eq_some_and_symm hO ι hg hOg hιg hOd hO'd hψ'
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single P r =>
    obtain ⟨F, h1, h2⟩ := key P
    rw [transformDivisor_single_of_eq_some h1, transformDivisor_single_of_eq_some h2]

end MMP.Mori.RationalMap
