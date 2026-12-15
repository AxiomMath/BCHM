module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.InducedQDivisor
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.KltTrivialQDivisor
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.CrepantInvariance
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.WitnessShrink
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationContraction
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationGenericallyFinite
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverShrink
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.WitnessShrink

/-!
# Push-forward of the discriminant along a birational model

Let `f : (X, B) → Y` be a klt-trivial fibration over a field `k` of characteristic zero, with the
form `Ω` and the data `(r, φ, D)`, and let `σ : W ⟶ Y` be a proper birational morphism from a
normal variety `W`. Let `f_W : (X_W, B'_W) → W`, with `ν_X : X_W ⟶ X`, be the fibration induced
by `σ`. The discriminants `B_W` of `f_W` and `B_Y` of `f` are `ℚ`-divisors, and `σ_* B_W = B_Y`.

Indeed, `σ` is an isomorphism over a neighbourhood `U` of the generic point of every prime divisor
`P_Y` of `Y`, whose strict transform `P_W` is the only prime divisor of `W` pushed forward onto
`P_Y`. Over `σ⁻¹(U) ≅ U` the induced fibration is `f` restricted over `U`, so the thresholds
`λ_{P_W}(f_W)` and `λ_{P_Y}(f)` agree; the `σ`-exceptional prime divisors push forward to `0`.

## Main results

* `IsKltTrivialFibration.transformDivisor_eq_of_isInducedFibration`: if `B_W` and `B_Y` are
  `ℚ`-divisors whose coefficients are those of the discriminants of `f_W` and of `f`, then
  `σ_* B_W = B_Y`.

## Implementation notes

* `discriminant` is a function on prime divisors. The `ℚ`-divisors `B_W` and `B_Y` are given
  together with the coefficientwise equalities identifying them with the two discriminants;
  that such divisors exist is
  `IsKltTrivialFibration.exists_qDivisor_discriminant_eq_of_isInducedFibration` and
  `IsKltTrivialFibration.exists_qDivisor_discriminant_eq`.
* The push-forward `σ_*` along the birational morphism `σ` is the birational transform
  `Mori.RationalMap.transformDivisor` of `σ` regarded as a rational map.
* As in `IsInducedFibration`, the structure morphism of `X_W` is `ν_X ≫ s_X`, its canonical
  divisor is `div_{X_W}(ν_X^* Ω)`, and the boundaries `B`, `B'_W` are `ℚ`-divisors, regarded as
  `ℝ`-divisors. That `σ` is a morphism of `k`-varieties is the equation `σ ≫ s_Y = s_W`.
* In [Ambro2004] and [FujinoMori2000] the base field is `ℂ`; here `k` is any field of
  characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- The function field of the source of a birational morphism is finite over that of the
target. -/
private theorem moduleFinite_of_isBirationalMorphism' {Y' Y : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Y'] (σ : Y' ⟶ Y) [IsDominant σ] (hσ : IsBirationalMorphism σ) :
    letI := functionFieldMapAlgebra σ
    Module.Finite Y.functionField Y'.functionField := by
  letI := functionFieldMapAlgebra σ
  have hs : Function.Surjective (Algebra.linearMap Y.functionField Y'.functionField) :=
    hσ.functionFieldMap_bijective.2
  exact Module.Finite.of_surjective (Algebra.linearMap Y.functionField Y'.functionField) hs

/-- A dominant proper morphism of integral schemes inducing a bijection of function fields is
birational. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective' {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] (g : Y ⟶ Z) [LocallyOfFiniteType g] [IsProper g]
    [IsDominant g] (hbij : Function.Bijective (functionFieldMap g)) :
    MMP.Mori.IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : IsIso (g.stalkMap (genericPoint Y)) := by
    haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := by
    refine isBirational_of_bijOn_of_isIso_stalkMap g ?_ fun x hx => ?_
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr (map_genericPoint_of_isDominant g)
    · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact inferInstance
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- A proper dominant morphism is surjective. -/
private theorem surjective_of_isProper_of_isDominant_aux' {A B : Scheme.{u}} (g : A ⟶ B)
    [IsProper g] [IsDominant g] : Function.Surjective g := by
  have hc : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
  have hd : DenseRange g := IsDominant.denseRange (f := g)
  intro y
  have : Set.range g = Set.univ := by
    rw [← hc.closure_eq]; exact hd.closure_eq
  have hy : y ∈ Set.range g := this ▸ Set.mem_univ y
  exact hy

/-- The restrictions of a morphism over nested opens commute with the inclusions. -/
private theorem homOfLE_comp_morphismRestrict' {A B : Scheme.{u}} (g : A ⟶ B) {W U : B.Opens}
    (h : W ≤ U) :
    A.homOfLE (g.preimage_mono h) ≫ g ∣_ U = g ∣_ W ≫ B.homOfLE h := by
  rw [← cancel_mono U.ι]
  simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι]
  rw [← Category.assoc, Scheme.homOfLE_ι, ← morphismRestrict_ι]

/-- If `σ` is an isomorphism over an open `U`, it is an isomorphism over every smaller open. -/
private theorem isIso_morphismRestrict_of_le {A B : Scheme.{u}} (σ : A ⟶ B) {U₂ U : B.Opens}
    (h : U₂ ≤ U) (hU : IsIso (σ ∣_ U)) : IsIso (σ ∣_ U₂) := by
  have hc := homOfLE_comp_morphismRestrict' σ h
  haveI : IsOpenImmersion (σ ∣_ U₂ ≫ B.homOfLE h) := by rw [← hc]; infer_instance
  haveI : IsOpenImmersion (σ ∣_ U₂) := IsOpenImmersion.of_comp _ (B.homOfLE h)
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := ((isIso_iff_isOpenImmersion_and_surjective _).mp hU).2.surj
    ((B.homOfLE h) y)
  have h1 : σ x.1 = y.1 := by
    have e1 := congrArg (fun F => F x) (morphismRestrict_ι σ U)
    have e3 := congrArg (fun F => F y) (Scheme.homOfLE_ι B h)
    simp only at e1 e3
    have : U.ι ((σ ∣_ U) x) = σ ((σ ⁻¹ᵁ U).ι x) := e1
    rw [hx] at this
    exact (e3.symm.trans this).symm
  have hx2 : x.1 ∈ σ ⁻¹ᵁ U₂ := by
    change σ x.1 ∈ U₂
    rw [h1]; exact y.2
  refine ⟨⟨x.1, hx2⟩, ?_⟩
  apply Subtype.ext
  have e2 := congrArg (fun F => F (⟨x.1, hx2⟩ : σ ⁻¹ᵁ U₂)) (morphismRestrict_ι σ U₂)
  have e2' : U₂.ι ((σ ∣_ U₂) ⟨x.1, hx2⟩) = σ ((σ ⁻¹ᵁ U₂).ι ⟨x.1, hx2⟩) := e2
  exact e2'.trans h1

/-- Every open of `A` inside the locus over which `σ` is an isomorphism is the preimage of an
open of `B` inside the base locus. -/
private theorem exists_opens_preimage_eq {A B : Scheme.{u}} (σ : A ⟶ B) {U : B.Opens}
    (hU : IsIso (σ ∣_ U)) (V : A.Opens) (hV : V ≤ σ ⁻¹ᵁ U) :
    ∃ U'' : B.Opens, U'' ≤ U ∧ σ ⁻¹ᵁ U'' = V := by
  have hinj : Function.Injective (σ ∣_ U) := (σ ∣_ U).isOpenEmbedding.injective
  have hset : σ '' (V : Set A) = U.ι '' ((σ ∣_ U) '' ((σ ⁻¹ᵁ U).ι ⁻¹' (V : Set A))) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ σ ⁻¹ᵁ U := hV hw
      refine ⟨(σ ∣_ U) ⟨w, hw'⟩, ⟨⟨w, hw'⟩, hw, rfl⟩, ?_⟩
      have e1 := congrArg (fun F => F (⟨w, hw'⟩ : σ ⁻¹ᵁ U)) (morphismRestrict_ι σ U)
      exact e1
    · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩
      refine ⟨w'.1, hw', ?_⟩
      have e1 := congrArg (fun F => F w') (morphismRestrict_ι σ U)
      exact e1.symm
  have hopen : IsOpen (σ '' (V : Set A)) := by
    rw [hset]
    exact U.ι.isOpenEmbedding.isOpenMap _ ((σ ∣_ U).isOpenEmbedding.isOpenMap _
      ((σ ⁻¹ᵁ U).ι.continuous.isOpen_preimage _ V.isOpen))
  refine ⟨⟨σ '' (V : Set A), hopen⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact hV hw
  · ext w
    constructor
    · intro hw
      obtain ⟨w₀, hw₀, hww⟩ := hw
      have hw0 : w₀ ∈ σ ⁻¹ᵁ U := hV hw₀
      have hw1 : w ∈ σ ⁻¹ᵁ U := by
        change σ w ∈ U
        rw [← hww]; exact hw0
      have : (⟨w, hw1⟩ : σ ⁻¹ᵁ U) = ⟨w₀, hw0⟩ := by
        apply hinj
        apply U.ι.isOpenEmbedding.injective
        have e1 := congrArg (fun F => F (⟨w, hw1⟩ : σ ⁻¹ᵁ U)) (morphismRestrict_ι σ U)
        have e2 := congrArg (fun F => F (⟨w₀, hw0⟩ : σ ⁻¹ᵁ U)) (morphismRestrict_ι σ U)
        have e1' : U.ι ((σ ∣_ U) ⟨w, hw1⟩) = σ w := e1
        have e2' : U.ι ((σ ∣_ U) ⟨w₀, hw0⟩) = σ w₀ := e2
        rw [e1', e2', hww]
      have := congrArg Subtype.val this
      simp only at this
      rw [this]; exact hw₀
    · intro hw
      exact ⟨w, hw, rfl⟩

private theorem pdm_inv_apply {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B] (e : A ⟶ B)
    [IsIso e] (E : Mori.PrimeDivisor B) :
    OpenWeilRestriction.primeDivisorMap e (OpenWeilRestriction.primeDivisorMap (inv e) E) = E := by
  refine PrimeDivisor.genericPoint_injective ?_
  rw [OpenWeilRestriction.genericPoint_primeDivisorMap,
    OpenWeilRestriction.genericPoint_primeDivisorMap]
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

/-- Cartier-ness of a divisor is transported along an isomorphism. -/
private theorem isCartier_iff_of_comap {A B : Scheme.{u}} [IsIntegral A] [IsLocallyNoetherian A]
    [IsNormal A] [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B] (e : A ⟶ B) [IsIso e]
    {C : Divisor B} {C' : Divisor A}
    (hC : ∀ E, C' E = C (OpenWeilRestriction.primeDivisorMap e E)) :
    C.IsCartier ↔ C'.IsCartier := by
  have hdomE : IsDominant e := inferInstance
  have hdomI : IsDominant (inv e) := inferInstance
  have h1 : C' = Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap e) C
      (OpenWeilRestriction.primeDivisorMap_injective e).injOn := by
    ext E; exact hC E
  have h2 : C = Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (inv e)) C'
      (OpenWeilRestriction.primeDivisorMap_injective (inv e)).injOn := by
    ext E
    change C E = C' (OpenWeilRestriction.primeDivisorMap (inv e) E)
    rw [hC, pdm_inv_apply]
  constructor
  · intro h; rw [h1]; exact isCartier_comapDomain e h
  · intro h; rw [h2]; exact isCartier_comapDomain (inv e) h

/-- Pull-backs of a Cartier divisor along `g ≫ e` for an isomorphism `e` are the pull-backs of the
transported divisor along `g`. -/
private theorem isPullback_comp_iso_iff {X'' A B : Scheme.{u}} [IsIntegral X'']
    [IsLocallyNoetherian X''] [IsNormal X''] [CompactSpace X''] [IsIntegral A]
    [IsLocallyNoetherian A] [IsNormal A] [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]
    (g : X'' ⟶ A) [IsDominant g] (e : A ⟶ B) [IsIso e]
    {C : Divisor B} {C' : Divisor A}
    (hC : ∀ E, C' E = C (OpenWeilRestriction.primeDivisorMap e E)) (hCc : C.IsCartier)
    (hB : ∀ Z : irreducibleComponents X'', (g ≫ e) (componentGenericPoint X'' Z) ∉ C.supp)
    (hA : ∀ Z : irreducibleComponents X'', g (componentGenericPoint X'' Z) ∉ C'.supp)
    (P'' : Divisor X'') :
    C.IsPullback (g ≫ e) hB P'' ↔ C'.IsPullback g hA P'' := by
  have hdomE : IsDominant e := inferInstance
  have h1 : C' = Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap e) C
      (OpenWeilRestriction.primeDivisorMap_injective e).injOn := by
    ext E; exact hC E
  have hE : C.IsPullback e (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp e C) C' := by
    rw [h1]; exact isPullback_comapDomain' e hCc
  have hC'c := (isCartier_iff_of_comap e hC).mp hCc
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant g hC'c
    have hcomp := Divisor.IsPullback.comp hCc hE hQ hB
    obtain rfl := Divisor.IsPullback.eq hCc h hcomp
    exact hQ
  · intro h
    exact Divisor.IsPullback.comp hCc hE h hB

/-- The restriction of the prime divisor `P_W` to `σ⁻¹(U)` is the transport of the restriction of
`P_Y` to `U` along the isomorphism `σ ∣_ U`. -/
private theorem restrictOpen_single_comap {W Y : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (σ : W ⟶ Y) (U₂ : Y.Opens) [IsIso (σ ∣_ U₂)] (PW : Mori.PrimeDivisor W)
    (PY : Mori.PrimeDivisor Y) (hη : σ PW.genericPoint = PY.genericPoint)
    (hηU : PY.genericPoint ∈ U₂) (E' : Mori.PrimeDivisor (σ ⁻¹ᵁ U₂)) :
    (DivisorWithCoeffs.restrictOpen (σ ⁻¹ᵁ U₂) (Finsupp.single PW 1 : Divisor W)) E' =
      (DivisorWithCoeffs.restrictOpen U₂ (Finsupp.single PY 1 : Divisor Y))
        (OpenWeilRestriction.primeDivisorMap (σ ∣_ U₂) E') := by
  classical
  haveI : Nonempty U₂ := ⟨⟨PY.genericPoint, hηU⟩⟩
  haveI : Nonempty (σ ⁻¹ᵁ U₂) :=
    ⟨⟨PW.genericPoint, by change σ PW.genericPoint ∈ U₂; rw [hη]; exact hηU⟩⟩
  change (Finsupp.single PW 1 : Divisor W) (OpenWeilRestriction.primeDivisorMap (σ ⁻¹ᵁ U₂).ι E') =
    (Finsupp.single PY 1 : Divisor Y) (OpenWeilRestriction.primeDivisorMap U₂.ι
      (OpenWeilRestriction.primeDivisorMap (σ ∣_ U₂) E'))
  rw [Finsupp.single_apply, Finsupp.single_apply]
  have hgp : ∀ x : σ ⁻¹ᵁ U₂, U₂.ι ((σ ∣_ U₂) x) = σ ((σ ⁻¹ᵁ U₂).ι x) := fun x => by
    have e1 := congrArg (fun F => F x) (morphismRestrict_ι σ U₂)
    exact e1
  have hη' : σ (AlgebraicGeometry.PrimeDivisor.genericPoint PW) =
      AlgebraicGeometry.PrimeDivisor.genericPoint PY := hη
  have hiff : PW = OpenWeilRestriction.primeDivisorMap (σ ⁻¹ᵁ U₂).ι E' ↔
      PY = OpenWeilRestriction.primeDivisorMap U₂.ι
        (OpenWeilRestriction.primeDivisorMap (σ ∣_ U₂) E') := by
    constructor
    · intro h
      have h1 : AlgebraicGeometry.PrimeDivisor.genericPoint PW =
          (σ ⁻¹ᵁ U₂).ι (AlgebraicGeometry.PrimeDivisor.genericPoint E') := by
        rw [h, OpenWeilRestriction.genericPoint_primeDivisorMap]
      apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap,
        OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact (hη'.symm.trans (congrArg σ h1)).trans (hgp _).symm
    · intro h
      have h0 : AlgebraicGeometry.PrimeDivisor.genericPoint PY =
          U₂.ι ((σ ∣_ U₂) (AlgebraicGeometry.PrimeDivisor.genericPoint E')) := by
        rw [h, OpenWeilRestriction.genericPoint_primeDivisorMap,
          OpenWeilRestriction.genericPoint_primeDivisorMap]
      apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
      have hmem : AlgebraicGeometry.PrimeDivisor.genericPoint PW ∈ σ ⁻¹ᵁ U₂ := by
        change σ PW.genericPoint ∈ U₂; rw [hη]; exact hηU
      have hz : (⟨AlgebraicGeometry.PrimeDivisor.genericPoint PW, hmem⟩ : σ ⁻¹ᵁ U₂) =
          AlgebraicGeometry.PrimeDivisor.genericPoint E' := by
        apply (σ ∣_ U₂).isOpenEmbedding.injective
        apply U₂.ι.isOpenEmbedding.injective
        exact ((hgp _).trans hη').trans h0
      exact (congrArg Subtype.val hz)
  by_cases hc : PW = OpenWeilRestriction.primeDivisorMap (σ ⁻¹ᵁ U₂).ι E'
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]

section Threshold

variable {k : Type u} [Field k]

private theorem isSubLcOver_comp_iff' {X' : Scheme.{u}} (s : X' ⟶ Spec (.of k)) [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType s]
    {W Y : Scheme.{u}} (g : X' ⟶ W) (σ : W ⟶ Y)
    (U₂ : Y.Opens) [Nonempty ((g ≫ σ) ⁻¹ᵁ U₂)] [Nonempty (g ⁻¹ᵁ (σ ⁻¹ᵁ U₂))] (n : ℕ)
    (K : Divisor X') (D : RDivisor ((g ≫ σ) ⁻¹ᵁ U₂)) :
    IsSubLcOver s (g ≫ σ) U₂ n K D ↔ IsSubLcOver s g (σ ⁻¹ᵁ U₂) n K D := Iff.rfl

/-- The witnesses of the threshold set of `g ≫ σ` over `U₂` and those of `g` over `σ⁻¹(U₂)`
correspond, when `σ` is an isomorphism over `U₂`. -/
private theorem threshold_witness_iff {X' : Scheme.{u}} (s : X' ⟶ Spec (.of k)) [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType s]
    {W Y : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (g : X' ⟶ W) [IsDominant g] (σ : W ⟶ Y) [IsDominant σ]
    (U₂ : Y.Opens) [IsIso (σ ∣_ U₂)] (n : ℕ) (K : Divisor X') (B : RDivisor X')
    (PW : Mori.PrimeDivisor W) (PY : Mori.PrimeDivisor Y)
    (hη : σ PW.genericPoint = PY.genericPoint) (hηU : PY.genericPoint ∈ U₂) (t : ℝ) :
    (∃ (_ : Nonempty ((g ≫ σ) ⁻¹ᵁ U₂))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U₂ (Finsupp.single PY 1 : Divisor Y)))
      (hB : ∀ Z : irreducibleComponents ((g ≫ σ) ⁻¹ᵁ U₂),
        ((g ≫ σ) ∣_ U₂) (componentGenericPoint ((g ≫ σ) ⁻¹ᵁ U₂) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U₂ (Finsupp.single PY 1 : Divisor Y)))
      (P' : Divisor ((g ≫ σ) ⁻¹ᵁ U₂)),
        Divisor.IsPullback ((g ≫ σ) ∣_ U₂)
          (DivisorWithCoeffs.restrictOpen U₂ (Finsupp.single PY 1 : Divisor Y)) hB P' ∧
          IsSubLcOver s (g ≫ σ) U₂ n K
            (B.restrictOpen ((g ≫ σ) ⁻¹ᵁ U₂) + t • Divisor.toRDivisor P')) ↔
    (∃ (_ : Nonempty (g ⁻¹ᵁ (σ ⁻¹ᵁ U₂)))
      (_ : Divisor.IsCartier
        (DivisorWithCoeffs.restrictOpen (σ ⁻¹ᵁ U₂) (Finsupp.single PW 1 : Divisor W)))
      (hB : ∀ Z : irreducibleComponents (g ⁻¹ᵁ (σ ⁻¹ᵁ U₂)),
        (g ∣_ (σ ⁻¹ᵁ U₂)) (componentGenericPoint (g ⁻¹ᵁ (σ ⁻¹ᵁ U₂)) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen (σ ⁻¹ᵁ U₂) (Finsupp.single PW 1 : Divisor W)))
      (P' : Divisor (g ⁻¹ᵁ (σ ⁻¹ᵁ U₂))),
        Divisor.IsPullback (g ∣_ (σ ⁻¹ᵁ U₂))
          (DivisorWithCoeffs.restrictOpen (σ ⁻¹ᵁ U₂) (Finsupp.single PW 1 : Divisor W)) hB P' ∧
          IsSubLcOver s g (σ ⁻¹ᵁ U₂) n K
            (B.restrictOpen (g ⁻¹ᵁ (σ ⁻¹ᵁ U₂)) + t • Divisor.toRDivisor P')) := by
  haveI : IsNoetherian X' := {}
  haveI : Nonempty U₂ := ⟨⟨PY.genericPoint, hηU⟩⟩
  haveI hnW : Nonempty (σ ⁻¹ᵁ U₂) :=
    ⟨⟨PW.genericPoint, by change σ PW.genericPoint ∈ U₂; rw [hη]; exact hηU⟩⟩
  have hC := restrictOpen_single_comap σ U₂ PW PY hη hηU
  haveI : CompactSpace (g ⁻¹ᵁ (σ ⁻¹ᵁ U₂)) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  constructor
  · rintro ⟨hne, hCc, hB, P', hpb, hsub⟩
    haveI hne' : Nonempty (g ⁻¹ᵁ (σ ⁻¹ᵁ U₂)) := hne
    haveI : IsDominant (g ∣_ (σ ⁻¹ᵁ U₂)) := isDominant_morphismRestrict g (σ ⁻¹ᵁ U₂)
    refine ⟨hne', (isCartier_iff_of_comap (σ ∣_ U₂) hC).mp hCc,
      fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z, P', ?_,
      (isSubLcOver_comp_iff' s g σ U₂ n K _).mp hsub⟩
    refine (isPullback_comp_iso_iff (g ∣_ (σ ⁻¹ᵁ U₂)) (σ ∣_ U₂) hC hCc
      (fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z)
      (fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z) P').mp ?_
    exact Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom (morphismRestrict_comp g σ U₂) hpb
  · rintro ⟨hne', hCc, hB, P', hpb, hsub⟩
    haveI hne : Nonempty ((g ≫ σ) ⁻¹ᵁ U₂) := hne'
    haveI : IsDominant (g ∣_ (σ ⁻¹ᵁ U₂)) := isDominant_morphismRestrict g (σ ⁻¹ᵁ U₂)
    haveI : IsDominant ((g ≫ σ) ∣_ U₂) := isDominant_morphismRestrict (g ≫ σ) U₂
    have hCY := (isCartier_iff_of_comap (σ ∣_ U₂) hC).mpr hCc
    refine ⟨hne, hCY, fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z, P', ?_,
      (isSubLcOver_comp_iff' s g σ U₂ n K _).mpr hsub⟩
    refine Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom (morphismRestrict_comp g σ U₂).symm
      (hB := fun Z => map_componentGenericPoint_notMem_supp_of_isDominant
        (g ∣_ (σ ⁻¹ᵁ U₂) ≫ σ ∣_ U₂) _ Z) ?_
    exact (isPullback_comp_iso_iff (g ∣_ (σ ⁻¹ᵁ U₂)) (σ ∣_ U₂) hC hCY
      (fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z)
      (fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z) P').mpr hpb

/-- A witness over an open `V ⊆ σ⁻¹(U)` of `W` produces a witness over an open of `Y`. -/
private theorem threshold_witness_back {X' : Scheme.{u}} (s : X' ⟶ Spec (.of k)) [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType s]
    {W Y : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (g : X' ⟶ W) [IsDominant g] (σ : W ⟶ Y) [IsDominant σ]
    (U : Y.Opens) (hU : IsIso (σ ∣_ U)) (n : ℕ) (K : Divisor X') (B : RDivisor X')
    (PW : Mori.PrimeDivisor W) (PY : Mori.PrimeDivisor Y)
    (hη : σ PW.genericPoint = PY.genericPoint) (V : W.Opens) (hVle : V ≤ σ ⁻¹ᵁ U)
    (hηV : PW.genericPoint ∈ V) (t : ℝ)
    (hw : ∃ (_ : Nonempty (g ⁻¹ᵁ V))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen V (Finsupp.single PW 1 : Divisor W)))
      (hB : ∀ Z : irreducibleComponents (g ⁻¹ᵁ V),
        (g ∣_ V) (componentGenericPoint (g ⁻¹ᵁ V) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen V (Finsupp.single PW 1 : Divisor W)))
      (P' : Divisor (g ⁻¹ᵁ V)),
        Divisor.IsPullback (g ∣_ V)
          (DivisorWithCoeffs.restrictOpen V (Finsupp.single PW 1 : Divisor W)) hB P' ∧
          IsSubLcOver s g V n K (B.restrictOpen (g ⁻¹ᵁ V) + t • Divisor.toRDivisor P')) :
    ∃ (U₂ : Y.Opens) (_ : PY.genericPoint ∈ U₂) (_ : Nonempty ((g ≫ σ) ⁻¹ᵁ U₂))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U₂ (Finsupp.single PY 1 : Divisor Y)))
      (hB : ∀ Z : irreducibleComponents ((g ≫ σ) ⁻¹ᵁ U₂),
        ((g ≫ σ) ∣_ U₂) (componentGenericPoint ((g ≫ σ) ⁻¹ᵁ U₂) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U₂ (Finsupp.single PY 1 : Divisor Y)))
      (P' : Divisor ((g ≫ σ) ⁻¹ᵁ U₂)),
        Divisor.IsPullback ((g ≫ σ) ∣_ U₂)
          (DivisorWithCoeffs.restrictOpen U₂ (Finsupp.single PY 1 : Divisor Y)) hB P' ∧
          IsSubLcOver s (g ≫ σ) U₂ n K
            (B.restrictOpen ((g ≫ σ) ⁻¹ᵁ U₂) + t • Divisor.toRDivisor P') := by
  obtain ⟨U₂, hle, rfl⟩ := exists_opens_preimage_eq σ hU V hVle
  haveI : IsIso (σ ∣_ U₂) := isIso_morphismRestrict_of_le σ hle hU
  have hηU : PY.genericPoint ∈ U₂ := by
    have : σ PW.genericPoint ∈ U₂ := hηV
    rwa [hη] at this
  exact ⟨U₂, hηU, (threshold_witness_iff s g σ U₂ n K B PW PY hη hηU t).mpr hw⟩

/-- **Threshold over a base isomorphism.** Let `g : X' ⟶ W` be dominant and `σ : W ⟶ Y` a dominant
morphism which is an isomorphism over an open `U ⊆ Y`, and `P_W`, `P_Y` prime divisors with
`σ(η_{P_W}) = η_{P_Y} ∈ U`. Then the threshold of `(X', B)` over `P_Y` for `g ≫ σ` is the threshold
over `P_W` for `g`. -/
private theorem lcThresholdOver_comp_eq_aux [PerfectField k]
    {X' : Scheme.{u}} {s : X' ⟶ Spec (.of k)} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType s]
    {W Y : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (g : X' ⟶ W) [IsDominant g] (σ : W ⟶ Y) [IsDominant σ]
    (U : Y.Opens) (hU : IsIso (σ ∣_ U)) (n : ℕ) (K : Divisor X') (B : RDivisor X')
    (PW : Mori.PrimeDivisor W) (PY : Mori.PrimeDivisor Y)
    (hη : σ PW.genericPoint = PY.genericPoint) (hηU : PY.genericPoint ∈ U) :
    lcThresholdOver s (g ≫ σ) n K B PY = lcThresholdOver s g n K B PW := by
  have hset : {t : ℝ | ∃ (U : Y.Opens) (_ : PY.genericPoint ∈ U)
      (_ : Nonempty ((g ≫ σ) ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single PY 1 : Divisor Y)))
      (hB : ∀ Z : irreducibleComponents ((g ≫ σ) ⁻¹ᵁ U),
        ((g ≫ σ) ∣_ U) (componentGenericPoint ((g ≫ σ) ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single PY 1 : Divisor Y)))
      (P' : Divisor ((g ≫ σ) ⁻¹ᵁ U)),
        Divisor.IsPullback ((g ≫ σ) ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single PY 1 : Divisor Y)) hB P' ∧
          IsSubLcOver s (g ≫ σ) U n K (B.restrictOpen ((g ≫ σ) ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} =
    {t : ℝ | ∃ (U : W.Opens) (_ : PW.genericPoint ∈ U) (_ : Nonempty (g ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single PW 1 : Divisor W)))
      (hB : ∀ Z : irreducibleComponents (g ⁻¹ᵁ U),
        (g ∣_ U) (componentGenericPoint (g ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single PW 1 : Divisor W)))
      (P' : Divisor (g ⁻¹ᵁ U)),
        Divisor.IsPullback (g ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single PW 1 : Divisor W)) hB P' ∧
          IsSubLcOver s g U n K (B.restrictOpen (g ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨U₁, hηU₁, hne, hC, hB, P', hpb, hsub⟩
      have hηm : PY.genericPoint ∈ U₁ ⊓ U := ⟨hηU₁, hηU⟩
      obtain ⟨hne2, hC2, hB2, P2, hpb2, hsub2⟩ := IsSubLcOver.exists_isPullback_of_le s
        (g ≫ σ) n K B PY t (U := U₁) (U' := U₁ ⊓ U) inf_le_left hηm hC hB P' hpb hsub
      haveI : IsIso (σ ∣_ (U₁ ⊓ U)) := isIso_morphismRestrict_of_le σ inf_le_right hU
      refine ⟨σ ⁻¹ᵁ (U₁ ⊓ U), ?_, ?_⟩
      · change σ PW.genericPoint ∈ U₁ ⊓ U
        rw [hη]; exact hηm
      · exact (threshold_witness_iff s g σ (U₁ ⊓ U) n K B PW PY hη hηm t).mp
          ⟨hne2, hC2, hB2, P2, hpb2, hsub2⟩
    · rintro ⟨U₁, hηU₁, hne, hC, hB, P', hpb, hsub⟩
      have hηW : PW.genericPoint ∈ σ ⁻¹ᵁ U := by
        change σ PW.genericPoint ∈ U
        rw [hη]; exact hηU
      have hηm : PW.genericPoint ∈ U₁ ⊓ σ ⁻¹ᵁ U := ⟨hηU₁, hηW⟩
      obtain ⟨hne2, hC2, hB2, P2, hpb2, hsub2⟩ := IsSubLcOver.exists_isPullback_of_le s
        g n K B PW t (U := U₁) (U' := U₁ ⊓ σ ⁻¹ᵁ U) inf_le_left hηm hC hB P' hpb hsub
      exact threshold_witness_back s g σ U hU n K B PW PY hη (U₁ ⊓ σ ⁻¹ᵁ U) inf_le_right hηm t
        ⟨hne2, hC2, hB2, P2, hpb2, hsub2⟩
  simp only [lcThresholdOver]
  rw [hset]

end Threshold

/-- **Push-forward of the discriminant along a birational model.** Let `f : (X, B) → Y` be a
klt-trivial fibration over a field of characteristic zero, with the form `Ω` and the data
`(r, φ, D)`, and `σ : W ⟶ Y` a proper birational morphism of `k`-varieties from a normal variety
`W`. Let `f_W : (X_W, B'_W) → W`, with `ν_X : X_W ⟶ X`, be the fibration induced by `σ`. If the
`ℚ`-divisors `B_W` on `W` and `B_Y` on `Y` are the discriminants of `f_W` (computed with
`K_{X_W} = div(ν_X^* Ω)`) and of `f`, then `σ_* B_W = B_Y`. -/
@[mmp "lem_cbf_discriminant_birational_pushforward"]
public theorem IsKltTrivialFibration.transformDivisor_eq_of_isInducedFibration {k : Type u}
    [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D)
    {W : Scheme.{u}} {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] (hW : IsNormalVariety k sW) {σ : W ⟶ Y} (hσs : σ ≫ sY = sW)
    [IsProper σ] (hσ : IsBirationalMorphism σ)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {f' : X' ⟶ W}
    {B' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor W}
    (hind : IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ D νX f'
      (QDivisor.toRDivisor B') φ' D')
    {BW : QDivisor W}
    (hBW : ∀ P : Mori.PrimeDivisor W,
      discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
        (QDivisor.toRDivisor B') P = (BW.coeff P : ℝ))
    {BY : QDivisor Y}
    (hBY : ∀ P : Mori.PrimeDivisor Y,
      discriminant sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P = (BY.coeff P : ℝ)) :
    RationalMap.transformDivisor σ.toRationalMap BW = BY := by
  classical
  haveI hσd : IsDominant σ := hσ.isDominant
  have hc : IsContraction k sY sX f := h.1
  have hX : IsNormalVariety k sX := h.2.1
  have hY : IsNormalVariety k sY := h.2.2.1
  have hΩnz : Ω ≠ 0 := h.2.2.2.1
  have hK : (divisorOfForm Ω).IsCanonicalDivisor sX n := h.2.2.2.2.1
  have hα := moduleFinite_of_isBirationalMorphism' σ hσ
  obtain ⟨hdomf', e', he'⟩ := hind.exists_ringEquiv_tensorProduct_functionField hc hα
  haveI := hdomf'
  obtain ⟨hpν, hsν, -⟩ := hind.isProper_surjective_finite_functionField hc hα
  haveI := hpν
  haveI : LocallyOfFiniteType νX := locallyOfFiniteType_of_comp νX sX
  obtain ⟨hZ, e, hν, hf', hRC, -⟩ := id hind
  have hcomm : νX ≫ f = f' ≫ σ := by
    rw [hν, hf']
    simp only [Category.assoc, pullback.condition]
  have hsX : f ≫ sY = sX := hc.comp_eq
  have hcontr : IsContraction k sW (νX ≫ sX) f' := by
    have h0 := hind.isContraction hc hW.1
    have h1 : f' ≫ sW = νX ≫ sX := by
      rw [← hσs, ← hsX, ← Category.assoc, ← hcomm, Category.assoc]
    rwa [h1] at h0
  haveI : IsProper f' := hcontr.isProper
  haveI : Surjective f' := ⟨surjective_of_isProper_of_isDominant_aux' f'⟩
  have hX'v : IsNormalVariety k (νX ≫ sX) := ⟨hcontr.isVariety_source, inferInstance⟩
  have hbijν : Function.Bijective (functionFieldMap νX) := by
    refine ⟨(functionFieldMap νX).injective, fun x => ?_⟩
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra σ
    obtain ⟨t, rfl⟩ := e'.surjective x
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a c =>
      obtain ⟨d, rfl⟩ := hσ.functionFieldMap_bijective.2 c
      refine ⟨a * functionFieldMap f d, ?_⟩
      rw [he', map_mul,
        MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply νX f d,
        MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply f' σ d,
        MMP.Positivity.DivisorOver.functionFieldMap_congr hcomm]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  have hbirν : IsBirationalMorphism νX :=
    isBirationalMorphism_of_functionFieldMap_bijective' νX hbijν
  haveI : IsProper f := hc.isProper
  haveI : Surjective f := ⟨surjective_of_isProper_of_isDominant_aux' f⟩
  have hdisc := discriminant_comp_eq_of_isRCartierPullback hX f νX hbirν hX'v Ω hΩnz hK
    (QDivisor.toRDivisor B) (QDivisor.toRDivisor B') hRC
  rw [hcomm] at hdisc
  ext P
  obtain ⟨E, hEη, -, hE⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hY (f := σ) (by rw [hσs]; exact hW) hσ P
  have hlhs := hE BW
  have hPE : (BW.coeff E : ℝ) = (BY.coeff P : ℝ) := by
    rw [← hBW E, ← hBY P, ← hdisc]
    obtain ⟨-, V, hV2, hVbir⟩ := isIso_app_and_exists_isBiregular_of_isBirationalMorphism hY σ
      (by rw [hσs]; exact hW.1) hσ
    have hηV : P.genericPoint ∈ V := by
      by_contra hnot
      have h2 := MMP.Flips.le_closedsCodimension_iff_le_coheight.mp hV2 P.genericPoint hnot
      rw [MMP.Mori.PrimeDivisor.coheight_genericPoint] at h2
      exact absurd h2 (by norm_num)
    haveI : PerfectField k := inferInstance
    have := lcThresholdOver_comp_eq_aux (s := νX ≫ sX) f' σ V hVbir n
      (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) (QDivisor.toRDivisor B') E P hEη hηV
    simp only [discriminant]
    rw [this]
  rw [DivisorWithCoeffs.coeff_apply, hlhs]
  exact_mod_cast hPE

end MMP.Flips
