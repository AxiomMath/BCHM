module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefModelEquivalence

/-!
# Push-forward along a common resolution of a birational contraction

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties over a field `k`,
`φ : X ⤏ Y` a birational contraction over `U` and `(W, p, q)` a common resolution of `φ`. Then
for every `ℝ`-divisor `B` on `W` the push-forward along `q` is the push-forward along `φ` of the
push-forward along `p`: `q_* B = φ_* (p_* B)`.

## Main results

* `Mori.IsCommonResolution.transformDivisor_snd_eq`: `q_* B = φ_* (p_* B)`.

## Implementation notes

Push-forwards of divisors along morphisms and rational maps are the birational transforms
`Mori.RationalMap.transformDivisor`; a morphism is viewed as a rational map via
`AlgebraicGeometry.Scheme.Hom.toRationalMap`. The base `U` is an arbitrary scheme: only the
projectivity of `π` and `π_Y`, recorded in `BCHM.RationalMap.IsBirationalContractionOver`, is part
of the setting.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.IsCommonResolution

section Helpers

variable {X W : Scheme.{u}}

/-- If a representative `g'` of `φ` sends the generic point of `P` to that of `E`, the strict
transform of `P` is `E`. -/
private theorem transformPrimeDivisor_eq_some_of_genericPoint_eq' {X Y : Scheme.{u}}
    [IsReduced X] [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y}
    {P : MMP.Mori.PrimeDivisor X} {E : MMP.Mori.PrimeDivisor Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain)
    (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    MMP.Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨MMP.Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : MMP.Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [MMP.Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W]

/-- A dominant morphism inducing an isomorphism of function fields induces an isomorphism of
local rings at every point lying over the generic point of a prime divisor. -/
private theorem isIso_stalkMap_of_map_eq_genericPoint (p : W ⟶ X) [IsDominant p]
    (hp : Function.Bijective (functionFieldMap p)) {w : W} {P : MMP.Mori.PrimeDivisor X}
    (hw : p w = P.genericPoint) : IsIso (p.stalkMap w) := by
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := by
    haveI := P.isDiscreteValuationRing_localRing
    exact inferInstanceAs (ValuationRing P.localRing)
  haveI : ValuationRing (X.presheaf.stalk (p w)) := by
    rw [hw]
    infer_instance
  exact MMP.Positivity.isIso_stalkMap_of_valuationRing p hp w

/-- For a separated dominant morphism inducing an isomorphism of function fields, at most one
point lies over the generic point of a prime divisor. -/
private theorem eq_of_map_eq_genericPoint (p : W ⟶ X) [IsSeparated p] [IsDominant p]
    (hp : Function.Bijective (functionFieldMap p)) {w w' : W} {P : MMP.Mori.PrimeDivisor X}
    (hw : p w = P.genericPoint) (hw' : p w' = P.genericPoint) : w = w' := by
  haveI := isIso_stalkMap_of_map_eq_genericPoint p hp hw
  haveI := isIso_stalkMap_of_map_eq_genericPoint p hp hw'
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := by
    haveI := P.isDiscreteValuationRing_localRing
    exact inferInstanceAs (ValuationRing P.localRing)
  haveI : ValuationRing (X.presheaf.stalk (p w)) := by
    rw [hw]
    infer_instance
  exact MMP.Positivity.eq_of_isIso_stalkMap p hp (hw'.trans hw.symm)

variable [IsSeparated (X ↘ ⊤_ Scheme)]

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse [IsReduced W] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- **The strict transform under the inverse of a resolution.** If `p : W ⟶ X` is a proper
birational morphism with inverse `h`, and the prime divisor `P_W` of `W` lies over the prime
divisor `P` of `X`, then `h` sends `P` to `P_W`. -/
private theorem transformPrimeDivisor_eq_some_of_isInverse [IsNormal W] [IsLocallyNoetherian W]
    [IsSeparated (W ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p] (hp : Function.Bijective (functionFieldMap p))
    {h : X.RationalMap W} (hinv : RationalMap.IsInverse p.toRationalMap h)
    {P : MMP.Mori.PrimeDivisor X} {PW : MMP.Mori.PrimeDivisor W}
    (hPW : p PW.genericPoint = P.genericPoint) :
    RationalMap.transformPrimeDivisor h P = some PW := by
  have := IsSeparated.of_comp p (X ↘ ⊤_ Scheme)
  have hdom : P.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id P.coheight_genericPoint.le
  obtain ⟨g, hgP, hg⟩ := RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse hinv g hg
  have hw : p (g.hom ⟨P.genericPoint, hgP⟩) = P.genericPoint := by
    change (g.hom ≫ p) ⟨P.genericPoint, hgP⟩ = _
    rw [hgp]
    rfl
  exact transformPrimeDivisor_eq_some_of_genericPoint_eq' g hg hgP
    (eq_of_map_eq_genericPoint p hp hPW hw)

/-- If `h : X ⤏ W` sends the prime divisor `P` to `P'`, then `q ∘ h` sends `P` where the
morphism `q` sends `P'`. -/
private theorem transformPrimeDivisor_compHom {Y : Scheme.{u}} [IsReduced W]
    [IsSeparated (W ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)] {h : X.RationalMap W}
    {P : MMP.Mori.PrimeDivisor X} {P' : MMP.Mori.PrimeDivisor W}
    (hP : RationalMap.transformPrimeDivisor h P = some P') (q : W ⟶ Y) :
    RationalMap.transformPrimeDivisor (h.compHom q) P =
      RationalMap.transformPrimeDivisor (X := W) q.toRationalMap P' := by
  obtain ⟨hdef, -⟩ := RationalMap.transformPrimeDivisor_eq_some_iff.mp hP
  obtain ⟨g', hg'P, hg'⟩ := RationalMap.definedAt_iff.mp hdef
  have hη := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP g' hg' hg'P
  have hrep : (g'.compHom q).toRationalMap = h.compHom q := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg']
  refine Option.ext fun F => ?_
  rw [MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h1 (g'.compHom q) hrep
      hg'P
    rw [h2, hη]
    rfl
  · refine transformPrimeDivisor_eq_some_of_genericPoint_eq' (g'.compHom q) hrep hg'P ?_
    rw [← h1, hη]
    rfl

/-- **Strict transforms compose through a resolution.** Let `p : W ⟶ X` and `q : W ⟶ Y` be proper
birational morphisms of normal varieties, `h` the inverse of `p`, and suppose `φ = q ∘ h`
extracts no prime divisor. Then `φ_* p_* D = q_* D` for every divisor `D` on `W`. -/
private theorem transformDivisor_compHom_transformDivisor {k : Type u} [Field k]
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [IsNormal W]
    [IsLocallyNoetherian W] [IsSeparated (Y ↘ ⊤_ Scheme)] [IsSeparated (W ↘ ⊤_ Scheme)]
    {sX : X ⟶ Spec (.of k)} (hXn : IsNormalVariety k sX)
    {p : W ⟶ X} {q : W ⟶ Y} [IsProper p] [IsProper q] (hWp : IsNormalVariety k (p ≫ sX))
    (hpb : IsBirationalMorphism p) (hqb : IsBirationalMorphism q) {h : X.RationalMap W}
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h)
    (hφ : ∀ F, ¬ MMP.Flips.RationalMap.IsInverseExceptional (h.compHom q) F)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R W) :
    MMP.Mori.RationalMap.transformDivisor (h.compHom q)
        (MMP.Mori.RationalMap.transformDivisor p.toRationalMap D) =
      MMP.Mori.RationalMap.transformDivisor q.toRationalMap D := by
  classical
  haveI : IsSeparated p := IsSeparated.of_comp p (X ↘ ⊤_ Scheme)
  haveI : IsSeparated q := IsSeparated.of_comp q (Y ↘ ⊤_ Scheme)
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  have hpbij := hpb.functionFieldMap_bijective
  have hqbij := hqb.functionFieldMap_bijective
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single Q r =>
    rw [MMP.Mori.RationalMap.transformDivisor_single (X := W) p.toRationalMap,
      MMP.Mori.RationalMap.transformDivisor_single (X := W) q.toRationalMap]
    rcases hpQ : MMP.Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap Q with
      _ | P
    · rcases hqQ : MMP.Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap Q with
        _ | F
      · simp
      · exfalso
        refine hφ F fun P hP => ?_
        obtain ⟨E, hE, -, -⟩ :=
          MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hXn hWp hpb P
        have hhP := transformPrimeDivisor_eq_some_of_isInverse hpbij hinv hE
        rw [transformPrimeDivisor_compHom hhP q] at hP
        have h1 := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q E F).1 hP
        have h2 := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q Q F).1 hqQ
        have hEQ : E = Q := AlgebraicGeometry.PrimeDivisor.genericPoint_injective
          (eq_of_map_eq_genericPoint q hqbij h1 h2)
        subst hEQ
        rw [(MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p E P).2 hE] at hpQ
        simp at hpQ
    · have hP := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p Q P).1 hpQ
      have hhP := transformPrimeDivisor_eq_some_of_isInverse hpbij hinv hP
      rw [show ((some P).elim 0 (Finsupp.single · r) : DivisorWithCoeffs R X) =
          Finsupp.single P r from rfl, MMP.Mori.RationalMap.transformDivisor_single,
        transformPrimeDivisor_compHom hhP q]

end Helpers

/-- Let `π : X ⟶ U`, `π_Y : Y ⟶ U` be projective morphisms of normal varieties, `φ : X ⤏ Y` a
birational contraction over `U` and `(W, p, q)` a common resolution of `φ`. Then for every
`ℝ`-divisor `B` on `W`, `q_* B = φ_* (p_* B)`. -/
@[mmp "lem_bcv_model_pushforward_resolution"]
public theorem transformDivisor_snd_eq {k : Type u} [Field k] {X Y W U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} (hX : IsNormalVariety k sX)
    (hY : IsNormalVariety k sY) {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : BCHM.RationalMap.IsBirationalContractionOver π πY φ) {p : W ⟶ X} {q : W ⟶ Y}
    (hres : IsCommonResolution sX sY φ p q) (B : RDivisor W) :
    RationalMap.transformDivisor (X := W) q.toRationalMap B =
      RationalMap.transformDivisor φ (RationalMap.transformDivisor (X := W) p.toRationalMap B) := by
  classical
  obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  have hWp : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
  have hWq : IsNormalVariety k (q ≫ sY) := hres.comp_eq_comp ▸ hWp
  have : IsIntegral X := hX.1.toIsIntegral
  have : IsIntegral Y := hY.1.toIsIntegral
  have : IsIntegral W := hWp.1.toIsIntegral
  have : IsNormal X := hX.2
  have : IsNormal Y := hY.2
  have : IsNormal W := hWp.2
  have : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  have : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  have hsep : ∀ {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)}, IsNormalVariety k s →
      IsSeparated (Z ↘ ⊤_ Scheme) := fun {Z s} hZ => by
    have := hZ.1
    rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (X ↘ ⊤_ Scheme) := hsep hX
  have : IsSeparated (Y ↘ ⊤_ Scheme) := hsep hY
  have : IsSeparated (W ↘ ⊤_ Scheme) := hsep hWp
  have : IsProper p := hres.isGrothendieckProjective_fst.isProper
  have : IsProper q := hres.isGrothendieckProjective_snd.isProper
  have hnx := hφ.not_isInverseExceptional
  subst hcomp
  exact (transformDivisor_compHom_transformDivisor hX hWp
    hres.isBirationalMorphism_fst hres.isBirationalMorphism_snd hinv hnx B).symm

end MMP.Mori.IsCommonResolution
