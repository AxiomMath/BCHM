module

public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula

/-!
# Divisors over a variety, its birational models, and snc boundaries

Let `X` be a normal variety over a field `k`. This file proves three facts about divisors over
`X` and their valuations.

* A prime divisor `P` of `X`, viewed as the divisor `(X, 𝟙_X, P)` over `X`, has valuation
  `ord_P`; and a divisor over `X` which is not exceptional has the valuation `ord_P` of some
  prime divisor `P` of `X`.
* If `f : Y ⟶ X` is a proper birational morphism from a normal variety, every divisor `D` over
  `X` is also a divisor over `Y`: the valuation `ord_D`, carried to `k(Y)` along the isomorphism
  `f^* : k(X) ≅ k(Y)`, dominates the local ring of a point of `Y` by the valuative criterion of
  properness, and is therefore the valuation of a divisor over `Y`.
* Let `Y` be a smooth variety over a perfect field, `G` an snc divisor on `Y` and `D_Y` an
  `ℝ`-divisor supported on `G` with every coefficient `< 1`. Then every log discrepancy
  `1 + a(F, Y, D_Y)` is positive. For `F` not exceptional it is `1 - coeff_F D_Y`; for `F`
  exceptional the snc log discrepancy formula writes it as `l + ∑ nᵢ (1 - coeff_{Gᵢ} D_Y)` with
  natural numbers `l, nᵢ` satisfying `2 ≤ codim c_Y(F) ≤ l + ∑ nᵢ`, so not all of them vanish.

## Main results

* `MMP.Mori.DivisorOver.valuation_ofPrimeDivisor`: the valuation of `(X, 𝟙_X, P)` is `ord_P`.
* `MMP.Mori.DivisorOver.exists_valuation_eq_divisorialValuation_of_not_isExceptional`: a
  non-exceptional divisor over `X` has the valuation of a prime divisor of `X`.
* `MMP.Flips.ProperDivisorOver.exists_valuation_comap_eq_of_isBirationalMorphism`: a divisor
  over `X` is a divisor over any normal proper birational model of `X`.
* `MMP.Flips.IsDiscrepancy.one_add_pos_of_isSNCDivisor`: log discrepancies over a smooth
  variety with a boundary supported on an snc divisor, with coefficients `< 1`, are positive.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] {sX : X ⟶ Spec (.of k)}

/-- The valuation of a prime divisor `P` of `X`, viewed as the divisor `(X, 𝟙_X, P)` over `X`,
is `ord_P`. -/
theorem valuation_ofPrimeDivisor (hX : IsNormalVariety k sX) (P : PrimeDivisor X) :
    (ofPrimeDivisor k hX P).valuation = P.divisorialValuation :=
  Valuation.ext fun φ => by
    change P.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
    rw [functionFieldMap_id_apply]

/-- A divisor over a normal variety `X` which is not exceptional has the valuation `ord_P` of a
prime divisor `P` of `X`. -/
theorem exists_valuation_eq_divisorialValuation_of_not_isExceptional
    (hX : IsNormalVariety k sX) (D : DivisorOver k sX) (hD : ¬ D.IsExceptional) :
    ∃ P : PrimeDivisor X, D.valuation = P.divisorialValuation := by
  obtain ⟨P, hP⟩ := MMP.Threefold.Mori.exists_primeDivisor_valuation_eq_of_not_isExceptional hX D hD
  exact ⟨P, hP.trans (valuation_ofPrimeDivisor hX P)⟩

end MMP.Mori.DivisorOver

namespace MMP.Flips

open MMP.Mori

/-- For a proper birational morphism `f : Y ⟶ X` from a normal variety, every divisor `D` over
`X` has the valuation of a divisor `E` over `Y`, read on `k(X)` through `f^*`. -/
theorem ProperDivisorOver.exists_valuation_comap_eq_of_isBirationalMorphism {k : Type u}
    [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y]
    {f : Y ⟶ X} (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsProper f]
    (D : ProperDivisorOver k sX) :
    haveI : IsDominant f := hf.isDominant
    ∃ E : ProperDivisorOver k (f ≫ sX), E.valuation.comap (functionFieldMap f) = D.valuation := by
  have : IsDominant f := hf.isDominant
  have : IsNormal Y := hY.2
  have : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  have hbW := hf.functionFieldMap_bijective
  let e : X.functionField ≃+* Y.functionField := RingEquiv.ofBijective (functionFieldMap f) hbW
  let ξ : Valuation Y.functionField ℤᵐ⁰ := D.valuation.comap (e.symm : Y.functionField →+* _)
  have hξ : ξ.comap (functionFieldMap f) = D.valuation := by
    ext t
    exact congrArg D.valuation (e.symm_apply_apply t)
  -- `ξ` dominates the local ring of a point of `Y` (valuative criterion for `f`)
  obtain ⟨x, h1, h2⟩ : ∃ x : Y, (∀ a : Y.presheaf.stalk x,
      ξ (algebraMap _ Y.functionField a) ≤ 1) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk x),
        ξ (algebraMap _ Y.functionField a) < 1 := by
    set z := D.f D.E.genericPoint
    have hw : ∀ b : X.presheaf.stalk z,
        ξ (functionFieldMap f (algebraMap _ X.functionField b)) =
          D.valuation (algebraMap _ X.functionField b) := fun b => by
      simpa only [Valuation.comap_apply] using
        congrArg (fun v => v (algebraMap _ X.functionField b)) hξ
    let R := ξ.valuationSubring
    let φ : X.presheaf.stalk z →+* R :=
      ((functionFieldMap f).comp (algebraMap (X.presheaf.stalk z) X.functionField)).codRestrict R
        fun b => (ξ.mem_valuationSubring_iff _).2 (by
          rw [RingHom.comp_apply, hw]
          exact MMP.Positivity.DivisorOver.valuation_algebraMap_le_one D.toDivisorOver z rfl _)
    have hgen : genericPoint X ⤳ z := (genericPoint_spec X).specializes trivial
    have hex : ValuativeCriterion.Existence f := by
      have h : @IsProper _ _ f := inferInstance
      rw [IsProper.eq_valuativeCriterion] at h
      exact h.1.1.1.existence
    let S : ValuativeCommSq f :=
      { R := R
        K := Y.functionField
        i₁ := Y.fromSpecStalk (genericPoint Y)
        i₂ := Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk z
        commSq := ⟨by
          rw [← functionFieldMap_fromSpecStalk f,
            ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hgen, ← Category.assoc,
            ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
          rfl⟩ }
    obtain ⟨⟨l, hl₁, -⟩⟩ := (hex S).exists_lift
    have hl₁' : Spec.map (CommRingCat.ofHom (algebraMap R Y.functionField)) ≫ l =
        Y.fromSpecStalk (genericPoint Y) := hl₁
    set x := l (IsLocalRing.closedPoint R)
    have hx : genericPoint Y ⤳ x := (genericPoint_spec Y).specializes trivial
    let g := Scheme.stalkClosedPointTo l
    have hg : g ≫ CommRingCat.ofHom (algebraMap R Y.functionField) =
        Y.presheaf.stalkSpecializes hx := by
      apply Spec.map_injective
      apply (cancel_mono (Y.fromSpecStalk x)).mp
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl₁',
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    have hga : ∀ a : Y.presheaf.stalk x,
        algebraMap _ Y.functionField a = ((g.hom a : R) : Y.functionField) := fun a =>
      (congrArg (fun q => q.hom a) hg).symm
    refine ⟨x, fun a => ?_, fun a ha => ?_⟩
    · rw [hga]; exact (g.hom a).2
    · rw [hga]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
        (fun hu => (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_of_map_unit g.hom a hu))
  -- `ξ` is a divisor of `k(Y)`: `ord_E` on `D.Y`, along `k(Y) ≅ k(X) ≅ k(D.Y)`
  have : AlgebraicGeometry.IsVariety k (f ≫ sX) := hY.1
  have hdiv : IsDivisorOfFunctionField k (f ≫ sX) ξ := by
    have := D.isIntegral
    have := D.isNormal
    have := D.isLocallyNoetherian
    have := D.isDominant
    refine ⟨D.Y, D.f ≫ sX, D.isNormalVariety, D.E, ?_⟩
    let := functionFieldAlgebra sX
    let := functionFieldAlgebra (f ≫ sX)
    let := functionFieldAlgebra (D.f ≫ sX)
    let eP := functionFieldAlgEquiv sX f hbW
    let eY := functionFieldAlgEquiv sX D.f D.isBirationalMorphism.functionFieldMap_bijective
    refine ⟨eP.symm.trans eY, ?_⟩
    ext t
    obtain ⟨s, rfl⟩ := hbW.2 t
    have hs := congrArg (fun v => v s) hξ
    simp only [Valuation.comap_apply] at hs
    have h1 : eP.symm (functionFieldMap f s) = s := eP.symm_apply_apply s
    change ξ (functionFieldMap f s) = D.E.divisorialValuation (eY (eP.symm (functionFieldMap f s)))
    rw [h1, hs]
    rfl
  obtain ⟨D', -, hv, -⟩ := exists_properDivisorOver_isProjective_of_dominates (f ≫ sX) hdiv x h1 h2
  exact ⟨D', by rw [hv, hξ]⟩

/-- A nonpositive sum `l + ∑ nᵢ cᵢ` with natural `l, nᵢ` and positive `cᵢ` forces
`l = 0` and every `nᵢ = 0`. -/
private theorem eq_zero_of_add_sum_mul_nonpos {ι : Type*} {s : Finset ι} {l : ℕ} {n : ι → ℕ}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i) (h : (l : ℝ) + ∑ i ∈ s, n i * c i ≤ 0) :
    l = 0 ∧ ∀ i ∈ s, n i = 0 := by
  have hnn : ∀ i ∈ s, 0 ≤ (n i : ℝ) * c i := fun i hi =>
    mul_nonneg (Nat.cast_nonneg _) (hc i hi).le
  have hsum := Finset.sum_nonneg hnn
  have hl : (l : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hs0 : ∑ i ∈ s, (n i : ℝ) * c i = 0 := by linarith
  refine ⟨by exact_mod_cast hl, fun i hi => ?_⟩
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs0 i hi) with h | h
  · exact_mod_cast h
  · exact absurd h (hc i hi).ne'

/-- Let `Y` be a smooth variety over a perfect field, `G` an snc divisor on `Y` and `D_Y` an
`ℝ`-divisor supported on `G` with coefficients less than one. Then every log discrepancy
`1 + a(F, Y, D_Y)` of a divisor `F` of `k(Y)` is positive. -/
theorem IsDiscrepancy.one_add_pos_of_isSNCDivisor {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] (hY : IsNormalVariety k sY)
    (hsm : IsSmoothScheme sY)
    {G : Divisor Y} (hG : IsSNCDivisor sY G) {n : ℕ} {KY : Divisor Y} {DY : RDivisor Y}
    (hsupp : ∀ P, DY.coeff P ≠ 0 → G.coeff P = 1) (hlt : ∀ P, DY.coeff P < 1)
    {v : Valuation Y.functionField ℤᵐ⁰} {b : ℝ} (hb : IsDiscrepancy sY n KY DY v b) :
    0 < 1 + b := by
  classical
  obtain ⟨-, -, -, E, -, -, -, -, hEv, -, -⟩ := id hb
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  by_cases hex : E.toDivisorOver.IsExceptional
  swap
  · obtain ⟨P, hP⟩ :=
      DivisorOver.exists_valuation_eq_divisorialValuation_of_not_isExceptional hY _ hex
    rw [← hEv, show E.valuation = P.divisorialValuation from hP] at hb
    linarith [hb.eq_neg_coeff, hlt P]
  · have hS : ∀ P, DY.coeff P ≠ 0 → P ∈ G.support := fun P h =>
      Finsupp.mem_support_iff.mpr (by
        rw [← DivisorWithCoeffs.coeff_apply, hsupp P h]; exact one_ne_zero)
    obtain ⟨l, nn, hbeq, -, -, -, hcod2⟩ :=
      exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sY hY.1 hsm hG hS E
        (b := 1 + b) ⟨b, hEv ▸ hb, rfl⟩
    have hcod : 2 ≤ codimension E.center := by
      rw [E.center_eq_toDivisorOver_center, MMP.Positivity.DivisorOver.codimension_center]
      exact (DivisorOver.isExceptional_iff_two_le_coheight hY _).mp hex
    by_contra! hneg
    obtain ⟨hl, hnR⟩ := eq_zero_of_add_sum_mul_nonpos (s := G.support)
      (c := fun P => 1 - DY.coeff P) (fun P _ => by linarith [hlt P]) (by linarith)
    rw [hl, Finset.sum_eq_zero hnR] at hcod2
    have := hcod.trans hcod2
    norm_num at this

end MMP.Flips
