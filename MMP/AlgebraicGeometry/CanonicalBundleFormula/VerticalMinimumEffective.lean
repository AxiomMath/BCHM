module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimum
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
# Effectivity of `G` minus the pull-back of its vertical minimum

Let `h : V ⟶ T` be a dominant morphism of integral locally Noetherian schemes with `T` normal, let
`G` be a `ℚ`-divisor on `V`, and let `D_G = Flips.verticalMinimum h G` be its vertical minimum.
Write `G.coeff Q` for the coefficient of `G` at a prime divisor `Q` of `V`, and
`Mori.formalSumPullback h D_G` for the pull-back of `D_G` to `V`. If `G.coeff Q ≥ 0` for every
prime divisor `Q` of `V` whose generic point maps to the generic point of `T`, then
`G.coeff Q - (Mori.formalSumPullback h D_G) Q ≥ 0` for every prime divisor `Q` of `V` whose generic
point maps to the generic point of `T` or of a prime divisor of `T`.

When the generic point of `Q` maps to that of `T`, the pull-back of `D_G` has coefficient `0` at
`Q`. When it maps to the generic point of a prime divisor `P` of `T`, the coefficient of the
pull-back at `Q` is the coefficient of `D_G` at `P` times the order along `Q` of the pull-back of
a local equation of `P`; this order is positive, and the product is at most `G.coeff Q` by the
definition of `Flips.verticalMinimum`.

## Main results

* `Flips.coeff_sub_formalSumPullback_verticalMinimum_nonneg`: the coefficient of
  `G - Mori.formalSumPullback h D_G` is nonnegative at every prime divisor `Q` of `V` whose generic
  point maps to the generic point of `T` or of a prime divisor of `T`.

## Implementation notes

A prime divisor `Q` of `V` is horizontal exactly when `h` maps the generic point of `Q` to the
generic point of `T`, and the closure of its image is a prime divisor `P` of `T` exactly when `h`
maps the generic point of `Q` to that of `P`; the hypotheses of
`Flips.coeff_sub_formalSumPullback_verticalMinimum_nonneg` are stated in these forms.

Unlike [FujinoMori2000], Proposition 4.2, the morphism `h` is not assumed proper or surjective,
`V` is not assumed normal, and `T` is assumed normal rather than smooth. Normality of `T` makes
the local ring of `T` at a prime divisor `P` a discrete valuation ring, so a local equation of `P`
has positive order along every prime divisor of `V` over `P`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Proposition 4.2
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- A nonzero element of the maximal ideal of the stalk at a codimension one point has
positive order of vanishing. -/
private theorem one_le_ord_algebraMap_stalk_of_mem {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {z : X} (hz : Order.coheight z = 1) {a : X.presheaf.stalk z}
    (ha0 : a ≠ 0) (ha : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z)) :
    1 ≤ X.ord (algebraMap (X.presheaf.stalk z) X.functionField a) z := by
  have hf : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha0
  rw [Scheme.le_ord_iff hz hf]
  haveI : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  show _ ≤ Ring.ordFrac (X.presheaf.stalk z) _
  rw [Ring.ordFrac_eq_ord _ ha0]
  have hnz : a ∈ nonZeroDivisors (X.presheaf.stalk z) := mem_nonZeroDivisors_of_ne_zero ha0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
  rw [Ring.ordMonoidWithZeroHom_eq_coe _ hnz hn.symm]
  have hpos : 0 < Ring.ord (X.presheaf.stalk z) a := by
    haveI : Nontrivial (X.presheaf.stalk z ⧸ Ideal.span {a}) := by
      apply Ideal.Quotient.nontrivial_iff.mpr
      rw [Ne, Ideal.span_singleton_eq_top]
      exact (IsLocalRing.mem_maximalIdeal _).mp ha
    exact Module.length_pos
  rw [← hn] at hpos
  have h1 : 1 ≤ n := by exact_mod_cast hpos
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by exact_mod_cast h1))

/-- The pull-back of a nonzero element of the maximal ideal of the stalk at `h x` has positive
order of vanishing at the codimension one point `x`. -/
private theorem one_le_ord_functionFieldMap_algebraMap {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] (h : V ⟶ T) [IsDominant h] {x : V}
    (hx : Order.coheight x = 1) {y : T} (hxy : h x = y) {a : T.presheaf.stalk y}
    (ha0 : algebraMap (T.presheaf.stalk y) T.functionField a ≠ 0)
    (ha : a ∈ IsLocalRing.maximalIdeal (T.presheaf.stalk y)) :
    1 ≤ V.ord (functionFieldMap h (algebraMap (T.presheaf.stalk y) T.functionField a)) x := by
  subst hxy
  have hne : functionFieldMap h (algebraMap (T.presheaf.stalk (h x)) T.functionField a) ≠ 0 :=
    (map_ne_zero _).2 ha0
  rw [functionFieldMap_algebraMap_stalk] at hne ⊢
  refine one_le_ord_algebraMap_stalk_of_mem hx ?_ 
    ((IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      ((IsLocalRing.mem_maximalIdeal _).mp ha) (isUnit_of_map_unit (h.stalkMap x).hom a hu))
  intro h0
  exact hne (by rw [h0, map_zero])

/-- On a normal scheme every prime divisor `P` has a rational function of order `1` along it. -/
private theorem exists_ord_eq_one {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] (P : Mori.PrimeDivisor T) :
    ∃ u : T.functionField, T.ord u P.genericPoint = 1 := by
  haveI := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  have hne : algebraMap P.localRing T.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖ.ne_zero
  refine ⟨algebraMap P.localRing T.functionField ϖ, ?_⟩
  have h1 := P.divisorialValuation_algebraMap_of_irreducible hϖ
  rw [P.divisorialValuation_eq_exp_neg_ord hne, WithZero.exp_inj] at h1
  omega

/-- A rational function of order `1` along `P` is the image of a nonzero element of the maximal
ideal of the local ring at `P`. -/
private theorem exists_mem_maximalIdeal_of_ord_eq_one {T : Scheme.{u}} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] (P : Mori.PrimeDivisor T) {u : T.functionField}
    (hu : T.ord u P.genericPoint = 1) :
    ∃ a : T.presheaf.stalk P.genericPoint,
      a ∈ IsLocalRing.maximalIdeal (T.presheaf.stalk P.genericPoint) ∧
      algebraMap (T.presheaf.stalk P.genericPoint) T.functionField a = u ∧ u ≠ 0 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Scheme.ord_zero] at hu
    exact absurd hu (by simp)
  have hv : P.divisorialValuation u < 1 := by
    rw [P.divisorialValuation_eq_exp_neg_ord hu0, hu, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by norm_num)
  obtain ⟨a, ha⟩ := (P.divisorialValuation_le_one_iff u).mp hv.le
  refine ⟨a, ?_, ha, hu0⟩
  rw [← P.divisorialValuation_algebraMap_lt_one_iff, ha]
  exact hv

/-- The pull-back of a formal sum at a prime divisor `Q` lying over `P`. -/
private theorem formalSumPullback_apply_of_eq {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] (h : V ⟶ T) [IsDominant h]
    (F : Mori.PrimeDivisor T → ℚ) (Q : Mori.PrimeDivisor V) (P : Mori.PrimeDivisor T)
    (hQP : h Q.genericPoint = P.genericPoint) :
    formalSumPullback (R := ℚ) h F Q =
      V.ord (functionFieldMap h
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Q.genericPoint • F P := by
  have hc : Order.coheight (h Q.genericPoint) = 1 := by
    rw [hQP]; exact P.coheight_genericPoint
  have hPP : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc = P :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc).trans hQP)
  simp only [formalSumPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos hc]
  rw [hPP]

private theorem verticalMinimum_apply_of_not {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] (h : V ⟶ T) [IsDominant h]
    (G : QDivisor V) (P : Mori.PrimeDivisor T)
    (hP : ¬ ∃ Q ∈ G.support, h Q.genericPoint = P.genericPoint) :
    verticalMinimum h G P = 0 := by
  classical
  simp only [verticalMinimum]
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hxP : x = P
  · subst hxP
    rw [if_pos rfl]
    exact dif_neg hP
  · simp [hxP]

open scoped Classical in
private theorem verticalMinimum_apply_le {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] (h : V ⟶ T) [IsDominant h]
    (G : QDivisor V) (P : Mori.PrimeDivisor T)
    (hP : ∃ Q ∈ G.support, h Q.genericPoint = P.genericPoint) (Q : Mori.PrimeDivisor V)
    (hQP : h Q.genericPoint = P.genericPoint) :
    verticalMinimum h G P ≤
      G.coeff Q / formalSumPullback (R := ℚ) h (Pi.single P 1) Q := by
  classical
  simp only [verticalMinimum]
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  rw [if_pos (by simpa using hP)]
  split_ifs with hm
  · apply Finset.min'_le
    rw [Set.Finite.mem_toFinset]
    exact ⟨Q, hQP, rfl⟩
  · exact absurd hP hm

/-- Let `h : V ⟶ T` be dominant with `T` normal and let `G` be a `ℚ`-divisor on `V` with
`0 ≤ G.coeff Q` at every prime divisor `Q` whose generic point maps to the generic point of `T`.
Then `G.coeff Q - formalSumPullback h (verticalMinimum h G) Q` is nonnegative at every prime
divisor `Q` of `V` whose generic point maps to the generic point of `T` or of a prime divisor of
`T`. -/
@[mmp "lem_cbf_vertical_minimum_effective"]
public theorem coeff_sub_formalSumPullback_verticalMinimum_nonneg {V T : Scheme.{u}}
    [IsIntegral V] [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    (h : V ⟶ T) [IsDominant h] (G : QDivisor V)
    (hG : ∀ Q : Mori.PrimeDivisor V, h Q.genericPoint = _root_.genericPoint T → 0 ≤ G.coeff Q)
    (Q : Mori.PrimeDivisor V)
    (hQ : h Q.genericPoint = _root_.genericPoint T ∨
      ∃ P : Mori.PrimeDivisor T, h Q.genericPoint = P.genericPoint) :
    0 ≤ G.coeff Q - formalSumPullback (R := ℚ) h (verticalMinimum h G) Q := by
  classical
  by_cases hηT : h Q.genericPoint = _root_.genericPoint T
  · have hc : ¬ Order.coheight (h Q.genericPoint) = 1 := by
      rw [hηT]
      have : Order.coheight (_root_.genericPoint T) = 0 :=
        Order.coheight_eq_zero.mpr fun y _ =>
          (Scheme.le_iff_specializes).mpr (genericPoint_specializes y)
      rw [this]; exact zero_ne_one
    have h0 : formalSumPullback (R := ℚ) h (verticalMinimum h G) Q = 0 := by
      simp only [formalSumPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_neg hc]
    rw [h0, sub_zero]
    exact hG Q hηT
  · obtain ⟨P, hP⟩ := hQ.resolve_left hηT
    rw [formalSumPullback_apply_of_eq h _ Q P hP]
    set u := Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1 with hu
    have hu1 : T.ord u P.genericPoint = 1 := Classical.epsilon_spec (exists_ord_eq_one P)
    obtain ⟨a, ha, hau, hu0⟩ := exists_mem_maximalIdeal_of_ord_eq_one P hu1
    have hm : 1 ≤ V.ord (functionFieldMap h u) Q.genericPoint := by
      rw [← hau]
      exact one_le_ord_functionFieldMap_algebraMap h Q.coheight_genericPoint hP
        (hau ▸ hu0) ha
    by_cases hP' : ∃ Q' ∈ G.support, h Q'.genericPoint = P.genericPoint
    · have hle := verticalMinimum_apply_le h G P hP' Q hP
      rw [formalSumPullback_apply_of_eq h _ Q P hP, Pi.single_eq_same,
        zsmul_eq_mul, mul_one] at hle
      have hm' : (0 : ℚ) < (V.ord (functionFieldMap h u) Q.genericPoint : ℚ) := by
        exact_mod_cast hm
      have := (le_div_iff₀ hm').mp hle
      rw [zsmul_eq_mul]
      change 0 ≤ G.coeff Q - _ * (verticalMinimum h G P)
      nlinarith
    · rw [verticalMinimum_apply_of_not h G P hP']
      have hQs : Q ∉ G.support := fun hQs => hP' ⟨Q, hQs, hP⟩
      have : G.coeff Q = 0 := Finsupp.notMem_support_iff.mp hQs
      simp [this]

end MMP.Flips
