module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic
public import MMP.AlgebraicGeometry.Singularities.SncStrata.ZeroPlaceExtraction
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyBirationalTransform
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres

/-!
Helpers of card `lem_bcv_stratum_extra_component`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_stratum_extra_component` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_stratum_extra_component

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori TopologicalSpace
open scoped WithZero
open MMP.Resolution





section Part1

variable {k : Type u} [Field k] [PerfectField k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]





open Classical in





/-- Along a prime divisor `F` with uniformizer `ϖ`, the order of `u ϖ^m`, `u` a unit, is `m`. -/
theorem ord_unit_mul_pow' {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (F : MMP.Mori.PrimeDivisor Z) [IsDiscreteValuationRing F.localRing]
    {ϖ : F.localRing} (hϖ : Irreducible ϖ) (v : F.localRingˣ) (m : ℕ) :
    Z.ord (algebraMap F.localRing Z.functionField (v * ϖ ^ m)) F.genericPoint = m := by
  have hϖK : algebraMap F.localRing Z.functionField ϖ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
      hϖ.ne_zero)
  have hord1 : Z.ord (algebraMap F.localRing Z.functionField ϖ) F.genericPoint = 1 := by
    rw [Scheme.ord_eq_iff F.coheight_genericPoint hϖK]
    have : Ring.KrullDimLE 1 F.localRing := krullDimLE_of_coheight_le F.coheight_genericPoint.le
    exact Ring.ordFrac_irreducible hϖ
  have hvK : algebraMap F.localRing Z.functionField v ≠ 0 := (v.isUnit.map _).ne_zero
  rw [map_mul, Scheme.ord_mul hvK (by rw [map_pow]; exact pow_ne_zero _ hϖK),
    F.ord_algebraMap_of_isUnit v.isUnit, map_pow, ← zpow_natCast,
    MMP.Mori.ord_zpow _ hϖK, hord1]
  simp

/-- Along a prime divisor `F` with uniformizer `ϖ`, a nonzero element of `𝔪_F^N` has order at
least `N`. -/
theorem le_ord_of_mem_pow' {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (F : MMP.Mori.PrimeDivisor Z)
    [IsDiscreteValuationRing F.localRing]
    {h : F.localRing} (hh : h ≠ 0) {N : ℕ}
    (hN : h ∈ IsLocalRing.maximalIdeal F.localRing ^ N) :
    (N : ℤ) ≤ Z.ord (algebraMap F.localRing Z.functionField h) F.genericPoint := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible F.localRing
  obtain ⟨M, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hh hϖ
  rw [ord_unit_mul_pow' F hϖ v M, Nat.cast_le]
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    Units.dvd_mul_left] at hN
  exact (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp hN





end Part1

section Transfer

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]






end Transfer

section Stratum




end Stratum

end Helpers_lem_bcv_stratum_extra_component
