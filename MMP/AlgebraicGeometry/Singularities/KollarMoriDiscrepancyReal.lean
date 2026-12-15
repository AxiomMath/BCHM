module

public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux

/-!
# Kollár–Mori discrepancies as real discrepancies

Let `Y` be a normal variety, `K` a canonical divisor of `Y` and `Δ` a `ℚ`-divisor with
`K + Δ` `ℚ`-Cartier. A divisor over `Y` has a Kollár–Mori discrepancy `a(E, Y, Δ) ∈ ℚ`, computed
from a local generator of `𝒪_Y(m(K + Δ))`, and, viewing `Δ` as an `ℝ`-divisor, a real discrepancy
`a(F, Δ)` of its valuation `F`, computed from an `ℝ`-Cartier presentation of `K + Δ`. The two
agree. Along the way, a `ℚ`-Cartier `ℚ`-divisor is `ℝ`-Cartier.

We also record that on a scheme of dimension at most one every prime divisor, with its reduced
scheme structure, is normal: it is a single point, the spectrum of a field.

## Main results

* `AlgebraicGeometry.PrimeDivisor.isNormal_subscheme_of_topologicalKrullDim_le_one`: on a
  scheme of dimension at most one, every prime divisor is normal.
* `MMP.Mori.QDivisor.IsQCartier.isCartierCombination_toRDivisor`: a `ℚ`-Cartier `ℚ`-divisor is
  `ℝ`-Cartier.
* `MMP.Mori.IsDiscrepancy.isDiscrepancy_toRDivisor`: a Kollár–Mori discrepancy `a(E, Y, Δ)` is the
  real discrepancy `a(F, Δ)` of every divisor with proper model whose valuation is that of `E`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.25
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

/-! ### Prime divisors on a scheme of dimension at most one -/

namespace AlgebraicGeometry.PrimeDivisor

variable {X : Scheme.{u}}

/-- On a scheme of dimension at most one, the closure of the generic point of a prime divisor is
that point alone: a proper specialization would have codimension at least two. -/
private theorem eq_genericPoint_of_mem_closure (hd : topologicalKrullDim X ≤ 1)
    (P : AlgebraicGeometry.PrimeDivisor X) {z : X} (hz : z ∈ closure {P.genericPoint}) :
    z = P.genericPoint := by
  by_contra hne
  have hlt : IrreducibleCloseds.closureSingleton z <
      IrreducibleCloseds.closureSingleton P.genericPoint :=
    lt_of_le_of_ne (closure_minimal (Set.singleton_subset_iff.mpr hz) isClosed_closure)
      fun heq => hne (inseparable_iff_closure_eq.mpr
        (congrArg (fun a : IrreducibleCloseds X => (a : Set X)) heq)).eq
  have h1 : Order.coheight (IrreducibleCloseds.closureSingleton P.genericPoint) = 1 :=
    P.codimension_one
  have h2 : (2 : ℕ∞) ≤ Order.coheight (IrreducibleCloseds.closureSingleton z) := by
    simpa [h1, one_add_one_eq_two] using Order.coheight_add_one_le hlt
  have h3 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1 :=
    (WithBot.coe_le_coe.mpr h2).trans
      ((Order.coheight_le_krullDim (IrreducibleCloseds.closureSingleton z)).trans hd)
  exact absurd h3 (by decide)

/-- On a scheme of dimension at most one, every prime divisor, with its reduced scheme structure,
is normal: it is a single point, whose stalk is the function field. -/
theorem isNormal_subscheme_of_topologicalKrullDim_le_one (hd : topologicalKrullDim X ≤ 1)
    (P : AlgebraicGeometry.PrimeDivisor X) : IsNormal P.idealSheaf.subscheme := by
  haveI : IsIntegral P.idealSheaf.subscheme := P.integral
  refine (isNormal_iff_stalk_normal _).mpr fun x => ?_
  obtain rfl : x = _root_.genericPoint P.idealSheaf.subscheme := by
    apply P.idealSheaf.subschemeι.isClosedEmbedding.injective
    apply eq_genericPoint_of_mem_closure hd P
    rw [← support_eq_closure, support, ← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self x
  exact ⟨inferInstanceAs (IsDomain P.idealSheaf.subscheme.functionField),
    inferInstanceAs (IsIntegrallyClosed P.idealSheaf.subscheme.functionField)⟩

end AlgebraicGeometry.PrimeDivisor

/-! ### `ℚ`-Cartier divisors are `ℝ`-Cartier -/

namespace MMP.Mori.QDivisor.IsQCartier

open MMP.Flips

/-- A `ℚ`-Cartier `ℚ`-divisor is `ℝ`-Cartier: if `mD` is Cartier with `m > 0`, then
`D = m⁻¹ • (mD)`. -/
theorem isCartierCombination_toRDivisor {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D : QDivisor X} (hD : D.IsQCartier) : IsCartierCombination (QDivisor.toRDivisor D) := by
  obtain ⟨m, hm, D', hD', hD'c⟩ := hD.exists_pos
  refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => D', fun _ => hD'c, ?_⟩
  rw [Fin.sum_univ_one]
  ext P
  have hP : ((D' P : ℤ) : ℚ) = ((m : ℤ) : ℚ) * D P := congrArg (fun F : QDivisor X => F P) hD'
  change ((D P : ℚ) : ℝ) = (m : ℝ)⁻¹ * ((D' P : ℤ) : ℝ)
  have h : ((D' P : ℤ) : ℝ) = (m : ℝ) * ((D P : ℚ) : ℝ) := by
    simpa using congrArg (fun x : ℚ => (x : ℝ)) hP
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_mul]

end MMP.Mori.QDivisor.IsQCartier

/-! ### Kollár–Mori discrepancies are real discrepancies -/

namespace MMP.Mori

open MMP.Flips

variable {k : Type u} [Field k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

/-- The data computing a real discrepancy `a(F, B)` compute the log discrepancy `1 + a(F, B)` of a
divisor over `Y` with valuation `F`. -/
private theorem _root_.MMP.Flips.IsDiscrepancy.exists_isLogDiscrepancy {n : ℕ} {K : Divisor Y}
    {B : RDivisor Y} {F : Valuation Y.functionField (WithZero (Multiplicative ℤ))} {a : ℝ}
    (h : Flips.IsDiscrepancy sY n K B F a) :
    ∃ E : ProperDivisorOver k sY, E.valuation = F ∧
      MMP.Intersection.IsLogDiscrepancy sY n B E.toDivisorOver (1 + a) := by
  obtain ⟨hK, -, -, E, ω, m, r, L, hEF, hω, hX, -, hω0, hLc, hsum, L', hpb, rfl⟩ := h
  refine ⟨E, hEF, hX, E.isProper, ω, hω0, ⟨K, hK, fun Γ => by rw [← hω]; rfl⟩, m, r, L, L',
    hLc, fun Γ => ?_, hpb, by ring⟩
  simpa only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm,
    coeff_sum_smul_toRDivisor] using congrArg (fun D : RDivisor Y => D.coeff Γ) hsum

/-- **A Kollár–Mori discrepancy is a real discrepancy.** If `a(D, Y, Δ) = q`, then `q` is the
real discrepancy `a(F, Δ)` of the valuation of every divisor `E₀` with proper model having the
valuation of `D`. The real discrepancy `a` and the Kollár–Mori discrepancy of a divisor `E'` with
the same valuation give log discrepancies `1 + a` and `1 + a(E', Y, Δ)` of `E'`, which agree;
and `a(E', Y, Δ) = q` since Kollár–Mori discrepancies depend only on the valuation. -/
theorem IsDiscrepancy.isDiscrepancy_toRDivisor [PerfectField k] {n : ℕ} {K : Divisor Y}
    {Δ : QDivisor Y} {D : DivisorOver k sY} {q : ℚ} (hq : IsDiscrepancy sY n K Δ D q)
    (E₀ : ProperDivisorOver k sY) (hE₀ : E₀.valuation = D.valuation) :
    Flips.IsDiscrepancy sY n K (QDivisor.toRDivisor Δ) E₀.valuation q := by
  obtain ⟨hX, hK, m, hm, hmC, -⟩ := id hq
  have hQ : (Divisor.toQDivisor K + Δ).IsQCartier :=
    QDivisor.isQCartier_iff_exists_pos.mpr ⟨m, hm, hmC⟩
  have hKc : IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor Δ) := by
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using
      hQ.isCartierCombination_toRDivisor
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX hK hKc E₀
  obtain ⟨E', hE'v, hE'⟩ := ha.exists_isLogDiscrepancy
  obtain ⟨a', ha'⟩ := MMP.Positivity.IsPair.exists_isDiscrepancy hq.isPair hK E'.toDivisorOver
  have h1 := MMP.Threefold.Bridges.IsLogDiscrepancy.unique hE'
    (MMP.Threefold.Bridges.isLogDiscrepancy_one_add_of_isDiscrepancy ha' E'.isProper)
  have hv : E'.toDivisorOver.valuation = D.valuation := hE'v.trans hE₀
  have h2 : a' = q := MMP.Threefold.Mori.ModelIndependence.isDiscrepancy_eq_of_center_eq hv
    (MMP.Threefold.Mori.ModelIndependence.center_eq_of_valuation_eq hX hv) ha' hq
  obtain rfl : a = q := by rw [← h2]; linarith
  exact ha

end MMP.Mori
