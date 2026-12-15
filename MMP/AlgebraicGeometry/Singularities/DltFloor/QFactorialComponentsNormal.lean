module
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.DltFloorComponentsNormal
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.KollarMoriDiscrepancyReal

/-!
# The components of the round down of a `ℚ`-factorial dlt pair are normal

Let `(Y, Γ)` be a divisorially log terminal pair with `Y` `ℚ`-factorial, and let `T` be a
component of `⌊Γ⌋`. Then `T`, with its reduced scheme structure, is normal. Since `Y` is
`ℚ`-factorial, `K_Y + ⌊Γ⌋` is `ℚ`-Cartier, and the pair `(Y, ⌊Γ⌋)` is dlt in the sense of
Kollár–Mori, as its log discrepancies dominate those of `(Y, Γ)`; the components of the round
down of such a pair are normal.

## Main results

* `IsDivisoriallyLogTerminal.isNormal_subscheme_of_coeff_roundDown_ne_zero`: every prime divisor
  occurring in `⌊Γ⌋` is normal.

## Implementation notes

The prime divisor `T` carries its reduced closed subscheme structure `T.idealSheaf.subscheme`.
A component of `⌊Γ⌋` is a prime divisor with nonzero coefficient in
`DivisorWithCoeffs.roundDown Γ`. [BCHM] works over `ℂ`; the statement here is over any
algebraically closed field of characteristic zero.

When `dim Y ≤ 1` a prime divisor is a closed point, hence the spectrum of a field, and is normal.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 5.52
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type} [Field k] {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of k)}
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

/-- On a `ℚ`-factorial variety every integral Weil divisor is `ℚ`-Cartier. -/
private theorem isQCartier_toQDivisor_of_isQFactorial (hY : Fourfold.IsQFactorial sY)
    (M : Divisor Y) : (Divisor.toQDivisor M).IsQCartier := by
  obtain ⟨m, hm, hc⟩ := hY.2 M
  exact ⟨(m : ℤ), by exact_mod_cast hm.ne', (m : ℤ) • M, by simp [map_zsmul], hc⟩

/-- A smooth open subscheme is contained in the smooth locus. -/
public theorem le_smoothLocus_of_isSmoothScheme (U : Y.Opens) (hU : IsSmoothScheme (U.ι ≫ sY)) :
    U ≤ smoothLocus sY := by
  intro x hx
  have hx' : (⟨x, hx⟩ : U) ∈ smoothLocus (U.ι ≫ sY) := by
    unfold IsSmoothScheme at hU
    rw [hU]
    trivial
  rw [smoothLocus_eq_smoothLocus] at hx' ⊢
  have hx2 : (⟨x, hx⟩ : U) ∈ U.ι ⁻¹ᵁ sY.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq]
    exact hx'
  exact hx2

/-- If `Γ` is log smooth on an open `U` and `Δ` has the coefficients `⌊Γ.coeff P⌋`, then `Δ` is
simple normal crossings on `U`. -/
public theorem isSNC_restrictOpen_of_coeff_eq_floor [IsAlgClosed k] [CharZero k]
    {Γ : RDivisor Y} {Δ : QDivisor Y}
    (U : Y.Opens) (hZsm : IsLogSmooth (U.ι ≫ sY) (DivisorWithCoeffs.restrictOpen U Γ))
    (hΔcoeff : ∀ P, Δ.coeff P = ((⌊Γ.coeff P⌋ : ℤ) : ℚ)) :
    (Δ.restrictOpen U).IsSNC (U.ι ≫ sY) := by
  haveI : IsNoetherian Y := {}
  haveI : CompactSpace U :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (U : Set Y))
  have hS := MMP.Flips.IsSNCDivisor.isSNC hZsm.isLogPair.isNormalVariety.1
    hZsm.isSmoothScheme hZsm.isSNCDivisor
  refine hS.of_support_subset ?_
  intro W hW
  rw [Finsupp.mem_support_iff] at hW
  change W ∈
    (MMP.Intersection.reducedDivisorOf (DivisorWithCoeffs.restrictOpen U Γ).support).support
  rw [MMP.Intersection.support_reducedDivisorOf, Finsupp.mem_support_iff]
  intro h0
  apply hW
  have e : (Δ.restrictOpen U) W =
      ((⌊Γ.coeff (OpenWeilRestriction.primeDivisorMap U.ι W)⌋ : ℤ) : ℚ) :=
    hΔcoeff _
  have e2 : Γ.coeff (OpenWeilRestriction.primeDivisorMap U.ι W) = 0 := h0
  rw [e, e2]
  simp

/-- A divisor over `Y` centred in the closed set `Z` has discrepancy `> -1` with respect to a
`ℚ`-divisor `Δ ≤ Γ`, when all such divisors have positive log discrepancy for `Γ`. -/
public theorem neg_one_lt_of_isDiscrepancy_of_center_subset_compl [IsAlgClosed k] [CharZero k]
    {Γ : RDivisor Y} {n : ℕ} {K : Divisor Y} {Δ : QDivisor Y} {Z : Closeds Y}
    (hX : IsNormalVariety k sY) (hK : Divisor.IsCanonicalDivisor sY n K)
    (hKΓ : IsCartierCombination (Divisor.toRDivisor K + Γ)) (hΔle : QDivisor.toRDivisor Δ ≤ Γ)
    {U : Y.Opens} (hU : U = Z.compl)
    (hZpos : ∀ (n : ℕ) (K : Divisor Y) (E : ProperDivisorOver k sY),
      (E.center : Set Y) ⊆ Z → ∀ b : ℝ, IsLogDiscrepancy sY n K Γ E.valuation b → 0 < b)
    (D : DivisorOver k sY) (a : ℚ) (hc : (D.center : Set Y) ⊆ (U : Set Y)ᶜ)
    (ha : MMP.Mori.IsDiscrepancy sY n K Δ D a) : -1 < a := by
  obtain ⟨E₀, hE₀⟩ := MMP.Threefold.Bridges.exists_properDivisorOver_valuation_eq hX D
  have hflips := ha.isDiscrepancy_toRDivisor E₀ hE₀
  obtain ⟨b, hb⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX hK hKΓ E₀
  have hle : b ≤ (a : ℝ) := IsDiscrepancy.le_of_le hb hflips hΔle
  have hcen : (E₀.center : Set Y) ⊆ (Z : Set Y) := by
    rw [Helpers_lem_bcv_add_divisor_avoiding_centres.center_subset_iff_mem Z.isClosed]
    have hv : E₀.toDivisorOver.valuation = D.valuation := hE₀
    rw [MMP.Threefold.Mori.ModelIndependence.center_eq_of_valuation_eq hX hv]
    have := hc (by rw [D.center_eq_closure_genericPoint]; exact subset_closure rfl)
    simpa [hU] using this
  have hpos := hZpos n K E₀ hcen (1 + b) ⟨b, hb, rfl⟩
  have : (-1 : ℝ) < a := by linarith
  exact_mod_cast this

/-- **Components of the round down of a `ℚ`-factorial dlt pair are normal.** If `(Y, Γ)` is a
divisorially log terminal pair over an algebraically closed field of characteristic zero, with `Y`
`ℚ`-factorial, then every prime divisor `T` occurring in `⌊Γ⌋` is normal with its reduced scheme
structure. -/
@[mmp "lem_bnv_dlt_floor_normal"]
public theorem IsDivisoriallyLogTerminal.isNormal_subscheme_of_coeff_roundDown_ne_zero
    [IsAlgClosed k] [CharZero k] {Γ : RDivisor Y} (h : IsDivisoriallyLogTerminal sY Γ)
    (hY : Fourfold.IsQFactorial sY) (T : Mori.PrimeDivisor Y)
    (hT : (DivisorWithCoeffs.roundDown Γ).coeff T ≠ 0) :
    IsNormal T.idealSheaf.subscheme := by
  classical
  obtain ⟨⟨hX, hΓ0, n, K, hK, hKΓ⟩, hbd, Z, hZsm, hZpos⟩ := h
  have hn : topologicalKrullDim Y = n := hK.topologicalKrullDim_eq
  by_cases h2 : 2 ≤ n
  swap
  · refine AlgebraicGeometry.PrimeDivisor.isNormal_subscheme_of_topologicalKrullDim_le_one ?_ T
    rw [hn]
    exact_mod_cast (by omega : n ≤ 1)
  set Δ : QDivisor Y := Divisor.toQDivisor (DivisorWithCoeffs.roundDown Γ) with hΔdef
  have hΔcoeff : ∀ P, Δ.coeff P = ((⌊Γ.coeff P⌋ : ℤ) : ℚ) := fun P => by
    rw [hΔdef, Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_roundDown]
  have hQΔ : (Divisor.toQDivisor K + Δ).IsQCartier := by
    rw [hΔdef, ← map_add]
    exact isQCartier_toQDivisor_of_isQFactorial hY _
  have hΔle : QDivisor.toRDivisor Δ ≤ Γ := by
    intro P
    have e : (QDivisor.toRDivisor Δ) P = ((Δ.coeff P : ℚ) : ℝ) := QDivisor.coeff_toRDivisor Δ P
    rw [e, hΔcoeff]
    push_cast
    exact Int.floor_le (Γ.coeff P)
  have hcoef : ∀ P, 0 ≤ Δ.coeff P ∧ Δ.coeff P ≤ 1 := fun P => by
    rw [hΔcoeff]
    obtain ⟨h0, h1⟩ := hbd P
    constructor
    · exact_mod_cast Int.floor_nonneg.mpr h0
    · have : ⌊Γ.coeff P⌋ ≤ 1 := (Int.floor_mono h1).trans (by simp)
      exact_mod_cast this
  set U : Y.Opens := (Z.compl : Y.Opens) with hU
  have hdlt : MMP.Mori.IsDltPair sY n K Δ :=
    ⟨⟨hX, hK, hQΔ⟩, hcoef, U, le_smoothLocus_of_isSmoothScheme U hZsm.isSmoothScheme,
      isSNC_restrictOpen_of_coeff_eq_floor U hZsm hΔcoeff,
      neg_one_lt_of_isDiscrepancy_of_center_subset_compl hX hK hKΓ hΔle hU hZpos⟩
  have hΔ0 : 0 ≤ Δ := fun P => (hcoef P).1
  refine hdlt.isNormal_subscheme_of_coeff_roundDown_ne_zero h2 hΔ0 T ?_
  rw [DivisorWithCoeffs.coeff_roundDown, hΔcoeff, Int.floor_intCast]
  rwa [DivisorWithCoeffs.coeff_roundDown] at hT

end MMP.BCHM
