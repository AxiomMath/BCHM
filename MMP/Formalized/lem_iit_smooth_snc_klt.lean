module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula

/-!
# Simple normal crossing boundaries with coefficients less than one are Kawamata log terminal

For a smooth variety `X` over a perfect field and an `ℝ`-divisor `Δ = ∑ᵢ bᵢ Bᵢ` on `X`, where
`B₁, …, Bᵣ` are distinct prime components of a simple normal crossing divisor on `X` and
`0 ≤ bᵢ < 1`, `(X, Δ)` is a Kawamata log terminal log variety. `Δ` is a boundary, and `K_X + Δ` is
`ℝ`-Cartier because every Weil divisor on a smooth variety is Cartier. For every divisor `F` over
`X`, `exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor` expresses the log discrepancy of `F` with
respect to `(X, Δ)` as `l + ∑ᵢ nᵢ (1 - bᵢ)` for natural numbers `l`, `nᵢ` with `l + ∑ᵢ nᵢ ≥ 1`; the
log discrepancy of `F` is positive because `1 - bᵢ > 0` for every `i`.

## Main results

* `isKawamataLogTerminal_of_isSNCDivisor`: if `X` is a smooth variety over a perfect field and
  `Δ ≥ 0` is an `ℝ`-divisor with coefficients `< 1` supported on a simple normal crossing divisor,
  then `(X, Δ)` is Kawamata log terminal.

## Implementation notes

[KollarFlips] works over `ℂ` with `ℚ`-divisors as boundaries.
`isKawamataLogTerminal_of_isSNCDivisor` holds over an arbitrary perfect field with `ℝ`-divisors as
boundaries, a `ℚ`-divisor entering through `QDivisor.toRDivisor`. Simple normal crossing divisors
are elements of `Divisor` satisfying `IsSNCDivisor`, and the support of `Δ` is only required to be
contained in the support of a simple normal crossing divisor. `IsKawamataLogTerminal` takes a
canonical divisor as an explicit argument, and `isKawamataLogTerminal_of_isSNCDivisor` holds for
every canonical divisor.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13, 4.12
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- The sum of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_add_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D D' : RDivisor X} (h : IsCartierCombination D)
    (h' : IsCartierCombination D') : IsCartierCombination (D + D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add]

/-- On a smooth scheme every `ℝ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_forall_isCartier_aux {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (hcart : ∀ D : Divisor X, D.IsCartier)
    (D : RDivisor X) : IsCartierCombination D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | add D D' h h' => exact isCartierCombination_add_aux h h'
  | single P r =>
    refine ⟨1, fun _ => r, fun _ => Finsupp.single P 1,
      fun _ => hcart _, ?_⟩
    ext Q
    simp only [← toRDivisor_eq_mapCoeffs, Fin.sum_univ_one,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    by_cases hQ : P = Q
    · subst hQ
      simp [DivisorWithCoeffs.coeff]
    · simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, hQ]

/-- If `X` is a smooth variety over a perfect field `k`, `S` is a simple normal crossing divisor on
`X` and `Δ ≥ 0` is an `ℝ`-divisor supported on `S` with all coefficients `< 1`, then `(X, Δ)` is a
Kawamata log terminal log variety for every canonical divisor `K` of `X`. -/
@[mmp "lem_iit_smooth_snc_klt"]
public theorem isKawamataLogTerminal_of_isSNCDivisor {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : Mori.IsVariety k sX)
    (hsm : IsSmoothScheme sX) {S : Divisor X} (hS : IsSNCDivisor sX S)
    {Δ : RDivisor X} (hΔ : Δ.IsEffective) (hΔS : ∀ P, Δ.coeff P ≠ 0 → P ∈ S.support)
    (hΔ1 : ∀ P, Δ.coeff P < 1) {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) :
    IsKawamataLogTerminal sX n K Δ := by
  classical
  have hXn : IsNormalVariety k sX := ⟨hX, ‹IsNormal X›⟩
  have : AlgebraicGeometry.IsVariety k sX := hX
  have : Smooth sX := MMP.Mori.IsSmoothScheme.smooth hsm
  have : IsSmoothVariety k sX := ⟨⟩
  obtain ⟨hcart, -, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX
  refine ⟨⟨hXn, fun P => ⟨hΔ P, (hΔ1 P).le⟩⟩, hK,
    isCartierCombination_of_forall_isCartier_aux hcart _, ?_⟩
  rintro F ⟨-, ν, rfl⟩ b hb
  have hcodim : 1 ≤ codimension ν.center := by
    rw [ν.center_eq_toDivisorOver_center, MMP.Positivity.DivisorOver.codimension_center]
    exact ENat.one_le_iff_ne_zero.2
      (MMP.Positivity.DivisorOver.coheight_map_genericPoint_ne_zero _)
  obtain ⟨l, m, rfl, -, hm, -, hc⟩ :=
    exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sX hX hsm hS hΔS ν hb
  have hpos : ∀ P ∈ S.support, 0 < 1 - Δ.coeff P := fun P _ => sub_pos.2 (hΔ1 P)
  have hsum_nonneg : 0 ≤ ∑ P ∈ S.support, (m P : ℝ) * (1 - Δ.coeff P) :=
    Finset.sum_nonneg fun P hP => mul_nonneg (Nat.cast_nonneg _) (hpos P hP).le
  have h1 : 1 ≤ l + ∑ P ∈ S.support, m P := by exact_mod_cast hcodim.trans hc
  by_cases hl : 1 ≤ l
  · have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  · have hex : ∃ P ∈ S.support, m P ≠ 0 := by
      by_contra hne
      simp only [not_exists, not_and, not_not] at hne
      have : ∑ P ∈ S.support, m P = 0 := Finset.sum_eq_zero hne
      omega
    obtain ⟨P, hP, hmP⟩ := hex
    have h1m : (1 : ℝ) ≤ m P := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hmP
    have hle : (m P : ℝ) * (1 - Δ.coeff P) ≤ ∑ Q ∈ S.support, (m Q : ℝ) * (1 - Δ.coeff Q) :=
      Finset.single_le_sum (f := fun Q => (m Q : ℝ) * (1 - Δ.coeff Q))
        (fun Q hQ => mul_nonneg (Nat.cast_nonneg _) (hpos Q hQ).le) hP
    have : 0 < (m P : ℝ) * (1 - Δ.coeff P) :=
      mul_pos (by linarith) (hpos P hP)
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    linarith

end MMP.Flips
