module

public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentre
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
# Log smooth pairs with zero round-down are klt

A log pair `(X, Δ)` such that `X` is smooth, `Supp Δ` is a simple normal crossing divisor and
`⌊Δ⌋ = 0` is Kawamata log terminal.

Every prime divisor on a smooth scheme is Cartier
(`Threefold.Mori.isCartier_single_of_isSmoothScheme`), so `K_X + Δ` is `ℝ`-Cartier. If a divisor
`F` over `X` has log discrepancy `a_ℓ(F, X, Δ) ≤ 0`, then its center lies in a prime divisor along
which `Δ` has coefficient one (`BCHM.IsLogSmooth.exists_coeff_eq_one_of_isLogDiscrepancy_nonpos`).
Since `Δ ≥ 0` and `⌊Δ⌋ = 0`, every coefficient of `Δ` is less than one, so every divisor over `X`
has positive log discrepancy.

## Main results

* `BCHM.IsLogSmooth.isKawamataLogTerminal`: a log smooth log pair `(X, Δ)` with `⌊Δ⌋ = 0` is klt
  with respect to every canonical divisor `K_X`.

## Implementation notes

In [BCHM] varieties are defined over `ℂ`. In `BCHM.IsLogSmooth.isKawamataLogTerminal`, `X` is an
integral normal scheme over a perfect field `k`, with structure morphism `sX : X ⟶ Spec k`. The
predicate `Flips.IsKawamataLogTerminal sX n K Δ` takes a divisor `K` with
`K.IsCanonicalDivisor sX n`, where `n` is the dimension of `X`, and
`BCHM.IsLogSmooth.isKawamataLogTerminal` holds for every canonical divisor `K`. Neither the
condition that `Δ` is a boundary, which follows from `Δ ≥ 0` and `⌊Δ⌋ = 0`, nor the condition that
`K_X + Δ` is `ℝ`-Cartier, which follows from the smoothness of `X`, is a hypothesis of
`BCHM.IsLogSmooth.isKawamataLogTerminal`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A log smooth log pair `(X, Δ)` with `⌊Δ⌋ = 0` is Kawamata log terminal, with respect to any
canonical divisor `K` of `X`. -/
@[mmp "lem_bnv_log_smooth_klt"]
public theorem IsLogSmooth.isKawamataLogTerminal [PerfectField k] {Δ : RDivisor X}
    (hΔ : IsLogSmooth sX Δ) (hΔ0 : DivisorWithCoeffs.roundDown Δ = 0) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    IsKawamataLogTerminal sX n K Δ := by
  classical
  have hcart : ∀ D : Divisor X, D.IsCartier := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => exact Divisor.isCartier_zero
    | add f g hf hg => exact hf.add hg
    | single E m =>
      have := (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hΔ.isSmoothScheme E).zsmul m
      simpa [Finsupp.smul_single] using this
  have hlt : ∀ P, Δ.coeff P < 1 := by
    intro P
    have h := DivisorWithCoeffs.coeff_roundDown Δ P
    rw [hΔ0] at h
    have h0 : (0 : DivisorWithCoeffs ℤ X).coeff P = 0 := rfl
    rw [h0] at h
    have := (Int.floor_eq_zero_iff (a := Δ.coeff P)).1 h.symm
    exact this.2
  have hbd : MMP.Flips.IsBoundary Δ := fun P => ⟨hΔ.isLogPair.isEffective P, (hlt P).le⟩
  refine ⟨⟨hΔ.isLogPair.isNormalVariety, hbd⟩, hK,
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart _, ?_⟩
  intro F _ b hb
  by_contra hneg
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨-, -, -, E, -, -, -, -, hEF, -⟩ := id ha
  have hbE : IsLogDiscrepancy sX n K Δ E.valuation (1 + a) := by
    rw [hEF]; exact ⟨a, ha, rfl⟩
  obtain ⟨P, hP, -⟩ := hΔ.exists_coeff_eq_one_of_isLogDiscrepancy_nonpos (fun P => (hbd P).2) E
    hbE (not_lt.1 hneg)
  exact absurd hP (hlt P).ne

end MMP.BCHM
