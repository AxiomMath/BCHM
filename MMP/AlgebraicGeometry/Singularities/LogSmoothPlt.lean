module
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentre
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentreCoefficients
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentreStratum
public import MMP.AlgebraicGeometry.Dimension.LocallyOfFiniteType

/-!
# Log smooth pairs with reduced part at most one prime divisor are plt

A log smooth log pair `(X, Δ)` over a perfect field, with `Δ` a boundary and with round-down `⌊Δ⌋`
either `0` or a prime divisor, is purely log terminal: every exceptional divisor over `X` has
positive log discrepancy with respect to `(X, Δ)`.

## Main results

* `BCHM.IsLogSmooth.isPurelyLogTerminal`: a log smooth pair `(X, Δ)` with `Δ` a boundary and
  `⌊Δ⌋` zero or a prime divisor is plt.

## Implementation notes

The round-down `⌊Δ⌋` is `Mori.DivisorWithCoeffs.roundDown Δ`, and the condition that `⌊Δ⌋` is a
prime divisor is stated as `⌊Δ⌋ = Finsupp.single S 1` for a prime divisor `S` of `X`. The base
field `k` is an arbitrary perfect field rather than `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- If `d + c = n` and `d + 2 ≤ n` in `WithBot ℕ∞`, then `2 ≤ c`. -/
private theorem two_le_of_add_eq_natCast {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ} (h : d + c = n)
    (h2 : d + 2 ≤ n) : 2 ≤ c := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + c = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_add, top_add]
      rw [this] at h
      exact ENat.top_ne_natCast n (WithBot.coe_injective h)
    | coe d =>
      induction c using ENat.recTopCoe with
      | top => exact le_top
      | coe c =>
        have h' : d + c = n := by exact_mod_cast h
        have h2' : d + 2 ≤ n := by
          rw [show ((d : ℕ∞) : WithBot ℕ∞) + 2 = (((d + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) from rfl,
            show (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe,
            Nat.cast_le] at h2
          exact h2
        exact_mod_cast (show 2 ≤ c by omega)

/-- A divisor over `X` whose centre is the support of a prime divisor of `X` is not exceptional. -/
private theorem not_isExceptional_of_center_eq_support {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [CompactSpace X] [LocallyOfFiniteType sX]
    (S : Mori.PrimeDivisor X) (E : ProperDivisorOver k sX)
    (h : ((E.center : TopologicalSpace.IrreducibleCloseds X) : Set X) = S.support) :
    ¬ E.IsExceptional := by
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType sX
  intro hE
  unfold ProperDivisorOver.IsExceptional at hE
  have hd := topologicalKrullDim_closure_singleton_add_coheight sX S.genericPoint
  rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure, hn, S.coheight_genericPoint] at hd
  rw [h, hn] at hE
  have := two_le_of_add_eq_natCast hd hE
  exact absurd this (by decide)

/-- **Log smooth pairs with `⌊Δ⌋` zero or prime are plt.** A log smooth log pair `(X, Δ)` over a
perfect field, with `Δ` a boundary and `⌊Δ⌋` equal to `0` or to a prime divisor, is purely log
terminal. -/
@[mmp "lem_bnv_log_smooth_plt"]
public theorem IsLogSmooth.isPurelyLogTerminal {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Δ : RDivisor X} (hΔ : IsLogSmooth sX Δ)
    (hB : IsBoundary Δ)
    (hrd : DivisorWithCoeffs.roundDown Δ = 0 ∨
      ∃ S : Mori.PrimeDivisor X, DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1) :
    IsPurelyLogTerminal sX Δ := by
  classical
  refine ⟨hΔ.isLogPair, hB, ?_⟩
  intro n K E hE b hb
  by_contra hb0
  have hb0 : b ≤ 0 := not_lt.mp hb0
  have hΔ1 : ∀ P, Δ.coeff P ≤ 1 := fun P => (hB P).2
  obtain ⟨P₀, hP₀, hP₀c⟩ :=
    hΔ.exists_coeff_eq_one_of_isLogDiscrepancy_nonpos hΔ1 E hb hb0
  have hfloor : ∀ P : Mori.PrimeDivisor X, Δ.coeff P = 1 →
      (DivisorWithCoeffs.roundDown Δ).coeff P = 1 := fun P hP => by
    rw [DivisorWithCoeffs.coeff_roundDown, hP]; simp
  rcases hrd with h0 | ⟨S, hS⟩
  · have := hfloor P₀ hP₀
    rw [h0] at this
    simp at this
  · have hsub : ∀ P : Mori.PrimeDivisor X, Δ.coeff P ≠ 0 →
        (E.center : Set X) ⊆ P.support → P = S := fun P hP hPc => by
      have h1 := hΔ.coeff_eq_one_of_isLogDiscrepancy_nonpos hΔ1 E hb hb0 hP hPc
      have := hfloor P h1
      rw [hS, DivisorWithCoeffs.coeff_apply, Finsupp.single_apply] at this
      by_contra hne
      rw [if_neg (Ne.symm hne)] at this
      simp at this
    have hP₀S : P₀ = S := hsub P₀ (by rw [hP₀]; exact one_ne_zero) hP₀c
    subst hP₀S
    have key := hΔ.maximal_center_subset_iInter_of_isLogDiscrepancy_nonpos hΔ1 E hb hb0
    have hset : {P : Mori.PrimeDivisor X | Δ.coeff P ≠ 0 ∧ (E.center : Set X) ⊆ P.support} =
        {P₀} := by
      ext P
      refine ⟨fun hP => hsub P hP.1 hP.2, fun hP => ?_⟩
      rw [Set.mem_singleton_iff] at hP
      subst hP
      exact ⟨by rw [hP₀]; exact one_ne_zero, hP₀c⟩
    rw [hset] at key
    simp only [Set.mem_singleton_iff, Set.iInter_iInter_eq_left] at key
    have hirr : IsIrreducible (P₀.support : Set X) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact isIrreducible_singleton.closure
    have hle := key.2 (y := P₀.support) ⟨hirr, subset_rfl⟩ hP₀c
    exact not_isExceptional_of_center_eq_support P₀ E (Set.Subset.antisymm hP₀c hle) hE

end MMP.BCHM
