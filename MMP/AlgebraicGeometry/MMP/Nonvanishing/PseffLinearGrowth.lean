module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Positivity.NefBigOfAmpleApproximation
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.Birational
public import MMP.AlgebraicGeometry.Dimension.IntegralLocallyOfFiniteType
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.PositivePart
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.PositivePartPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.PositivePartNegativePart
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PseffDegreeNonneg
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PseffDegreeZeroTrivial
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.MovableLinearGrowth

/-!
# Linear growth of twisted sections of pseudo-effective divisors

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` and
`N = N_σ(D)` the negative part of the σ-decomposition of `D`. If `D` is not numerically equivalent
to `N`, then there are a divisor `A₀` on `X`, a rational number `β > 0` and an integer `m₀ ≥ 1`
with `h⁰(X, 𝒪_X(⌊mD⌋ + A₀)) > β m` for every `m ≥ m₀`; that is, the sections of the round-downs
`⌊mD⌋` twisted by `A₀` grow at least linearly in `m`.

## Main results

* `Mori.RDivisor.IsSigmaNegativePart.exists_lt_h0_roundDown_smul_add`: the linear growth of
  `h⁰(X, 𝒪_X(⌊mD⌋ + A₀))` when `D ≢ N_σ(D)`.

## Implementation notes

The hypothesis `N = N_σ(D)` is `Mori.RDivisor.IsSigmaNegativePart`, which contains the
pseudo-effectivity of `D` and the projectivity of `X`. Numerical equivalence is
`Flips.IsWeilNumericallyEquivalentOver` over `Spec ℂ` along the structure morphism `X ⟶ Spec ℂ`,
which only asks that `D - N` be `ℝ`-Cartier and numerically trivial. The round-down is
`Mori.DivisorWithCoeffs.roundDown` and `h⁰(X, 𝒪_X(-))` is `Mori.Divisor.h0`, the `ℂ`-dimension of
the global sections of the divisorial sheaf.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], V.1.12
-/

public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

section Aux

/-- Every point of a smooth variety of dimension `n` has coheight at most `n`. -/
private theorem coheight_le_of_topologicalKrullDim_eq' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] {n : ℕ} (hdim : topologicalKrullDim X = n) (x : X) :
    Order.coheight x ≤ n := by
  haveI : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  haveI : LocallyOfFiniteType sX := inferInstance
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX x
  rw [hdim] at h
  haveI : Nonempty ↑(closure ({x} : Set X)) := ⟨⟨x, subset_closure rfl⟩⟩
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({x} : Set X)) :=
    Stacks.TwistedSheafEuler.topologicalKrullDim_nonneg
  revert h0 h
  generalize topologicalKrullDim (closure ({x} : Set X)) = a
  intro h h0
  induction a using WithBot.recBotCoe with
  | bot => simp at h0
  | coe a =>
    have h' : a + Order.coheight x = n := by exact_mod_cast h
    calc Order.coheight x ≤ a + Order.coheight x := le_add_self
      _ = n := h'

/-- On a variety of dimension `0` there are no prime divisors. -/
private theorem isEmpty_primeDivisor_of_dim_zero {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X]
    (hdim : topologicalKrullDim X = ((0 : ℕ) : WithBot ℕ∞)) : IsEmpty (PrimeDivisor X) :=
  ⟨fun P => by
    have h := coheight_le_of_topologicalKrullDim_eq' (sX := sX) hdim P.genericPoint
    rw [P.coheight_genericPoint] at h
    exact absurd h (by decide)⟩

/-- Monotonicity of `h⁰` in the divisor, for Cartier divisors on a proper variety. -/
private theorem h0_mono {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
    {V W : Divisor X} (hW : W.IsCartier) (hle : V ≤ W) :
    V.h0 ℂ sX ≤ W.h0 ℂ sX := by
  have h1 : (1 : (rationalFunctionsPresheaf X).obj (Opposite.op ⊤)) ∈
      (0 : Divisor X).divisorialSubmodule ⊤ := Divisor.IsDivisorialSection.one le_rfl _
  have hle' : V + (0 : Divisor X) ≤ W := by simpa using hle
  refine Divisor.h0_le_of_add_le (S := 0) (k := ℂ) (sX := sX) hW hle' ⟨1, h1⟩ ?_
  intro h
  have h2 : (1 : (rationalFunctionsPresheaf X).obj (Opposite.op ⊤)) = 0 :=
    congrArg Subtype.val h
  have h3 := congrArg
    (rationalFunctionsEquivFunctionField X ∘ rationalFunctionsPresheafTopEquiv X) h2
  simp at h3

end Aux

/-- **Linear growth of twisted sections.** Let `X` be a smooth projective variety over `ℂ` with
structure morphism `sX`, `D` a pseudo-effective `ℝ`-divisor on `X` and `N = N_σ(D)`. If `D` is
not numerically equivalent to `N`, then there are a divisor `A₀` on `X`, a rational `β > 0` and an
integer `m₀ ≥ 1` such that `h⁰(X, 𝒪_X(⌊mD⌋ + A₀)) > β m` for every `m ≥ m₀`. -/
@[mmp "lem_nud_linear_growth"]
public theorem IsSigmaNegativePart.exists_lt_h0_roundDown_smul_add {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsProper sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {D N : RDivisor X} (hN : D.IsSigmaNegativePart sX N)
    (hDN : ¬ MMP.Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D N) :
    ∃ A₀ : Divisor X, ∃ β : ℚ, 0 < β ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      (β : ℝ) * m < (Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown ((m : ℝ) • D) + A₀) : ℝ) := by
  classical
  haveI hXi : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  haveI : LocallyOfFiniteType sX := inferInstance
  obtain ⟨n, hdim⟩ := exists_topologicalKrullDim_eq_natCast_of_isIntegral sX
  have hcart : ∀ E : Divisor X, E.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    apply hDN
    haveI := isEmpty_primeDivisor_of_dim_zero (sX := sX) hdim
    have hz : D - N = 0 := Finsupp.ext fun P => isEmptyElim P
    show MMP.Flips.IsNumericallyTrivialOver ℂ sX sX (D - N)
    rw [hz]
    refine ⟨⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
      ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, fun C _ => ?_⟩
    exfalso
    have h1 := C.dim_le
    have h2 : topologicalKrullDim C.scheme ≤ topologicalKrullDim X :=
      Topology.IsInducing.topologicalKrullDim_le (f := C.ι) C.ι.isClosedEmbedding.isInducing
    have h3 := C.dim_eq
    rw [h3, hdim] at h2
    exact absurd h2 (by decide)
  obtain ⟨N', ι, H, hι, hιs, hH, hH'⟩ :=
    MMP.Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne sX
      hN.isPseudoEffectiveOver.1
  haveI := hι
  have hPpos : D.IsSigmaPositivePart sX (D - N) := ⟨N, hN, rfl⟩
  have hPp := hPpos.isPseudoEffectiveOver
  have hP0 := hPpos.isSigmaNegativePart_zero
  have hge := hPp.hyperplaneDegree_nonneg sX n hdim hH
  have hne : hyperplaneDegree sX n hdim.le H (D - N) ≠ 0 := fun h0 => hDN (by
    have h := hPp.isWeilNumericallyEquivalentOver_zero_of_hyperplaneDegree_eq_zero hdim hn hH h0
    have e : MMP.Flips.IsNumericallyTrivialOver ℂ sX sX ((D - N) - 0) := h
    rwa [sub_zero] at e)
  have hdeg : 0 < hyperplaneDegree sX n hdim.le H (D - N) := lt_of_le_of_ne hge (Ne.symm hne)
  obtain ⟨A₀, c₀, hA⟩ :=
    IsSigmaNegativePart.exists_mul_hyperplaneDegree_add_le_h0_roundDown hdim hιs hH' hP0 hdeg
  set d := hyperplaneDegree sX n hdim.le H (D - N) with hd
  obtain ⟨q, hq0, hqd⟩ := exists_rat_btwn hdeg
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  refine ⟨A₀, q, hq0', max 1 (⌈-c₀ / (d - q)⌉₊ + 1), le_max_left _ _, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : ⌈-c₀ / (d - q)⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) hm
  have hpos : 0 < d - q := sub_pos.2 hqd
  have hlt : -c₀ / (d - q) < m := by
    have : (⌈-c₀ / (d - q)⌉₊ : ℝ) < m := by
      have : ⌈-c₀ / (d - q)⌉₊ < m := by omega
      exact_mod_cast this
    exact lt_of_le_of_lt (Nat.le_ceil _) this
  have hlt' : -c₀ < m * (d - q) := by
    rw [div_lt_iff₀ hpos] at hlt
    linarith
  have h1 := hA m hm1
  have h2 : (Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown ((m : ℝ) • (D - N)) + A₀) : ℝ) ≤
      (Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown ((m : ℝ) • D) + A₀) : ℝ) := by
    refine Nat.cast_le.2 (h0_mono (hcart _) ?_)
    refine add_le_add_left ?_ _
    intro E
    have hNE : 0 ≤ N.coeff E := hN.nonneg E
    have e1 := DivisorWithCoeffs.coeff_roundDown ((m : ℝ) • (D - N)) E
    have e2 := DivisorWithCoeffs.coeff_roundDown ((m : ℝ) • D) E
    change (DivisorWithCoeffs.roundDown ((m : ℝ) • (D - N))).coeff E ≤
      (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).coeff E
    rw [e1, e2]
    refine Int.floor_mono ?_
    simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_sub, smul_eq_mul]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  nlinarith

end MMP.Mori.RDivisor

end
