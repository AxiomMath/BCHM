module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Recurrent
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyGerm

/-!
# Stability of log terminal models of a plt datum

Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor `K` and
structure morphism `sX`, `S` a prime divisor, `B` an `ℝ`-divisor and `A₀` a `ℚ`-divisor on `X`, and
let `D : BCHM.NonvanishingPltDatum sX n K S B A₀` be a plt datum for `(X, S, B, A₀)`, with ample
divisors `H = D.H` and `A = D.A`, a real number `α = D.α` and birational contractions
`φᵢ = D.φ i : X ⤏ D.Y i`, for `i : Fin D.l`. A rational map `ψ : X ⤏ Z` *agrees with `φᵢ` near `S`*
if the rational map `χ : D.Y i ⤏ Z` with `χ ∘ φᵢ = ψ` restricts to an isomorphism between open
neighbourhoods of the images of `S`. Call a pair `(B', t)` *admissible* if `B'` is an `ℝ`-divisor
supported on `B.support`, `0 < t ≤ 1` and `‖B' - B‖ < α t`; write `Δ(B', t) = S + A + B' + t H`.
An index `i` is *recurrent*, `D.IsRecurrent i`, if for every `δ > 0` some log terminal model of
`K + Δ(B', t)`, for an admissible pair `(B', t)` with `t < δ`, agrees with `φᵢ` near `S`.

There is `δ₀ ∈ (0, 1]` such that for every admissible pair `(B', t)` with `t < δ₀`, every log
terminal model of `K + Δ(B', t)` agrees near `S` with `φᵢ` for some recurrent index `i`.

## Main results

* `BCHM.NonvanishingPltDatum.exists_forall_isLogTerminalModel_exists_isRecurrent`: there is
  `δ₀ ∈ (0, 1]` such that every log terminal model of `K + Δ(B', t)`, for an admissible pair
  `(B', t)` with `t < δ₀`, agrees near `S` with `φᵢ` for some recurrent index `i`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and log
terminal models are taken over `Spec ℂ`. Admissibility of `(B', t)` is `B'.support ⊆ B.support`,
`t ≤ 1` and `‖B' - B‖ < α t`; since `t < δ₀ ≤ 1`, the condition `t ≤ 1` holds and is not assumed.
For a rational map `ψ : X ⤏ Z` to a normal locally noetherian scheme `Z`, agreement near `S` with
`φᵢ` is `BCHM.RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S 1)`, together with nonemptiness
of `D.Y i` and dominance of `D.φ i`; `D.IsRecurrent i` is also defined in terms of
`BCHM.RationalMap.AgreesNear`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5, the non-vanishing theorem for purely log terminal pairs
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor
`K`, and let `D` be a plt datum for a prime divisor `S`, an `ℝ`-divisor `B` and a `ℚ`-divisor `A₀`
on `X`. There is `δ₀ ∈ (0, 1]` such that whenever `B'` is an `ℝ`-divisor with
`B'.support ⊆ B.support`, `t < δ₀`, `‖B' - B‖ < D.α t`, and `ψ : X ⤏ Z` is a log terminal model of
`K + S + D.A + B' + t D.H`, the map `ψ` agrees near `S` with `D.φ i` for some `i` with
`D.IsRecurrent i`. -/
@[mmp "lem_bnv_plt_stable"]
public theorem exists_forall_isLogTerminalModel_exists_isRecurrent {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ (B' : RDivisor X) (t : ℝ), B'.support ⊆ B.support →
        DivisorWithCoeffs.supNorm (B' - B) < D.α * t → t < δ₀ →
        ∀ (Z : Scheme.{0}) [IsLocallyNoetherian Z] [IsNormal Z] (sZ : Z ⟶ Spec (.of ℂ))
          (ψ : X.RationalMap Z),
          RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
            (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ →
          ∃ (i : Fin D.l), D.IsRecurrent i ∧ ∃ (_ : Nonempty (D.Y i)) (_ : (D.φ i).IsDominant),
            RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S (1 : ℝ)) := by
  classical
  have hδ : ∀ i : Fin D.l, ∃ δ : ℝ, 0 < δ ∧ (¬ D.IsRecurrent i →
      ∀ (B' : RDivisor X) (t : ℝ), B'.support ⊆ B.support → t ≤ 1 →
        DivisorWithCoeffs.supNorm (B' - B) < D.α * t → t < δ →
        ∀ (Z : Scheme.{0}) (_ : IsLocallyNoetherian Z) (_ : IsNormal Z) (sZ : Z ⟶ Spec (.of ℂ))
          (ψ : X.RationalMap Z),
          RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
            (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ →
          ∀ (_ : Nonempty (D.Y i)) (_ : (D.φ i).IsDominant),
            ¬ RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S (1 : ℝ))) := by
    intro i
    by_cases hi : D.IsRecurrent i
    · exact ⟨1, one_pos, fun h => absurd hi h⟩
    · unfold IsRecurrent at hi
      push Not at hi
      obtain ⟨δ, hδ, h⟩ := hi
      refine ⟨δ, hδ, fun _ B' t h1 h2 h3 h4 Z hl hn sZ ψ hψ hY hd hag => ?_⟩
      exact h B' t h1 h2 h3 h4 Z hl hn sZ ψ hψ hY hd hag
  choose δ hδpos hδspec using hδ
  set T : Finset ℝ := insert 1 (Finset.univ.image δ) with hT
  have hTne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hTne, ?_, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rw [hT, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨i, _, rfl⟩
    · exact one_pos
    · exact hδpos i
  · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  · intro B' t hB' hnorm ht Z hl hn sZ ψ hψ
    have ht1 : t ≤ 1 :=
      (ht.trans_le (Finset.min'_le _ _ (Finset.mem_insert_self _ _))).le
    obtain ⟨i, hY, hd, hag⟩ :=
      D.exists_agreesNear_of_isLogTerminalModel hB' ht1 hnorm hψ
    refine ⟨i, ?_, hY, hd, hag⟩
    by_contra hrec
    have hti : t < δ i :=
      ht.trans_le (Finset.min'_le _ _ (by
        rw [hT]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    exact hδspec i hrec B' t hB' ht1 hnorm hti Z hl hn sZ ψ hψ hY hd hag

end MMP.BCHM.NonvanishingPltDatum
