module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective

/-!
# Pseudo-effectivity over a base under `∼_{ℝ,U}` and positive scaling

Let `π : X ⟶ U` be a morphism from a normal complex variety `X` to a quasi-projective complex
variety `U`, let `D` be an `ℝ`-divisor on `X` which is pseudo-effective over `U`, let `c > 0` be
a real number and let `D'` be an `ℝ`-divisor with `D' ∼_{ℝ,U} c D`. Then `D'` is
pseudo-effective over `U`.

## Main results

* `RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalentOver_smul`: an `ℝ`-divisor
  `ℝ`-linearly equivalent over `U` to a positive multiple of a divisor pseudo-effective over `U`
  is pseudo-effective over `U`.

## Implementation notes

Varieties are over `ℂ`, so the schemes live in `Scheme.{0}`. The variety `X` is
`Mori.IsVariety ℂ sX`, with normality, local Noetherianity, quasi-compactness and irreducibility
as instances, since the predicates on divisors are stated under them. In [BCHM], `X` and `U` are
normal projective varieties; the statement
`RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalentOver_smul` assumes only that `U` is
quasi-projective, and not that `U` is normal. Projectivity of `π` is part of
`RDivisor.IsPseudoEffectiveOver`, and `π` is a morphism over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

section Helpers

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_refl_aux (π : X ⟶ U) (D : RDivisor X) : D.RLinearlyEquivalentOver π D :=
  ⟨0, 0, fun _ => 0, fun i => i.elim0, fun _ => 0, fun i => i.elim0,
    fun i => i.elim0, by simp⟩

private theorem rLE_congr_sub_aux {π : X ⟶ U} {D E D' E' : RDivisor X} (h : D - E = D' - E')
    (h1 : D.RLinearlyEquivalentOver π E) : D'.RLinearlyEquivalentOver π E' := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h1
  exact ⟨k, l, r, φ, s, L, hL, by rw [← h, he]⟩

private theorem rLE_add_aux {π : X ⟶ U} {D E D' E' : RDivisor X}
    (h1 : D.RLinearlyEquivalentOver π E) (h2 : D'.RLinearlyEquivalentOver π E') :
    (D + D').RLinearlyEquivalentOver π (E + E') := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', he'⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s',
    Fin.append L L', ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hL i
    · simpa using hL' i
  · have : D + D' - (E + E') = (D - E) + (D' - E') := by abel
    rw [this, he, he']
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

private theorem rLE_trans_aux {π : X ⟶ U} {D E F : RDivisor X}
    (h1 : D.RLinearlyEquivalentOver π E) (h2 : E.RLinearlyEquivalentOver π F) :
    D.RLinearlyEquivalentOver π F :=
  rLE_congr_sub_aux (by abel) (rLE_add_aux h1 h2)

private theorem rLE_smul_aux {π : X ⟶ U} {D E : RDivisor X} (c : ℝ)
    (h1 : D.RLinearlyEquivalentOver π E) :
    (c • D).RLinearlyEquivalentOver π (c • E) := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h1
  refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, hL, ?_⟩
  rw [← smul_sub, he, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]

end Helpers

/-- **Pseudo-effectivity over `U` is invariant under `∼_{ℝ,U}` and positive scaling.** Let
`π : X ⟶ U` be a morphism over `ℂ` from a normal complex variety `X` to a quasi-projective
complex variety `U`, `D` an `ℝ`-divisor on `X` pseudo-effective over `U`, `c > 0` and `D'` an
`ℝ`-divisor with `D' ∼_{ℝ,U} c D`. Then `D'` is pseudo-effective over `U`. -/
@[mmp "lem_bfm_pseff_linear"]
public theorem IsPseudoEffectiveOver.of_rLinearlyEquivalentOver_smul {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] [IrreducibleSpace X] (hX : IsVariety ℂ sX)
    (hU : IsQuasiProjectiveVariety ℂ sU) {π : X ⟶ U} (hπ : π ≫ sU = sX) {D D' : RDivisor X}
    (hD : D.IsPseudoEffectiveOver π) {c : ℝ} (hc : 0 < c)
    (hD' : D'.RLinearlyEquivalentOver π (c • D)) : D'.IsPseudoEffectiveOver π := by
  haveI : IsDominant π := hD.isDominant
  haveI : IsIntegral X := hX.toIsIntegral
  refine ⟨hD.1, fun A hA ε hε => ?_⟩
  have hbig : IsBigOver π (D + (ε / c) • A) := hD.2 A hA _ (div_pos hε hc)
  obtain ⟨A₁, -, hA₁, B₁, hB₁, hlin⟩ :=
    IsBigOver.exists_isRelativelyAmple_add_nonneg hX hU hπ hbig
  have hlin2 := rLE_smul_aux c hlin
  have hsm : c • (D + (ε / c) • A) = c • D + ε • A := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hc.ne']
  rw [hsm, smul_add] at hlin2
  have hlin3 := rLE_trans_aux (rLE_add_aux hD' (rLE_refl_aux π (ε • A))) hlin2
  refine isBigOver_of_rLinearlyEquivalentOver_add (k := ℂ) hU.toIsVariety π hD.1
    (A := c • QDivisor.toRDivisor A₁) (B := c • B₁) ?_ ?_ hlin3
  · obtain ⟨m, r, L, hm, hr, hL, he⟩ := hA₁
    refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
    rw [he, Finset.smul_sum]
    simp only [smul_smul]
  · exact smul_nonneg hc.le hB₁

end MMP.Mori.RDivisor
