module
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec

/-!
# The adjoint divisor of `Φ_t` for an unbounded datum

Let `X` be a variety with canonical divisor `K_X`, let `Δ = A + B` with `A` a `ℚ`-divisor and `B`
an `ℝ`-divisor, and let `k` be an integer with `kA` integral. An unbounded datum
`D : BCHM.UnboundedDatum` for `(X, Δ, k)` along a log resolution `π : Y ⟶ X` provides an integer
`m ≥ 1`, a divisor `H ∼_ℝ m(K_X + Δ) + A`, an exceptional divisor `F'` on `Y`, rationals `ε` and
`η`, and a divisor `C ∼_ℚ π^*A' - ηF'`, where `A' = (ε/m)A`. For `t ∈ [0, m]` let
`Δ_t = ((m - t)/m)A + B + (t/m)H`, let `Θ_t` be the crepant boundary with
`K_Y + Θ_t = π^*(K_X + Δ_t)`, let `Ψ_t = Θ_t⁺` and `E_t = Θ_t⁻`, let `(π^*A')_exc` be the part
of `π^*A'` supported on `π`-exceptional primes, and let
`Φ_t = C + Ψ_t + (π^*A')_exc + ηF' - π^*A'`. Then
`K_Y + Φ_t ∼_ℝ (t + 1)π^*(K_X + Δ) + E_t + (π^*A')_exc`.

## Main results

* `BCHM.UnboundedDatum.rLinearlyEquivalent_KY_add_Φ`: for `t ∈ [0, m]`,
  `K_Y + Φ_t ∼_ℝ (t + 1)π^*(K_X + Δ) + E_t + (π^*A')_exc`.

## Implementation notes

In [BCHM] the divisor `Φ_t` is considered only for `t ∈ [0, m - ε]`; the linear equivalence
holds for every `t ∈ [0, m]`, since it only needs `Θ_t` to be the crepant boundary of `Δ_t`. The
pull-back `π^*(K_X + Δ)` is the field `BCHM.UnboundedDatum.pullbackKΔ`, the divisor `Θ_t` is
`D.Θ t`, and `E_t` is the negative part `(D.Θ t)⁻`.

## References

* [BCHM] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of 𝕜)}
  [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The `ℝ`-span of the principal divisors. -/
private noncomputable def principalSpan (Z : Scheme.{u}) [IsLocallyNoetherian Z] [CompactSpace Z]
    [IsNormal Z] : Submodule ℝ (RDivisor Z) :=
  Submodule.span ℝ (Set.range fun φ : (RationalFunctions Z)ˣ =>
    Divisor.toRDivisor (principalDivisor φ))

private theorem exists_sum_of_mem_principalSpan {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [CompactSpace Z] [IsNormal Z] {x : RDivisor Z} (hx : x ∈ principalSpan Z) :
    ∃ (k : ℕ) (r : Fin k → ℝ) (φ : Fin k → (RationalFunctions Z)ˣ),
      x = ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, rfl⟩ := hx
    exact ⟨1, fun _ => 1, fun _ => φ, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, r, φ, rfl⟩ := hx
    obtain ⟨l, s, ψ, rfl⟩ := hy
    refine ⟨k + l, Fin.append r s, Fin.append φ ψ, ?_⟩
    rw [Fin.sum_univ_add]
    simp
  | smul a x _ hx =>
    obtain ⟨k, r, φ, rfl⟩ := hx
    refine ⟨k, fun i => a * r i, φ, ?_⟩
    rw [Finset.smul_sum]
    simp [mul_smul]

private theorem rLinearlyEquivalent_iff_mem {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [CompactSpace Z] [IsNormal Z] {D D' : RDivisor Z} :
    D.RLinearlyEquivalent D' ↔ D - D' ∈ principalSpan Z := by
  refine ⟨?_, exists_sum_of_mem_principalSpan⟩
  rintro ⟨k, r, φ, h⟩
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ i, rfl⟩)

private theorem mem_principalSpan_of_qLinearlyEquivalent {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [CompactSpace Z] [IsNormal Z] {D D' : RDivisor Z} (h : D.QLinearlyEquivalent D') :
    D - D' ∈ principalSpan Z := by
  obtain ⟨k, q, φ, h⟩ := h
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ i, rfl⟩)

/-- For an unbounded datum `D` along `π : Y ⟶ X` and `t ∈ [0, D.m]`, the divisor `D.KY + D.Φ t` is
`ℝ`-linearly equivalent to `(t + 1) • D.pullbackKΔ + (D.Θ t)⁻ + D.pullbackA'Exc`, that is,
`K_Y + Φ_t ∼_ℝ (t + 1)π^*(K_X + Δ) + Θ_t⁻ + (π^*A')_exc`. -/
@[mmp "lem_bnv_unbounded_linear"]
public theorem UnboundedDatum.rLinearlyEquivalent_KY_add_Φ {n : ℕ} {K : Divisor X}
    {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X} {π : Y ⟶ X}
    [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.m) :
    (Divisor.toRDivisor D.KY + D.Φ t).RLinearlyEquivalent
      ((t + 1) • D.pullbackKΔ + (D.Θ t)⁻ + D.pullbackA'Exc) := by
  classical
  have hm : (D.m : ℝ) ≠ 0 := by
    have := D.one_le_m
    positivity
  have h1 : ((t + 1) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)) -
      (Divisor.toRDivisor K + ((((D.m : ℝ) - t) / D.m) • QDivisor.toRDivisor A + B +
        (t / D.m) • D.H))) ∈ principalSpan X := by
    have hH := rLinearlyEquivalent_iff_mem.1 D.rLinearlyEquivalent_H
    have := Submodule.smul_mem _ (-(t / D.m)) hH
    convert this using 1
    match_scalars <;> field_simp <;> ring
  have hX : ((t + 1) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B))).RLinearlyEquivalentOver
      sX (Divisor.toRDivisor K + ((((D.m : ℝ) - t) / D.m) • QDivisor.toRDivisor A + B +
        (t / D.m) • D.H)) :=
    (RDivisor.rLinearlyEquivalentOver_spec_iff sX _ _).2 (rLinearlyEquivalent_iff_mem.2 h1)
  have hG : IsRCartierPullback π ((t + 1) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)))
      ((t + 1) • D.pullbackKΔ) :=
    MMP.Fourfold.isRCartierPullback_smul _ D.isRCartierPullback_pullbackKΔ
  have hG' : IsRCartierPullback π (Divisor.toRDivisor K + ((((D.m : ℝ) - t) / D.m) •
      QDivisor.toRDivisor A + B + (t / D.m) • D.H)) (Divisor.toRDivisor D.KY + D.Θ t) := by
    have := (D.isCrepantBoundaryWith_Θ t ht).2.2
    rwa [D.formDivisor_σ, ← D.KY_eq] at this
  have hY := RDivisor.RLinearlyEquivalentOver.pullback hX hG hG'
  have h2 := rLinearlyEquivalent_iff_mem.1
    ((RDivisor.rLinearlyEquivalentOver_spec_iff (π ≫ sX) _ _).1 hY)
  have h2' : (t + 1) • D.pullbackKΔ - (Divisor.toRDivisor D.KY + ((D.Θ t)⁺ - (D.Θ t)⁻)) ∈
      principalSpan Y := by
    rwa [posPart_sub_negPart]
  have h3 := mem_principalSpan_of_qLinearlyEquivalent D.qLinearlyEquivalent_C
  rw [rLinearlyEquivalent_iff_mem]
  have := (principalSpan Y).add_mem ((principalSpan Y).neg_mem h2') h3
  convert this using 1
  rw [D.Φ_eq, D.R_eq]
  module

end MMP.BCHM
