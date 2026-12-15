module
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic

/-!
# Unbounded data

Let `X` be a smooth projective variety of dimension `n ≥ 1` over a field `𝕜`, with a canonical
divisor `K_X`, and let `Δ = A + B` with `A ≥ 0` an ample `ℚ`-divisor and `B ≥ 0`, such that
`(X, Δ)` is log smooth with all coefficients `< 1` and `K_X + Δ` is pseudo-effective; let `k ≥ 1`
be an integer with `kA` integral. An *unbounded datum* for `(X, Δ, k)` is a tuple
`(m, x, H, π, F', ε, η, C)` consisting of

1. an integer `m ≥ 1` with `h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + kA)) > binom(kn + n, n)`;
2. a closed point `x ∉ Supp A` such that `σ_E(K_X + Δ) = 0` for every divisor `E` over `X` whose
   center contains `x`;
3. an `ℝ`-divisor `H ≥ 0` with `H ∼_ℝ m(K_X + Δ) + A` and `mult_x H > n`;
4. a projective log resolution `π : Y ⟶ X` of `(X, Supp(Δ + H))` with `Y` smooth projective,
   `K_X = div_X(σ)` and `K_Y = div_Y(π^*σ)` for a rational top form `σ`, and an effective Cartier
   divisor `F'` on `Y` with `π`-exceptional components and `-F'` `π`-ample; `Σ_Y` is the reduced
   divisor whose components are those of `π⁻¹_* Supp(Δ + H)` and the `π`-exceptional primes;
5. a rational `0 < ε < m` with `(1 - ε/m) mult_x H > n` and all coefficients of
   `Ψ₀ + (π^*A')_exc` smaller than `1`, where `A' = (ε/m)A`;
6. a rational `η > 0` with `π^*A' - ηF'` ample and all coefficients of
   `Ψ₀ + (π^*A')_exc + ηF'` smaller than `1`;
7. `C = (1/c)C'` with an integer `c ≥ 2` and a reduced divisor `C'`, `C` ample,
   `C ∼_ℚ π^*A' - ηF'`, no component of `C'` a component of `Σ_Y` or a prime `P` with
   `σ_P(π^*(K_X + Δ)) > 0`, and `C' + Σ_Y` snc.

Here, for `t ∈ [0, m]`, `Δ_t = ((m - t)/m)A + B + (t/m)H`, `Θ_t` is the crepant boundary with
`K_Y + Θ_t = π^*(K_X + Δ_t)`, and `Ψ_t = Θ_t⁺`, `E_t = Θ_t⁻` are its boundary and exceptional
parts. For `t ∈ [0, m - ε]` the datum defines
`R_t = Ψ_t + (π^*A')_exc + ηF' - π^*A'`, `Φ_t = C + R_t`,
`N_t = (t + 1)N_σ(π^*(K_X + Δ)) + E_t + (π^*A')_exc` and `Γ_t = Φ_t - Φ_t ⊓ N_t`.

## Main definitions

* `BCHM.UnboundedDatum`: an unbounded datum for `(X, Δ, k)` along a morphism `π : Y ⟶ X`.

## Implementation notes

The resolution `π : Y ⟶ X` is a parameter of the structure rather than a field, so that the
instances on `Y` (locally Noetherian, normal, quasi-compact, a variety over `𝕜` through
`π ≫ sX`) and the dominance of `π` are available to the predicates on `Y`; a datum in the sense of
[BCHM] is a morphism `π` together with an `UnboundedDatum` along it. The integral divisor `kA`
is the parameter `L`, which in applications satisfies `Divisor.toQDivisor L = k • A`. The setting
hypotheses on `(X, Δ, k)` (smoothness and projectivity of `X`, `n ≥ 1`, ampleness of `A`,
`B ≥ 0`, log smoothness of `(X, Δ)`, the bound on its coefficients, pseudo-effectivity of
`K_X + Δ`) constrain the parameters, not the datum, and are hypotheses of the results about it.

The pull-backs of `ℝ`-Cartier divisors are relations (`Flips.IsRCartierPullback`), as are
crepant boundaries (`Flips.IsCrepantBoundaryWith`) and negative parts
(`Mori.RDivisor.IsSigmaNegativePart`); the divisors `π^*A'`, `π^*(K_X + Δ)`, `Θ_t` and
`N_σ(π^*(K_X + Δ))` are therefore fields, characterized by these relations (each determines its
divisor). The divisors `K_Y`, `(π^*A')_exc` (the part of `π^*A'` supported on `π`-exceptional
primes), `C`, `R_t`, `Φ_t`, `N_t` and `Γ_t` are fields with their defining equations. The divisor
`Σ_Y` is the field `S`, the reduced divisor of `Flips.IsLogResolution` for the boundary
`Supp(Δ + H)`. Positive and negative parts are Mathlib's `posPart` and `negPart`, and the
coefficientwise minimum is the lattice infimum `⊓` of finitely supported functions. Ampleness of
`ℝ`-divisors on `Y` is `Flips.IsRelativelyAmple` over `Spec 𝕜`. The base field is an arbitrary
field `𝕜`; [BCHM] works over `ℂ`.

## References

* [BCHM] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of 𝕜))
  [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

open scoped Classical in
/-- An *unbounded datum* for `(X, Δ, k)`, `Δ = A + B`, along a morphism `π : Y ⟶ X`, where `X`
has dimension `n` and canonical divisor `K`, and `L` is the integral divisor `kA`: an integer
`m ≥ 1` with `h⁰(⌊mk(K + Δ)⌋ + L) > binom(kn + n, n)`, a closed point `x ∉ Supp A` at which
`σ_E(K + Δ) = 0` for every divisor `E` over `X` with `x ∈ center E`, a divisor
`H ∼_ℝ m(K + Δ) + A`, `H ≥ 0`, with `mult_x H > n`, the structure of a projective log resolution
of `(X, Supp(Δ + H))` on `π` with an anti-ample effective exceptional Cartier divisor `F'`,
rationals `0 < ε < m` and `η > 0` bounding the coefficients of `Ψ₀ + (π^*A')_exc + ηF'` below `1`
with `π^*A' - ηF'` ample, and an ample divisor `C = (1/c)C' ∼_ℚ π^*A' - ηF'` with `C' + Σ_Y`
snc, together with the divisors `Θ_t`, `R_t`, `Φ_t`, `N_t`, `Γ_t` they determine. -/
@[mmp "def_bnv_unbounded_datum"]
public structure UnboundedDatum (n : ℕ) (K : Divisor X) (A : QDivisor X) (B : RDivisor X)
    (k : ℕ) (L : Divisor X) (π : Y ⟶ X) [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)]
    [IsDominant π] where
  /-- The integer `m`. -/
  m : ℕ
  /-- `m ≥ 1`. -/
  one_le_m : 1 ≤ m
  /-- (1) `h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + kA)) > binom(kn + n, n)`. -/
  choose_lt_h0 : (k * n + n).choose n < Divisor.h0 𝕜 sX
    (DivisorWithCoeffs.roundDown (((m : ℝ) * k) •
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B))) + L)
  /-- The point `x`. -/
  x : X
  /-- (2) `x` is a closed point. -/
  isClosed_x : IsClosed ({x} : Set X)
  /-- (2) `x ∉ Supp A`. -/
  x_notMem_supp : x ∉ (A.supp : Set X)
  /-- (2) `σ_E(K_X + Δ) = 0` for every divisor `E` over `X` whose center contains `x`. -/
  sigma_eq_zero : ∀ E : DivisorOver 𝕜 sX, x ∈ (E.center : Set X) →
    E.sigma (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)) = 0
  /-- The divisor `H`. -/
  H : RDivisor X
  /-- (3) `H ≥ 0`. -/
  H_nonneg : 0 ≤ H
  /-- (3) `H ∼_ℝ m(K_X + Δ) + A`. -/
  rLinearlyEquivalent_H : H.RLinearlyEquivalent
    ((m : ℝ) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)) + QDivisor.toRDivisor A)
  /-- (3) `mult_x H > n`. -/
  lt_multiplicityAt_H : (n : ℝ) < H.multiplicityAt x
  /-- (4) `π` is birational. -/
  isBirationalMorphism : IsBirationalMorphism π
  /-- (4) `π` is a log resolution of `(X, Supp(Δ + H))`. -/
  isLogResolution : IsLogResolution sX
    (Divisor.toRDivisor (MMP.Intersection.reducedDivisor (QDivisor.toRDivisor A + B + H))) π
  /-- (4) `π` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective π
  /-- (4) `Y` is projective. -/
  isGrothendieckProjective_comp : IsGrothendieckProjective (π ≫ sX)
  /-- (4) The rational top form `σ`. -/
  σ : RationalTopForms sX n
  /-- (4) `K_X = div_X(σ)`. -/
  formDivisor_σ : formDivisor sX σ = K
  /-- (4) The canonical divisor `K_Y` of `Y`. -/
  KY : Divisor Y
  /-- (4) `K_Y = div_Y(π^*σ)`. -/
  KY_eq : KY = divisorOfForm (pullbackRationalPluriForms sX π (σ.toPluriForms sX))
  /-- (4) The divisor `F'`. -/
  F' : Divisor Y
  /-- (4) `F'` is Cartier. -/
  isCartier_F' : F'.IsCartier
  /-- (4) `F'` is effective. -/
  F'_nonneg : 0 ≤ F'
  /-- (4) Every component of `F'` is `π`-exceptional. -/
  isExceptionalPrimeDivisor_of_coeff_F' :
    ∀ P : Mori.PrimeDivisor Y, F'.coeff P ≠ 0 → IsExceptionalPrimeDivisor sX π P
  /-- (4) `-F'` is `π`-ample. -/
  isRelativelyAmpleCartier_neg_F' : IsRelativelyAmpleCartier π (-F')
  /-- (4) The reduced divisor `Σ_Y`. -/
  S : Divisor Y
  /-- (4) `Σ_Y` is reduced. -/
  coeff_S : ∀ P, S.coeff P = 0 ∨ S.coeff P = 1
  /-- (4) The components of `Σ_Y` are those of `π⁻¹_* Supp(Δ + H)` and the `π`-exceptional
  primes. -/
  coeff_S_eq_one_iff : ∀ P, S.coeff P = 1 ↔
    (birationalInverseTransform π isBirationalMorphism
      (Divisor.toRDivisor (MMP.Intersection.reducedDivisor
        (QDivisor.toRDivisor A + B + H)))).coeff P ≠ 0 ∨
      IsExceptionalPrimeDivisor sX π P
  /-- (4) `Σ_Y` is an snc divisor. -/
  isSNCDivisor_S : IsSNCDivisor (π ≫ sX) S
  /-- The crepant boundaries `Θ_t`. -/
  Θ : ℝ → RDivisor Y
  /-- `K_Y + Θ_t = π^*(K_X + Δ_t)` for `t ∈ [0, m]`, `Δ_t = ((m - t)/m)A + B + (t/m)H`. -/
  isCrepantBoundaryWith_Θ : ∀ t ∈ Set.Icc (0 : ℝ) m, IsCrepantBoundaryWith sX π σ
    ((((m : ℝ) - t) / m) • QDivisor.toRDivisor A + B + (t / m) • H) (Θ t)
  /-- The pull-back `π^*(K_X + Δ)`. -/
  pullbackKΔ : RDivisor Y
  /-- `pullbackKΔ = π^*(K_X + Δ)`. -/
  isRCartierPullback_pullbackKΔ : IsRCartierPullback π
    (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)) pullbackKΔ
  /-- The negative part `N_σ(π^*(K_X + Δ))`. -/
  Nσ : RDivisor Y
  /-- `Nσ = N_σ(π^*(K_X + Δ))`. -/
  isSigmaNegativePart_Nσ : RDivisor.IsSigmaNegativePart (π ≫ sX) pullbackKΔ Nσ
  /-- (5) The rational number `ε`. -/
  ε : ℚ
  /-- (5) `0 < ε`. -/
  ε_pos : 0 < ε
  /-- (5) `ε < m`. -/
  ε_lt_m : ε < m
  /-- (5) `(1 - ε/m) mult_x H > n`. -/
  lt_one_sub_mul_multiplicityAt_H : (n : ℝ) < (1 - (ε : ℝ) / m) * H.multiplicityAt x
  /-- The pull-back `π^*A'` of `A' = (ε/m)A`. -/
  pullbackA' : RDivisor Y
  /-- `pullbackA' = π^*((ε/m)A)`. -/
  isRCartierPullback_pullbackA' : IsRCartierPullback π
    (((ε : ℝ) / m) • QDivisor.toRDivisor A) pullbackA'
  /-- The part `(π^*A')_exc` of `π^*A'` supported on `π`-exceptional primes. -/
  pullbackA'Exc : RDivisor Y
  /-- `(π^*A')_exc` is the restriction of `π^*A'` to the `π`-exceptional primes. -/
  pullbackA'Exc_eq : pullbackA'Exc = pullbackA'.filter (IsExceptionalPrimeDivisor sX π)
  /-- (5) Every coefficient of `Ψ₀ + (π^*A')_exc` is smaller than `1`. -/
  coeff_posPart_Θ_zero_add_lt_one : ∀ P, ((Θ 0)⁺ + pullbackA'Exc).coeff P < 1
  /-- (6) The rational number `η`. -/
  η : ℚ
  /-- (6) `0 < η`. -/
  η_pos : 0 < η
  /-- (6) `π^*A' - ηF'` is ample. -/
  isRelativelyAmple_sub : IsRelativelyAmple (π ≫ sX) (pullbackA' - (η : ℝ) • Divisor.toRDivisor F')
  /-- (6) Every coefficient of `Ψ₀ + (π^*A')_exc + ηF'` is smaller than `1`. -/
  coeff_posPart_Θ_zero_add_add_lt_one :
    ∀ P, ((Θ 0)⁺ + pullbackA'Exc + (η : ℝ) • Divisor.toRDivisor F').coeff P < 1
  /-- (7) The integer `c`. -/
  c : ℕ
  /-- (7) `c ≥ 2`. -/
  two_le_c : 2 ≤ c
  /-- (7) The reduced divisor `C'`. -/
  C' : Divisor Y
  /-- (7) `C'` is reduced and effective. -/
  coeff_C' : ∀ P, C'.coeff P = 0 ∨ C'.coeff P = 1
  /-- (7) The divisor `C`. -/
  C : RDivisor Y
  /-- (7) `C = (1/c)C'`. -/
  C_eq : C = ((c : ℝ))⁻¹ • Divisor.toRDivisor C'
  /-- (7) `C` is ample. -/
  isRelativelyAmple_C : IsRelativelyAmple (π ≫ sX) C
  /-- (7) `C ∼_ℚ π^*A' - ηF'`. -/
  qLinearlyEquivalent_C : C.QLinearlyEquivalent (pullbackA' - (η : ℝ) • Divisor.toRDivisor F')
  /-- (7) No component of `C'` is a component of `Σ_Y`. -/
  coeff_C'_eq_zero_of_coeff_S : ∀ P, S.coeff P = 1 → C'.coeff P = 0
  /-- (7) No component of `C'` is a prime `P` with `σ_P(π^*(K_X + Δ)) > 0`. -/
  coeff_C'_eq_zero_of_sigma_pos : ∀ P : Mori.PrimeDivisor Y,
    0 < (DivisorOver.ofPrimeDivisor 𝕜
      (⟨inferInstance, inferInstance⟩ : IsNormalVariety 𝕜 (π ≫ sX)) P).sigma pullbackKΔ →
      C'.coeff P = 0
  /-- (7) `C' + Σ_Y` is an snc divisor. -/
  isSNCDivisor_C'_add_S : IsSNCDivisor (π ≫ sX) (C' + S)
  /-- The divisors `R_t`. -/
  R : ℝ → RDivisor Y
  /-- `R_t = Ψ_t + (π^*A')_exc + ηF' - π^*A'`. -/
  R_eq : ∀ t, R t = (Θ t)⁺ + pullbackA'Exc + (η : ℝ) • Divisor.toRDivisor F' - pullbackA'
  /-- The divisors `Φ_t`. -/
  Φ : ℝ → RDivisor Y
  /-- `Φ_t = C + R_t`. -/
  Φ_eq : ∀ t, Φ t = C + R t
  /-- The divisors `N_t`. -/
  N : ℝ → RDivisor Y
  /-- `N_t = (t + 1)N_σ(π^*(K_X + Δ)) + E_t + (π^*A')_exc`. -/
  N_eq : ∀ t, N t = (t + 1) • Nσ + (Θ t)⁻ + pullbackA'Exc
  /-- The divisors `Γ_t`. -/
  Γ : ℝ → RDivisor Y
  /-- `Γ_t = Φ_t - Φ_t ⊓ N_t`. -/
  Γ_eq : ∀ t, Γ t = Φ t - Φ t ⊓ N t

end MMP.BCHM

end
