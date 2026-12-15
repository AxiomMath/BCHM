module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.SupNorm
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor

/-!
# Plt data for the non-vanishing theorem

Let `X` be a smooth projective variety of dimension `n + 1`, `S` a prime divisor, `B ≥ 0` an
`ℝ`-divisor such that `(X, S + B)` is log smooth, `S` is not a component of `B` and every
coefficient of `B` is smaller than `1`, and `A₀` an ample `ℚ`-divisor such that
`K_X + S + A₀ + B` is pseudo-effective with `σ_S(K_X + S + A₀ + B) = 0`. Let `P₁, …, P_r` be the
components of `B`, `V₀` the real vector space of `ℝ`-divisors supported on them, and `𝔈` the set of
prime divisors `P` with `σ_P(K_X + S + A₀ + B) > 0`.

A *plt datum* for `(X, S, B, A₀)` is a tuple `(σ, ρ, H, α, A, φ₁, …, φ_l)` where

1. `σ` is a nonzero rational top form on `X` with `K_X = div_X(σ)` and `ρ = Res_S σ` is a nonzero
   rational top form on `S`;
2. `H = H' / h` with `h ≥ 2` and `H'` a reduced effective divisor, `H` is ample, no component of
   `H'` is a component of `S + B` and `H' + S + ∑ P_k` is snc;
3. `0 < α ≤ 1`, `α ≤ min(b_k, 1 - b_k)` for every coefficient `b_k` of `B`, and `H + v` is ample
   for every `v ∈ V₀` of sup norm `‖v‖ < α`;
4. `A = A' / a` with `a ≥ 2` and `A'` a reduced effective divisor, `A` is ample, `A ∼_ℚ A₀`, no
   component of `A'` is a component of `S + B + H'` and `A' + H' + S + ∑ P_k` is snc;
5. `φᵢ : X ⤏ Yᵢ` are birational contractions onto normal varieties such that, whenever
   `ψ : X ⤏ Z` is a weak log canonical model of `K_X + S + A + B''` with `Z` `ℚ`-factorial,
   `0 ≤ B''` in the span `V` of `P₁, …, P_r, H'`, every `ψ`-exceptional prime divisor in `𝔈` and
   `ψ_* S ≠ 0`, some `ψ ∘ φᵢ⁻¹` restricts to an isomorphism from an open neighbourhood of
   `Supp φᵢ_* S` onto an open neighbourhood of `Supp ψ_* S`.

The *family* `𝓕` of the datum is the set of pairs `(B', t)` with `B' ∈ V₀`, `0 < t ≤ 1` and
`‖B' - B‖ < α t`, and `Δ(B', t) = S + A + B' + t H`.

## Main definitions

* `BCHM.NonvanishingPltDatum`: a plt datum for `(X, S, B, A₀)`.

## Implementation notes

The variety `X` lives over an arbitrary field `k`; [BCHM] works over `ℂ`. Its dimension is written
`n + 1`, so that `σ` has degree `n + 1` and `ρ` degree `n`, as in `Mori.IsTopFormResidue`; the
dimension is recorded by `K.IsCanonicalDivisor sX (n + 1)`. The canonical divisor `K` is an
argument and condition (1) is `div_X(σ) = K`. Smoothness of `X` is the instance
`IsSmoothVariety k sX`. The standing assumptions on `(X, S, B, A₀)` are fields of the structure, so
that a plt datum carries them.

The prime divisor `S`, as a divisor, is `Finsupp.single S 1`, and carries its reduced closed
subscheme structure `S.idealSheaf.subscheme`. The reduced divisor `S + ∑ P_k` is
`Intersection.reducedDivisor (S + B)`. A reduced effective divisor is one with all coefficients in
`{0, 1}`. Membership `v ∈ V₀` is `v.support ⊆ B.support`, and the sup norm is
`Mori.DivisorWithCoeffs.supNorm`. The numerical order `σ_P` is `Mori.DivisorOver.sigma` along the
divisor `(X, 𝟙_X, P)` over `X`. A prime divisor `P` is `ψ`-exceptional when `ψ_* P = 0`. Ampleness
is `Flips.IsRelativelyAmple` over `Spec k`, and the birational contractions and weak log canonical
models are over `Spec k`, so the morphisms to the base are the structure morphisms. Log canonicity
of `(X, S + A + B'')` is part of `BCHM.RationalMap.IsWeakLogCanonicalModel`.

That `ψ ∘ φᵢ⁻¹` restricts to an isomorphism `ι : Oᵢ ≅ O` is written without composing rational
maps, as in `BCHM.SpecialFiniteness`: some representative `g` of `φᵢ` takes its domain into `Oᵢ`,
and following it by `ι` represents `ψ`.

The family `𝓕` and the boundaries `Δ(B', t)` are not separate declarations: statements about
them use the conditions `B'.support ⊆ B.support`, `0 < t ≤ 1`, `supNorm (B' - B) < α * t` and
the divisor `S + A + B' + t • H` directly.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A *plt datum* `(σ, ρ, H, α, A, φ₁, …, φ_l)` for `(X, S, B, A₀)`, where `X` is a smooth
projective variety of dimension `n + 1` with canonical divisor `K`, `S` a prime divisor, `B ≥ 0`
with `(X, S + B)` log smooth, `coeff_S B = 0` and all coefficients of `B` below `1`, and `A₀` an
ample `ℚ`-divisor with `K + S + A₀ + B` pseudo-effective and `σ_S(K + S + A₀ + B) = 0`:
`σ ≠ 0` with `div σ = K` and `ρ = Res_S σ ≠ 0`; `H = H' / h` ample with `h ≥ 2`, `H'` reduced
effective without components in `S + B`, and `H' + S + ∑ P_k` snc; `0 < α ≤ 1` below every
`b_k` and `1 - b_k` with `H + v` ample for `v` supported on `Supp B` with `‖v‖ < α`;
`A = A' / a` ample with `a ≥ 2`, `A ∼_ℚ A₀`, `A'` reduced effective without components in
`S + B + H'`, and `A' + H' + S + ∑ P_k` snc; and birational contractions `φᵢ : X ⤏ Yᵢ` onto
normal varieties such that every weak log canonical model `ψ : X ⤏ Z` of `K + S + A + B''`, with
`Z` `ℚ`-factorial, `0 ≤ B''` in the span of the `P_k` and `H'`, all `ψ`-exceptional primes `P`
having `σ_P(K + S + A₀ + B) > 0` and `ψ_* S ≠ 0`, agrees with some `φᵢ` on open neighbourhoods of
`Supp φᵢ_* S` and `Supp ψ_* S`. -/
@[mmp "def_bnv_plt_datum"]
public structure NonvanishingPltDatum {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (n : ℕ) (K : Divisor X) (S : Mori.PrimeDivisor X) (B : RDivisor X)
    (A₀ : QDivisor X) where
  /-- `X` is projective. -/
  isProjectiveVariety : Mori.IsProjectiveVariety k sX
  /-- `K` is a canonical divisor of `X`, which has dimension `n + 1`. -/
  isCanonicalDivisor : K.IsCanonicalDivisor sX (n + 1)
  /-- `B` is effective. -/
  nonneg : 0 ≤ B
  /-- `(X, S + B)` is log smooth. -/
  isLogSmooth : IsLogSmooth sX (Finsupp.single S 1 + B)
  /-- `S` is not a component of `B`. -/
  coeff_self : B.coeff S = 0
  /-- Every coefficient of `B` is smaller than `1`. -/
  coeff_lt_one : ∀ P, B.coeff P < 1
  /-- `A₀` is ample. -/
  isRelativelyAmple_A₀ : IsRelativelyAmple sX A₀.toRDivisor
  /-- `K + S + A₀ + B` is pseudo-effective. -/
  isPseudoEffectiveOver :
    (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B).IsPseudoEffectiveOver sX
  /-- `σ_S(K + S + A₀ + B) = 0`. -/
  sigma_eq_zero :
    (DivisorOver.ofPrimeDivisor k (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety k sX)
      S).sigma (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B) = 0
  /-- The rational top form `σ` on `X`. -/
  σ : RationalTopForms sX (n + 1)
  /-- The rational top form `ρ` on `S`. -/
  ρ : RationalTopForms (S.idealSheaf.subschemeι ≫ sX) n
  /-- `σ ≠ 0`. -/
  σ_ne_zero : σ ≠ 0
  /-- `ρ ≠ 0`. -/
  ρ_ne_zero : ρ ≠ 0
  /-- `ρ = Res_S σ`. -/
  isTopFormResidue : IsTopFormResidue sX S.idealSheaf.subschemeι σ ρ
  /-- `K = div_X(σ)`. -/
  formDivisor_eq : formDivisor sX σ = K
  /-- The denominator `h` of `H`. -/
  h : ℕ
  /-- The reduced divisor `H'`. -/
  H' : Divisor X
  /-- The ample `ℚ`-divisor `H`. -/
  H : QDivisor X
  /-- `h ≥ 2`. -/
  two_le_h : 2 ≤ h
  /-- `H = H' / h`. -/
  H_eq : H = (h : ℚ)⁻¹ • Divisor.toQDivisor H'
  /-- `H'` is reduced and effective. -/
  coeff_H' : ∀ P, H'.coeff P = 0 ∨ H'.coeff P = 1
  /-- `H` is ample. -/
  isRelativelyAmple_H : IsRelativelyAmple sX H.toRDivisor
  /-- No component of `H'` is a component of `S + B`. -/
  ne_and_coeff_eq_zero_of_coeff_H' : ∀ P, H'.coeff P ≠ 0 → P ≠ S ∧ B.coeff P = 0
  /-- `H' + S + ∑ P_k` is snc. -/
  isSNCDivisor_H' :
    IsSNCDivisor sX (H' + Intersection.reducedDivisor (Finsupp.single S (1 : ℝ) + B))
  /-- The radius `α`. -/
  α : ℝ
  /-- `α > 0`. -/
  α_pos : 0 < α
  /-- `α ≤ 1`. -/
  α_le_one : α ≤ 1
  /-- `α ≤ min(b_k, 1 - b_k)` for every coefficient `b_k` of `B`. -/
  α_le_coeff : ∀ P, B.coeff P ≠ 0 → α ≤ B.coeff P ∧ α ≤ 1 - B.coeff P
  /-- `H + v` is ample for every `v` supported on `Supp B` with `‖v‖ < α`. -/
  isRelativelyAmple_H_add : ∀ v : RDivisor X, v.support ⊆ B.support →
    DivisorWithCoeffs.supNorm v < α → IsRelativelyAmple sX (H.toRDivisor + v)
  /-- The denominator `a` of `A`. -/
  a : ℕ
  /-- The reduced divisor `A'`. -/
  A' : Divisor X
  /-- The ample `ℚ`-divisor `A`. -/
  A : QDivisor X
  /-- `a ≥ 2`. -/
  two_le_a : 2 ≤ a
  /-- `A = A' / a`. -/
  A_eq : A = (a : ℚ)⁻¹ • Divisor.toQDivisor A'
  /-- `A'` is reduced and effective. -/
  coeff_A' : ∀ P, A'.coeff P = 0 ∨ A'.coeff P = 1
  /-- `A` is ample. -/
  isRelativelyAmple_A : IsRelativelyAmple sX A.toRDivisor
  /-- `A ∼_ℚ A₀`. -/
  qLinearlyEquivalent : RDivisor.QLinearlyEquivalent A.toRDivisor A₀.toRDivisor
  /-- No component of `A'` is a component of `S + B + H'`. -/
  ne_and_coeff_eq_zero_of_coeff_A' :
    ∀ P, A'.coeff P ≠ 0 → P ≠ S ∧ B.coeff P = 0 ∧ H'.coeff P = 0
  /-- `A' + H' + S + ∑ P_k` is snc. -/
  isSNCDivisor_A' :
    IsSNCDivisor sX (A' + H' + Intersection.reducedDivisor (Finsupp.single S (1 : ℝ) + B))
  /-- The number `l` of birational contractions. -/
  l : ℕ
  /-- The targets `Yᵢ`. -/
  Y : Fin l → Scheme.{u}
  /-- The structure morphisms of the `Yᵢ`. -/
  sY : ∀ i, Y i ⟶ Spec (.of k)
  /-- The birational contractions `φᵢ : X ⤏ Yᵢ`. -/
  φ : ∀ i, X.RationalMap (Y i)
  /-- Each `φᵢ` is a birational contraction. -/
  isBirationalContractionOver : ∀ i, RationalMap.IsBirationalContractionOver sX (sY i) (φ i)
  /-- Each `Yᵢ` is a normal variety. -/
  isNormalVariety : ∀ i, Mori.IsNormalVariety k (sY i)
  /-- Every weak log canonical model `ψ : X ⤏ Z` of `K + S + A + B''`, with `Z` `ℚ`-factorial,
  `0 ≤ B''` in the span of the components of `B` and `H'`, every `ψ`-exceptional prime divisor
  `P` with `σ_P(K + S + A₀ + B) > 0`, and `ψ_* S ≠ 0`, agrees with some `φᵢ` near `S`: `ψ ∘ φᵢ⁻¹`
  restricts to an isomorphism `Oᵢ ≅ O` of open neighbourhoods of `Supp φᵢ_* S` and
  `Supp ψ_* S`. -/
  exists_iso : ∀ (Z : Scheme.{u}) (sZ : Z ⟶ Spec (.of k)) [IsLocallyNoetherian Z] [IsNormal Z]
      (ψ : X.RationalMap Z) (B'' : RDivisor X), Fourfold.IsQFactorial sZ →
      (∃ (v : RDivisor X) (c : ℝ), v.support ⊆ B.support ∧ B'' = v + c • Divisor.toRDivisor H') →
      0 ≤ B'' →
      RationalMap.IsWeakLogCanonicalModel sX sZ sX sZ (n + 1) K
        (Finsupp.single S 1 + A.toRDivisor + B'') ψ →
      (∀ P : Mori.PrimeDivisor X,
        Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) = 0 →
          0 < (DivisorOver.ofPrimeDivisor k
            (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety k sX) P).sigma
            (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B)) →
      Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) ≠ 0 →
      ∃ (i : Fin l) (Oi : (Y i).Opens) (O : Z.Opens) (ι : Oi.toScheme ≅ O.toScheme),
        ((Mori.RationalMap.transformDivisor (φ i) (Finsupp.single S (1 : ℝ))).supp :
          Set (Y i)) ⊆ Oi ∧
        ((Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ))).supp : Set Z) ⊆ O ∧
        ∃ (g : X.PartialMap (Y i)) (β : g.domain.toScheme ⟶ Oi.toScheme),
          g.toRationalMap = φ i ∧ β ≫ Oi.ι = g.hom ∧
          (Scheme.PartialMap.mk g.domain g.dense_domain (β ≫ ι.hom ≫ O.ι)).toRationalMap = ψ

end MMP.BCHM

end
