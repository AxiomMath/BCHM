module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogCanonicalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair

/-!
# Terminal data of a sequence of log canonical models

Let `π : X ⟶ U` be a projective morphism of normal varieties, `T` a prime divisor of `X`,
`(φ_i : X ⤏ Y_i)_i` a sequence of birational maps over `U` and `I` a set of indices. A *terminal
datum* of `(φ_i)_{i ∈ I}` along `T` is a tuple `(f, a, H', Δ'⁺, β', (Θ'_i)_{i ∈ I})` made of a
projective birational morphism `f : X' ⟶ X` from a smooth variety, a rational number `a > 0`, an
effective `(π ∘ f)`-ample Cartier divisor `H'` on `X'` not containing the strict transform
`T' = f⁻¹_* T`, a `ℚ`-divisor `Δ'⁺`, a real number `β' > 0` and `ℝ`-divisors `Θ'_i` on `X'`, such
that, with `A' = a H'`:

1. `(X', Δ'⁺)` is log smooth, `⌊Δ'⁺⌋ = T'` and `(T', (Δ'⁺ - T')|_{T'})` is terminal;
2. for `i ∈ I`, `Supp (Θ'_i - T') = Supp (Δ'⁺ - T')`, every nonzero coefficient of `Θ'_i - T'` is
   at least `β'`, and `A' ≤ Θ'_i - T' ≤ Δ'⁺ - T'`;
3. for `i ∈ I`, `φ'_i = φ_i ∘ f` is a log canonical model of `K_{X'} + Θ'_i` over `U`,
   `φ'_{i*} T' = φ_{i*} T`, and the set of `φ'_i`-exceptional prime divisors of `X'` does not
   depend on `i`.

## Main definitions

* `BCHM.IsTerminalDatum`: `(f, a, H', Δ'⁺, β', (Θ'_i)_{i ∈ I})` is a terminal datum of
  `(φ_i)_{i ∈ I}` along `T`.

## Implementation notes

The varieties are `k`-schemes for an arbitrary field `k`, where [BCHM] works over `ℂ`. The variety
`X'` carries a structure morphism `sX'`, and `BCHM.IsTerminalDatum.comp_eq` asserts `f ≫ sX = sX'`.
The scheme `X'` is assumed integral, locally Noetherian, normal and quasi-compact, and `sX'`
locally of finite type. The strict transform `T'` is an explicit argument, and
`BCHM.IsTerminalDatum.birationalInverseTransform_eq` asserts `T' = f⁻¹_* T`
(`Flips.birationalInverseTransform`). The sequence `(Θ'_i)` is a function `ℕ → RDivisor X'`,
constrained only at the indices `i ∈ I`. The smoothness of `X'` and the effectivity of `Δ'⁺` are
part of `BCHM.IsLogSmooth sX' Δ'⁺`.

The divisor `T'` is regarded as a scheme through a closed immersion `j : S ⟶ X'` of an integral
normal scheme `S` with image `T'`, and `(Δ'⁺ - T')|_{T'}` is a divisor `Ψ` on `S` satisfying
`Mori.RDivisor.IsRestriction` for `Δ'⁺ - T'` and `j`. The restriction `Ψ` exists and is unique by
`Mori.RDivisor.existsUnique_isRestriction`. The log canonical model condition on `φ'_i` uses one
canonical divisor `K_{X'}` of `X'` for all `i`. The composite `φ_i ∘ f` is Mathlib's
`AlgebraicGeometry.Scheme.RationalMap.comp`, formed with the dominance of the birational morphism
`f`. The push-forward of prime divisors is `Mori.RationalMap.transformPrimeDivisor`, valued in
`Option`: `φ'_{i*} T' = φ_{i*} T` is an equality of optional prime divisors, and a prime divisor
`P` of `X'` is `φ'_i`-exceptional when `φ'_{i*} P = none`.

[BCHM] assumes that `U` is a normal projective variety, that `π` is projective and that each `φ_i`
is birational over `U`. `BCHM.IsTerminalDatum` does not assume that `U` is normal or projective,
that `π` is projective, or that `φ_i` is birational. The projectivity of `π ∘ f` and of `Y_i ⟶ U`
is part of `BCHM.IsTerminalDatum.exists_isLogCanonicalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- `(f, a, H', Δ'⁺, β', (Θ'_i)_{i ∈ I})` is a *terminal datum* of the sequence of maps
`(φ_i : X ⤏ Y_i)_{i ∈ I}` along the prime divisor `T` of `X`, where `π : X ⟶ U` and
`π_{Y_i} : Y_i ⟶ U`: `f : X' ⟶ X` is a projective birational morphism, `T'` is the strict
transform `f⁻¹_* T`, `a > 0` is rational, `H'` is an effective `(π ∘ f)`-ample Cartier divisor with
`coeff_{T'} H' = 0`, `β' > 0`, and with `A' = a H'`: `(X', Δ'⁺)` is log smooth with `Δ'⁺` a
`ℚ`-divisor, `⌊Δ'⁺⌋ = T'` and `(T', (Δ'⁺ - T')|_{T'})` terminal; for `i ∈ I`,
`Supp (Θ'_i - T') = Supp (Δ'⁺ - T')`, the nonzero coefficients of `Θ'_i - T'` are `≥ β'` and
`A' ≤ Θ'_i - T' ≤ Δ'⁺ - T'`; and for `i ∈ I`, `φ_i ∘ f` is a log canonical model of `K_{X'} + Θ'_i`
over `U` with `(φ_i ∘ f)_* T' = φ_{i*} T`, and the `(φ_i ∘ f)`-exceptional prime divisors of `X'`
do not depend on `i ∈ I`. -/
@[mmp "def_bsl_terminal_datum"]
public structure IsTerminalDatum {k : Type u} [Field k] {X X' U : Scheme.{u}} {Y : ℕ → Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sX' : X' ⟶ Spec (.of k)) (sY : ∀ i, Y i ⟶ Spec (.of k))
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [LocallyOfFiniteType sX'] [∀ i, IsLocallyNoetherian (Y i)] [∀ i, IsNormal (Y i)]
    (π : X ⟶ U) (πY : ∀ i, Y i ⟶ U) (φ : ∀ i, X.RationalMap (Y i)) (T : Mori.PrimeDivisor X)
    (I : Set ℕ) (f : X' ⟶ X) (T' : Mori.PrimeDivisor X') (a : ℚ) (H : Divisor X')
    (Δ : RDivisor X') (β : ℝ) (Θ : ℕ → RDivisor X') : Prop where
  /-- `X'` lies over `k` through `f`. -/
  comp_eq : f ≫ sX = sX'
  /-- `f` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective f
  /-- `f` is birational. -/
  isBirationalMorphism : IsBirationalMorphism f
  /-- `T'` is the strict transform `f⁻¹_* T` of `T`. -/
  birationalInverseTransform_eq :
    Flips.birationalInverseTransform f isBirationalMorphism (Finsupp.single T (1 : ℤ)) =
      Finsupp.single T' 1
  /-- `a > 0`. -/
  pos : 0 < a
  /-- `H'` is effective. -/
  isEffective : H.IsEffective
  /-- `H'` is a `(π ∘ f)`-ample Cartier divisor. -/
  isRelativelyAmpleCartier : Flips.IsRelativelyAmpleCartier (f ≫ π) H
  /-- `H'` does not contain `T'`. -/
  coeff_eq_zero : H.coeff T' = 0
  /-- `β' > 0`. -/
  pos' : 0 < β
  /-- `(X', Δ'⁺)` is log smooth; in particular `X'` is a smooth variety. -/
  isLogSmooth : IsLogSmooth sX' Δ
  /-- `Δ'⁺` is a `ℚ`-divisor. -/
  exists_rat : ∀ P, ∃ q : ℚ, Δ.coeff P = q
  /-- `⌊Δ'⁺⌋ = T'`. -/
  roundDown_eq : DivisorWithCoeffs.roundDown Δ = Finsupp.single T' 1
  /-- `(T', (Δ'⁺ - T')|_{T'})` is terminal, with `T'` regarded as a scheme through a closed
  immersion `j : S ⟶ X'` with image `T'`. -/
  exists_isRestriction_isTerminalPair :
    ∃ (S : Scheme.{u}) (_ : IsIntegral S) (_ : IsLocallyNoetherian S) (_ : IsNormal S)
      (_ : CompactSpace S) (j : S ⟶ X') (_ : IsClosedImmersion j)
      (_ : LocallyOfFiniteType (j ≫ sX')) (Ψ : RDivisor S),
      Set.range j.base = (T'.support : Set X') ∧
        (Δ - Finsupp.single T' 1).IsRestriction j T' Ψ ∧ IsTerminalPair (j ≫ sX') Ψ
  /-- `Supp (Θ'_i - T') = Supp (Δ'⁺ - T')` for `i ∈ I`. -/
  support_eq : ∀ i ∈ I,
    (Θ i - Finsupp.single T' 1).support = (Δ - Finsupp.single T' 1).support
  /-- The nonzero coefficients of `Θ'_i - T'` are at least `β'`, for `i ∈ I`. -/
  le_coeff : ∀ i ∈ I, ∀ P ∈ (Θ i - Finsupp.single T' 1).support,
    β ≤ (Θ i - Finsupp.single T' 1).coeff P
  /-- `A' ≤ Θ'_i - T'` for `i ∈ I`, where `A' = a H'`. -/
  le_sub : ∀ i ∈ I, (a : ℝ) • Divisor.toRDivisor H ≤ Θ i - Finsupp.single T' 1
  /-- `Θ'_i - T' ≤ Δ'⁺ - T'` for `i ∈ I`. -/
  sub_le : ∀ i ∈ I, Θ i - Finsupp.single T' 1 ≤ Δ - Finsupp.single T' 1
  /-- For `i ∈ I`, `φ_i ∘ f` is a log canonical model of `K_{X'} + Θ'_i` over `U`, for one
  canonical divisor `K_{X'}` of `X'` (of dimension `n`). -/
  exists_isLogCanonicalModel :
    haveI : Nonempty X := ⟨f (Classical.arbitrary X')⟩
    haveI := isBirationalMorphism.isDominant
    ∃ (n : ℕ) (K : Divisor X'), ∀ i ∈ I,
      RationalMap.IsLogCanonicalModel sX' (sY i) (f ≫ π) (πY i) n K (Θ i)
        (f.toRationalMap.comp (φ i))
  /-- `(φ_i ∘ f)_* T' = φ_{i*} T` for `i ∈ I`. -/
  transformPrimeDivisor_eq : ∀ i ∈ I,
    haveI : Nonempty X := ⟨f (Classical.arbitrary X')⟩
    haveI := isBirationalMorphism.isDominant
    Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ i)) T' =
      Mori.RationalMap.transformPrimeDivisor (φ i) T
  /-- The `φ_i ∘ f`-exceptional prime divisors of `X'` do not depend on `i ∈ I`. -/
  transformPrimeDivisor_eq_none_iff : ∀ i ∈ I, ∀ j ∈ I, ∀ P : Mori.PrimeDivisor X',
    haveI : Nonempty X := ⟨f (Classical.arbitrary X')⟩
    haveI := isBirationalMorphism.isDominant
    Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ i)) P = none ↔
      Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp (φ j)) P = none

end MMP.BCHM

end
