module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.CrepantBoundary
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOver
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOverFinite
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOverNonempty
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DiscriminantTransfer
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.LcThresholdUpperBound
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.LcThresholdAttained

/-!
# The discriminant on a semistable root model

Let `f : (X, B) → Y` be a klt-trivial fibration (`Flips.IsKltTrivialFibration`) of normal
projective complex varieties, with canonical divisor `K_X = div_X(Ω)` for a rational `n`-form `Ω`
on `X` and normalized data `(b, φ, D)` (`Flips.IsNormalizedData`), so that
`K_X + B + (1/b) div_X(φ) = f^*D`. Let `π : X̃ → X` be the root cover of `f`, the normalization of
`X` in `ℂ(X)(φ^{1/b})`, and let `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` be a semistable root model
of `f` (`Flips.IsSemistableRootModel`): `T` is a smooth projective variety with a non-zero rational
top form `ω_T` and an snc divisor `Σ_T`, `α : T → Y` is a surjective generically finite morphism,
`V` is a normal projective variety with automorphisms `ĝ_V` indexed by the `b`-th roots of unity,
`h : V → T` is weakly semistable with respect to `Σ_T` (`IsWeaklySemistableWithReducedFibres`),
`ρ : V → X̃`, and `ν : V → X_T` maps to the total space of the fibration `f_T : (X_T, B_{X_T}) → T`
induced by `α` (`Flips.IsInducedFibration`). Write `B_T` for the discriminant
(`Flips.discriminant`) of `f_T` and `B_V = (π ∘ ρ)^*(K_X + B) - div_V((π ∘ ρ)^* Ω)` for the
boundary on `V`. For a prime divisor `P` of `T`, write `𝒬_P(h)` for the set of prime divisors `Q`
of `V` with `h(Q) = P`. Then the coefficient of `P` in `B_T` is the largest of the coefficients
`coeff_Q(B_V)` with `Q ∈ 𝒬_P(h)`: `coeff_P(B_T) = max_{Q ∈ 𝒬_P(h)} coeff_Q(B_V)`.

The discriminant of `f_T` is the discriminant of `h : (V, B_V) → T`, since `ν : V → X_T` is
generically finite and crepant. The log canonical threshold (`Flips.lcThresholdOver`) of `(V, B_V)`
over `P` is at most `1 - coeff_Q(B_V)` for each `Q ∈ 𝒬_P(h)`, as `h^*P = ∑_{Q ∈ 𝒬_P(h)} Q`, and
equals the minimum `t₀` of `1 - coeff_Q(B_V)` over `Q ∈ 𝒬_P(h)`, since near `h⁻¹(P)` the divisor
`B_V + t₀ h^*P` is at most the reduced divisor `h^*P`, which is log canonical since `h` is weakly
semistable.

## Main results

* `Flips.IsSemistableRootModel.isGreatest_coeff_crepantBoundary_discriminant`: the coefficient of
  `P` in `B_T` is the greatest of the coefficients `coeff_Q(B_V)`, `Q ∈ 𝒬_P(h)`.

## Implementation notes

* The maximum of the coefficients `coeff_Q(B_V)` over the finite non-empty set `𝒬_P(h)`
  (`Mori.PrimeDivisor.primesOver h P`) is stated with Mathlib's `IsGreatest`: `coeff_P(B_T)` equals
  some `coeff_Q(B_V)` with `Q ∈ 𝒬_P(h)` and is at least `coeff_Q(B_V)` for every `Q ∈ 𝒬_P(h)`. The
  coefficients of the `ℚ`-divisor `B_V` are regarded as real numbers, as the discriminant `B_T` is
  a real-valued function on the prime divisors of `T`.
* The discriminant `B_T` is `Flips.discriminant` of `f_T`, computed with the canonical divisor
  `K_{X_T} = div_{X_T}(ν_X^* Ω)`, where `ν_X : X_T → X` is the structure morphism of `X_T`, and the
  boundary `B_{X_T}` of `Flips.IsSemistableRootModel`. The boundary `B_V` is
  `Flips.crepantBoundary` of the morphism `π ∘ ρ : V → X`, formed from `Ω` and the `ℚ`-Cartier
  divisor `K_X + B`; the `ℚ`-divisor `B` enters `Flips.IsSemistableRootModel` as the `ℝ`-divisor
  `Mori.QDivisor.toRDivisor B`.
* The varieties `X`, `Y`, `T`, `V` and `X_T` are over `ℂ`: log canonicity of the reduced fibre
  `h^*P` of the weakly semistable morphism `h` is known over `ℂ`, and every `b`-th root of unity
  lies in `ℂ`, so no hypothesis on roots of unity is needed.
* The normality of `V` and the dominance and finite type of `π ∘ ρ`, needed to form `B_V`, are
  instance arguments, satisfied by every semistable root model.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- **The discriminant on a semistable root model.** Let `f : (X, B) → Y` be a klt-trivial
fibration of normal projective complex varieties with canonical divisor `K_X = div_X(Ω)` and
normalized data `(b, φ, D)`, and let `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` be a semistable root
model of `f`, with induced fibration `f_T : (X_T, B_{X_T}) → T` and root cover `π : X̃ → X`. For
every prime divisor `P` of `T`, the coefficient of `P` in the discriminant `B_T` of `f_T` is the
maximum of the coefficients `coeff_Q(B_V)` of the boundary
`B_V = (π ∘ ρ)^*(K_X + B) - div_V((π ∘ ρ)^* Ω)` over the prime divisors `Q` of `V` with
`h(Q) = P`. -/
@[mmp "lem_msp_lct_on_model"]
public theorem IsSemistableRootModel.isGreatest_coeff_crepantBoundary_discriminant
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of ℂ)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [CompactSpace V] {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (P : Mori.PrimeDivisor T) :
    IsGreatest
      ((fun Q => ((crepantBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization)).coeff Q : ℝ)) ''
        Mori.PrimeDivisor.primesOver h P)
      (discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P) := by
  classical
  obtain ⟨-, -, -, -, hdisc⟩ :=
    IsSemistableRootModel.discriminant_eq_one_sub_lcThresholdOver_crepantBoundary hK hB hM
  have hh := hM.isWeaklySemistableWithReducedFibres
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  obtain ⟨Q₀, hQ₀, hmin⟩ := Set.exists_min_image (PrimeDivisor.primesOver h P)
    (fun Q => 1 - ((crepantBoundary sX Ω B hB (ρ ≫ π)).coeff Q : ℝ))
    (hh.finite_primesOver P) (IsWeaklySemistableWithReducedFibres.primesOver_nonempty hh P)
  have ht₀ : IsLeast ((fun Q => 1 - ((crepantBoundary sX Ω B hB (ρ ≫ π)).coeff Q : ℝ)) ''
      PrimeDivisor.primesOver h P) (1 - ((crepantBoundary sX Ω B hB (ρ ≫ π)).coeff Q₀ : ℝ)) :=
    ⟨⟨Q₀, hQ₀, rfl⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact hmin Q hQ⟩
  have hmem := IsSemistableRootModel.mem_lcThresholdSet_crepantBoundary_of_isLeast hX hY hK hφ
    hB hM P ht₀
  have key : ∀ (S : Set ℝ) (t₀ : ℝ), t₀ ∈ S → (∀ t ∈ S, t ≤ t₀) →
      (if S.Nonempty ∧ BddAbove S then sSup S else 1) = t₀ := by
    intro S t₀ h1 h2
    rw [if_pos ⟨⟨t₀, h1⟩, ⟨t₀, h2⟩⟩]
    exact IsGreatest.csSup_eq ⟨h1, h2⟩
  have hlct : lcThresholdOver ((ρ ≫ π) ≫ sX) h n
      (divisorOfForm (pullbackRationalPluriForms sX (ρ ≫ π) Ω))
      (QDivisor.toRDivisor (crepantBoundary sX Ω B hB (ρ ≫ π))) P =
      1 - ((crepantBoundary sX Ω B hB (ρ ≫ π)).coeff Q₀ : ℝ) := by
    unfold lcThresholdOver
    refine key _ _ hmem ?_
    intro t ht
    have := MMP.IsWeaklySemistableWithReducedFibres.add_coeff_le_one_of_mem_lcThresholdSet hh ht
      hQ₀
    rw [QDivisor.coeff_toRDivisor] at this
    linarith
  rw [hdisc P, hlct, sub_sub_cancel]
  refine ⟨⟨Q₀, hQ₀, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have := hmin Q hQ
  linarith

end MMP.Flips
