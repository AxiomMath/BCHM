module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.MMP.Termination.LiftDivisor
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient

/-!
# The divisor `Ξ` pushes forward to the different

Let `(π, π_Y, Δ, φ)` be a restriction setting over `U`, with `S = ⌊Δ⌋`, `T = φ_* S`,
`Γ = φ_* Δ` and `Θ = (Δ - S)|_S`, such that `(S, Θ)` is terminal, `T` is normal and the induced
map `τ = φ_S : S ⤏ T` is a birational contraction over `U`. Let `Ψ = Diff_T(Γ - T)`. Then the
divisor `Ξ = Ξ(τ, Θ, Ψ)` on `S`, which has the coefficients of `Ψ` along the prime divisors not
contracted by `τ` and those of `Θ` along the contracted ones, satisfies `τ_* Ξ = Ψ`.

Every prime divisor `Q_T` of `T` is `τ_* Q` for exactly one prime divisor `Q` of `S`, since `τ`
is a birational contraction and `𝒪_{S,Q} = 𝒪_{T,Q_T}` inside the common function field. The
coefficient of `τ_* Ξ` at `Q_T` is therefore `coeff_Q Ξ = coeff_{Q_T} Ψ`.

## Main results

* `BCHM.IsRestrictionSetting.transformDivisor_liftDivisor_inducedMap`: in a restriction setting
  with `(S, Θ)` terminal, `T` normal and `τ` a birational contraction, `τ_* Ξ(τ, Θ, Ψ) = Ψ`.

## Implementation notes

The restriction setting is `BCHM.IsRestrictionSetting`, the induced map `τ` is
`BCHM.RationalMap.inducedMap φ hST` and `Ξ(τ, Θ, Ψ)` is `BCHM.RationalMap.liftDivisor τ Θ Ψ`.

The varieties are schemes over `ℂ` in `Scheme.{0}`. The dimension of `X` is written `n + 1`, so
that the different on `T` is computed with forms of degree `n + 1` on `Y` and `n` on `T`. The prime
divisors `S` and `T` are regarded as schemes through their reduced closed subscheme structures
`S.idealSheaf.subscheme` and `T.idealSheaf.subscheme`, over `ℂ` through
`S.idealSheaf.subschemeι ≫ sX` and `T.idealSheaf.subschemeι ≫ sY` and over `U` through
`S.idealSheaf.subschemeι ≫ π` and `T.idealSheaf.subschemeι ≫ π_Y`. The equality `⌊Δ⌋ = S` is
`Mori.DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1` and `T = φ_* S` is
`Mori.RationalMap.transformPrimeDivisor φ S = some T`. The restriction `Θ` and the different `Ψ`
are given as divisors satisfying `Mori.RDivisor.IsRestriction` and
`Mori.RDivisor.IsFormIndependentDifferent`. The normality of `S` and of `T` is assumed as
instances on these subschemes, together with the other instances needed to speak of pairs on
them. The normality of `S` holds whenever `S` is a component of a simple normal crossings divisor.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsRestrictionSetting

open MMP.Mori

/-- **`Ξ` pushes forward to the different.** Let `(π, π_Y, Δ, φ)` be a restriction setting over
`U` with `⌊Δ⌋ = S`, `T = φ_* S` and `Θ = (Δ - S)|_S`, such that `(S, Θ)` is terminal, `T` is
normal and the induced map `τ = φ_S : S ⤏ T` is a birational contraction over `U`. If
`Ψ = Diff_T(φ_* Δ - T)`, then `τ_* Ξ(τ, Θ, Ψ) = Ψ`. -/
@[mmp "lem_bsl_terminal_negative_xi_pushforward"]
public theorem transformDivisor_liftDivisor_inducedMap
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : IsRestrictionSetting sX sY sU π πY (n + 1) K Δ φ) {S : Mori.PrimeDivisor X}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1) {T : Mori.PrimeDivisor Y}
    (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    [IsIntegral S.idealSheaf.subscheme] [IsLocallyNoetherian S.idealSheaf.subscheme]
    [IsNormal S.idealSheaf.subscheme] [CompactSpace S.idealSheaf.subscheme]
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [IsNormal T.idealSheaf.subscheme] [CompactSpace T.idealSheaf.subscheme]
    {Θ : RDivisor S.idealSheaf.subscheme}
    (hΘ : RDivisor.IsRestriction S.idealSheaf.subschemeι S (Δ - Finsupp.single S 1) Θ)
    (hterm : IsTerminalPair (S.idealSheaf.subschemeι ≫ sX) Θ)
    (hτ : RationalMap.IsBirationalContractionOver (S.idealSheaf.subschemeι ≫ π)
      (T.idealSheaf.subschemeι ≫ πY) (RationalMap.inducedMap φ hST))
    {Ψ : RDivisor T.idealSheaf.subscheme}
    (hΨ : RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n
      (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1) Ψ) :
    Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST)
      (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ) = Ψ := by
  classical
  set τ := RationalMap.inducedMap φ hST with hτdef
  have hXvar : Mori.IsVariety ℂ sX := h.isLogSmooth.isLogPair.isNormalVariety.1
  haveI := hXvar
  have hYsep : IsSeparated sY := by
    have h1 : IsSeparated (sY ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme)) := by
      rw [show (sY ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme)) = (Y ↘ ⊤_ Scheme) from
        Limits.terminal.hom_ext _ _]
      exact (inferInstance : Scheme.IsSeparated Y).1
    exact IsSeparated.of_comp sY (Spec (.of ℂ) ↘ ⊤_ Scheme)
  have hYqc : QuasiCompact sY := inferInstance
  have hSvar : Mori.IsVariety ℂ (S.idealSheaf.subschemeι ≫ sX) := by
    haveI : IsSeparated (S.idealSheaf.subschemeι ≫ sX) := inferInstance
    haveI : LocallyOfFiniteType (S.idealSheaf.subschemeι ≫ sX) := inferInstance
    haveI : QuasiCompact (S.idealSheaf.subschemeι ≫ sX) := inferInstance
    exact ⟨⟩
  have hTvar : IsNormalVariety ℂ (T.idealSheaf.subschemeι ≫ sY) := by
    refine ⟨?_, inferInstance⟩
    haveI : IsSeparated (T.idealSheaf.subschemeι ≫ sY) := inferInstance
    haveI : LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sY) := inferInstance
    haveI : QuasiCompact (T.idealSheaf.subschemeι ≫ sY) := inferInstance
    exact ⟨⟩
  have hcoeff : ∀ (B : RDivisor S.idealSheaf.subscheme) {P : Mori.PrimeDivisor S.idealSheaf.subscheme}
      {Q : Mori.PrimeDivisor T.idealSheaf.subscheme},
      Mori.RationalMap.transformPrimeDivisor τ P = some Q →
      (Mori.RationalMap.transformDivisor τ B).coeff Q = B.coeff P := fun B P Q hPQ =>
    hτ.coeff_transformDivisor hSvar hTvar hPQ B
  have hex : ∀ P : Mori.PrimeDivisor T.idealSheaf.subscheme,
      ∃ Q, Mori.RationalMap.transformPrimeDivisor τ Q = some P := by
    intro P
    by_contra hne
    exact hτ.not_isInverseExceptional P fun Q hQ => hne ⟨Q, hQ⟩
  have huniq : ∀ {Q Q' : Mori.PrimeDivisor S.idealSheaf.subscheme}
      {P : Mori.PrimeDivisor T.idealSheaf.subscheme},
      Mori.RationalMap.transformPrimeDivisor τ Q = some P →
      Mori.RationalMap.transformPrimeDivisor τ Q' = some P → Q' = Q := by
    intro Q Q' P hQ hQ'
    have h1 := hcoeff (Finsupp.single Q 1) hQ
    have h2 := hcoeff (Finsupp.single Q 1) hQ'
    rw [h1] at h2
    by_contra hne
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hne] at h2
  choose g hg using hex
  set a : Mori.PrimeDivisor S.idealSheaf.subscheme → ℝ := fun Q =>
    (Mori.RationalMap.transformPrimeDivisor τ Q).elim (Θ.coeff Q) Ψ.coeff with ha
  have hfin : (Function.support a).Finite := by
    refine ((Θ.support.finite_toSet).union (Ψ.support.finite_toSet.image g)).subset ?_
    intro Q hQ
    by_cases hnone : Mori.RationalMap.transformPrimeDivisor τ Q = none
    · left
      simp only [ha, hnone, Option.elim_none, Function.mem_support,
        DivisorWithCoeffs.coeff_apply] at hQ
      simpa using hQ
    · obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.mp hnone
      right
      simp only [ha, hP, Option.elim_some, Function.mem_support,
        DivisorWithCoeffs.coeff_apply] at hQ
      refine ⟨P, by simpa using hQ, ?_⟩
      exact (huniq (hg P) hP).symm
  have hlift : RationalMap.liftDivisor τ Θ Ψ = Finsupp.ofSupportFinite a hfin := by
    unfold RationalMap.liftDivisor
    exact dif_pos hfin
  rw [hlift]
  ext P
  obtain ⟨Q, hQ⟩ : ∃ Q, Mori.RationalMap.transformPrimeDivisor τ Q = some P := ⟨g P, hg P⟩
  have := hcoeff (Finsupp.ofSupportFinite a hfin) hQ
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at this
  rw [DivisorWithCoeffs.coeff_apply]
  rw [this, Finsupp.ofSupportFinite_coe]
  simp [ha, hQ, DivisorWithCoeffs.coeff_apply]

end MMP.BCHM.IsRestrictionSetting
