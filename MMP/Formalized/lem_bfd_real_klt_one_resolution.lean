module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.PairClasses
import MMP.AlgebraicGeometry.Singularities.DivisorOverBirationalModel

/-!
# Kawamata log terminality is tested on one log resolution

Let `X` be a normal variety over a perfect field, `Δ` a boundary on `X` with `K_X + Δ`
`ℝ`-Cartier and `f : Y ⟶ X` a log resolution of `(X, Δ)`. Let `K_Y` be a canonical divisor of
`Y` with `f_* K_Y = K_X`, and `Γ` the `ℝ`-divisor on `Y` with `K_Y + Γ = f^*(K_X + Δ)`. If every
coefficient of `Γ` is smaller than `1`, then `(X, Δ)` is Kawamata log terminal.

## Main results

* `Flips.IsLogResolution.isKawamataLogTerminal_of_forall_coeff_lt_one`: if every coefficient of
  `Γ` is smaller than `1`, then `(X, Δ)` is Kawamata log terminal.

## Implementation notes

The push-forward `f_* K_Y` is the birational transform of `K_Y` along `f`, and the pull-back
`f^*(K_X + Δ)` is expressed by `Flips.IsRCartierPullback`. The base field is assumed perfect, so
that canonical divisors are divisors of rational top forms.

## References

* J. Kollár et al., *Flips and abundance for algebraic threefolds*, 2.13
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **klt is tested on one log resolution.** Let `X` be a normal variety of dimension `n` over a
perfect field `k` with canonical divisor `K_X`, `Δ` a boundary with `K_X + Δ` `ℝ`-Cartier and
`f : Y ⟶ X` a log resolution of `(X, Δ)`. Let `K_Y` be a canonical divisor of `Y` with
`f_* K_Y = K_X` and `Γ` the `ℝ`-divisor on `Y` with `K_Y + Γ = f^*(K_X + Δ)`. If every
coefficient of `Γ` is `< 1`, then `(X, Δ)` is Kawamata log terminal. -/
@[mmp "lem_bfd_real_klt_one_resolution"]
public theorem IsLogResolution.isKawamataLogTerminal_of_forall_coeff_lt_one {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] {n : ℕ} {K_X : Divisor X}
    {Δ : RDivisor X} {f : Y ⟶ X} (hf : IsLogResolution sX Δ f)
    (hK_X : K_X.IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K_X + Δ))
    {K_Y : Divisor Y} (hK_Y : K_Y.IsCanonicalDivisor (f ≫ sX) n)
    (hpush : Mori.RationalMap.transformDivisor f.toRationalMap K_Y = K_X)
    {Γ : RDivisor Y} (hΓ : IsRCartierPullback f (Divisor.toRDivisor K_X + Δ)
      (Divisor.toRDivisor K_Y + Γ))
    (hlt : ∀ P : Mori.PrimeDivisor Y, Γ.coeff P < 1) :
    IsKawamataLogTerminal sX n K_X Δ := by
  classical
  obtain ⟨hlv, hYvar, hYsm, hfp, hfb, G, -, hGiff, hGsnc⟩ := id hf
  have hX : IsNormalVariety k sX := hlv.isNormalVariety
  refine ⟨hlv, hK_X, hKΔ, fun F hF b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨-, -, -, E₀, -, -, -, -, hE₀F, -, -⟩ := id ha
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI := hfp
  haveI : IsDominant f := hfb.isDominant
  haveI : AlgebraicGeometry.IsVariety k sX := hX.1
  haveI : AlgebraicGeometry.IsVariety k (f ≫ sX) := hYvar
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨ω, hω0, rfl, rfl⟩ :=
    MMP.Positivity.exists_divisorOfForm_eq_of_transformDivisor_eq hX hY hfb hK_X hK_Y hpush
  have hcrep := isDiscrepancy_comap_functionFieldMap_iff hX hω0 hK_X hKΔ f hY hfb hΓ hK_Y
  have hsupp : ∀ P, Γ.coeff P ≠ 0 → G.coeff P = 1 := by
    obtain ⟨Ex, aE, GP', hEx, hGP', -, hform⟩ := discrepancy_formula hX Δ ω hω0 hK_X hKΔ f hY hfb
    have hGG := IsRCartierPullback.eq f hGP' hΓ
    intro P hP
    refine (hGiff P).mpr ?_
    by_cases hex : IsExceptionalPrimeDivisor sX f P
    · exact Or.inr hex
    · left
      have hPEx : P ∉ Ex := fun h => hex ((hEx P).mp h)
      have h := DFunLike.congr_fun hform P
      simp only [Finsupp.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.single_apply, Finset.sum_ite_eq', hPEx, if_false, add_zero, hGG] at h
      rw [DivisorWithCoeffs.coeff_apply] at hP ⊢
      rwa [add_left_cancel h]
  obtain ⟨E, hE⟩ := E₀.exists_valuation_comap_eq_of_isBirationalMorphism hY hfb
  have haY := (hcrep E a).mp (by rw [hE, hE₀F]; exact ha)
  exact haY.one_add_pos_of_isSNCDivisor hY hYsm hGsnc hsupp hlt

end MMP.Flips
