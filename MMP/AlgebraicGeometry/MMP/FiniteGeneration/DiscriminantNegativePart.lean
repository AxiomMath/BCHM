module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.BirationalPushforward
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.KltTrivialQDivisor
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# The negative part of the discriminant on a birational model

Let `f : (X, B) → Y` be a klt-trivial fibration (`Flips.IsKltTrivialFibration`) over a field `k` of
characteristic zero, given by a rational pluri-form `Ω` with `K_X = div_X(Ω)` and data `(r, φ, D)`:
an integer `r ≥ 1`, a unit `φ` of `k(X)` and a `ℚ`-Cartier `ℚ`-divisor `D` on `Y` with
`K_X + B + (1/r) div_X(φ) = f^*D`. Let `B_Y` be its discriminant. Let `N` be an effective
`ℚ`-Cartier `ℚ`-divisor on `Y` with `B_Y + N ≥ 0`, let `ρ : W ⟶ Y` be a proper birational morphism
from a normal variety, and let `B_W` be the discriminant of the fibration induced by `ρ`. If
`B_W = B⁺ - B⁻` with `B⁺`, `B⁻` effective `ℚ`-divisors without common components, then there is an
effective `ℚ`-divisor `E_W` on `W` with `ρ_* E_W = 0` and `B⁻ ≤ ρ^* N + E_W`.

## Main results

* `Flips.IsKltTrivialFibration.exists_le_pullback_add_of_isInducedFibration`: the negative part of
  the discriminant on a birational model is bounded by the pull-back of `N` up to an effective
  exceptional divisor.

## Implementation notes

* The discriminants `B_Y` and `B_W` are functions on prime divisors (`Flips.discriminant`), so
  `B_Y + N ≥ 0` and `B_W = B⁺ - B⁻` are read coefficientwise. That `B⁺` and `B⁻` have no common
  components means that at every prime divisor one of their coefficients vanishes.
* The pull-back `ρ^* N` is a `ℚ`-divisor `N_W` with `Mori.QDivisor.IsPullback`; that `ρ` maps no
  generic point of `W` into `Supp N` is part of the data of that relation. The push-forward `ρ_*`
  along the birational morphism `ρ` is the birational transform `Mori.RationalMap.transformDivisor`
  of `ρ` regarded as a rational map.
* Write `s_X`, `s_Y`, `s_W` for the structure morphisms to `Spec k`, and `f_W : (X_W, B'_W) → W`
  with `ν_X : X_W ⟶ X` for the fibration induced by `ρ`. As in `Flips.IsInducedFibration`, the
  structure morphism of `X_W` is `ν_X ≫ s_X`, its canonical divisor is `div_{X_W}(ν_X^* Ω)`, and
  the boundaries `B`, `B'_W` are `ℚ`-divisors, regarded as `ℝ`-divisors. That `ρ` is a morphism of
  `k`-varieties is the equation `ρ ≫ s_Y = s_W`.
* [FujinoMori2000] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **The negative part of the discriminant on a model.** Let `f : (X, B) → Y` be a klt-trivial
fibration over a field of characteristic zero, given by a rational pluri-form `Ω` and data
`(r, φ, D)`, and `B_Y` its discriminant. Let `N` be an effective `ℚ`-Cartier `ℚ`-divisor on `Y`
with `B_Y + N ≥ 0`, `ρ : W ⟶ Y` a proper birational morphism of `k`-varieties from a normal
variety, `N_W = ρ^* N`, and `f_W : (X_W, B'_W) → W`, with `ν_X : X_W ⟶ X`, the fibration
induced by `ρ`, whose discriminant `B_W` (computed with `K_{X_W} = div(ν_X^* Ω)`) is `B⁺ - B⁻`
for effective `ℚ`-divisors `B⁺`, `B⁻` without common components. Then there is an effective
`ℚ`-divisor `E_W` on `W` with `ρ_* E_W = 0` and `B⁻ ≤ ρ^* N + E_W`. -/
@[mmp "lem_iit_negative_part_bound"]
public theorem IsKltTrivialFibration.exists_le_pullback_add_of_isInducedFibration {k : Type u}
    [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D)
    {N : QDivisor Y} (hN0 : 0 ≤ N) (hNq : N.IsQCartier)
    (hBN : ∀ P : Mori.PrimeDivisor Y,
      0 ≤ discriminant sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P + (N.coeff P : ℝ))
    {W : Scheme.{u}} {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] (hW : IsNormalVariety k sW) {ρ : W ⟶ Y} (hρs : ρ ≫ sY = sW)
    [IsProper ρ] (hρ : IsBirationalMorphism ρ)
    (hNρ : ∀ T : irreducibleComponents W, ρ (componentGenericPoint W T) ∉ N.supp)
    {NW : QDivisor W} (hNW : N.IsPullback ρ hNρ NW)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {f' : X' ⟶ W}
    {B' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor W}
    (hind : IsInducedFibration sX f ρ n Ω (QDivisor.toRDivisor B) φ D νX f'
      (QDivisor.toRDivisor B') φ' D')
    {Bp Bm : QDivisor W} (hBp : 0 ≤ Bp) (hBm : 0 ≤ Bm)
    (hBpm : ∀ P : Mori.PrimeDivisor W, Bp.coeff P = 0 ∨ Bm.coeff P = 0)
    (hBW : ∀ P : Mori.PrimeDivisor W,
      discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
        (QDivisor.toRDivisor B') P = ((Bp.coeff P - Bm.coeff P : ℚ) : ℝ)) :
    ∃ EW : QDivisor W, 0 ≤ EW ∧ RationalMap.transformDivisor ρ.toRationalMap EW = 0 ∧
      Bm ≤ NW + EW := by
  classical
  obtain ⟨BY, hBY⟩ := h.exists_qDivisor_discriminant_eq
  have hBW' : ∀ P : Mori.PrimeDivisor W,
      discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
        (QDivisor.toRDivisor B') P = (((Bp - Bm).coeff P : ℚ) : ℝ) := fun P => by
    rw [hBW P]; rfl
  have hpush := h.transformDivisor_eq_of_isInducedFibration hW hρs hρ hind hBW' hBY
  have hY : IsNormalVariety k sY := h.2.2.1
  have hX : IsNormalVariety k (ρ ≫ sY) := by rw [hρs]; exact hW
  have hNpush := MMP.Positivity.transformDivisor_of_isPullback hY hX hρ hNq hNρ hNW
  refine ⟨(Bm - NW) ⊔ 0, le_sup_right, ?_, ?_⟩
  · refine Finsupp.ext fun P => ?_
    obtain ⟨E, -, -, hE⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hX hρ P
    have h1 : (Bp - Bm) E = BY P := by
      rw [← hE (Bp - Bm), hpush]
    have h2 : NW E = N P := by
      rw [← hE NW, hNpush]
    have h3 : (0 : ℚ) ≤ BY P + N P := by
      have := hBN P
      rw [hBY P] at this
      have h4 : (0 : ℝ) ≤ ((BY P + N P : ℚ) : ℝ) := by push_cast; exact this
      exact_mod_cast h4
    have h5 : (0 : ℚ) ≤ N P := hN0 P
    have h6 : Bm E ≤ NW E := by
      rcases hBpm E with h7 | h7
      · have : (Bp - Bm) E = - Bm E := by
          rw [Finsupp.sub_apply]; change Bp.coeff E - Bm E = _
          rw [h7]; ring
        linarith
      · change Bm.coeff E ≤ _ at *
        rw [h7, h2]; exact h5
    rw [hE]
    simp only [Finsupp.sup_apply, Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact sup_eq_right.mpr (sub_nonpos.mpr h6)
  · refine Finsupp.le_def.mpr fun P => ?_
    simp only [Finsupp.add_apply, Finsupp.sup_apply, Finsupp.sub_apply, Finsupp.coe_zero,
      Pi.zero_apply]
    have := le_sup_left (a := Bm P - NW P) (b := (0 : ℚ))
    linarith

end MMP.Flips
