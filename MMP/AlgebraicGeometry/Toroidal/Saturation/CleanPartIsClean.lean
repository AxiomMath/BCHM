module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Clean
public import MMP.AlgebraicGeometry.Toroidal.Saturation.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealInvertibleMonomial

/-!
# The clean part of a balanced ideal sheaf is clean

Let `(W, D_W, f)` be a `B`-scheme over a base `(B, D_B)`, where `B` lies over a field `k` by
`s_B : B ⟶ Spec k`, and let `ℐ ⊆ 𝒪_W` be a balanced ideal sheaf (`IsBalanced`). Then its clean part
`ℐ^cln = ℳ(ℐ)⁻¹ℐ` (`cleanPart`) is clean (`IsClean`): `𝒟^∞_{W/B}(ℐ^cln) = 𝒪_W`.

Since `ℐ ⊆ ℳ(ℐ)` and `ℳ(ℐ)` is invertible, `ℐ = ℳ(ℐ) · ℐ^cln`. As `ℳ(ℐ)` is a monomial ideal,
derivative ideals commute with it (`IsMonomialIdeal.logDerivativeIdeal_mul`), so
`ℳ(ℐ) · 𝒟^∞(ℐ^cln) = 𝒟^∞(ℐ) = ℳ(ℐ)`, the last equality because `ℐ` is logarithmically clean.
Cancelling the invertible ideal `ℳ(ℐ)` gives `𝒟^∞(ℐ^cln) = 𝒪_W`.

## Main results

* `IsBalanced.isClean_cleanPart`: the clean part of a balanced ideal sheaf is clean.

## Implementation notes

* [ATW] states that the clean part of a balanced ideal sheaf is clean for a log smooth `B`-scheme.
  The proof uses only that `ℳ(ℐ)` is an invertible monomial ideal containing `ℐ` and that `ℐ` is
  logarithmically clean, all of which are part of balancedness, so `IsBalanced.isClean_cleanPart`
  does not assume `(W, D_W, f)` log smooth.

## References

* [ATW] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization
  of ideals*, arXiv:2003.03659.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace CleanPartAux

/-- An effective Cartier divisor can be cancelled from an inclusion `N A ≤ N B`. -/
private theorem le_of_mul_le_mul {X : Scheme.{u}} {A B N : X.IdealSheafData}
    (hN : Stacks.Divisors.IsEffectiveCartierDivisor N) (h : N * A ≤ N * B) : A ≤ B := by
  have key : A ⊓ B = A := by
    choose U hU hxU b hb hgen using fun x : X =>
      Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor N hN x
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun x : X => (⟨U x, hU x⟩ : X.affineOpens))
      (top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hxU z⟩) fun x => ?_
    rw [Scheme.IdealSheafData.ideal_inf]
    refine inf_eq_left.2 fun y hy => ?_
    have h1 := Scheme.IdealSheafData.le_def.1 h ⟨U x, hU x⟩
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Pi.mul_apply, hgen x] at h1
    have h2 := h1 (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (b x)) hy)
    obtain ⟨c, hc, hcy⟩ := Ideal.mem_span_singleton_mul.mp h2
    have : c = y := (hb x).left hcy
    exact this ▸ hc
  exact inf_eq_left.1 key

end CleanPartAux

/-- **The clean part is clean.** If `ℐ` is a balanced ideal sheaf on a `B`-scheme `(W, D_W, f)`,
then its clean part `ℐ^cln = ℳ(ℐ)⁻¹ℐ` is clean: `𝒟^∞_{W/B}(ℐ^cln) = 𝒪_W`. -/
@[mmp "lem_tzn1_or_clean_part_clean"]
public theorem IsBalanced.isClean_cleanPart {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW I : W.IdealSheafData}
    (hI : IsBalanced sB DB f DW I) :
    IsClean f DW (cleanPart sB f DW I) := by
  obtain ⟨hclean, hmon, hinv⟩ := hI
  set M := monomialSaturation sB f DW I with hM
  have hIM : I ≤ M :=
    le_sInf fun J hJ V g hg => hJ V [] (fun _ h => by cases h) g hg
  have hcol : Resolution.idealColon I M = I.colon M (fg_ideal_of_isEffectiveCartierDivisor M hinv) :=
    by
    unfold Resolution.idealColon
    exact Scheme.IdealSheafData.ofIdeals_ideal
      (Scheme.IdealSheafData.colon I M (fg_ideal_of_isEffectiveCartierDivisor M hinv))
  have hMC : M * cleanPart sB f DW I = I := by
    show M * Resolution.idealColon I M = I
    rw [hcol]
    exact mul_colon_eq_of_isEffectiveCartierDivisor M I hinv hIM
  have hsat : logDifferentialSaturation f DW I = M := hclean
  have hle : M ≤ M * logDifferentialSaturation f DW (cleanPart sB f DW I) := by
    calc M = logDifferentialSaturation f DW I := hsat.symm
      _ = ⨆ a : ℕ, logDerivativeIdeal f DW a (M * cleanPart sB f DW I) := by
          rw [hMC]; rfl
      _ ≤ M * logDifferentialSaturation f DW (cleanPart sB f DW I) := by
          refine iSup_le fun a => ?_
          rw [IsMonomialIdeal.logDerivativeIdeal_mul hmon hinv]
          exact mul_le_mul_right (le_iSup (fun a : ℕ => logDerivativeIdeal f DW a
            (cleanPart sB f DW I)) a) M
  have h2 : M * (⊤ : W.IdealSheafData) ≤ M * logDifferentialSaturation f DW (cleanPart sB f DW I) := by
    rw [← Scheme.IdealSheafData.one_eq_top, mul_one]
    exact hle
  exact top_le_iff.1 (CleanPartAux.le_of_mul_le_mul hinv h2)

end MMP
