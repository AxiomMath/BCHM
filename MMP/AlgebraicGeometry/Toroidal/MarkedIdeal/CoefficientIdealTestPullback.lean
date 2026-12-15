module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdeal

/-!
# Coefficient ideals pull back along test morphisms

Let `k` be an algebraically closed field of characteristic `0`, let `B` and `B'` be schemes over
`k` with divisors `DB` and `DB'` (`Mori.Divisor`), and let `f : W ⟶ B` with log structure `DW` be
log smooth over `(B, DB)` (`IsLogSmoothOver`). Let `g : W' ⟶ W` be a test morphism
(`IsTestMorphism`) from `f' : W' ⟶ B'` with log structure `DW'` over `(B', DB')`: either `g` is
smooth and `B' = B`, or `g` is the normalized base change (`IsNormalizedBaseChange`) of `W` along a
base modification `B' ⟶ B` (`IsBaseModification`). For a marked ideal `(ℐ, a)` on `W`, write `g^*ℐ`
for `ℐ.comap g`, `𝒞(ℐ, a)` for `MarkedIdeal.coefficientIdeal f DW (ℐ, a)` and `𝒞'` for
`MarkedIdeal.coefficientIdeal f' DW'`. Then `𝒞'(g^*ℐ, a) = g^*𝒞(ℐ, a)`.

For every `i : ℕ` the `i`-th log derivative ideals satisfy
`logDerivativeIdeal f' DW' i (g^*ℐ) = g^*(logDerivativeIdeal f DW i ℐ)`, and
`Scheme.IdealSheafData.comap g` commutes with suprema, finite products and powers of ideals.
`MarkedIdeal.homogenizedSum` is built from log derivative ideals by suprema, finite products and
powers, so `𝒞'(g^*ℐ, a) = g^*𝒞(ℐ, a)`.

## Main results

* `IsTestMorphism.coefficientIdeal_comap`: `𝒞'(g^*ℐ, a) = g^*𝒞(ℐ, a)` for a test morphism `g`.

## Implementation notes

* The pullback `g^*(ℐ, a)` of a marked ideal is `(ℐ.comap g, a)`; the marked ideals `𝒞'(g^*ℐ, a)`
  and `g^*𝒞(ℐ, a)` both have marking `a!`.
* No hypothesis `a ≥ 1` is imposed: for `a = 0` the coefficient ideals `𝒞'(g^*ℐ, 0)` and
  `𝒞(ℐ, 0)` are the zero ideal with marking `1`, and the zero ideal pulls back to the zero ideal.
* The base field is assumed algebraically closed of characteristic `0`, the hypotheses under
  which `IsNormalizedBaseChange.logDerivativeIdeal_comap` holds.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace FunctorialCoefficientAux

variable {X Y : Scheme.{u}}

private theorem comap_iSup_sheaf (g : Y ⟶ X) {ι : Sort*}
    (J : ι → X.IdealSheafData) : (⨆ i, J i).comap g = ⨆ i, (J i).comap g :=
  (Scheme.IdealSheafData.map_gc g).l_iSup

private theorem comap_prod_sheaf (g : Y ⟶ X) {ι : Type*} (t : Finset ι)
    (J : ι → X.IdealSheafData) : (∏ i ∈ t, J i).comap g = ∏ i ∈ t, (J i).comap g := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.comap_top]
    exact Scheme.IdealSheafData.one_eq_top.symm
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Stacks.IdealSheaf.comap_mul, ih]

private theorem comap_pow_sheaf (g : Y ⟶ X) (J : X.IdealSheafData) (n : ℕ) :
    (J ^ n).comap g = J.comap g ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
    exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih => rw [pow_succ, pow_succ, Stacks.IdealSheaf.comap_mul, ih]

/-- The homogenized sum of weight `c` commutes with pullback of ideal sheaves. -/
private theorem comap_homogenizedSum (g : Y ⟶ X) {ι : Type*} [Fintype ι] (c : ℕ)
    (𝔞 : ι → MarkedIdeal X) :
    (MarkedIdeal.homogenizedSum c 𝔞).I.comap g =
      (MarkedIdeal.homogenizedSum c (fun i ↦ (⟨(𝔞 i).I.comap g, (𝔞 i).m⟩ : MarkedIdeal Y))).I := by
  show (⨆ (l : ι → ℕ) (_ : ∑ i, l i * (𝔞 i).m = c), ∏ i, (𝔞 i).I ^ l i).comap g = _
  rw [comap_iSup_sheaf]
  refine iSup_congr fun l ↦ ?_
  rw [comap_iSup_sheaf]
  refine iSup_congr fun hl ↦ ?_
  rw [comap_prod_sheaf]
  simp only [comap_pow_sheaf]

/-- If the derivative ideals pull back, so does the coefficient ideal. -/
private theorem coefficientIdeal_comap_of_derivatives {B B' W W' : Scheme.{u}} (f : W ⟶ B)
    (f' : W' ⟶ B') (DW : W.IdealSheafData) (DW' : W'.IdealSheafData) (g : W' ⟶ W)
    (h : ∀ (I : W.IdealSheafData) (i : ℕ),
      logDerivativeIdeal f' DW' i (I.comap g) = (logDerivativeIdeal f DW i I).comap g)
    (𝔞 : MarkedIdeal W) :
    MarkedIdeal.coefficientIdeal f' DW' ⟨𝔞.I.comap g, 𝔞.m⟩ =
      ⟨(MarkedIdeal.coefficientIdeal f DW 𝔞).I.comap g,
        (MarkedIdeal.coefficientIdeal f DW 𝔞).m⟩ := by
  have e := comap_homogenizedSum g 𝔞.m.factorial
    (fun i : Fin 𝔞.m ↦ (⟨logDerivativeIdeal f DW i 𝔞.I, 𝔞.m - i⟩ : MarkedIdeal W))
  show MarkedIdeal.homogenizedSum _ _ = ⟨_, _⟩
  unfold MarkedIdeal.coefficientIdeal
  simp only [h]
  rw [e]
  rfl

/-- The base change case, over an algebraically closed field of characteristic `0`. -/
private theorem coefficientIdeal_comap_of_isNormalizedBaseChange {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hW : IsLogSmoothOver sB DB f DW) (hβ : IsBaseModification sB sB'' DB D'' β)
    (𝔞 : MarkedIdeal W) :
    MarkedIdeal.coefficientIdeal f'' DW'' ⟨𝔞.I.comap g, 𝔞.m⟩ =
      ⟨(MarkedIdeal.coefficientIdeal f DW 𝔞).I.comap g,
        (MarkedIdeal.coefficientIdeal f DW 𝔞).m⟩ :=
  coefficientIdeal_comap_of_derivatives f f'' DW DW'' g
    (fun I i ↦ hbc.logDerivativeIdeal_comap hW hβ I i) 𝔞

end FunctorialCoefficientAux

/-- **Coefficient ideals pull back along test morphisms.** Let `f : W ⟶ B` with log structure
`DW` be log smooth over `(B, DB)`, over an algebraically closed field of characteristic `0`, and
let `g : W' ⟶ W` be a test morphism to `f' : W' ⟶ B'` with log structure `DW'`. Then for every
marked ideal `(ℐ, a)` on `W`, the coefficient ideal of `(g^*ℐ, a)` with respect to `f'` and `DW'`
is the pullback along `g` of the coefficient ideal of `(ℐ, a)` with respect to `f` and `DW`. -/
@[mmp "lem_tzn1_mk_functorial_coefficient"]
public theorem IsTestMorphism.coefficientIdeal_comap {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f' : W' ⟶ B'}
    {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) (hW : IsLogSmoothOver sB DB f DW)
    (𝔞 : MarkedIdeal W) :
    MarkedIdeal.coefficientIdeal f' DW' ⟨𝔞.I.comap g, 𝔞.m⟩ =
      ⟨(MarkedIdeal.coefficientIdeal f DW 𝔞).I.comap g,
        (MarkedIdeal.coefficientIdeal f DW 𝔞).m⟩ := by
  cases hg with
  | of_smooth g =>
    exact FunctorialCoefficientAux.coefficientIdeal_comap_of_derivatives f _ DW _ g
      (fun I i ↦ hW.logDerivativeIdeal_comap_of_smooth g I i) 𝔞
  | of_isNormalizedBaseChange hβ h =>
    exact FunctorialCoefficientAux.coefficientIdeal_comap_of_isNormalizedBaseChange h hW hβ 𝔞

end MMP
