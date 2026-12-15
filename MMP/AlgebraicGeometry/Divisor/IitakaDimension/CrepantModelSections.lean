module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.SectionsAddExceptional
public import MMP.AlgebraicGeometry.Divisor.LinearSystem

/-!
# Crepant models have the same multiple section spaces

Let `μ : X' ⟶ X` be a proper birational morphism of normal varieties over a field `k`, `D` a
`ℚ`-Cartier `ℚ`-divisor on `X` (for instance `D = K_X + Δ`) with pull-back `μ^*D`, and `E ≥ 0` a
`ℚ`-divisor on `X'` with `μ_*E = 0`. Put `D' = μ^*D + E` (for instance `D' = K_{X'} + Δ'`). Then
for every integer `m ≥ 0`, `H⁰(X', 𝒪_{X'}(⌊mD'⌋)) = H⁰(X, 𝒪_X(⌊mD⌋))` inside `k(X') = k(X)`.

We have `mD' = μ^*(mD) + mE` with `mE ≥ 0` and `μ_*(mE) = 0`, and for a nonzero rational function
`s`, `div(s) + ⌊M⌋ ≥ 0` if and only if `div(s) + M ≥ 0` since `div(s)` is integral; so the equality
of section spaces follows from `Flips.ord_add_pullback_add_exceptional_nonneg_iff` with `L = mD`.

## Main results

* `Flips.image_sections_roundDown_nsmul_eq_of_isPullback_add`:
  `H⁰(X', 𝒪_{X'}(⌊mD'⌋)) = H⁰(X, 𝒪_X(⌊mD⌋))` for `D' = μ^*D + E` and every `m : ℕ`.

## Implementation notes

* Fujino and Mori [FujinoMori2000] fix `K_X = div_X(Ω)`, `K_{X'} = div_{X'}(μ^*Ω)`, an integer
  `b₀ ≥ 1` with `b₀(K_X + Δ)` Cartier and `b₀Δ'` integral, and prove the equality in the degrees
  `m = i b₀`, with `X` and `μ` projective. None of this is needed: the statement holds for any
  `ℚ`-Cartier `ℚ`-divisor `D` and `D' = μ^*D + E`, in every degree `m`, with `μ` proper and `X`
  any normal variety.
* The pull-back `μ^*D` is any `ℚ`-divisor `L'` with `Mori.QDivisor.IsPullback`, and `μ_*` is the
  birational transform `Mori.RationalMap.transformDivisor` along `μ`.
* `H⁰(X, 𝒪_X(⌊mD⌋))` is read in `k(X)` through `Mori.rationalFunctionsEquivFunctionField`, and
  `k(X)` is identified with `k(X')` by `AlgebraicGeometry.functionFieldMap μ`; the equality of
  section spaces is the equality of the image of `H⁰(X, 𝒪_X(⌊mD⌋))` with `H⁰(X', 𝒪_{X'}(⌊mD'⌋))`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000]
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- A rational function lies in the image of the global sections of `𝒪_X(M)` in `k(X)` if and only
if it is zero or `ord_E g ≥ -M_E` along every prime divisor `E`. -/
private theorem mem_range_sections_iff_aux {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (M : Divisor X) (g : X.functionField) :
    g ∈ Set.range (fun φ : M.divisorialSubmodule ⊤ =>
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) ↔
      ∀ E : Mori.PrimeDivisor X, g = 0 ∨ -M.coeff E ≤ X.ord g E.genericPoint := by
  have key := Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' M ⊤ g
  have hid : ∀ x, (rationalFunctionsPresheaf X).map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op x
      = x := fun x => by
    have : (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ := rfl
    rw [this, op_id, CategoryTheory.Functor.map_id]
    rfl
  simp only [hid] at key
  have hne : ∀ E : Mori.PrimeDivisor X,
      (E.support ∩ ((⊤ : X.Opens) : Set X)).Nonempty := fun E => by
    have : E.genericPoint ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact ⟨_, this, trivial⟩
  rw [show (∀ E : Mori.PrimeDivisor X, g = 0 ∨ -M.coeff E ≤ X.ord g E.genericPoint) ↔
      ∀ E : Mori.PrimeDivisor X, (E.support ∩ ((⊤ : X.Opens) : Set X)).Nonempty →
        g = 0 ∨ -M.coeff E ≤ X.ord g E.genericPoint from
    ⟨fun h E _ => h E, fun h E => h E (hne E)⟩, ← key]
  constructor
  · rintro ⟨φ, rfl⟩
    have : (rationalFunctionsPresheafTopEquiv X).symm
        ((rationalFunctionsEquivFunctionField X).symm
          (rationalFunctionsEquivFunctionField X
            (Divisor.sectionToRationalFunctions φ))) = φ.1 := by
      rw [RingEquiv.symm_apply_apply]
      exact (rationalFunctionsPresheafTopEquiv X).symm_apply_apply _
    rw [this]
    exact φ.2
  · intro h
    refine ⟨⟨_, h⟩, ?_⟩
    change rationalFunctionsEquivFunctionField X
      (rationalFunctionsPresheafTopEquiv X
        ((rationalFunctionsPresheafTopEquiv X).symm
          ((rationalFunctionsEquivFunctionField X).symm g))) = g
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- For a nonzero rational function `g`, `-⌊M_E⌋ ≤ ord_E g` for all prime divisors `E` if and only
if `0 ≤ ord_E g + M_E` for all `E`. -/
private theorem forall_neg_roundDown_le_iff_aux {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (M : QDivisor X) (g : X.functionField) (hg : g ≠ 0) :
    (∀ E : Mori.PrimeDivisor X,
        g = 0 ∨ -(DivisorWithCoeffs.roundDown M).coeff E ≤ X.ord g E.genericPoint) ↔
      ∀ P : Mori.PrimeDivisor X, 0 ≤ (X.ord g P.genericPoint : ℚ) + M.coeff P := by
  refine forall_congr' fun E => ?_
  rw [DivisorWithCoeffs.coeff_roundDown]
  simp only [hg, false_or]
  rw [neg_le, Int.le_floor]
  push_cast
  constructor <;> intro h <;> linarith

/-- The pull-back of `D` multiplies by `m` when `D` is multiplied by `m`. -/
private theorem isPullback_nsmul_aux {X X' : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (μ : X' ⟶ X) {D : QDivisor X}
    (hD : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D.supp)
    {L' : QDivisor X'} (hL' : D.IsPullback μ hD L') (m : ℕ)
    (hm : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ (m • D).supp) :
    (m • D).IsPullback μ hm (m • L') := by
  intro n hn D₀ hD₀ hc
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have : D₀ = 0 := Divisor.toQDivisor_injective (by rw [hD₀]; simp)
    subst this
    exact ⟨0, by simp, Divisor.isPullback_zero _⟩
  · have h' : Divisor.toQDivisor D₀ = ((n * m : ℕ) : ℤ) • D := by
      rw [hD₀, ← natCast_zsmul D m, ← mul_smul]
      push_cast
      rfl
    obtain ⟨D', h1, h2⟩ := hL' (n * m) (Nat.mul_pos hn hm0) D₀ h' hc
    refine ⟨D', ?_, h2⟩
    rw [h1, ← natCast_zsmul L' m, ← mul_smul]
    push_cast
    rfl

/-- **Crepant models have the same multiple section spaces.** Let `μ : X' ⟶ X` be a proper
birational morphism of normal varieties, `D` a `ℚ`-Cartier `ℚ`-divisor on `X` with pull-back
`L' = μ^*D`, `E ≥ 0` a `ℚ`-divisor on `X'` with `μ_*E = 0`, and `D' = μ^*D + E`. Then for every
`m : ℕ`, `H⁰(X', 𝒪_{X'}(⌊mD'⌋)) = H⁰(X, 𝒪_X(⌊mD⌋))` inside `k(X') = k(X)`. -/
@[mmp "lem_iit_crepant_sections"]
public theorem image_sections_roundDown_nsmul_eq_of_isPullback_add {k : Type u} [Field k]
    {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety k sX) (μ : X' ⟶ X) (hX' : IsNormalVariety k (μ ≫ sX))
    [IsProper μ] [IsDominant μ] (hμ : IsBirationalMorphism μ)
    {D : QDivisor X} (hDq : D.IsQCartier)
    (hD : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D.supp)
    {L' : QDivisor X'} (hL' : D.IsPullback μ hD L')
    {E : QDivisor X'} (hE : 0 ≤ E)
    (hμE : RationalMap.transformDivisor (X := X') μ.toRationalMap E = 0)
    {D' : QDivisor X'} (hD' : D' = L' + E) (m : ℕ) :
    functionFieldMap μ '' Set.range
        (fun φ : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) =
      Set.range (fun ψ : (DivisorWithCoeffs.roundDown (m • D')).divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X' (Divisor.sectionToRationalFunctions ψ)) := by
  have hbij : Function.Bijective (functionFieldMap μ) := hμ.functionFieldMap_bijective
  have hmQ : (m • D).IsQCartier := by
    obtain ⟨n, hn, D₀, hD₀, hc⟩ := hDq
    refine ⟨n, hn, (m : ℤ) • D₀, ?_, hc.zsmul _⟩
    rw [map_zsmul, hD₀, natCast_zsmul]
    exact smul_comm _ _ _
  have hmD : ∀ Z : irreducibleComponents X',
      μ (componentGenericPoint X' Z) ∉ (m • D).supp := fun Z h => by
    refine hD Z ?_
    obtain ⟨F, hF, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
    refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨F, fun h0 => hF ?_, hx⟩
    simp [h0]
  have hmL : (m • D).IsPullback μ hmD (m • L') := isPullback_nsmul_aux μ hD hL' m hmD
  have hmE : 0 ≤ m • E := nsmul_nonneg hE m
  have hmμE : RationalMap.transformDivisor (X := X') μ.toRationalMap (m • E) = 0 := by
    rw [map_nsmul, hμE, smul_zero]
  have key : ∀ s : X.functionField, s ≠ 0 →
      ((∀ P : Mori.PrimeDivisor X, 0 ≤ (X.ord s P.genericPoint : ℚ) + (m • D).coeff P) ↔
        ∀ Q : Mori.PrimeDivisor X',
          0 ≤ (X'.ord (functionFieldMap μ s) Q.genericPoint : ℚ) + (m • D').coeff Q) := by
    intro s hs
    refine Iff.trans (ord_add_pullback_add_exceptional_nonneg_iff hX μ hX' hμ hmQ hmD hmL hmE
      hmμE hs).symm (forall_congr' fun Q => ?_)
    subst hD'
    rw [smul_add, DivisorWithCoeffs.coeff_add, add_assoc]
  ext g'
  obtain ⟨s, rfl⟩ := hbij.2 g'
  rw [hbij.1.mem_set_image, mem_range_sections_iff_aux, mem_range_sections_iff_aux]
  by_cases hs : s = 0
  · subst hs
    simp
  · have hs' : functionFieldMap μ s ≠ 0 := (map_ne_zero _).mpr hs
    rw [forall_neg_roundDown_le_iff_aux _ s hs, forall_neg_roundDown_le_iff_aux _ _ hs']
    exact key s hs

end MMP.Flips
