module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Divisor.Arithmetic
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.SectionsAddExceptional
public import MMP.AlgebraicGeometry.Singularities.Adjunction.SmoothDivisorResidueRestriction
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
# The section sandwich

Let `ρ : W ⟶ C'` be a proper birational morphism of normal varieties over a field `k`, with `C'`
smooth, `b ≥ 1` an integer, and `D''`, `N ≥ 0` `ℚ`-divisors on `C'` such that
`H⁰(C', 𝒪_{C'}(⌊i(D'' + bN)⌋)) = H⁰(C', 𝒪_{C'}(⌊iD''⌋))` for every `i ≥ 0`. Let `B⁻`, `E_W` be
effective `ℚ`-divisors on `W` with `ρ_*E_W = 0` and `B⁻ ≤ ρ^*N + E_W`, `ε ≥ 0` rational, and `L` a
`ℚ`-divisor on `W` with `L ∼_ℚ ((1 + ε)/b) ρ^*D'' + B⁻`. Then there are integers `m, s ≥ 1` and
`u ∈ k(W)^×` such that `mL` and `sD''` are integral and
`H⁰(W, 𝒪_W(imL)) = u⁻ⁱ · H⁰(C', 𝒪_{C'}(isD''))` inside `k(W) = k(C')` for every `i ≥ 0`.

Choose `m`, `s` with `mL = sρ^*D'' + mB⁻ + div(u)` and `m ≤ sb`. A section `x` of `isD''` pulls
back to a section of `isρ^*D''`, so `u⁻ⁱx` is a section of `imL` since `B⁻ ≥ 0`. Conversely, for a
section `y` of `imL`, `x = uⁱy` satisfies `div_W(x) + ρ^*(isD'' + imN) + imE_W ≥ 0`, so
`div_{C'}(x) + isD'' + imN ≥ 0` (`Flips.ord_add_pullback_add_exceptional_nonneg_iff`), hence `x` is
a section of `⌊is(D'' + bN)⌋`, which is a section of `isD''` by hypothesis.

## Main results

* `Flips.exists_range_sections_eq_pow_mul_functionFieldMap`: the sections of `imL` on `W` are
  `u⁻ⁱ` times the sections of `isD''` on `C'`, for every `i ≥ 0`.

## Implementation notes

* Fujino and Mori state this for smooth projective varieties over `ℂ`, a projective `ρ`, and
  `L = K_W + Δ_W` with `K_W` a canonical divisor and `Δ_W ≥ 0`. The argument uses neither the
  canonical divisor nor the effectivity of `Δ_W`, which enter only through `K_W + Δ_W`, so the
  statement is made for an arbitrary `ℚ`-divisor `L` (apply it to
  `L = Divisor.toQDivisor K_W + Δ_W`). The field `k` is arbitrary, `W` is a normal variety and `ρ`
  is proper; smoothness of `C'` makes `D''` and `N` `ℚ`-Cartier, so that their pull-backs exist.
* The pull-backs `ρ^*D''`, `ρ^*N` are `ℚ`-divisors with `Mori.QDivisor.IsPullback`, and the
  push-forward `ρ_*` is the birational transform `Mori.RationalMap.transformDivisor`.
* "`mL` is integral" is that every coefficient of `mL` is an integer; then `⌊imL⌋ = imL`, and the
  sections `H⁰(W, 𝒪_W(imL))` are those of `⌊imL⌋`, `Mori.Divisor.divisorialSubmodule` over `⊤`.
  Sections are read in the function fields through `Mori.rationalFunctionsEquivFunctionField`, and
  `k(C')` is identified with `k(W)` by `AlgebraicGeometry.functionFieldMap ρ`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori Helpers_lem_voc_sections_non_positive

/-- A `ℚ`-divisor has a common denominator. -/
private theorem exists_den {X : Scheme.{u}} (A : QDivisor X) :
    ∃ d : ℕ, 0 < d ∧ ∀ P : Mori.PrimeDivisor X, ∃ n : ℤ, (d : ℚ) * A.coeff P = n := by
  classical
  refine ⟨∏ E ∈ A.support, (A E).den, Finset.prod_pos fun E _ => (A E).den_pos, fun E => ?_⟩
  by_cases hE : E ∈ A.support
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun E => (A E).den) hE
    refine ⟨(c : ℤ) * (A E).num, ?_⟩
    rw [DivisorWithCoeffs.coeff_apply]
    have h1 : ((A E).den : ℚ) * A E = (A E).num := Rat.den_mul_eq_num _
    have h2 : ((∏ E ∈ A.support, (A E).den : ℕ) : ℚ) = ((A E).den : ℚ) * c := by
      exact_mod_cast hc
    rw [h2, Int.cast_mul, Int.cast_natCast, ← h1]
    ring
  · refine ⟨0, ?_⟩
    rw [Finsupp.notMem_support_iff] at hE
    simp [DivisorWithCoeffs.coeff_apply, hE]

/-- The sections of `𝒪_X(M)` read as rational functions: `z` is one iff `ord_E z ≥ -M_E` for
every prime divisor `E`. -/
private theorem mem_range_sections_iff {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (M : Divisor X) (z : X.functionField) :
    z ∈ Set.range (fun φ : M.divisorialSubmodule ⊤ =>
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) ↔
      ∀ E : Mori.PrimeDivisor X, z = 0 ∨ -M.coeff E ≤ X.ord z E.genericPoint := by
  have key : z ∈ Set.range (fun φ : M.divisorialSubmodule ⊤ =>
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) ↔
      (rationalFunctionsPresheafTopEquiv X).symm ((rationalFunctionsEquivFunctionField X).symm z)
        ∈ M.divisorialSubmodule ⊤ := by
    constructor
    · rintro ⟨φ, rfl⟩
      simpa [Divisor.sectionToRationalFunctions] using φ.2
    · intro h
      exact ⟨⟨_, h⟩, by simp [Divisor.sectionToRationalFunctions]⟩
  rw [key]
  have h := mem_divisorialSubmodule_iff' M ⊤ z
  have hne : ∀ E : Mori.PrimeDivisor X, (E.support ∩ ((⊤ : X.Opens) : Set X)).Nonempty :=
    fun E => ⟨E.genericPoint, by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl, trivial⟩
  have hid : ∀ a, ((rationalFunctionsPresheaf X).map
      (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op).hom a = a := fun a => by simp
  rw [hid] at h
  rw [h]
  exact ⟨fun h E => h E (hne E), fun h E _ => h E⟩

/-- The sections of `𝒪_X(⌊A⌋)` read as rational functions: `z` is one iff `ord_E z + A_E ≥ 0`
for every prime divisor `E`. -/
private theorem mem_range_sections_roundDown_iff {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (A : QDivisor X) (z : X.functionField) :
    z ∈ Set.range (fun φ : A.roundDown.divisorialSubmodule ⊤ =>
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) ↔
      ∀ E : Mori.PrimeDivisor X, z = 0 ∨ 0 ≤ (X.ord z E.genericPoint : ℚ) + A.coeff E := by
  rw [mem_range_sections_iff]
  refine forall_congr' fun E => or_congr_right ?_
  rw [DivisorWithCoeffs.coeff_roundDown]
  constructor
  · intro h
    have : ((-⌊A.coeff E⌋ : ℤ) : ℚ) ≤ (X.ord z E.genericPoint : ℚ) := by exact_mod_cast h
    have h2 := Int.floor_le (A.coeff E)
    push_cast at this
    linarith
  · intro h
    have : (-(X.ord z E.genericPoint : ℚ)) ≤ A.coeff E := by linarith
    have h3 : -(X.ord z E.genericPoint) ≤ ⌊A.coeff E⌋ := Int.le_floor.mpr (by exact_mod_cast this)
    omega

private theorem coeff_nsmul' {X : Scheme.{u}} (c : ℕ) (A : QDivisor X) (E : Mori.PrimeDivisor X) :
    (c • A).coeff E = c * A.coeff E := by
  simp [DivisorWithCoeffs.coeff_apply]

private theorem mem_supp_of_mem_supp_nsmul {X : Scheme.{u}} {c : ℕ} {D : QDivisor X} {x : X}
    (h : x ∈ (c • D).supp) : x ∈ D.supp := by
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, fun h0 => hE ?_, hx⟩
  rw [coeff_nsmul', h0, mul_zero]

private theorem mem_supp_add {X : Scheme.{u}} {A B : QDivisor X} {x : X}
    (h : x ∈ (A + B).supp) : x ∈ A.supp ∨ x ∈ B.supp := by
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  by_cases hA : A.coeff E = 0
  · right
    refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, fun h0 => hE ?_, hx⟩
    rw [DivisorWithCoeffs.coeff_add, hA, h0, zero_add]
  · exact Or.inl (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, hA, hx⟩)

/-- The pull-back of a `ℕ`-multiple is the multiple of the pull-back. -/
private theorem isPullback_nsmul' {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {B : QDivisor Y}
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : QDivisor X} (h : B.IsPullback f hB B') (c : ℕ)
    (hc : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ (c • B).supp) :
    (c • B).IsPullback f hc (c • B') := by
  intro m hm D hD hDc
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · have hD0 : D = 0 := by
      apply Divisor.toQDivisor_injective
      rw [hD]
      simp
    subst hD0
    refine ⟨0, by simp, ?_⟩
    exact Divisor.isPullback_zero _
  · have hD' : Divisor.toQDivisor D = ((m * c : ℕ) : ℤ) • B := by
      rw [hD]
      ext E
      simp [DivisorWithCoeffs.coeff_smul, coeff_nsmul']
      ring
    obtain ⟨D', hD'q, hp⟩ := h (m * c) (Nat.mul_pos hm hc0) D hD' hDc
    refine ⟨D', ?_, hp⟩
    rw [hD'q]
    ext E
    simp [DivisorWithCoeffs.coeff_smul, coeff_nsmul']
    ring

section Transfer

variable {k : Type u} [Field k] {W C : Scheme.{u}} {sC : C ⟶ Spec (.of k)}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    [IsIntegral C] [IsLocallyNoetherian C] [IsNormal C]
    (hC : IsNormalVariety k sC) (hCs : IsSmoothScheme sC)
    (ρ : W ⟶ C) (hW : IsNormalVariety k (ρ ≫ sC))
    [IsProper ρ] [IsDominant ρ] (hρ : IsBirationalMorphism ρ)

include hC hCs hW hρ in
/-- Pulling back a rational function with `ord y + c D ≥ 0` gives `ord ρ^*y + c ρ^*D ≥ 0`. -/
private theorem ord_pullback_nonneg {c : ℕ} {D : QDivisor C}
    (hDsupp : ∀ Z : irreducibleComponents W, ρ (componentGenericPoint W Z) ∉ D.supp)
    {PD : QDivisor W} (hPD : D.IsPullback ρ hDsupp PD) {y : C.functionField} (hy : y ≠ 0)
    (h : ∀ P : Mori.PrimeDivisor C, 0 ≤ (C.ord y P.genericPoint : ℚ) + (c • D).coeff P)
    (Q : Mori.PrimeDivisor W) :
    0 ≤ (W.ord (functionFieldMap ρ y) Q.genericPoint : ℚ) + (c • PD).coeff Q := by
  have hcs : ∀ Z : irreducibleComponents W, ρ (componentGenericPoint W Z) ∉ (c • D).supp :=
    fun Z hZ => hDsupp Z (mem_supp_of_mem_supp_nsmul hZ)
  have hpb := isPullback_nsmul' hPD c hcs
  have := (ord_add_pullback_add_exceptional_nonneg_iff hC ρ hW hρ
    (MMP.Fourfold.isQCartier_of_isSmoothScheme hCs (c • D)) hcs hpb
    (E := 0) le_rfl (map_zero _) hy).mpr h Q
  simpa using this

include hC hCs hW hρ in
/-- If `ord ρ^*y + c₁ ρ^*D + c₂ ρ^*N + c₂ E ≥ 0` with `E ≥ 0` exceptional, then
`ord y + c₁ D + c₂ N ≥ 0`. -/
private theorem ord_nonneg_of_pullback {c₁ c₂ : ℕ} {D N : QDivisor C}
    (hDsupp : ∀ Z : irreducibleComponents W, ρ (componentGenericPoint W Z) ∉ D.supp)
    {PD : QDivisor W} (hPD : D.IsPullback ρ hDsupp PD)
    (hNsupp : ∀ Z : irreducibleComponents W, ρ (componentGenericPoint W Z) ∉ N.supp)
    {PN : QDivisor W} (hPN : N.IsPullback ρ hNsupp PN)
    {E : QDivisor W} (hE : 0 ≤ E)
    (hρE : RationalMap.transformDivisor (X := W) ρ.toRationalMap E = 0)
    {y : C.functionField} (hy : y ≠ 0)
    (h : ∀ Q : Mori.PrimeDivisor W, 0 ≤ (W.ord (functionFieldMap ρ y) Q.genericPoint : ℚ) +
      (c₁ • PD + c₂ • PN).coeff Q + (c₂ • E).coeff Q)
    (P : Mori.PrimeDivisor C) :
    0 ≤ (C.ord y P.genericPoint : ℚ) + (c₁ • D + c₂ • N).coeff P := by
  have h1 : ∀ Z : irreducibleComponents W, ρ (componentGenericPoint W Z) ∉ (c₁ • D).supp :=
    fun Z hZ => hDsupp Z (mem_supp_of_mem_supp_nsmul hZ)
  have h2 : ∀ Z : irreducibleComponents W, ρ (componentGenericPoint W Z) ∉ (c₂ • N).supp :=
    fun Z hZ => hNsupp Z (mem_supp_of_mem_supp_nsmul hZ)
  have h12 : ∀ Z : irreducibleComponents W,
      ρ (componentGenericPoint W Z) ∉ (c₁ • D + c₂ • N).supp := fun Z hZ =>
    (mem_supp_add hZ).elim (h1 Z) (h2 Z)
  have hpb := QDivisor.IsPullback.add (f := ρ)
    (MMP.Fourfold.isQCartier_of_isSmoothScheme hCs (c₁ • D))
    (MMP.Fourfold.isQCartier_of_isSmoothScheme hCs (c₂ • N))
    (isPullback_nsmul' hPD c₁ h1) (isPullback_nsmul' hPN c₂ h2) h12
  have hE' : 0 ≤ c₂ • E := nsmul_nonneg hE c₂
  have hρE' : RationalMap.transformDivisor (X := W) ρ.toRationalMap (c₂ • E) = 0 := by
    rw [map_nsmul, hρE, smul_zero]
  exact (ord_add_pullback_add_exceptional_nonneg_iff hC ρ hW hρ
    (MMP.Fourfold.isQCartier_of_isSmoothScheme hCs (c₁ • D + c₂ • N)) h12 hpb hE' hρE' hy).mp
    h P

end Transfer

/-- **The section sandwich.** Let `ρ : W ⟶ C'` be a proper birational morphism of normal varieties
with `C'` smooth, `b ≥ 1`, `D''` and `N ≥ 0` `ℚ`-divisors on `C'` with
`H⁰(⌊i(D'' + bN)⌋) = H⁰(⌊iD''⌋)` for all `i ≥ 0`, `B⁻, E_W ≥ 0` on `W` with `ρ_*E_W = 0` and
`B⁻ ≤ ρ^*N + E_W`, `ε ≥ 0`, and `L ∼_ℚ ((1 + ε)/b) ρ^*D'' + B⁻`. Then there are `m, s ≥ 1` and
`u ∈ k(W)^×` with `mL`, `sD''` integral and `H⁰(W, imL) = u⁻ⁱ · H⁰(C', isD'')` in `k(W)` for
every `i ≥ 0`. -/
@[mmp "lem_iit_sandwich"]
public theorem exists_range_sections_eq_pow_mul_functionFieldMap {k : Type u} [Field k]
    {W C : Scheme.{u}} {sC : C ⟶ Spec (.of k)}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    [IsIntegral C] [IsLocallyNoetherian C] [IsNormal C]
    (hC : IsNormalVariety k sC) (hCs : IsSmoothScheme sC)
    (ρ : W ⟶ C) (hW : IsNormalVariety k (ρ ≫ sC))
    [IsProper ρ] [IsDominant ρ] (hρ : IsBirationalMorphism ρ)
    (b : ℕ) (hb : 1 ≤ b) (D N : QDivisor C) (hN : 0 ≤ N)
    (hDN : ∀ i : ℕ, (i • (D + (b : ℚ) • N)).roundDown.divisorialSubmodule ⊤ =
      (i • D).roundDown.divisorialSubmodule ⊤)
    (hDsupp : ∀ Z : irreducibleComponents W, ρ (componentGenericPoint W Z) ∉ D.supp)
    {PD : QDivisor W} (hPD : D.IsPullback ρ hDsupp PD)
    (hNsupp : ∀ Z : irreducibleComponents W, ρ (componentGenericPoint W Z) ∉ N.supp)
    {PN : QDivisor W} (hPN : N.IsPullback ρ hNsupp PN)
    {B E : QDivisor W} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hρE : RationalMap.transformDivisor (X := W) ρ.toRationalMap E = 0)
    (hBE : B ≤ PN + E)
    (ε : ℚ) (hε : 0 ≤ ε) (L : QDivisor W)
    (hL : L.QLinearlyEquivalent (((1 + ε) / b : ℚ) • PD + B)) :
    ∃ (m s : ℕ) (u : W.functionFieldˣ), 1 ≤ m ∧ 1 ≤ s ∧
      (∀ P, ∃ n : ℤ, (m : ℚ) * L.coeff P = n) ∧ (∀ P, ∃ n : ℤ, (s : ℚ) * D.coeff P = n) ∧
      ∀ i : ℕ,
        Set.range (fun φ : ((i * m) • L).roundDown.divisorialSubmodule ⊤ =>
            rationalFunctionsEquivFunctionField W (Divisor.sectionToRationalFunctions φ)) =
          Set.range (fun ψ : ((i * s) • D).roundDown.divisorialSubmodule ⊤ =>
            ((u⁻¹ ^ i : W.functionFieldˣ) : W.functionField) *
              functionFieldMap ρ
                (rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions ψ))) := by
  have hbij : Function.Bijective (functionFieldMap ρ) :=
    IsBirationalMorphism.functionFieldMap_bijective hρ
  obtain ⟨u, m, s, hm1, hs1, hkey, hmle, hint1, hint2⟩ : ∃ (u : W.functionFieldˣ) (m s : ℕ),
      1 ≤ m ∧ 1 ≤ s ∧
      (∀ Q : Mori.PrimeDivisor W, (m : ℚ) * L.coeff Q =
        s * PD.coeff Q + m * B.coeff Q + (W.ord (u : W.functionField) Q.genericPoint : ℚ)) ∧
      (m : ℚ) ≤ s * b ∧
      (∀ P, ∃ n : ℤ, (m : ℚ) * L.coeff P = n) ∧ (∀ P, ∃ n : ℤ, (s : ℚ) * D.coeff P = n) := by
    obtain ⟨m0, hm0, φ, hφ⟩ := hL
    have hφQ : ∀ Q : Mori.PrimeDivisor W, (m0 : ℚ) * (L.coeff Q -
        (((1 + ε) / b : ℚ) * PD.coeff Q + B.coeff Q)) = (Q.ord φ : ℚ) := by
      intro Q
      have := congrArg (fun G : QDivisor W => G.coeff Q) hφ
      simpa [DivisorWithCoeffs.coeff_smul] using this
    obtain ⟨p, q, hq, hεpq⟩ : ∃ p q : ℕ, 0 < q ∧ ε = (p : ℚ) / q := by
      obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hε)
      refine ⟨p, ε.den, ε.den_pos, ?_⟩
      have hpq : ((ε.num : ℤ) : ℚ) = (p : ℚ) := by rw [hp, Int.cast_natCast]
      calc ε = (ε.num : ℚ) / ε.den := (Rat.num_div_den ε).symm
        _ = (p : ℚ) / ε.den := by rw [hpq]
    obtain ⟨d1, hd1, hD1⟩ := exists_den D
    obtain ⟨d2, hd2, hD2⟩ := exists_den PD
    obtain ⟨d3, hd3, hD3⟩ := exists_den B
    have hdvd : ∀ {d e : ℕ} {a : ℚ}, d ∣ e → (∃ n : ℤ, (d : ℚ) * a = n) →
        ∃ n : ℤ, (e : ℚ) * a = n := by
      rintro d e a ⟨c, rfl⟩ ⟨n, hn⟩
      exact ⟨c * n, by push_cast; rw [mul_comm (d : ℚ) c, mul_assoc, hn]⟩
    obtain ⟨d, hdpos, hdD, hdPD, hdB⟩ : ∃ d : ℕ, 0 < d ∧ (∀ P, ∃ n : ℤ, (d : ℚ) * D.coeff P = n) ∧
        (∀ P, ∃ n : ℤ, (d : ℚ) * PD.coeff P = n) ∧ (∀ P, ∃ n : ℤ, (d : ℚ) * B.coeff P = n) := by
      refine ⟨d1 * d2 * d3, by positivity, fun P => hdvd ⟨d2 * d3, by ring⟩ (hD1 P),
        fun P => hdvd ⟨d1 * d3, by ring⟩ (hD2 P), fun P => hdvd ⟨d1 * d2, by ring⟩ (hD3 P)⟩
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : W.functionFieldˣ, ∀ Q : Mori.PrimeDivisor W,
        W.ord (u₀ : W.functionField) Q.genericPoint = Q.ord φ :=
      ⟨Units.map (rationalFunctionsEquivFunctionField W).toMonoidHom φ, fun Q =>
        (ord_eq_ord_rationalFunctionsEquivFunctionField' Q φ).symm⟩
    have hu : ∀ Q : Mori.PrimeDivisor W,
        (W.ord ((u₀ ^ (q * b * d) : W.functionFieldˣ) : W.functionField) Q.genericPoint : ℚ) =
          ((q * b * d : ℕ) : ℚ) * (Q.ord φ : ℚ) := by
      intro Q
      rw [Units.val_pow_eq_pow_val, ← zpow_natCast, MMP.Mori.ord_zpow _ u₀.ne_zero, hu₀]
      push_cast
      ring
    have hbq : (b : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ b := by exact_mod_cast hb
      linarith
    have hqq : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hkey : ∀ Q : Mori.PrimeDivisor W, ((m0 * (q * b * d) : ℕ) : ℚ) * L.coeff Q =
        ((m0 * d * (p + q) : ℕ) : ℚ) * PD.coeff Q + ((m0 * (q * b * d) : ℕ) : ℚ) * B.coeff Q +
          (W.ord ((u₀ ^ (q * b * d) : W.functionFieldˣ) : W.functionField) Q.genericPoint : ℚ) := by
      intro Q
      have h1 := hφQ Q
      rw [hεpq] at h1
      rw [hu]
      push_cast
      have e : (q : ℚ) * b * d * ((1 + (p : ℚ) / q) / b) = (q + p) * d := by
        field_simp
      linear_combination ((q : ℚ) * b * d) * h1 + ((m0 : ℚ) * PD.coeff Q) * e
    refine ⟨u₀ ^ (q * b * d), m0 * (q * b * d), m0 * d * (p + q), ?_, ?_, hkey, ?_, ?_, ?_⟩
    · have : 0 < m0 * (q * b * d) := by positivity
      omega
    · have : 0 < m0 * d * (p + q) := by positivity
      omega
    · push_cast
      have : (0 : ℚ) ≤ m0 * d * b * p := by positivity
      nlinarith
    · intro P
      obtain ⟨n, hn⟩ := hdPD P
      obtain ⟨n', hn'⟩ := hdB P
      refine ⟨(m0 * (p + q) : ℤ) * n + (m0 * q * b : ℤ) * n' +
        W.ord ((u₀ ^ (q * b * d) : W.functionFieldˣ) : W.functionField) P.genericPoint, ?_⟩
      rw [hkey P]
      push_cast
      linear_combination ((m0 : ℚ) * (p + q)) * hn + ((m0 : ℚ) * q * b) * hn'
    · intro P
      obtain ⟨n, hn⟩ := hdD P
      refine ⟨(m0 * (p + q) : ℤ) * n, ?_⟩
      push_cast
      rw [← hn]
      ring
  refine ⟨m, s, u, hm1, hs1, hint1, hint2, fun i => ?_⟩
  have hu0 : (u : W.functionField) ≠ 0 := u.ne_zero
  have hordx : ∀ z : W.functionField, z ≠ 0 → ∀ Q : Mori.PrimeDivisor W,
      (W.ord ((u : W.functionField) ^ i * z) Q.genericPoint : ℚ) =
        i * (W.ord (u : W.functionField) Q.genericPoint : ℚ) + (W.ord z Q.genericPoint : ℚ) := by
    intro z hz Q
    rw [Scheme.ord_mul (pow_ne_zero _ hu0) hz, ← zpow_natCast, MMP.Mori.ord_zpow _ hu0]
    push_cast
    ring
  have hcancel : ∀ z : W.functionField, ((u⁻¹ ^ i : W.functionFieldˣ) : W.functionField) *
      ((u : W.functionField) ^ i * z) = z := fun z => by
    rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel,
      one_pow, Units.val_one, one_mul]
  have hcancel' : ∀ z : W.functionField, (u : W.functionField) ^ i *
      (((u⁻¹ ^ i : W.functionFieldˣ) : W.functionField) * z) = z := fun z => by
    rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel,
      one_pow, Units.val_one, one_mul]
  have hmi : ∀ Q : Mori.PrimeDivisor W, (((i * m) • L).coeff Q : ℚ) =
      i * (s * PD.coeff Q + m * B.coeff Q + (W.ord (u : W.functionField) Q.genericPoint : ℚ)) := by
    intro Q
    rw [coeff_nsmul', Nat.cast_mul, mul_assoc, hkey Q]
  ext z
  rw [mem_range_sections_roundDown_iff]
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := hbij.2 ((u : W.functionField) ^ i * z)
    have hy' : y ∈ Set.range (fun φ : ((i * s) • (D + (b : ℚ) • N)).roundDown.divisorialSubmodule
        ⊤ => rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions φ)) := by
      rw [mem_range_sections_roundDown_iff]
      intro P
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      right
      have hz0 : z ≠ 0 := by
        rintro rfl
        apply hy0
        apply hbij.1
        rw [hy, map_zero, mul_zero]
      have hQ : ∀ Q : Mori.PrimeDivisor W, 0 ≤ (W.ord (functionFieldMap ρ y) Q.genericPoint : ℚ) +
          ((i * s) • PD + (i * m) • PN).coeff Q + ((i * m) • E).coeff Q := by
        intro Q
        have h1 := (hz Q).resolve_left hz0
        rw [hy, hordx z hz0 Q]
        rw [hmi Q] at h1
        have h2 : B.coeff Q ≤ PN.coeff Q + E.coeff Q := hBE Q
        have h3 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
        have h4 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
        rw [DivisorWithCoeffs.coeff_add, coeff_nsmul', coeff_nsmul', coeff_nsmul']
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 h4)]
      have h5 := ord_nonneg_of_pullback hC hCs ρ hW hρ hDsupp hPD hNsupp hPN hE hρE hy0 hQ P
      rw [DivisorWithCoeffs.coeff_add, coeff_nsmul', coeff_nsmul'] at h5
      rw [coeff_nsmul', DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul]
      have h6 : (0 : ℚ) ≤ N.coeff P := hN P
      have h7 : (i : ℚ) * m ≤ i * s * b := by
        have := mul_le_mul_of_nonneg_left hmle (Nat.cast_nonneg i : (0 : ℚ) ≤ i)
        nlinarith
      push_cast at h5 ⊢
      rw [smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right h7 h6]
    obtain ⟨φ', hφ'⟩ := hy'
    have hφ'' : rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions φ') =
        y := hφ'
    have hmem : φ'.1 ∈ ((i * s) • D).roundDown.divisorialSubmodule ⊤ := by
      rw [← hDN (i * s)]
      exact φ'.2
    refine ⟨⟨φ'.1, hmem⟩, ?_⟩
    have hrf : Divisor.sectionToRationalFunctions
        (⟨φ'.1, hmem⟩ : ((i * s) • D).roundDown.divisorialSubmodule ⊤) =
        Divisor.sectionToRationalFunctions φ' := rfl
    show ((u⁻¹ ^ i : W.functionFieldˣ) : W.functionField) * functionFieldMap ρ
      (rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions
        (⟨φ'.1, hmem⟩ : ((i * s) • D).roundDown.divisorialSubmodule ⊤))) = z
    rw [hrf, hφ'', hy, hcancel]
  · rintro ⟨ψ, hψ⟩
    have hψ' : ((u⁻¹ ^ i : W.functionFieldˣ) : W.functionField) * functionFieldMap ρ
        (rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions ψ)) = z := hψ
    have hyr : rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions ψ) ∈
        Set.range (fun ψ : ((i * s) • D).roundDown.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions ψ)) :=
      ⟨ψ, rfl⟩
    rw [mem_range_sections_roundDown_iff] at hyr
    generalize rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions ψ) = y
      at hψ' hyr
    intro Q
    by_cases hy0 : y = 0
    · left
      rw [← hψ', hy0, map_zero, mul_zero]
    right
    have hx0 : functionFieldMap ρ y ≠ 0 := (map_ne_zero _).mpr hy0
    have hz0 : z ≠ 0 := by
      rw [← hψ']
      exact mul_ne_zero (Units.ne_zero _) hx0
    have hxz : functionFieldMap ρ y = (u : W.functionField) ^ i * z := by
      rw [← hψ', hcancel']
    have hT := ord_pullback_nonneg hC hCs ρ hW hρ (c := i * s) hDsupp hPD hy0
      (fun P => (hyr P).resolve_left hy0) Q
    rw [hxz, hordx z hz0 Q] at hT
    rw [hmi Q]
    rw [coeff_nsmul'] at hT
    have hBQ : 0 ≤ B.coeff Q := hB Q
    have h3 : (0 : ℚ) ≤ i * m * B.coeff Q := by positivity
    push_cast at hT ⊢
    nlinarith

end MMP.Flips
