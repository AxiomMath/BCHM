module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Vanishing.KawamataViehwegKltWeil
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionCartierNear
public import MMP.AlgebraicGeometry.Cohomology.LongExactDimensionBound
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffectiveAbsolute
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigAbsolute
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections

/-!
# Lifting a section from the round-down of a plt pair

Let `X` be a `ℚ`-factorial normal projective complex variety with canonical divisor `K_X`, and
`(X, Δ = S + A + B)` a plt pair with `S = ⌊Δ⌋` a prime divisor and `A, B ≥ 0` `ℚ`-divisors. Let
`m > 1` be an integer with `m(K_X + Δ)` a divisor which is Cartier on an open neighbourhood of `S`,
and suppose that `H⁰(S, i^* 𝒪_X(m(K_X + Δ))) ≠ 0`, where `i : S → X` is the inclusion. If
`G ≥ 0` is a `ℚ`-divisor with `(X, G + B)` klt, `A ∼_ℚ (m - 1) t H + G` for a rational number
`t` and a `ℚ`-divisor `H`, and `K_X + Δ + t H` is nef and big, then
`H⁰(X, 𝒪_X(m(K_X + Δ))) ≠ 0`.

With `N = m(K_X + Δ) - S` one has `N ∼_ℚ K_X + (G + B) + (m - 1)(K_X + Δ + t H)`, so
Kawamata–Viehweg vanishing gives `H¹(X, 𝒪_X(N)) = 0`, and the restriction sequence
`0 → 𝒪_X(N) → 𝒪_X(m(K_X + Δ)) → i_* i^* 𝒪_X(m(K_X + Δ)) → 0` shows that
`H⁰(X, 𝒪_X(m(K_X + Δ))) → H⁰(S, i^* 𝒪_X(m(K_X + Δ)))` is surjective.

## Main results

* `IsPurelyLogTerminal.nontrivial_cohomologyOverField_zero_divisorialSheaf`: the non-vanishing
  `H⁰(X, 𝒪_X(m(K_X + Δ))) ≠ 0`.

## Implementation notes

The variety is an integral scheme `X` over `ℂ`; Kawamata–Viehweg vanishing needs characteristic
zero. That `m(K_X + Δ)` is a divisor is expressed by an integral divisor whose associated
`ℝ`-divisor is `m(K_X + Δ)`, which records that `mΔ` has integral coefficients. That it is Cartier
on an open neighbourhood of `S` says that it has a local equation near every point of that
neighbourhood. The prime divisor `S` carries its reduced structure, the closed subscheme of its
ideal sheaf, and `i` is the corresponding closed immersion. Cohomology is sheaf cohomology as a
`ℂ`-vector space, and "`≠ 0`" is `Nontrivial`.

The canonical divisor `K_X` is an integral divisor, and that it is canonical is part of the klt
hypothesis `Flips.IsKawamataLogTerminal` on `(X, G + B)`. Nefness and bigness are absolute, that
is, relative to the structure morphism `X ⟶ Spec ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §6
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A nonnegative multiple of a nef `ℝ`-divisor is nef. -/
private theorem isRelativelyNef_smul_aux {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of ℂ)} [QuasiCompact sX] {D : RDivisor X}
    (h : IsRelativelyNef ℂ sX sX D) {a : ℝ} (ha : 0 ≤ a) :
    IsRelativelyNef ℂ sX sX (a • D) := by
  obtain ⟨m, r, L, hL, hD, hn⟩ := h
  have hD' : a • D = ∑ j, (a • r) j • Divisor.toRDivisor (L j) := by
    rw [hD, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_smul, smul_eq_mul]
  refine ⟨m, a • r, L, hL, hD', fun C hC x hx => ?_⟩
  have e := MMP.Flips.isRIntersectionNumber_sum_degreeOn ℂ sX C (a • r) L hL
  rw [← hD'] at e
  have e0 := MMP.Flips.isRIntersectionNumber_sum_degreeOn ℂ sX C r L hL
  rw [← hD] at e0
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ _ _ _ _ _ _ hx e]
  have h0 := hn C hC _ e0
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg ha h0

/-- A positive multiple of a big `ℝ`-divisor on a normal projective complex variety is big. -/
private theorem isBigOver_smul_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IrreducibleSpace X]
    [IsIntegral X] (hX : MMP.Mori.IsVariety ℂ sX) {D : RDivisor X} (hD : D.IsBigOver sX) {c : ℝ}
    (hc : 0 < c) : (c • D).IsBigOver sX := by
  obtain ⟨ε, hε, H, hH, B, hB, hlin⟩ :=
    RDivisor.IsBigOver.exists_rLinearlyEquivalent_smul_add_nonneg hX hD
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  refine RDivisor.isBigOver_of_rLinearlyEquivalent_add sX hD.1
    (A := (c * ε) • Divisor.toRDivisor H) (B := c • B) ?_ ?_ ?_
  · exact ⟨1, fun _ => c * ε, fun _ => H, le_rfl, fun _ => mul_pos hc hε', fun _ => hH,
      by simp⟩
  · intro E
    change (0 : ℝ) ≤ c * B E
    exact mul_nonneg hc.le (hB E)
  · obtain ⟨k, r, φ, h⟩ := hlin
    refine ⟨k, fun i => c * r i, φ, ?_⟩
    calc c • D - ((c * ε) • Divisor.toRDivisor H + c • B)
        = c • (D - ((ε : ℝ) • Divisor.toRDivisor H + B)) := by module
      _ = _ := by
        rw [h, Finset.smul_sum]
        simp only [smul_smul]

/-- A divisor with local equations around every point of an open `O` has Cartier restriction
to `O`. -/
private theorem isCartier_restrictOpen_of_forall_isLocalEquation {Y : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] {D : Divisor Y} {O : Y.Opens}
    (h : ∀ x ∈ O, ∃ U : Y.Opens, x ∈ U ∧ ∃ φ : (RationalFunctions Y)ˣ, D.IsLocalEquation U φ) :
    Divisor.IsCartier (D.restrictOpen O) := by
  intro x
  haveI : Nonempty O := ⟨x⟩
  have : IsDominant O.ι := Opens.isDominant_ι (O.isOpen.dense ⟨x.1, x.2⟩)
  obtain ⟨U, hxU, g, hg⟩ := h x.1 x.2
  obtain ⟨g', hg', hφg'⟩ := MMP.Positivity.exists_ord_eq_of_units g
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap O.ι)).2 hg')
  refine ⟨O.ι ⁻¹ᵁ U, hxU, φ', fun E hE => ?_⟩
  have hP : ((OpenWeilRestriction.primeDivisorMap O.ι E).support ∩ U).Nonempty := by
    rw [← PrimeDivisor.genericPoint_mem_iff]
    exact (congrArg (· ∈ U) (OpenWeilRestriction.genericPoint_primeDivisorMap O.ι E)).mpr
      ((E.genericPoint_mem_iff _).2 hE)
  rw [DivisorWithCoeffs.coeff_restrictOpen, hg _ hP, hφg', hφ',
    MMP.Positivity.ord_functionFieldMap_of_isIso O.ι E _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- **Lifting a section from the round-down**. Let `X` be a `ℚ`-factorial normal projective complex
variety, `(X, Δ = S + A + B)` a plt pair with `S = ⌊Δ⌋` a prime divisor and `A, B ≥ 0`
`ℚ`-divisors, and `m > 1` an integer such that `L = m(K_X + Δ)` is a divisor, Cartier on an open
`O ⊇ S`, with `H⁰(S, i^* 𝒪_X(L)) ≠ 0`. Let `G ≥ 0` be a `ℚ`-divisor with `(X, G + B)` klt (with
respect to the canonical divisor `K_X`), and `A ∼_ℚ (m - 1) t H + G` for `t ∈ ℚ` and a `ℚ`-divisor
`H` with `K_X + Δ + t H` nef and big. Then `H⁰(X, 𝒪_X(L)) ≠ 0`. -/
@[mmp "lem_bnv_pseudo"]
public theorem IsPurelyLogTerminal.nontrivial_cohomologyOverField_zero_divisorialSheaf
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hXQ : MMP.Fourfold.IsQFactorial sX)
    {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {A B G H : QDivisor X} {Δ : RDivisor X}
    (hΔ : Δ = Finsupp.single S 1 + QDivisor.toRDivisor A + QDivisor.toRDivisor B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hplt : IsPurelyLogTerminal sX Δ)
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    {m : ℕ} (hm : 1 < m) {L : Divisor X}
    (hL : Divisor.toRDivisor L = (m : ℝ) • (Divisor.toRDivisor K + Δ))
    {O : X.Opens} (hSO : S.support ⊆ (O : Set X))
    (hLO : ∀ x ∈ O, ∃ U : X.Opens, x ∈ U ∧ ∃ φ : (RationalFunctions X)ˣ, L.IsLocalEquation U φ)
    (hsec : Nontrivial (cohomologyOverField ℂ (S.idealSheaf.subschemeι ≫ sX)
      ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj L.divisorialSheaf) 0))
    (hG : 0 ≤ G) (hklt : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor (G + B)))
    {t : ℚ} (hAH : (QDivisor.toRDivisor A).QLinearlyEquivalent
      (QDivisor.toRDivisor ((((m : ℚ) - 1) * t) • H + G)))
    (hnef : IsRelativelyNef ℂ sX sX (Divisor.toRDivisor K + Δ + QDivisor.toRDivisor (t • H)))
    (hbig : (Divisor.toRDivisor K + Δ + QDivisor.toRDivisor (t • H)).IsBigOver sX) :
    Nontrivial (cohomologyOverField ℂ sX L.divisorialSheaf 0) := by
  classical
  haveI hXproj : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hX
  haveI hXvar : AlgebraicGeometry.IsVariety ℂ sX := hXproj.toIsVariety
  haveI : QuasiCompact sX := hXvar.toQuasiCompact
  have hrat : ∀ (r : ℚ) (D : QDivisor X),
      QDivisor.toRDivisor (r • D) = (r : ℝ) • QDivisor.toRDivisor D := fun r D => by
    ext E
    simp
  have hSR : QDivisor.toRDivisor (Divisor.toQDivisor (Finsupp.single S (1 : ℤ))) =
      (Finsupp.single S (1 : ℝ) : RDivisor X) := by
    refine DivisorWithCoeffs.ext' fun E => ?_
    rw [QDivisor.coeff_toRDivisor, Divisor.coeff_toQDivisor]
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
    split_ifs <;> simp
  set Pin : QDivisor X := Divisor.toQDivisor K + Divisor.toQDivisor (Finsupp.single S (1 : ℤ)) +
    A + B + t • H with hPin
  set P : QDivisor X := ((m : ℚ) - 1) • Pin with hP
  have hPinR : QDivisor.toRDivisor Pin = Divisor.toRDivisor K + Δ +
      QDivisor.toRDivisor (t • H) := by
    rw [hPin, hΔ]
    simp only [map_add, QDivisor.toRDivisor_toQDivisor, hSR]
    abel
  have hPR : QDivisor.toRDivisor P = ((m : ℝ) - 1) • (Divisor.toRDivisor K + Δ +
      QDivisor.toRDivisor (t • H)) := by
    rw [hP, hrat, hPinR]
    push_cast
    rfl
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast hm
    linarith
  have hQcart : ∀ D : QDivisor X, D.IsQCartier := fun D =>
    MMP.Fourfold.isQCartier_of_isQFactorial sX hXQ D
  have hSR' : Divisor.toRDivisor (Finsupp.single S (1 : ℤ)) = (Finsupp.single S (1 : ℝ) : RDivisor X) := by
    rw [← QDivisor.toRDivisor_toQDivisor, hSR]
  have hH' : QDivisor.toRDivisor ((((m : ℚ) - 1) * t) • H + G) =
      (((m : ℝ) - 1) * (t : ℝ)) • QDivisor.toRDivisor H + QDivisor.toRDivisor G := by
    rw [map_add, hrat]
    push_cast
    rfl
  have htH : QDivisor.toRDivisor (t • H) = (t : ℝ) • QDivisor.toRDivisor H := hrat t H
  have hH1 : Subsingleton (cohomologyOverField ℂ sX
      (L - Finsupp.single S (1 : ℤ)).divisorialSheaf 1) := by
    refine subsingleton_cohomologyOverField_divisorialSheaf_of_isKawamataLogTerminal
      (Θ := G + B) (P := P) hX hklt (hQcart _) (hQcart P) ?_ ?_ ?_ 1 one_pos
    · rw [hPR]
      exact isRelativelyNef_smul_aux hnef hm1.le
    · rw [hPR]
      exact isBigOver_smul_aux hXvar hbig hm1
    · obtain ⟨k, q, φ, h⟩ := hAH
      refine ⟨k, q, φ, ?_⟩
      rw [← h, map_sub, hSR', hL, hPR, map_add, hH', htH, hΔ]
      module
  haveI : IsIntegral X := inferInstance
  have hD : Divisor.IsCartier (L.restrictOpen O) :=
    isCartier_restrictOpen_of_forall_isLocalEquation hLO
  obtain ⟨w, hSE⟩ := Divisor.exists_restrictionSequence_shortExact S L hSO hD
  by_contra hcon
  rw [not_nontrivial_iff_subsingleton] at hcon
  haveI : Subsingleton (cohomologyOverField ℂ sX
      (ShortComplex.mk _ _ w).X₂ 0) := hcon
  haveI : Subsingleton (cohomologyOverField ℂ sX
      (ShortComplex.mk _ _ w).X₁ (0 + 1)) := hH1
  haveI : FiniteDimensional ℂ (cohomologyOverField ℂ sX (ShortComplex.mk _ _ w).X₂ 0) :=
    inferInstance
  haveI : FiniteDimensional ℂ (cohomologyOverField ℂ sX (ShortComplex.mk _ _ w).X₁ (0 + 1)) :=
    inferInstance
  obtain ⟨hfd, hle⟩ := MMP.Cohomology.finiteDimensional_and_finrank_cohomologyOverField_X₃_le
    ℂ sX hSE 0
  have h2 : Module.finrank ℂ (cohomologyOverField ℂ sX (ShortComplex.mk _ _ w).X₂ 0) = 0 :=
    Module.finrank_zero_of_subsingleton
  have h1 : Module.finrank ℂ (cohomologyOverField ℂ sX (ShortComplex.mk _ _ w).X₁ (0 + 1)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have h3 : Subsingleton (cohomologyOverField ℂ sX (ShortComplex.mk _ _ w).X₃ 0) := by
    rw [← Module.finrank_zero_iff (R := ℂ)]
    omega
  have e := cohomologyOverFieldPushforwardIsoOfIsClosedImmersion ℂ S.idealSheaf.subschemeι sX
    ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj L.divisorialSheaf) 0
  haveI : Subsingleton (cohomologyOverField ℂ (S.idealSheaf.subschemeι ≫ sX)
      ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj L.divisorialSheaf) 0) :=
    e.toLinearEquiv.toEquiv.subsingleton_congr.2 h3
  exact not_subsingleton _ ‹_›

end MMP.BCHM
