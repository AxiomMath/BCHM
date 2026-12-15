module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.KltImage
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralSncMember
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMemberExists
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.MMP.Flip.FlippedCurveDiscrepancy
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBaseTwist
public import MMP.AlgebraicGeometry.MMP.Flip.RelativePicardNumberOne
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.LinearlyTrivialOver

/-!
# A klt boundary in the class of the ample part

Let `X` be a smooth projective complex variety of dimension `n + 1`, with structure morphism
`sX : X ⟶ Spec ℂ` and canonical divisor `K`, and let `D : NonvanishingPltDatum sX n K S B A₀` be a
plt datum for `(X, S, B, A₀)`, with ample `ℚ`-divisors `A = D.A` and `H = D.H` and radius
`α = D.α`. Write `Δ(B', t) = S + A + B' + t H`. Let `B'` be an `ℝ`-divisor supported on the
components of `B` and `t ≤ 1` a rational number with `‖B' - B‖ < α t`, let `ψ : X ⤏ Z` be a log
terminal model of `K + Δ(B', t)`, and let `m` be a positive integer with `A - m t H` ample.
There exists an effective `ℚ`-divisor `G` on `Z` such that `(Z, G + ψ_* B')` is klt and
`ψ_* A ∼_ℚ (m - 1) t ψ_* H + G`.

The ample `ℚ`-divisor `A - (m - 1) t H = (1/m) A + ((m - 1)/m) (A - m t H)` is `ℚ`-linearly
equivalent to `L = L' / c`, with `c ≥ 2` and `L'` a general reduced divisor such that
`L' + Supp (S + B)` has simple normal crossings. The pair `(X, S + L + B')` is log smooth with
round-down `S`, and `K + S + L + B' ∼_ℝ K + Δ(B', t) - m t H` with `m t H` nef, so
`(Z, ψ_* L + ψ_* B')` is klt and `G = ψ_* L` satisfies both conditions.

## Main results

* `NonvanishingPltDatum.exists_isKawamataLogTerminal_and_qLinearlyEquivalent`: there is an
  effective `ℚ`-divisor `G` on `Z` with `(Z, G + ψ_* B')` klt and `ψ_* A ∼_ℚ (m - 1) t ψ_* H + G`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and the log
terminal model is over `Spec ℂ`, of dimension `n + 1`. The hypotheses on `(B', t)` are
`B'.support ⊆ B.support`, `t ≤ 1` and `supNorm (B' - B) < α t`. Since `α > 0` and the sup norm is
nonnegative, `0 < t` follows. The parameter `t` has type `ℚ` and is cast to `ℝ` in `Δ(B', t)`.

The canonical divisor of `Z` is `K_Z = ψ_* K`, and `(Z, G + ψ_* B')` is klt with respect to `K_Z`.
The push-forwards `ψ_* A` and `ψ_* H` are the push-forwards of the `ℚ`-divisors `A` and `H`, so
that the `ℚ`-linear equivalence is one between `ℚ`-divisors regarded as `ℝ`-divisors.

In [BCHM] the integer `m` satisfies `m ≥ 2`; the weaker hypothesis `0 < m` suffices, since for
`m ≥ 1` the divisor `A - (m - 1) t H = (1/m) A + ((m - 1)/m)(A - m t H)` is ample.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], §5 (the purely log terminal case of non-vanishing), proof of Lemma 5.2
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

section Aux

private instance uncountable_complex_aux : Uncountable ℂ :=
  Complex.ofReal_injective.uncountable

/-- The push-forward of a principal divisor along a `D`-negative birational contraction is
principal. -/
private theorem exists_transformDivisor_principalDivisor_eq_aux
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {π : X ⟶ U}
    {πY : Y ⟶ U} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {φ : X.RationalMap Y} {D : RDivisor X} (hX : IsNormalVariety ℂ sX)
    (hY : IsNormalVariety ℂ sY) (h : RationalMap.IsNegative sX sY π πY φ D)
    (g : (RationalFunctions X)ˣ) :
    ∃ ψ : (RationalFunctions Y)ˣ,
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (principalDivisor g)) =
        Divisor.toRDivisor (principalDivisor ψ) := by
  classical
  have hφ := h.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWln, hWno, -⟩ := h.exists_commonResolution
  haveI := hWln
  haveI := hWno
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety ℂ (q ≫ sY) := by rw [hqY]; exact hW
  have hqb : IsBirationalMorphism q := hpq.isBirationalMorphism_snd
  obtain ⟨χ, hχ⟩ : ∃ χ : (RationalFunctions W)ˣ, (principalDivisor g).IsPullback p
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant p _) (principalDivisor χ) :=
    ⟨_, Divisor.isPullback_principalDivisor_functionFieldMap p g⟩
  obtain ⟨ψ, hψ', hψχ⟩ := MMP.Fourfold.exists_pullbackRationalFunction_eq hqb χ
  have hpT : IsRCartierPullback p (Divisor.toRDivisor (principalDivisor g))
      (Divisor.toRDivisor (principalDivisor χ)) :=
    ⟨1, fun _ => 1, fun _ => principalDivisor g, fun _ => principalDivisor χ,
      fun _ => Divisor.isCartier_principalDivisor _, by simp, fun _ => ⟨_, hχ⟩, by simp⟩
  have hqT : IsRCartierPullback q (Divisor.toRDivisor (principalDivisor ψ))
      (Divisor.toRDivisor (principalDivisor χ)) :=
    ⟨1, fun _ => 1, fun _ => principalDivisor ψ, fun _ => principalDivisor χ,
      fun _ => Divisor.isCartier_principalDivisor _, by simp, fun _ => ⟨hψ', by
        have := Divisor.isPullback_principalDivisor ψ hψ'
        rwa [hψχ] at this⟩, by simp⟩
  have h1 := RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY
    hφ hpq hpT
  have h2 := MMP.Flips.transformDivisor_of_isRCartierPullback hY hW' hqb hqT
  exact ⟨ψ, by rw [← h1, h2]⟩

/-- The push-forward commutes with the change of coefficients `ℚ → ℝ`. -/
private theorem transformDivisor_toRDivisor_Q_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : QDivisor X') :
    Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor D) =
      QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        QDivisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [QDivisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero QDivisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

private theorem toRDivisor_smul_aux {Y : Scheme.{0}} (q : ℚ) (D : QDivisor Y) :
    QDivisor.toRDivisor (q • D) = (q : ℝ) • QDivisor.toRDivisor D := by
  ext Q
  change (((q • D) Q : ℚ) : ℝ) = (q : ℝ) * ((D Q : ℚ) : ℝ)
  simp

private theorem coeff_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y)
    (Q : Mori.PrimeDivisor Y) :
    ((c : ℚ)⁻¹ • Divisor.toQDivisor D).coeff Q = (c : ℚ)⁻¹ * (D.coeff Q : ℚ) := by
  change ((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q = _
  simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff]

private theorem toRDivisor_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y) :
    QDivisor.toRDivisor ((c : ℚ)⁻¹ • Divisor.toQDivisor D) =
      (c : ℝ)⁻¹ • Divisor.toRDivisor D := by
  ext Q
  have h' : (((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q) = (c : ℚ)⁻¹ * (D Q : ℚ) :=
    coeff_inv_smul_toQDivisor_aux c D Q
  change ((((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q : ℚ) : ℝ) = (c : ℝ)⁻¹ * ((D Q : ℤ) : ℝ)
  rw [h']; push_cast; ring

open scoped Classical in
/-- The coefficient of `P` in the reduced divisor on `Supp E` is `1` if `P` is a component of `E`
and `0` otherwise. -/
private theorem coeff_reducedDivisor_eq_aux {R : Type*} [Zero R] {X : Scheme.{0}}
    (E : DivisorWithCoeffs R X) (P : Mori.PrimeDivisor X) :
    (MMP.Intersection.reducedDivisor E).coeff P = if E P ≠ 0 then 1 else 0 := by
  classical
  unfold MMP.Intersection.reducedDivisor
  rw [MMP.Intersection.coeff_reducedDivisorOf]
  by_cases h : E P = 0
  · have : P ∉ E.support := by simpa using h
    simp [this, h]
  · have : P ∈ E.support := by simpa using h
    simp [this, h]

/-- A general member of the class of an ample `ℚ`-divisor, in snc with a given snc divisor. -/
private theorem exists_C_aux {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral Y]
    (hY : Mori.IsProjectiveVariety ℂ sY) (hsm : IsSmoothScheme sY)
    {S : Divisor Y} (hS : IsSNCDivisor sY S)
    {A₀ : QDivisor Y} (hA₀ : IsRelativelyAmple sY A₀.toRDivisor) :
    ∃ (c : ℕ) (C' : Divisor Y), 2 ≤ c ∧ (∀ Q, C'.coeff Q = 0 ∨ C'.coeff Q = 1) ∧
      ((c : ℝ)⁻¹ • Divisor.toRDivisor C').QLinearlyEquivalent A₀.toRDivisor ∧
      (∀ Q, S.coeff Q = 1 → C'.coeff Q = 0) ∧ IsSNCDivisor sY (C' + S) := by
  classical
  obtain ⟨A, hA𝒢, -, -, -, -, -, -, -, -, -, hAamp, hAq⟩ :=
    ContainsVeryGeneralMember.exists_mem_isRelativelyAmple hY hA₀
      (containsVeryGeneralMember_isSNCDivisor_add sY hY hsm (Or.inr hS) A₀)
  obtain ⟨c, hc, C', hAC, hred, hdisj, hsnc⟩ := hA𝒢
  have hAR : A.toRDivisor = (c : ℝ)⁻¹ • Divisor.toRDivisor C' := by
    rw [hAC]; exact toRDivisor_inv_smul_toQDivisor_aux c C'
  refine ⟨c, C', hc, hred, hAR ▸ hAq, fun Q hQ => ?_, hsnc⟩
  by_contra hne
  have hQC : Q ∈ C'.support := Finsupp.mem_support_iff.2 hne
  have hQS : Q ∈ S.support := Finsupp.mem_support_iff.2 (by
    have : S.coeff Q = S Q := rfl
    rw [← this, hQ]; exact one_ne_zero)
  exact Finset.disjoint_left.1 hdisj hQC hQS

/-- The coefficients of a divisor of sup norm `< r` have absolute value `< r`. -/
private theorem abs_coeff_lt_of_supNorm_lt_aux {X : Scheme.{0}} (E : RDivisor X) {r : ℝ}
    (h : DivisorWithCoeffs.supNorm E < r) (P : Mori.PrimeDivisor X) : |E.coeff P| < r := by
  refine lt_of_le_of_lt ?_ h
  by_cases hP : P ∈ E.support
  · have := Finset.le_sup (f := fun P => ‖E.coeff P‖₊) hP
    unfold DivisorWithCoeffs.supNorm
    have h2 : ((‖E.coeff P‖₊ : NNReal) : ℝ) ≤
        ((E.support.sup fun P => ‖E.coeff P‖₊ : NNReal) : ℝ) :=
      NNReal.coe_le_coe.mpr this
    simpa using h2
  · rw [Finsupp.notMem_support_iff] at hP
    rw [DivisorWithCoeffs.coeff_apply, hP]
    unfold DivisorWithCoeffs.supNorm
    simp

private theorem supNorm_nonneg_aux {X : Scheme.{0}} (E : RDivisor X) :
    0 ≤ DivisorWithCoeffs.supNorm E := by
  unfold DivisorWithCoeffs.supNorm
  exact NNReal.coe_nonneg _

/-- The coefficients of `B'`: `0 < t`, `B'` has the components of `B` only, and all its
coefficients lie in `[0, 1)`. -/
private theorem coeff_B'_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X}
    {S : Mori.PrimeDivisor X} {B : RDivisor X} {A₀ : QDivisor X}
    (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℚ}
    (hB' : B'.support ⊆ B.support) (ht : (t : ℝ) ≤ 1)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t) :
    (0 : ℝ) < t ∧ B' S = 0 ∧ (∀ P, B P = 0 → B' P = 0) ∧ ∀ P, 0 ≤ B' P ∧ B' P < 1 := by
  have hα := D.α_pos
  have ht0 : (0 : ℝ) < t := by
    by_contra h
    push Not at h
    have := supNorm_nonneg_aux (B' - B)
    nlinarith
  have hB'0 : ∀ P, B P = 0 → B' P = 0 := fun P h => by
    by_contra h'
    exact (Finsupp.mem_support_iff.mp (hB' (Finsupp.mem_support_iff.mpr h'))) h
  have hnorm : ∀ P, |B' P - B P| < D.α * t := fun P => by
    have := abs_coeff_lt_of_supNorm_lt_aux (B' - B) hB'B P
    simpa [DivisorWithCoeffs.coeff_apply] using this
  have hαt : D.α * t ≤ D.α := by nlinarith
  refine ⟨ht0, hB'0 S D.coeff_self, hB'0, fun P => ?_⟩
  by_cases hb : B P = 0
  · rw [hB'0 P hb]; exact ⟨le_refl _, one_pos⟩
  · obtain ⟨hl, hr⟩ := D.α_le_coeff P hb
    have hl' : D.α ≤ B P := hl
    have hr' : D.α ≤ 1 - B P := hr
    obtain ⟨h1, h2⟩ := abs_lt.mp (hnorm P)
    constructor <;> linarith

/-- `A - (m - 1) c H` is ample if `A` and `A - m c H` are. -/
private theorem isRelativelyAmple_sub_aux {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {sX : X ⟶ Spec (.of ℂ)} {A H : RDivisor X} {m : ℕ} (hm : 0 < m) (c : ℝ)
    (hA : IsRelativelyAmple sX A) (hAH : IsRelativelyAmple sX (A - ((m : ℝ) * c) • H)) :
    IsRelativelyAmple sX (A - (((m : ℝ) - 1) * c) • H) := by
  rcases Nat.lt_or_ge 1 m with h2 | h1
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast h2
    have hmpos : (0 : ℝ) < m := by linarith
    have e : A - (((m : ℝ) - 1) * c) • H =
        (1 / (m : ℝ)) • A + (((m : ℝ) - 1) / m) • (A - ((m : ℝ) * c) • H) := by
      refine Finsupp.ext fun P => ?_
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e]
    exact (hA.smul (by positivity)).add (hAH.smul (by apply div_pos <;> linarith))
  · have : m = 1 := by omega
    subst this
    simpa using hA

/-- Adding a general reduced member `C' / c` of snc position to the reduced part `S` of `S + B`
and the boundary `B'` supported on the components of `B` gives a log smooth boundary with
round-down `S`. -/
private theorem pair_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X]
    [IsNormal X] (hXn : IsNormalVariety ℂ sX) (hsm : IsSmoothScheme sX)
    (hCC : ∀ E : RDivisor X, IsCartierCombination E) {N : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX N) {S : Mori.PrimeDivisor X} {B B' : RDivisor X}
    (hBS : B S = 0) (hB'S : B' S = 0) (hB'0 : ∀ P, B P = 0 → B' P = 0)
    (hB'01 : ∀ P, 0 ≤ B' P ∧ B' P < 1) {c : ℕ} (hc : 2 ≤ c) {C' : Divisor X}
    (hC01 : ∀ Q, C'.coeff Q = 0 ∨ C'.coeff Q = 1)
    (hCS : ∀ Q, (MMP.Intersection.reducedDivisor
      (Finsupp.single S (1 : ℝ) + B)).coeff Q = 1 → C'.coeff Q = 0)
    (hsnc : IsSNCDivisor sX (C' + MMP.Intersection.reducedDivisor
      (Finsupp.single S (1 : ℝ) + B))) :
    IsLogSmooth sX (Finsupp.single S 1 + (c : ℝ)⁻¹ • Divisor.toRDivisor C' + B') ∧
    IsBoundary (Finsupp.single S 1 + (c : ℝ)⁻¹ • Divisor.toRDivisor C' + B') ∧
    DivisorWithCoeffs.roundDown
      (Finsupp.single S 1 + (c : ℝ)⁻¹ • Divisor.toRDivisor C' + B') = Finsupp.single S 1 := by
  classical
  set Sg : Divisor X := MMP.Intersection.reducedDivisor (Finsupp.single S (1 : ℝ) + B) with hSg
  have hSg' : ∀ P, Sg.coeff P = if (Finsupp.single S (1 : ℝ) + B) P ≠ 0 then 1 else 0 :=
    fun P => coeff_reducedDivisor_eq_aux _ P
  have hSg01 : ∀ P, Sg.coeff P = 0 ∨ Sg.coeff P = 1 := fun P => by
    rw [hSg' P]; split_ifs <;> simp
  have hSgS : Sg.coeff S = 1 := by
    rw [hSg' S, if_pos]
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hBS]; norm_num
  have hCS0 : C'.coeff S = 0 := hCS S hSgS
  have hCSg : ∀ P, C'.coeff P = 1 → Sg.coeff P = 0 := fun P h => by
    rcases hSg01 P with h0 | h1
    · exact h0
    · have := hCS P h1; omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hc2 : (c : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hc)
  have hcinv : 0 < (c : ℝ)⁻¹ := inv_pos.2 hc0
  set L : RDivisor X := (c : ℝ)⁻¹ • Divisor.toRDivisor C' with hL
  have hLP : ∀ P, L P = (c : ℝ)⁻¹ * (C'.coeff P : ℝ) := fun P => rfl
  set Γ : RDivisor X := Finsupp.single S 1 + L + B' with hΓ
  have hΓP : ∀ P, Γ P = (Finsupp.single S (1 : ℝ) : RDivisor X) P + L P + B' P := fun P => rfl
  have key : ∀ P, (P = S → Γ P = 1) ∧ (P ≠ S → 0 ≤ Γ P ∧ Γ P < 1) ∧
      (Γ P ≠ 0 → C'.coeff P + Sg.coeff P ≠ 0) := by
    intro P
    by_cases hPS : P = S
    · subst hPS
      have h1 : Γ P = 1 := by rw [hΓP, hLP, hCS0, hB'S]; simp
      refine ⟨fun _ => h1, fun h => absurd rfl h, fun _ => ?_⟩
      rw [hCS0, hSgS]; norm_num
    · have hs : (Finsupp.single S (1 : ℝ) : RDivisor X) P = 0 :=
        Finsupp.single_eq_of_ne' (Ne.symm hPS)
      rcases hC01 P with h0 | h1
      · have hΓ0 : Γ P = B' P := by rw [hΓP, hLP, h0, hs]; simp
        refine ⟨fun h => absurd h hPS, fun _ => by rw [hΓ0]; exact hB'01 P, fun hne => ?_⟩
        rw [hΓ0] at hne
        have hB : B P ≠ 0 := fun h => hne (hB'0 P h)
        have : Sg.coeff P = 1 := by
          rw [hSg' P, if_pos]
          rw [Finsupp.add_apply, hs, zero_add]; exact hB
        rw [h0, this]; norm_num
      · have hSgP := hCSg P h1
        have hBP : B P = 0 := by
          by_contra hB
          have : Sg.coeff P = 1 := by
            rw [hSg' P, if_pos]
            rw [Finsupp.add_apply, hs, zero_add]; exact hB
          omega
        have hΓ1 : Γ P = (c : ℝ)⁻¹ := by rw [hΓP, hLP, h1, hs, hB'0 P hBP]; simp
        refine ⟨fun h => absurd h hPS, fun _ => ?_, fun _ => ?_⟩
        · rw [hΓ1]; constructor <;> linarith
        · rw [h1, hSgP]; norm_num
  have hnn : ∀ P, 0 ≤ Γ P := fun P => by
    by_cases hPS : P = S
    · rw [(key P).1 hPS]; norm_num
    · exact ((key P).2.1 hPS).1
  have hle : ∀ P, Γ P ≤ 1 := fun P => by
    by_cases hPS : P = S
    · rw [(key P).1 hPS]
    · exact ((key P).2.1 hPS).2.le
  refine ⟨⟨⟨hXn, DivisorWithCoeffs.isEffective_iff_nonneg.2
    (Finsupp.le_def.2 fun P => by rw [Finsupp.coe_zero, Pi.zero_apply]; exact hnn P),
    ⟨N, K, hK, hCC _⟩⟩, hsm, ?_⟩, fun P => ⟨hnn P, hle P⟩, ?_⟩
  · refine MMP.Flips.IsSNCDivisor.of_support_subset' hsnc ?_ ?_
    · intro P
      rw [coeff_reducedDivisor_eq_aux]
      split_ifs <;> simp
    · intro P hP
      have hP' : (MMP.Intersection.reducedDivisor Γ).coeff P ≠ 0 :=
        Finsupp.mem_support_iff.1 hP
      rw [coeff_reducedDivisor_eq_aux] at hP'
      have hΓne : Γ P ≠ 0 := by
        by_contra h0
        exact hP' (by rw [if_neg (by simpa using h0)])
      refine Finsupp.mem_support_iff.2 ?_
      have := (key P).2.2 hΓne
      exact this
  · refine DivisorWithCoeffs.ext' fun P => ?_
    rw [DivisorWithCoeffs.coeff_roundDown]
    by_cases hPS : P = S
    · subst hPS
      have := (key P).1 rfl
      show ⌊Γ P⌋ = (Finsupp.single P (1 : ℤ)) P
      rw [this]; simp
    · have h := (key P).2.1 hPS
      show ⌊Γ P⌋ = (Finsupp.single S (1 : ℤ)) P
      rw [Finsupp.single_eq_of_ne' (Ne.symm hPS)]
      exact Int.floor_eq_zero_iff.mpr ⟨h.1, h.2⟩

end Aux

/-- **A klt boundary in the class of the ample part.** Let `D` be a plt datum for `(X, S, B, A₀)`
on a smooth projective complex variety `X` of dimension `n + 1` with canonical divisor `K`, with
ample `ℚ`-divisors `A = D.A` and `H = D.H` and radius `α = D.α`. Let `B'` be supported on the
components of `B`, `t ≤ 1` rational with `‖B' - B‖ < α t`, and `ψ : X ⤏ Z` a log terminal model of
`K + S + A + B' + t H`. If `m ≥ 1` and `A - m t H` is ample, there is a `ℚ`-divisor `G ≥ 0` on `Z`
with `(Z, G + ψ_* B')` klt (for the canonical divisor `ψ_* K`) and `ψ_* A ∼_ℚ (m - 1) t ψ_* H + G`.
-/
@[mmp "lem_bnv_plt_section_klt_boundary"]
public theorem exists_isKawamataLogTerminal_and_qLinearlyEquivalent {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℚ}
    (hB' : B'.support ⊆ B.support) (ht : (t : ℝ) ≤ 1)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + (t : ℝ) • D.H.toRDivisor) ψ)
    {m : ℕ} (hm : 0 < m)
    (hA : IsRelativelyAmple sX (D.A.toRDivisor - ((m : ℝ) * t) • D.H.toRDivisor)) :
    haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
    haveI := QuasiCompact.compactSpace_of_compactSpace sZ
    ∃ G : QDivisor Z, 0 ≤ G ∧
      IsKawamataLogTerminal sZ (n + 1) (Mori.RationalMap.transformDivisor ψ K)
        (G.toRDivisor + Mori.RationalMap.transformDivisor ψ B') ∧
      (QDivisor.toRDivisor (Mori.RationalMap.transformDivisor ψ D.A)).QLinearlyEquivalent
        (QDivisor.toRDivisor
          ((((m : ℚ) - 1) * t) • Mori.RationalMap.transformDivisor ψ D.H + G)) := by
  classical
  haveI hZv := hψ.isQuasiProjectiveVariety_target.toIsVariety
  haveI hZc := QuasiCompact.compactSpace_of_compactSpace sZ
  have hXn : IsNormalVariety ℂ sX := D.isLogSmooth.isLogPair.isNormalVariety
  haveI hXv : Mori.IsVariety ℂ sX := hXn.1
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  have hZn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  have hsm : IsSmoothScheme sX := D.isLogSmooth.isSmoothScheme
  obtain ⟨ht0, hB'S, hB'0, hB'01⟩ := coeff_B'_aux D hB' ht hB'B
  set Aq : QDivisor X := D.A - ((((m : ℚ) - 1) * t)) • D.H with hAq
  have hcast : ((((m : ℚ) - 1) * t : ℚ) : ℝ) = ((m : ℝ) - 1) * (t : ℝ) := by push_cast; ring
  have hAqR : Aq.toRDivisor = D.A.toRDivisor - (((m : ℝ) - 1) * t) • D.H.toRDivisor := by
    rw [hAq, map_sub, toRDivisor_smul_aux, hcast]
  have hAqamp : IsRelativelyAmple sX Aq.toRDivisor := by
    rw [hAqR]
    exact isRelativelyAmple_sub_aux hm (t : ℝ) D.isRelativelyAmple_A hA
  have hCCall : ∀ E : RDivisor X, IsCartierCombination E :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier
      (MMP.Fourfold.isCartier_of_isSmoothScheme hsm)
  obtain ⟨c, C', hc2, hC01, hCq, hCS, hCsnc⟩ :=
    exists_C_aux D.isProjectiveVariety hsm D.isLogSmooth.isSNCDivisor hAqamp
  obtain ⟨hls, hbd, hrd⟩ := pair_aux hXn hsm hCCall D.isCanonicalDivisor D.coeff_self hB'S hB'0
    hB'01 hc2 hC01 hCS hCsnc
  set Lq : QDivisor X := (c : ℚ)⁻¹ • Divisor.toQDivisor C' with hLq
  set L : RDivisor X := (c : ℝ)⁻¹ • Divisor.toRDivisor C' with hL
  have hLR : Lq.toRDivisor = L := toRDivisor_inv_smul_toQDivisor_aux c C'
  have hLq0 : 0 ≤ Lq := Finsupp.le_def.2 fun P => by
    rw [Finsupp.coe_zero, Pi.zero_apply]
    have h := coeff_inv_smul_toQDivisor_aux c C' P
    change 0 ≤ Lq.coeff P
    rw [hLq, h]
    rcases hC01 P with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hNamp : IsRelativelyAmple sX (((m : ℝ) * t) • D.H.toRDivisor) :=
    D.isRelativelyAmple_H.smul
      (by have : (0 : ℝ) < m := by exact_mod_cast hm
          positivity)
  have hN : IsRelativelyNef ℂ sX sX (((m : ℝ) * t) • D.H.toRDivisor) :=
    IsRelativelyAmple.isRelativelyNef sX hNamp
  have hlin : (Divisor.toRDivisor K + Finsupp.single S 1 + L + B').RLinearlyEquivalent
      (Divisor.toRDivisor K + (Finsupp.single S 1 + D.A.toRDivisor + B' + (t : ℝ) •
        D.H.toRDivisor) - (((m : ℝ) * t) • D.H.toRDivisor)) := by
    obtain ⟨k, q, φ, e⟩ := hCq
    refine ⟨k, fun i => (q i : ℝ), φ, ?_⟩
    rw [← e, hAqR]
    refine Finsupp.ext fun P => ?_
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hklt := hψ.isKawamataLogTerminal_transformDivisor_add hN hls hbd hrd hlin
  refine ⟨Mori.RationalMap.transformDivisor ψ Lq, Mori.RationalMap.transformDivisor_nonneg ψ hLq0,
    ?_, ?_⟩
  · have : QDivisor.toRDivisor (Mori.RationalMap.transformDivisor ψ Lq) =
        Mori.RationalMap.transformDivisor ψ L := by
      rw [← transformDivisor_toRDivisor_Q_aux, hLR]
    rw [this]
    exact hklt
  · obtain ⟨k, q, φ, e⟩ := hCq
    have hpr : ∀ i, ∃ ψ' : (RationalFunctions Z)ˣ,
        Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor (principalDivisor (φ i))) =
          Divisor.toRDivisor (principalDivisor ψ') := fun i =>
      exists_transformDivisor_principalDivisor_eq_aux hXn hZn hψ.isNegative (φ i)
    choose φ' hφ' using hpr
    have hs : ∀ (r : ℝ) (E : RDivisor X), Mori.RationalMap.transformDivisor ψ (r • E) =
        r • Mori.RationalMap.transformDivisor ψ E := fun r E =>
      (Mori.RationalMap.transformDivisorₗ ℝ ψ).map_smul r E
    have hX_eq : -(L - Aq.toRDivisor) =
        D.A.toRDivisor - (((m : ℝ) - 1) * t) • D.H.toRDivisor - Lq.toRDivisor := by
      rw [hAqR, hLR]; abel
    refine ⟨k, fun i => - q i, φ', ?_⟩
    have hmain : QDivisor.toRDivisor (Mori.RationalMap.transformDivisor ψ D.A) -
        QDivisor.toRDivisor ((((m : ℚ) - 1) * t) • Mori.RationalMap.transformDivisor ψ D.H +
          Mori.RationalMap.transformDivisor ψ Lq) =
        Mori.RationalMap.transformDivisor ψ (-(L - Aq.toRDivisor)) := by
      rw [hX_eq]
      simp only [map_sub, map_add, hs, transformDivisor_toRDivisor_Q_aux, toRDivisor_smul_aux,
        hcast]
      abel
    rw [hmain]
    simp only [map_neg, e, map_sum, hs, hφ', Rat.cast_neg, neg_smul, Finset.sum_neg_distrib]

end MMP.BCHM.NonvanishingPltDatum
