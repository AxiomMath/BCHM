module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentEffective
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionEffective
public import MMP.AlgebraicGeometry.Singularities.Plt.RationalBoundaryDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionDenominators
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor

/-!
# Finitely many differents and restricted components on a plt centre

Let $Y$ be a $\mathbb{Q}$-factorial normal variety and $(Y, \Gamma)$ a plt log pair whose
round-down $T = \lfloor \Gamma \rfloor$ is a normal prime divisor. Suppose that every component of
$\Gamma - T$ has coefficient at least $\beta > 0$ in $\Gamma$, and that every coefficient of the
different $\mathrm{Diff}_T(\Gamma - T)$ is at most $c < 1$. Put $M = \lfloor 1 / (1 - c) \rfloor$.
Then for every prime divisor $Q$ of $T$ there is an integer $1 \le m \le M$ with
$\mathrm{coeff}_Q \mathrm{Diff}_T(0) = 1 - 1/m$ such that, for every component $B$ of $\Gamma - T$,
$\mathrm{coeff}_Q (B|_T) = i/m$ for an integer $0 \le i \le mc/\beta$.

## Main results

* `IsPurelyLogTerminal.exists_coeff_different_zero_and_coeff_restriction`: the integer $m$ and
  the numerators $i$.

## Implementation notes

The different and the restriction are predicates on an $\mathbb{R}$-divisor of $T$
(`Mori.RDivisor.IsFormIndependentDifferent` and `Mori.RDivisor.IsRestriction`), so the
statement is made for every `Ψ` with $\Psi = \mathrm{Diff}_T(\Gamma - T)$, every `Θ` with
$\Theta = \mathrm{Diff}_T(0)$ and every `G` with $G = B|_T$. The divisor $T$ is given by a closed
immersion `j : T ⟶ Y` whose image is the prime divisor `P` of `Y`, with
$\lfloor \Gamma \rfloor = P$; the dimension of $Y$ is written $n + 1$, so that the differents are
computed with forms of degree $n + 1$ on $Y$ and $n$ on $T$. A component $B$ of $\Gamma - T$ is a
prime divisor in the support of $\Gamma - P$, and enters the restriction as the
$\mathbb{R}$-divisor $1 \cdot B$. The integer part $M$ is `⌊1 / (1 - c)⌋₊`, and $i$ is a natural
number.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §4
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- Decreasing a boundary keeps it purely log terminal on a `ℚ`-factorial variety. -/
private theorem isPurelyLogTerminal_of_le {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : Fourfold.IsQFactorial sX) {Γ Δ : RDivisor X}
    (hΓ : IsPurelyLogTerminal sX Γ) (h0 : 0 ≤ Δ) (hle : Δ ≤ Γ) :
    IsPurelyLogTerminal sX Δ := by
  obtain ⟨n₀, K₀, hK₀, -⟩ := hΓ.exists_isCanonicalDivisor
  have hQc : ∀ (K : Divisor X) (D : RDivisor X),
      MMP.Flips.IsCartierCombination (Divisor.toRDivisor K + D) :=
    fun K D => hX.isCartierCombination (K := ℝ) _
  refine ⟨⟨hΓ.isNormalVariety, h0, n₀, K₀, hK₀, hQc _ _⟩,
    fun P => ⟨h0 P, (hle P).trans (hΓ.isBoundary P).2⟩, ?_⟩
  intro n K E hE b hb
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨hK, -⟩ := id ha
  obtain ⟨b₀, hb₀⟩ :=
    MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
      hΓ.isNormalVariety hK (hQc K Γ) E
  have h1 := hΓ.logDiscrepancy_pos n K E hE b₀ hb₀
  obtain ⟨a₀, ha₀, rfl⟩ := hb₀
  have := MMP.Flips.IsDiscrepancy.le_of_le ha₀ ha hle
  linarith

/-- A `ℚ`-divisor between `0` and a plt boundary with the same round-down gives a plt pair in the
sense of Kollár–Mori. -/
private theorem isPltPair_of_le {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : Fourfold.IsQFactorial sX) {Γ : RDivisor X}
    (hΓ : IsPurelyLogTerminal sX Γ) {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Δ : QDivisor X} (h0 : 0 ≤ QDivisor.toRDivisor Δ) (hle : QDivisor.toRDivisor Δ ≤ Γ)
    {S : Mori.PrimeDivisor X} (hS : Δ.roundDown = Finsupp.single S 1) :
    IsPltPair sX n K Δ := by
  haveI : PerfectField k := PerfectField.ofCharZero
  exact IsPurelyLogTerminal.isPltPair (isPurelyLogTerminal_of_le hX hΓ h0 hle) hK
    (Fourfold.isQCartier_of_isQFactorial sX hX _) hS

/-- `(X, P)` is a plt pair in the sense of Kollár–Mori when `⌊Γ⌋ = P` for a plt boundary `Γ`. -/
private theorem isPltPair_single {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : Fourfold.IsQFactorial sX) {Γ : RDivisor X}
    (hΓ : IsPurelyLogTerminal sX Γ) {P : Mori.PrimeDivisor X}
    (hΓP : DivisorWithCoeffs.roundDown Γ = Finsupp.single P 1) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    IsPltPair sX n K (Finsupp.single P 1) := by
  classical
  have hfl : ∀ R : Mori.PrimeDivisor X, ⌊Γ.coeff R⌋ = if R = P then 1 else 0 := by
    intro R
    have := congrArg (fun D : Divisor X => D.coeff R) hΓP
    simp only [DivisorWithCoeffs.coeff_roundDown] at this
    rw [this]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hΔc : ∀ R : Mori.PrimeDivisor X,
      DivisorWithCoeffs.coeff (Finsupp.single P 1 : QDivisor X) R = if R = P then 1 else 0 := by
    intro R
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hrdc : ∀ R : Mori.PrimeDivisor X,
      (QDivisor.toRDivisor (Finsupp.single P 1 : QDivisor X)).coeff R =
        if R = P then 1 else 0 := by
    intro R
    rw [QDivisor.coeff_toRDivisor, hΔc]
    split_ifs <;> simp
  refine isPltPair_of_le (S := P) hX hΓ hK ?_ ?_ ?_
  · refine Finsupp.le_def.mpr fun R => ?_
    have := hrdc R
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [Finsupp.coe_zero, Pi.zero_apply, this]
    split_ifs <;> norm_num
  · refine Finsupp.le_def.mpr fun R => ?_
    have := hrdc R
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [this]
    change _ ≤ Γ.coeff R
    by_cases hRP : R = P
    · subst hRP
      have hc : Γ.coeff R = 1 := by
        have h1 := hfl R
        rw [if_pos rfl] at h1
        have h2 := (Int.floor_eq_iff.mp h1).1
        have h3 := (hΓ.isBoundary R).2
        push_cast at h2
        linarith
      rw [if_pos rfl, hc]
    · rw [if_neg hRP]
      exact (hΓ.isBoundary R).1
  · refine DivisorWithCoeffs.ext' fun R => ?_
    rw [DivisorWithCoeffs.coeff_roundDown, hΔc]
    by_cases hRP : R = P
    · subst hRP
      simp [DivisorWithCoeffs.coeff_apply]
    · rw [if_neg hRP]
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hRP]

/-- `T + bB` is a plt pair in the sense of Kollár–Mori for a rational `0 < b ≤ coeff_B Γ`. -/
private theorem isPltPair_single_add {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : Fourfold.IsQFactorial sX) {Γ : RDivisor X}
    (hΓ : IsPurelyLogTerminal sX Γ) {P : Mori.PrimeDivisor X}
    (hΓP : DivisorWithCoeffs.roundDown Γ = Finsupp.single P 1) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) {B : Mori.PrimeDivisor X} (hBP : B ≠ P) {b : ℚ} (hb : 0 < b)
    (hbB : (b : ℝ) ≤ Γ.coeff B) :
    IsPltPair sX n K (Finsupp.single P 1 + b • Divisor.toQDivisor (Finsupp.single B 1)) := by
  classical
  haveI : PerfectField k := PerfectField.ofCharZero
  have hfl : ∀ R : Mori.PrimeDivisor X, ⌊Γ.coeff R⌋ = if R = P then 1 else 0 := by
    intro R
    have := congrArg (fun D : Divisor X => D.coeff R) hΓP
    simp only [DivisorWithCoeffs.coeff_roundDown] at this
    rw [this]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hBlt : Γ.coeff B < 1 := by
    have h1 := hfl B
    rw [if_neg hBP] at h1
    have := (Int.floor_eq_iff.mp h1).2
    simpa using this
  have hΔc : ∀ R : Mori.PrimeDivisor X,
      (Finsupp.single P 1 + b • Divisor.toQDivisor (Finsupp.single B 1) : QDivisor X).coeff R =
        (if R = P then 1 else 0) + (if R = B then b else 0) := by
    intro R
    have e1 : (Divisor.toQDivisor (Finsupp.single B (1 : ℤ)) : QDivisor X) R =
        if B = R then 1 else 0 := by
      have := Divisor.coeff_toQDivisor (Finsupp.single B (1 : ℤ)) R
      rw [DivisorWithCoeffs.coeff_apply] at this
      rw [DivisorWithCoeffs.coeff_apply] at this
      rw [this]
      simp [Finsupp.single_apply]
    rw [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.smul_apply, e1,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hRP : R = P
    · subst hRP
      simp [hBP, Ne.symm hBP]
    · by_cases hRB : R = B
      · subst hRB
        simp [hRP, Ne.symm hRP]
      · simp [hRP, hRB, Ne.symm hRP, Ne.symm hRB]
  have hb1 : (b : ℝ) < 1 := lt_of_le_of_lt hbB hBlt
  have hbq1 : b < 1 := by exact_mod_cast hb1
  have hrdc : ∀ R : Mori.PrimeDivisor X, (QDivisor.toRDivisor
      (Finsupp.single P 1 + b • Divisor.toQDivisor (Finsupp.single B 1) : QDivisor X)).coeff R =
        (if R = P then 1 else 0) + (if R = B then (b : ℝ) else 0) := by
    intro R
    rw [QDivisor.coeff_toRDivisor, hΔc]
    split_ifs <;> simp_all
  have h0 : 0 ≤ QDivisor.toRDivisor
      (Finsupp.single P 1 + b • Divisor.toQDivisor (Finsupp.single B 1) : QDivisor X) := by
    refine Finsupp.le_def.mpr fun R => ?_
    have := hrdc R
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [Finsupp.coe_zero, Pi.zero_apply, this]
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    split_ifs <;> linarith
  have hle : QDivisor.toRDivisor
      (Finsupp.single P 1 + b • Divisor.toQDivisor (Finsupp.single B 1) : QDivisor X) ≤ Γ := by
    refine Finsupp.le_def.mpr fun R => ?_
    have := hrdc R
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [this]
    by_cases hRP : R = P
    · subst hRP
      have hBR : ¬ R = B := fun h => hBP h.symm
      have hc : Γ.coeff R = 1 := by
        have h1 := hfl R
        rw [if_pos rfl] at h1
        have h2 := (Int.floor_eq_iff.mp h1).1
        have h3 := (hΓ.isBoundary R).2
        push_cast at h2
        linarith
      rw [if_pos rfl, if_neg hBR]
      change _ ≤ Γ.coeff R
      rw [hc]; norm_num
    · by_cases hRB : R = B
      · subst hRB
        rw [if_neg hRP, if_pos rfl]
        change _ ≤ Γ.coeff R
        linarith
      · rw [if_neg hRP, if_neg hRB]
        change _ ≤ Γ.coeff R
        linarith [(hΓ.isBoundary R).1]
  have hS : DivisorWithCoeffs.roundDown
      (Finsupp.single P 1 + b • Divisor.toQDivisor (Finsupp.single B 1) : QDivisor X) =
        Finsupp.single P 1 := by
    refine DivisorWithCoeffs.ext' fun R => ?_
    rw [DivisorWithCoeffs.coeff_roundDown, hΔc]
    by_cases hRP : R = P
    · subst hRP
      have hBR : ¬ R = B := fun h => hBP h.symm
      rw [if_pos rfl, if_neg hBR]
      simp [DivisorWithCoeffs.coeff_apply]
    · by_cases hRB : R = B
      · subst hRB
        rw [if_neg hRP, if_pos rfl]
        simp only [zero_add]
        rw [Int.floor_eq_zero_iff.mpr ⟨hb.le, hbq1⟩]
        simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hRP]
      · rw [if_neg hRP, if_neg hRB]
        simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hRP]
  exact isPltPair_of_le hX hΓ hK h0 hle hS

/-- The difference of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_sub_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D D' : RDivisor X} (h : MMP.Flips.IsCartierCombination D)
    (h' : MMP.Flips.IsCartierCombination D') : MMP.Flips.IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (fun j => -r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- A divisor which has a restriction has coefficient zero along the divisor. -/
private theorem coeff_eq_zero_of_isRestriction {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, h0, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, h0 i]
  simp

/-- Decomposition of `Diff_T(Γ - T)` as `Diff_T(0) + (Γ - T)|_T`, and positivity of the pieces:
`Diff_T(0) ≥ 0`, `Diff_T(0) ≤ Diff_T(Γ - T)`, and for each component `B` of `Γ - T` with
`G = B|_T` one has `G ≥ 0` and `Diff_T(0) + c_B G ≤ Diff_T(Γ - T)`. -/
private theorem different_bounds {Y T : Scheme.{0}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsIntegral T] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    {sY : Y ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sY] (hY : Fourfold.IsQFactorial sY)
    {Γ : RDivisor Y} (hΓ : IsPurelyLogTerminal sY Γ)
    {j : T ⟶ Y} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sY)]
    {P : Mori.PrimeDivisor Y} (hP : Set.range j.base = (P.support : Set Y))
    (hcP : Γ.coeff P = 1) {n : ℕ} (hn : topologicalKrullDim Y = (n + 1 : ℕ))
    {Ψ : RDivisor T}
    (hΨ : RDivisor.IsFormIndependentDifferent sY j P n (Γ - Finsupp.single P 1) Ψ)
    {Θ : RDivisor T} (hΘ : RDivisor.IsFormIndependentDifferent sY j P n 0 Θ) :
    0 ≤ Θ ∧ (∀ Q, Θ Q ≤ Ψ Q) ∧
      ∀ B : Mori.PrimeDivisor Y, (Γ - Finsupp.single P 1).coeff B ≠ 0 →
        ∀ G : RDivisor T, RDivisor.IsRestriction j P (Finsupp.single B 1) G →
          0 ≤ G ∧ ∀ Q, Θ Q + (Γ - Finsupp.single P 1).coeff B * G Q ≤ Ψ Q := by
  classical
  have hX : IsNormalVariety ℂ sY := hY.1
  obtain ⟨⟨σ, ρ, hσ, hρ, hres, hcartΨ⟩, hΨall⟩ := hΨ
  have hΨd := hΨall σ ρ hσ hρ hres hcartΨ
  set D : RDivisor Y := Γ - Finsupp.single P 1 with hDdef
  have hDapp : ∀ Q, D.coeff Q = Γ.coeff Q - (Finsupp.single P (1 : ℝ) : RDivisor Y) Q :=
    fun Q => by simp [hDdef, DivisorWithCoeffs.coeff_apply]
  have hD0 : 0 ≤ D := by
    refine Finsupp.le_def.mpr fun Q => ?_
    have := hDapp Q
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [Finsupp.coe_zero, Pi.zero_apply, this]
    by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      have := hcP
      rw [DivisorWithCoeffs.coeff_apply] at this
      linarith
    · rw [Finsupp.single_eq_of_ne hQ]
      have := (hΓ.isBoundary Q).1
      linarith
  have hDP : D.coeff P = 0 := by
    rw [hDapp, hcP, Finsupp.single_eq_same]; norm_num
  have hQcart : ∀ (E : RDivisor Y) (_ : 0 ≤ E) (_ : E.coeff P = 0),
      MMP.Flips.IsCartierCombination E ∧ ∀ G : RDivisor T, E.IsRestriction j P G → 0 ≤ G :=
    fun E hE0 hEP => by
      obtain ⟨h1, h2⟩ := RDivisor.isCartierCombination_and_isRestriction_nonneg j P hP E hE0 hEP
        (fun Q _ => hY.2 (Finsupp.single Q 1))
      exact ⟨h1, fun G hG => (h2 G hG).1⟩
  obtain ⟨hDcart, hDres⟩ := hQcart D hD0 hDP
  have hc0 : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sY σ) + Finsupp.single P 1 + 0) := by
    have := isCartierCombination_sub_aux hcartΨ hDcart
    convert this using 1
    abel
  have hΘd := hΘ.2 σ ρ hσ hρ hres hc0
  have hΘ0 : 0 ≤ Θ := RDivisor.IsFormIndependentDifferent.nonneg hX hP hn (le_refl 0)
    (by simp [DivisorWithCoeffs.coeff_apply]) hΘ
  have hEP := coeff_eq_zero_of_isRestriction hΨd
  have huniq := RDivisor.existsUnique_isRestriction j P hP _ hcartΨ hEP
  obtain ⟨G_D, hGD⟩ := (RDivisor.existsUnique_isRestriction j P hP D hDcart hDP).exists
  have hsum := RDivisor.IsRestriction.smul_add_smul hΘd hGD 1 1
  have e1 : (1 : ℝ) • (Divisor.toRDivisor (formDivisor sY σ) + Finsupp.single P 1 + 0) +
      (1 : ℝ) • D = Divisor.toRDivisor (formDivisor sY σ) + Finsupp.single P 1 + D := by
    simp [add_assoc]
  rw [e1] at hsum
  have heq := huniq.unique hΨd hsum
  have hΨeq : ∀ Q, Ψ Q = Θ Q + G_D Q := fun Q => by
    have := DFunLike.congr_fun heq Q
    simp only [one_smul, Finsupp.coe_add, Pi.add_apply] at this
    linarith
  have hGD0 := hDres G_D hGD
  refine ⟨hΘ0, fun Q => ?_, fun B hB G hG => ?_⟩
  · rw [hΨeq]
    have h2 : 0 ≤ G_D Q := hGD0 Q
    linarith
  · have hBP : B ≠ P := fun h => hB (h ▸ hDP)
    have hBc : 0 < D.coeff B :=
      lt_of_le_of_ne (by simpa [DivisorWithCoeffs.coeff_apply] using hD0 B) (Ne.symm hB)
    set c : ℝ := D.coeff B with hc
    have hsingleP : DivisorWithCoeffs.coeff (Finsupp.single B (1 : ℝ) : RDivisor Y) P = 0 := by
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hBP]
    have hG0 := (hQcart _ (by
      refine Finsupp.le_def.mpr fun Q => ?_
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
      split_ifs <;> norm_num) hsingleP).2 G hG
    set D' : RDivisor Y := D - c • Finsupp.single B 1 with hD'def
    have hD'app : ∀ Q, D' Q = D Q - c * (Finsupp.single B (1 : ℝ) : RDivisor Y) Q := fun Q => by
      simp only [hD'def, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    have hD'0 : 0 ≤ D' := by
      refine Finsupp.le_def.mpr fun Q => ?_
      rw [Finsupp.coe_zero, Pi.zero_apply, hD'app]
      by_cases hQ : Q = B
      · subst hQ
        rw [Finsupp.single_eq_same]
        have : D Q = c := by rw [hc]; rfl
        linarith
      · rw [Finsupp.single_eq_of_ne hQ]
        have := hD0 Q
        simp only [Finsupp.coe_zero, Pi.zero_apply] at this
        linarith
    have hD'P : D'.coeff P = 0 := by
      rw [DivisorWithCoeffs.coeff_apply, hD'app, Finsupp.single_eq_of_ne (Ne.symm hBP)]
      have := hDP
      rw [DivisorWithCoeffs.coeff_apply] at this
      rw [this]; ring
    obtain ⟨hD'cart, hD'res⟩ := hQcart D' hD'0 hD'P
    obtain ⟨G', hG'⟩ := (RDivisor.existsUnique_isRestriction j P hP D' hD'cart hD'P).exists
    have hsum2 := RDivisor.IsRestriction.smul_add_smul hG hG' c 1
    have e2 : c • (Finsupp.single B (1 : ℝ) : RDivisor Y) + (1 : ℝ) • D' = D := by
      simp [hD'def]
    rw [e2] at hsum2
    have heq2 := (RDivisor.existsUnique_isRestriction j P hP D hDcart hDP).unique hGD hsum2
    have hG'0 := hD'res G' hG'
    refine ⟨hG0, fun Q => ?_⟩
    have h5 : G_D Q = c * G Q + G' Q := by
      have := DFunLike.congr_fun heq2 Q
      simpa using this
    have h2 : 0 ≤ G' Q := hG'0 Q
    rw [hΨeq, h5]
    linarith

/-- **Finitely many differents and restricted components.** Let `Y` be a `ℚ`-factorial normal
complex variety of dimension `n + 1`, `(Y, Γ)` a plt log pair with `⌊Γ⌋ = P`, and `j : T ⟶ Y`
the inclusion of the normal prime divisor `P`. Let `β > 0` and `c < 1` be such that every
component of `Γ - P` has coefficient `≥ β` in `Γ` and every coefficient of
`Ψ = Diff_T(Γ - P)` is `≤ c`, and let `Θ = Diff_T(0)`. Then for every prime divisor `Q` of `T`
there is an integer `1 ≤ m ≤ ⌊1/(1 - c)⌋` with `coeff_Q Θ = 1 - 1/m` such that for every
component `B` of `Γ - P` and every `G = B|_T`, `coeff_Q G = i/m` for an integer
`0 ≤ i ≤ mc/β`. -/
@[mmp "lem_bsl_finite_differents"]
public theorem IsPurelyLogTerminal.exists_coeff_different_zero_and_coeff_restriction
    {Y T : Scheme.{0}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsIntegral T] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    {sY : Y ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sY] (hY : Fourfold.IsQFactorial sY)
    {j : T ⟶ Y} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sY)]
    {P : Mori.PrimeDivisor Y} (hP : Set.range j.base = (P.support : Set Y))
    {n : ℕ} (hn : topologicalKrullDim Y = (n + 1 : ℕ))
    {Γ : RDivisor Y} (hΓ : IsPurelyLogTerminal sY Γ)
    (hΓP : DivisorWithCoeffs.roundDown Γ = Finsupp.single P 1)
    {β c : ℝ} (hβ : 0 < β) (hc : c < 1)
    (hβΓ : ∀ B ∈ (Γ - Finsupp.single P 1).support, β ≤ Γ.coeff B)
    {Ψ : RDivisor T}
    (hΨ : RDivisor.IsFormIndependentDifferent sY j P n (Γ - Finsupp.single P 1) Ψ)
    (hΨc : ∀ Q, Ψ.coeff Q ≤ c)
    {Θ : RDivisor T} (hΘ : RDivisor.IsFormIndependentDifferent sY j P n 0 Θ)
    (Q : Mori.PrimeDivisor T) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ ⌊1 / (1 - c)⌋₊ ∧ Θ.coeff Q = 1 - 1 / (m : ℝ) ∧
      ∀ B ∈ (Γ - Finsupp.single P 1).support, ∀ G : RDivisor T,
        RDivisor.IsRestriction j P (Finsupp.single B 1) G →
        ∃ i : ℕ, G.coeff Q = i / m ∧ (i : ℝ) ≤ m * c / β := by
  classical
  have hXn : IsNormalVariety ℂ sY := hY.1
  obtain ⟨n', K, hK, -⟩ := hΓ.exists_isCanonicalDivisor
  have hn' : n' = n + 1 := by
    have h := hK.topologicalKrullDim_eq
    rw [hn] at h
    exact_mod_cast h.symm
  subst hn'
  have hfl : ∀ R : Mori.PrimeDivisor Y, ⌊Γ.coeff R⌋ = if R = P then 1 else 0 := by
    intro R
    have := congrArg (fun D : Divisor Y => D.coeff R) hΓP
    simp only [DivisorWithCoeffs.coeff_roundDown] at this
    rw [this]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hcP : Γ.coeff P = 1 := by
    have h1 := hfl P
    rw [if_pos rfl] at h1
    have h2 := (Int.floor_eq_iff.mp h1).1
    have h3 := (hΓ.isBoundary P).2
    push_cast at h2
    linarith
  obtain ⟨hΘ0, hΘΨ, hB⟩ := different_bounds hY hΓ hP hcP hn hΨ hΘ
  have hplt₀ : IsPltPair sY (n + 1) K (Finsupp.single P 1) := isPltPair_single hY hΓ hΓP hK
  have hcart0 : MMP.Flips.IsCartierCombination (Divisor.toRDivisor (0 : Divisor Y)) :=
    hY.isCartierCombination (K := ℝ) _
  obtain ⟨G₀, hG₀⟩ := (RDivisor.existsUnique_isRestriction j P hP
    (Divisor.toRDivisor (0 : Divisor Y)) hcart0 (by simp)).exists
  obtain ⟨m, hm1, hΘm, -⟩ := exists_coeff_different_zero_and_coeff_restriction_denominators
    hXn hP hn (K := K) (B := 0) le_rfl (by simp)
    (Fourfold.isQCartier_of_isQFactorial sY hY _) (b := 1) one_pos hplt₀
    (by simpa using hplt₀) hΘ hG₀ Q
  have hΘQ0 : 0 ≤ Θ.coeff Q := hΘ0 Q
  have hΘΨQ : Θ.coeff Q ≤ c := (hΘΨ Q).trans (hΨc Q)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmle : m ≤ ⌊1 / (1 - c)⌋₊ := by
    apply Nat.le_floor
    rw [hΘm] at hΘΨQ
    have h1 : 1 - c ≤ 1 / (m : ℝ) := by linarith
    have h1c : 0 < 1 - c := by linarith
    rw [le_div_iff₀ h1c]
    calc (m : ℝ) * (1 - c) ≤ m * (1 / m) := mul_le_mul_of_nonneg_left h1 hmpos.le
      _ = 1 := by field_simp
  refine ⟨m, hm1, hmle, hΘm, fun B hBs G hG => ?_⟩
  have hBne : (Γ - Finsupp.single P 1).coeff B ≠ 0 := Finsupp.mem_support_iff.mp hBs
  have hDP : (Γ - Finsupp.single P 1).coeff P = 0 := by
    have : (Γ - Finsupp.single P 1).coeff P =
        Γ.coeff P - (Finsupp.single P (1 : ℝ) : RDivisor Y) P := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [this, hcP, Finsupp.single_eq_same]; norm_num
  have hBP : B ≠ P := fun h => hBne (h ▸ hDP)
  have hcB : (Γ - Finsupp.single P 1).coeff B = Γ.coeff B := by
    have : (Γ - Finsupp.single P 1).coeff B =
        Γ.coeff B - (Finsupp.single P (1 : ℝ) : RDivisor Y) B := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [this, Finsupp.single_eq_of_ne hBP]; ring
  have hβB : β ≤ Γ.coeff B := hβΓ B hBs
  obtain ⟨b, hb0, hbβ⟩ := exists_rat_btwn hβ
  have hb0' : (0 : ℚ) < b := by exact_mod_cast hb0
  have hpltb := isPltPair_single_add hY hΓ hΓP hK hBP hb0' (by linarith : (b : ℝ) ≤ Γ.coeff B)
  have htoR : Divisor.toRDivisor (Finsupp.single B (1 : ℤ) : Divisor Y) =
      (Finsupp.single B (1 : ℝ) : RDivisor Y) :=
    DivisorWithCoeffs.ext' fun R => by
      rw [Divisor.coeff_toRDivisor]
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
  obtain ⟨m', hm'1, hΘm', z, hz⟩ := exists_coeff_different_zero_and_coeff_restriction_denominators
    hXn hP hn (K := K) (B := Finsupp.single B 1) (Finsupp.single_nonneg.mpr zero_le_one)
    (by simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, hBP])
    (Fourfold.isQCartier_of_isQFactorial sY hY _) hb0' hplt₀ hpltb hΘ (htoR ▸ hG) Q
  have hmm : (m : ℝ) = m' := by
    have h1 : 1 / (m : ℝ) = 1 / (m' : ℝ) := by linarith
    have h2 : ((m : ℝ))⁻¹ = (m' : ℝ)⁻¹ := by simpa [one_div] using h1
    exact inv_injective h2
  obtain ⟨hG0, hGle⟩ := hB B hBne G hG
  have hGQ0 : 0 ≤ G.coeff Q := hG0 Q
  have key : Θ.coeff Q + (Γ - Finsupp.single P 1).coeff B * G.coeff Q ≤ Ψ.coeff Q := hGle Q
  rw [hcB] at key
  rw [← hmm] at hz
  have hz0 : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [← hz]; positivity
    exact_mod_cast this
  have hi : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
  refine ⟨z.toNat, ?_, ?_⟩
  · rw [hi, ← hz]; field_simp
  · rw [hi, ← hz, le_div_iff₀ hβ]
    have h1 : β * G.coeff Q ≤ c := by
      have := mul_le_mul_of_nonneg_right hβB hGQ0
      linarith [hΨc Q]
    calc (m : ℝ) * G.coeff Q * β = m * (β * G.coeff Q) := by ring
      _ ≤ m * c := mul_le_mul_of_nonneg_left h1 hmpos.le

end MMP.BCHM

end
