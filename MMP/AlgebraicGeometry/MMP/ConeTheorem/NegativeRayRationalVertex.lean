module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Fourfold.RelativeCurveFormDegree
public import MMP.AlgebraicGeometry.Singularities.LcKltInterpolation
public import MMP.AlgebraicGeometry.Singularities.RealKltRationalSimplex

/-!
# A negative extremal ray is negative for a rational klt boundary

Let `π : X ⟶ U` be a morphism, `X` a normal variety with canonical divisor `K`, `(X, Δ)` a log
canonical pair and `(X, Δ₀)` a Kawamata log terminal pair, and let `R` be a `(K + Δ)`-negative
extremal ray of the relative closed cone of curves `NE̅(X/U)`. Then there is an effective
`ℚ`-divisor `Δ'` with `Supp Δ' ⊆ Supp (Δ + Δ₀)`, `K + Δ'` `ℚ`-Cartier and `(X, Δ')` klt, such that
`R` is `(K + Δ')`-negative.

For a generator `z` of `R` and small `t > 0` the boundary `Δ_t = (1 - t) Δ + t Δ₀` is klt and
`(K + Δ_t) · z < 0`; writing `Δ_t` as a convex combination `∑ⱼ rⱼ Δⱼ` of rational klt boundaries,
some `(K + Δⱼ) · z` is negative.

## Main results

* `Flips.IsLogCanonical.exists_isKawamataLogTerminal_isNegativeRelativeExtremalRayOf`:
  a `(K + Δ)`-negative extremal ray is `(K + Δ')`-negative for a rational klt boundary `Δ'`.

## Implementation notes

The value `(K + Δ) · u` of the `ℝ`-Cartier divisor `K + Δ` on a class `u ∈ N₁(X/U)` is computed
from a presentation `K + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors `Lⱼ`, as `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ)`; it
does not depend on the presentation, and the hypothesis asks for one presentation on which it is
negative along `R`. Negativity of `R` for the `ℚ`-Cartier `ℚ`-divisor `K + Δ'` is expressed by
`Fourfold.IsNegativeRelativeExtremalRayOf`.

The main result holds for an arbitrary morphism `π`, with no projectivity hypothesis on `X` or
`U`, over any field of characteristic zero (where log resolutions exist) rather than over `ℂ`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori RelativeNumericalCurveClasses

/-- For `a < 0` there is `t ∈ (0, 1]` with `(1 - t) a + t b < 0`. -/
public theorem exists_convex_combination_neg {a b : ℝ} (ha : a < 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1 - t) * a + t * b < 0 := by
  have hpos : 0 < |a| + |b| + 1 := by positivity
  have hapos : 0 < -a / (|a| + |b| + 1) := div_pos (by linarith) hpos
  refine ⟨min 1 (-a / (|a| + |b| + 1)), lt_min one_pos hapos, min_le_left _ _, ?_⟩
  set t := min 1 (-a / (|a| + |b| + 1))
  have ht0 : 0 < t := lt_min one_pos hapos
  have h1 : t * (|a| + |b| + 1) ≤ -a := (le_div_iff₀ hpos).mp (min_le_right _ _)
  have h2 : t * (b - a) ≤ t * (|a| + |b|) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self b, neg_abs_le a]) ht0.le
  nlinarith

/-- The coefficients of the convex combination `(1 - t) Δ + t Δ₀`. -/
public theorem coeff_one_sub_smul_add_smul {X : Scheme.{u}} (Δ Δ₀ : RDivisor X) (t : ℝ)
    (P : Mori.PrimeDivisor X) :
    ((1 - t) • Δ + t • Δ₀).coeff P = (1 - t) * Δ.coeff P + t * Δ₀.coeff P := by
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]

/-- The support of a convex combination of effective `ℝ`-divisors lies in the support of their
sum. -/
public theorem support_one_sub_smul_add_smul_subset {X : Scheme.{u}} {Δ Δ₀ : RDivisor X}
    {t : ℝ} (hΔ : ∀ P, 0 ≤ Δ.coeff P) (hΔ₀ : ∀ P, 0 ≤ Δ₀.coeff P) :
    ((1 - t) • Δ + t • Δ₀).support ⊆ (Δ + Δ₀).support := fun P hP => by
  rw [Finsupp.mem_support_iff] at hP ⊢
  intro h0
  apply hP
  have h2 : (Δ + Δ₀).coeff P = Δ.coeff P + Δ₀.coeff P := DivisorWithCoeffs.coeff_add _ _ _
  have h3 : (Δ + Δ₀).coeff P = 0 := h0
  have h4 := hΔ P
  have h5 := hΔ₀ P
  have h6 : Δ.coeff P = 0 := by linarith
  have h7 : Δ₀.coeff P = 0 := by linarith
  change ((1 - t) • Δ + t • Δ₀).coeff P = 0
  rw [coeff_one_sub_smul_add_smul, h6, h7]
  ring

/-- If the convex combination `(1 - t) Δ + t Δ₀` is a convex combination `∑ⱼ wⱼ Δⱼ` of
`ℚ`-divisors with `K + Δⱼ` `ℚ`-Cartier, and `K + Δ`, `K + Δ₀` are presented by Cartier divisors
whose degrees on `v` combine to a negative number, then some `K + Δⱼ` is negative on `v`. -/
public theorem exists_relativeCurveForm_neg_of_convexCombination
    {k : Type u} [Field k] [CharZero k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] (π : X ⟶ U) {K : Divisor X} {Δ Δ₀ : RDivisor X}
    {t : ℝ} {m m₀ : ℕ} {r : Fin m → ℝ} {s : Fin m₀ → ℝ} {L : Fin m → Divisor X}
    {M : Fin m₀ → Divisor X} (hL : ∀ j, (L j).IsCartier) (hM : ∀ j, (M j).IsCartier)
    (hKΔ : Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j))
    (hKΔ₀ : Divisor.toRDivisor K + Δ₀ = ∑ j, s j • Divisor.toRDivisor (M j))
    {N : ℕ} {Δ' : Fin N → QDivisor X} {w : Fin N → ℝ} (hw0 : ∀ j, 0 < w j)
    (hw1 : ∑ j, w j = 1)
    (hΔt : (1 - t) • Δ + t • Δ₀ = ∑ j, w j • QDivisor.toRDivisor (Δ' j))
    (hΔQ : ∀ j, (Divisor.toQDivisor K + Δ' j).IsQCartier)
    (v : RelativeNumericalCurveClasses sX π)
    (htab : (1 - t) * ∑ j, r j * cartierDegree π v (L j) (hL j) +
      t * ∑ j, s j * cartierDegree π v (M j) (hM j) < 0) :
    ∃ j, MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + Δ' j)
      (hΔQ j) v < 0 := by
  set m' : Fin N → ℕ := fun j => (Divisor.toQDivisor K + Δ' j).cartierIndex (hΔQ j) with hm'
  set Nd : Fin N → Divisor.cartierSubgroup (X := X) :=
    fun j => (Divisor.toQDivisor K + Δ' j).cartierIndexSMul (hΔQ j) with hNd
  have hKj : ∀ j, Divisor.toRDivisor K + QDivisor.toRDivisor (Δ' j) =
      (1 / (m' j : ℝ)) • Divisor.toRDivisor (Nd j : Divisor X) := fun j => by
    rw [← QDivisor.toRDivisor_eq_smul_cartierIndexSMul, map_add, QDivisor.toRDivisor_toQDivisor]
  have hR1 : ∑ j, (w j * (1 / (m' j : ℝ))) • Divisor.toRDivisor (Nd j : Divisor X) =
      Divisor.toRDivisor K + ((1 - t) • Δ + t • Δ₀) :=
    calc _ = ∑ j, w j • (Divisor.toRDivisor K + QDivisor.toRDivisor (Δ' j)) := by
          simp only [mul_smul, ← hKj]
      _ = Divisor.toRDivisor K + ∑ j, w j • QDivisor.toRDivisor (Δ' j) :=
          (Finset.add_sum_smul_of_sum_eq_one hw1 _ _).symm
      _ = _ := by rw [← hΔt]
  have hcomb : ∑ c : Fin m ⊕ Fin m₀, Sum.elim (fun j => (1 - t) * r j) (fun i => t * s i) c •
      Divisor.toRDivisor (Sum.elim L M c) =
      ∑ j, (w j * (1 / (m' j : ℝ))) • Divisor.toRDivisor (Nd j : Divisor X) := by
    rw [hR1, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_smul, ← Finset.smul_sum, ← hKΔ, ← hKΔ₀]
    module
  have hdeg := sum_mul_cartierDegree_eq_of_sum_smul_eq π v
    (Sum.elim (fun j => (1 - t) * r j) (fun i => t * s i)) (Sum.elim L M)
    (fun c => Sum.rec hL hM c) (fun j => w j * (1 / (m' j : ℝ))) (fun j => (Nd j : Divisor X))
    (fun j => Divisor.mem_cartierSubgroup.mp (Nd j).2) hcomb
  rw [Fintype.sum_sum_type] at hdeg
  simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum] at hdeg
  have hlt : ∑ j, w j * (1 / (m' j : ℝ) *
      cartierDegree π v (Nd j : Divisor X) (Divisor.mem_cartierSubgroup.mp (Nd j).2)) < 0 := by
    rwa [← hdeg]
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (by simpa using hlt :
    ∑ j, w j * (1 / (m' j : ℝ) *
      cartierDegree π v (Nd j : Divisor X) (Divisor.mem_cartierSubgroup.mp (Nd j).2)) <
      ∑ j : Fin N, (0 : ℝ))
  have hjneg : 1 / (m' j : ℝ) *
      cartierDegree π v (Nd j : Divisor X) (Divisor.mem_cartierSubgroup.mp (Nd j).2) < 0 := by
    by_contra hcon
    exact absurd hj (not_lt.mpr (mul_nonneg (hw0 j).le (not_lt.mp hcon)))
  exact ⟨j, by rwa [MMP.Fourfold.QDivisor.relativeCurveForm_apply]⟩

/-- Let `(X, Δ)` be log canonical and `(X, Δ₀)` Kawamata log terminal (with the same canonical
divisor `K`), and let `R` be an extremal ray of `NE̅(X/U)` on which `K + Δ` is negative: for a
presentation `K + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier divisors, `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ) < 0` for every
`0 ≠ u ∈ R`. Then there is an effective `ℚ`-divisor `Δ'` with `Supp Δ' ⊆ Supp (Δ + Δ₀)`,
`K + Δ'` `ℚ`-Cartier and `(X, Δ')` klt, such that `R` is a `(K + Δ')`-negative extremal ray. -/
@[mmp "lem_bfd_negative_ray_vertex"]
public theorem IsLogCanonical.exists_isKawamataLogTerminal_isNegativeRelativeExtremalRayOf
    {k : Type u} [Field k] [CharZero k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (π : X ⟶ U) {n : ℕ} {K : Divisor X} {Δ Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    {R : Set (RelativeNumericalCurveClasses sX π)}
    (hR : IsExtremalRay ℝ
      (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) R)
    (hneg : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R, u ≠ 0 →
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) < 0) :
    ∃ Δ' : QDivisor X, Δ'.IsEffective ∧ Δ'.support ⊆ (Δ + Δ₀).support ∧
      (Divisor.toQDivisor K + Δ').IsQCartier ∧
      IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Δ') ∧
      MMP.Fourfold.IsNegativeRelativeExtremalRayOf sX π (Divisor.toQDivisor K + Δ') R := by
  classical
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  have hR' := hR
  obtain ⟨m, r, L, hL, hKΔ, hneg⟩ := hneg
  obtain ⟨-, v, hv0, hRv⟩ := hR
  have hvR : v ∈ R := by rw [hRv]; exact ⟨1, zero_le_one, one_smul _ _⟩
  have hva := hneg v hvR hv0
  obtain ⟨m₀, s, M, hM, hKΔ₀⟩ := hΔ₀.2.2.1
  obtain ⟨t, ht0, ht1, htab⟩ := exists_convex_combination_neg
    (a := ∑ j, r j * cartierDegree π v (L j) (hL j))
    (b := ∑ j, s j * cartierDegree π v (M j) (hM j)) hva
  have hklt := hΔ.isKawamataLogTerminal_one_sub_smul_add_smul hΔ₀ ht0 ht1
  have hΔnn : ∀ P, 0 ≤ Δ.coeff P := fun P => (hΔ.1.isBoundary P).1
  have hΔ₀nn : ∀ P, 0 ≤ Δ₀.coeff P := fun P => (hΔ₀.1.isBoundary P).1
  have hG : QDivisor.toRDivisor (0 : QDivisor X) ≤ (1 - t) • Δ + t • Δ₀ := by
    rw [map_zero]
    intro P
    have h1 := hΔnn P
    have h2 := hΔ₀nn P
    change (0 : ℝ) ≤ ((1 - t) • Δ + t • Δ₀).coeff P
    rw [coeff_one_sub_smul_add_smul]
    have : 0 ≤ 1 - t := by linarith
    positivity
  obtain ⟨N, Δ', w, hw0, hw1, hΔt, hΔj⟩ :=
    IsKawamataLogTerminal.exists_rat_klt_convexCombination sX hklt (G := 0)
      (fun P => le_rfl) hG
  choose hΔeff _ hΔsupp _ hΔQ hΔklt using hΔj
  obtain ⟨j, hform⟩ := exists_relativeCurveForm_neg_of_convexCombination π hL hM hKΔ hKΔ₀ hw0
    hw1 hΔt hΔQ v htab
  refine ⟨Δ' j, hΔeff j,
    fun P hP => support_one_sub_smul_add_smul_subset hΔnn hΔ₀nn (hΔsupp j hP), hΔQ j, hΔklt j,
    hΔQ j, hR', ?_⟩
  rintro u hu hu0
  rw [hRv] at hu
  obtain ⟨c, hc, rfl⟩ := hu
  have hc0 : 0 < c := hc.lt_of_ne (by rintro rfl; exact hu0 (zero_smul _ _))
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc0 hform

end MMP.Flips
