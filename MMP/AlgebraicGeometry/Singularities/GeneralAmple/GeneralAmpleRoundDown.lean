module
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily

/-!
# General ample divisors do not change the round-down

Let `π : X ⟶ U` be a morphism from a normal variety, `(f_j, Σ_j, G_j)` a family of triples on `X`
and `A_1, …, A_l` a general family of ample `ℚ`-divisors over `U` with respect to these triples
(`BCHM.IsGeneralAmpleFamily`). If `Θ` is an `ℝ`-divisor whose support is contained in that of
`G_j` for one of the triples, and `0 ≤ s_i ≤ 1`, then `⌊Θ + ∑ s_i A_i⌋ = ⌊Θ⌋`.

Indeed, writing `A_i = (1 / k_i) H_i`, no `H_i` has a component in the support of `Θ`, and the
`H_i` are reduced without common components, since `∑_i f_j^* H_i + Σ_j` is a reduced divisor.
So along a component of `Θ` nothing is added, and along any other prime divisor the coefficient
is `s_i / k_i ≤ 1 / 2` for at most one `i`.

## Main results

* `IsGeneralAmpleFamily.roundDown_add_sum_smul`: `⌊Θ + ∑ s_i A_i⌋ = ⌊Θ⌋`.

## Implementation notes

In [BCHM], `Θ` is a boundary, `G` is the reduced divisor with support `Supp Θ`, and there is a
single triple. Here the family of ample divisors may be general with respect to a whole family of
triples, of which one, `T j`, is used; of `G_j` it is only required that its support contain that
of `Θ`. That `Θ` is a boundary, that `π` is proper and that `U` is normal are not needed and not
assumed. The round-down is `Mori.DivisorWithCoeffs.roundDown`, and the `ℚ`-divisors `A_i` are
regarded as `ℝ`-divisors through `Mori.QDivisor.toRDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1, after Definition 1.1.4
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A weighted sum `∑ s_i c_i / n_i` with `0 ≤ s_i ≤ 1`, `n_i ≥ 2`, integers `c_i ≥ 0` of total at
most `1` lies in `[0, 1)`. -/
private theorem sum_mul_inv_mem_Ico {ι : Type*} [Fintype ι] {n : ι → ℕ} (hn : ∀ i, 2 ≤ n i)
    {c : ι → ℤ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i ≤ 1) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hs1 : ∀ i, s i ≤ 1) :
    0 ≤ ∑ i, s i * (((n i : ℝ))⁻¹ * (c i : ℝ)) ∧ ∑ i, s i * (((n i : ℝ))⁻¹ * (c i : ℝ)) < 1 := by
  have hterm : ∀ i, 0 ≤ s i * (((n i : ℝ))⁻¹ * (c i : ℝ)) ∧
      s i * (((n i : ℝ))⁻¹ * (c i : ℝ)) ≤ (1 / 2) * (c i : ℝ) := by
    intro i
    have hn2 : (2 : ℝ) ≤ n i := by exact_mod_cast hn i
    have hnpos : (0 : ℝ) < n i := by linarith
    have hc : (0 : ℝ) ≤ c i := by exact_mod_cast hc0 i
    have hinv : ((n i : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn2
    have hinv0 : 0 ≤ ((n i : ℝ))⁻¹ := inv_nonneg.mpr hnpos.le
    exact ⟨mul_nonneg (hs0 i) (mul_nonneg hinv0 hc),
      (mul_le_of_le_one_left (mul_nonneg hinv0 hc) (hs1 i)).trans
        (mul_le_mul_of_nonneg_right hinv hc)⟩
  refine ⟨Finset.sum_nonneg fun i _ => (hterm i).1, ?_⟩
  have h1 : ∑ i, s i * (((n i : ℝ))⁻¹ * (c i : ℝ)) ≤ ∑ i, (1 / 2) * (c i : ℝ) :=
    Finset.sum_le_sum fun i _ => (hterm i).2
  have h2 : ∑ i, (1 / 2) * (c i : ℝ) = (1 / 2) * ((∑ i, c i : ℤ) : ℝ) := by
    rw [← Finset.mul_sum]; push_cast; rfl
  have h3 : ((∑ i, c i : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hc1
  linarith

/-- If the pull-backs `H'_i` of Cartier divisors `H_i` along a log resolution of a triple have a
reduced sum together with `Σ`, then the coefficients of the `H_i` along any prime divisor add up
to at most `1`: the strict transform of the prime divisor sees the same coefficients. -/
private theorem sum_coeff_le_one {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X] (T : LogResolutionTriple sX)
    [IsLocallyNoetherian T.Y] [IsNormal T.Y] {ι : Type*} [Fintype ι] {H : ι → Divisor X}
    (hHc : ∀ i, (H i).IsCartier) {H' : ι → Divisor T.Y}
    (hpb : ∀ i, ∃ hB, (H i).IsPullback T.f hB (H' i))
    (hsnc : IsSNCDivisor (T.f ≫ sX) ((∑ i, H' i) + T.sigma)) (P : MMP.Mori.PrimeDivisor X) :
    ∑ i, (H i).coeff P ≤ 1 := by
  have hXv : IsNormalVariety k sX := T.isLogResolution.1.isNormalVariety
  have hYv : IsNormalVariety k (T.f ≫ sX) := ⟨T.isLogResolution.2.1, inferInstance⟩
  haveI : IsProper T.f := T.isLogResolution.2.2.2.1
  obtain ⟨hf, -⟩ := T.isLogResolution.2.2.2.2
  obtain ⟨E, heq, hiso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hXv hYv hf P
  haveI := hiso
  have hcoeff : ∀ i, (H' i).coeff E = (H i).coeff P := fun i =>
    MMP.Positivity.coeff_eq_of_isPullback E P heq (hHc i) (hpb i).choose_spec
  have hred := hsnc.1 E
  have hσ := T.isSNCDivisor_sigma.1 E
  rw [DivisorWithCoeffs.coeff_add] at hred
  have hsum : ((∑ i, H' i)).coeff E = ∑ i, (H i).coeff P := by
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply] at hcoeff ⊢
    exact Finset.sum_congr rfl fun i _ => hcoeff i
  rw [hsum] at hred
  omega

/-- If `A_1, …, A_l` is a general family of ample `ℚ`-divisors with respect to triples including
`(f_j, Σ_j, G_j)`, the support of `Θ` is contained in that of `G_j` and `0 ≤ s_i ≤ 1`, then
`⌊Θ + ∑ s_i A_i⌋ = ⌊Θ⌋`. -/
@[mmp "lem_bcv_general_ample_floor"]
public theorem IsGeneralAmpleFamily.roundDown_add_sum_smul {k : Type u} [Field k]
    {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {π : X ⟶ U} {J : Type*} {T : J → LogResolutionTriple sX} {ι : Type*}
    [Fintype ι] {A : ι → QDivisor X} (hA : IsGeneralAmpleFamily sX π T A) (j : J)
    {Θ : RDivisor X} (hG : ∀ P, Θ.coeff P ≠ 0 → (T j).G.coeff P ≠ 0) {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) :
    DivisorWithCoeffs.roundDown (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) =
      DivisorWithCoeffs.roundDown Θ := by
  obtain ⟨n, H, hn, hHeff, hHample, hAeq, hj⟩ := hA
  obtain ⟨hHG, H', hpb, -, hsnc⟩ := hj j
  haveI : IsLocallyNoetherian (T j).Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
      (T j).isLogResolution.2.2.1).1
  haveI : IsNormal (T j).Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
      (T j).isLogResolution.2.2.1).2
  have hHc : ∀ i, (H i).IsCartier := fun i => (hHample i).choose
  have hcoeff : ∀ P : MMP.Mori.PrimeDivisor X,
      (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)).coeff P =
        Θ.coeff P + ∑ i, s i * (((n i : ℝ))⁻¹ * (((H i).coeff P : ℤ) : ℝ)) := by
    intro P
    rw [DivisorWithCoeffs.coeff_add]
    congr 1
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (QDivisor.toRDivisor (A i)) P = (((A i).coeff P : ℚ) : ℝ) :=
      QDivisor.coeff_toRDivisor _ _
    rw [h1, hAeq i, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor]
    simp [DivisorWithCoeffs.coeff_apply]
  refine Finsupp.ext fun P => ?_
  have hL : (DivisorWithCoeffs.roundDown (Θ + ∑ i, s i • QDivisor.toRDivisor (A i))) P =
      ⌊(Θ + ∑ i, s i • QDivisor.toRDivisor (A i)).coeff P⌋ :=
    DivisorWithCoeffs.coeff_roundDown _ _
  have hR : (DivisorWithCoeffs.roundDown Θ) P = ⌊Θ.coeff P⌋ :=
    DivisorWithCoeffs.coeff_roundDown _ _
  rw [hL, hR, hcoeff P]
  by_cases hΘ : Θ.coeff P = 0
  · rw [hΘ, zero_add]
    have hc0 : ∀ i, 0 ≤ (H i).coeff P := fun i => hHeff i P
    have hsum := sum_coeff_le_one (T j) hHc hpb hsnc P
    obtain ⟨h0, h1⟩ := sum_mul_inv_mem_Ico hn hc0 hsum hs0 hs1
    rw [Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩, Int.floor_zero]
  · have hz : ∀ i, (H i).coeff P = 0 := fun i => by
      by_contra h
      exact hG P hΘ (hHG i P h)
    simp [hz]

end MMP.BCHM

end
