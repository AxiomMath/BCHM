module
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.ProperModel

/-!
# Coefficients of a terminal snc pair on intersecting components

Let `T` be a smooth variety over a field `k` and `Ψ = ∑ⱼ bⱼ Pⱼ ≥ 0` a divisor with distinct
prime divisors `Pⱼ` such that `∑ⱼ Pⱼ` is an snc divisor and `(T, Ψ)` is terminal. Then
`bᵢ + bⱼ < 1` whenever `i ≠ j` and `Pᵢ ∩ Pⱼ ≠ ∅`.

Indeed, an irreducible component `W` of `Pᵢ ∩ Pⱼ` has codimension `2`, lies in no other `Pₗ`,
and the local equations of `Pᵢ` and `Pⱼ` at its generic point are part of a regular system of
parameters, so the multiplicity of `Ψ` along `W` is `bᵢ + bⱼ`. The exceptional divisor `E_W` of
the blow-up of `T` along `W` is exceptional over `T` with discrepancy
`a(E_W, T, Ψ) = 2 - 1 - (bᵢ + bⱼ)`, and terminality, `a(E_W, T, Ψ) > 0`, gives `bᵢ + bⱼ < 1`.

## Main results

* `BCHM.IsTerminalPair.coeff_add_coeff_lt_one`: on a smooth variety, if the components of a
  terminal boundary `Ψ` form an snc divisor, then the coefficients of two distinct intersecting
  components sum to less than `1`.

## Implementation notes

[BCHM] takes `Ψ` a `ℚ`-divisor; the statement is made for an `ℝ`-divisor, which contains the
`ℚ`-case through `Mori.QDivisor.toRDivisor`. The divisor `∑ⱼ Pⱼ` is the reduced divisor
`Intersection.reducedDivisor Ψ` on the prime divisors with nonzero coefficient, so the `Pⱼ` are
the prime divisors `P` with `Ψ.coeff P ≠ 0`. Effectivity `Ψ ≥ 0` is part of `BCHM.IsTerminalPair`
(through `BCHM.IsLogPair`) and is not repeated. Smoothness of `T` is `Mori.IsSmoothScheme sT` for
the structure morphism `sT : T ⟶ Spec k`. The field `k` is algebraically closed of characteristic
zero; [BCHM] works over `ℂ`.

The exceptional divisor `E_W` is the one of
`Mori.exists_isExceptional_isDiscrepancy_eq_one_sub_sub`, whose discrepancy with respect to a
`ℚ`-divisor `Δ` supported on the `Pⱼ` is `1 - Δ.coeff Pᵢ - Δ.coeff Pⱼ`. For the `ℝ`-divisor `Ψ`
its discrepancy is computed from the `ℝ`-linear multiplicity along `E_W` on `ℝ`-Cartier
divisors: `a(E_W, T, Ψ)` is `a(E_W, T, 0)` minus the multiplicity of `Ψ` along `E_W`, where the
multiplicity of every prime divisor is nonnegative and that of `Pᵢ` and `Pⱼ` is `1`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

section Aux

variable {k : Type u} [Field k] {T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} [IsLocallyNoetherian T]
  [IsNormal T]

private lemma toRDivisor_single (R : Mori.PrimeDivisor T) :
    Divisor.toRDivisor (Finsupp.single R (1 : ℤ)) = (Finsupp.single R (1 : ℝ) : RDivisor T) := by
  ext S
  simp [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom, DivisorWithCoeffs.mapCoeffs]

/-- The prime divisor `R`, as an `ℝ`-divisor, is `ℝ`-Cartier on a smooth scheme. -/
private lemma isCartierCombination_single (hsm : IsSmoothScheme sT) (R : Mori.PrimeDivisor T) :
    MMP.Flips.IsCartierCombination (Finsupp.single R (1 : ℝ) : RDivisor T) :=
  ⟨1, fun _ => 1, fun _ => Finsupp.single R 1,
    fun _ => MMP.Fourfold.isCartier_of_isSmoothScheme hsm _, by
      simp only [Fin.sum_univ_one, one_smul, ← MMP.Flips.toRDivisor_eq_mapCoeffs,
        toRDivisor_single]⟩

/-- Every `ℝ`-divisor on a smooth scheme is `ℝ`-Cartier. -/
private lemma isCartierCombination_of_isSmoothScheme (hsm : IsSmoothScheme sT) (G : RDivisor T) :
    MMP.Flips.IsCartierCombination G := by
  have h : G = ∑ R ∈ G.support, G R • (Finsupp.single R (1 : ℝ) : RDivisor T) := by
    conv_lhs => rw [← Finsupp.sum_single G]
    simp [Finsupp.sum]
  change G ∈ Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T
  rw [h]
  exact Submodule.sum_mem _ fun R _ => Submodule.smul_mem _ _ (isCartierCombination_single hsm R)

end Aux

section Transfer

variable {k : Type u} [Field k] [PerfectField k] {T : Scheme.{u}} {sT : T ⟶ Spec (.of k)}
  [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] [LocallyOfFiniteType sT]

/-- A Kollár–Mori discrepancy of a divisor over the smooth variety `T` is the discrepancy of a
divisor with proper model with the same valuation. -/
private theorem isDiscrepancy_of_mori (hX : IsNormalVariety k sT) (hsm : IsSmoothScheme sT)
    {n : ℕ} {K : Divisor T} (hK : K.IsCanonicalDivisor sT n) {Δ : QDivisor T}
    {D : DivisorOver k sT} {q : ℚ} (hq : MMP.Mori.IsDiscrepancy sT n K Δ D q)
    (E₀ : MMP.Flips.ProperDivisorOver k sT) (hE₀ : E₀.valuation = D.valuation) :
    MMP.Flips.IsDiscrepancy sT n K (QDivisor.toRDivisor Δ) E₀.valuation q := by
  have hKc : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor K + QDivisor.toRDivisor Δ) :=
    isCartierCombination_of_isSmoothScheme hsm _
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX hK hKc E₀
  obtain ⟨E', hE'v, hE'⟩ := MMP.Flips.IsDiscrepancy.exists_isLogDiscrepancy_one_add ha
  have hP : MMP.Mori.IsPair sT Δ :=
    ⟨hX, n, K, hK, MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _⟩
  obtain ⟨a', ha'⟩ := MMP.Positivity.IsPair.exists_isDiscrepancy hP hK E'.toDivisorOver
  have h1 := MMP.Threefold.Bridges.isLogDiscrepancy_one_add_of_isDiscrepancy ha' E'.isProper
  have h2 := MMP.Threefold.Bridges.IsLogDiscrepancy.unique hE' h1
  have hv : E'.toDivisorOver.valuation = D.valuation := hE'v.trans hE₀
  have h3 : a' = q := MMP.Threefold.Mori.ModelIndependence.isDiscrepancy_eq_of_center_eq hv
    (MMP.Threefold.Mori.ModelIndependence.center_eq_of_valuation_eq hX hv) ha' hq
  have : a = q := by
    rw [← h3]
    linarith
  exact this ▸ ha

end Transfer

/-- **Terminal snc pairs have small coefficient sums on intersecting components.** Let `T` be a
smooth variety over an algebraically closed field of characteristic zero and `Ψ` an `ℝ`-divisor
on `T` whose components `∑ⱼ Pⱼ` form an snc divisor. If `(T, Ψ)` is terminal, then for distinct
components `P`, `Q` of `Ψ` that meet, `Ψ.coeff P + Ψ.coeff Q < 1`. -/
@[mmp "lem_bsl_terminal_pairs"]
public theorem IsTerminalPair.coeff_add_coeff_lt_one {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] [LocallyOfFiniteType sT]
    (hT : IsSmoothScheme sT) {Ψ : RDivisor T}
    (hsnc : MMP.Flips.IsSNCDivisor sT (MMP.Intersection.reducedDivisor Ψ))
    (hΨ : IsTerminalPair sT Ψ) {P Q : Mori.PrimeDivisor T} (hPQ : P ≠ Q)
    (hP : Ψ.coeff P ≠ 0) (hQ : Ψ.coeff Q ≠ 0)
    (hmeet : ((P.support : Set T) ∩ Q.support).Nonempty) :
    Ψ.coeff P + Ψ.coeff Q < 1 := by
  classical
  obtain ⟨hX, hΨ0, n, K, hK, hKΨ⟩ := hΨ.toIsLogPair
  have hn := hK.topologicalKrullDim_eq
  have hsncM : DivisorWithCoeffs.IsSNC sT (∑ E ∈ Ψ.support, Finsupp.single E (1 : ℤ)) :=
    MMP.Flips.IsSNCDivisor.isSNC hX.1 hT hsnc
  have hPS : P ∈ Ψ.support := Finsupp.mem_support_iff.mpr hP
  have hQS : Q ∈ Ψ.support := Finsupp.mem_support_iff.mpr hQ
  obtain ⟨D, hDex, hDc⟩ := MMP.Mori.exists_isExceptional_isDiscrepancy_eq_one_sub_sub hX hT hn
    hsncM hPS hQS hPQ hmeet
  obtain ⟨E₀, hE₀⟩ := MMP.Threefold.Bridges.exists_properDivisorOver_valuation_eq hX D
  have hE₀ex := MMP.Flips.ProperDivisorOver.isExceptional_of_valuation_eq hX hn hDex hE₀
  have hpair : ∀ Δ : QDivisor T, MMP.Mori.IsPair sT Δ := fun Δ =>
    ⟨hX, n, K, hK, MMP.Fourfold.isQCartier_of_isSmoothScheme hT _⟩
  have hval : ∀ Δ : QDivisor T, Δ.support ⊆ Ψ.support →
      MMP.Flips.IsDiscrepancy sT n K (QDivisor.toRDivisor Δ) E₀.valuation
        ((1 - Δ.coeff P - Δ.coeff Q : ℚ) : ℝ) := fun Δ hΔ => by
    obtain ⟨c, hc⟩ := MMP.Positivity.IsPair.exists_isDiscrepancy (hpair Δ) hK D
    have h := isDiscrepancy_of_mori hX hT hK hc E₀ hE₀
    rw [hDc K Δ hΔ c hc] at h
    exact h
  have h0 : MMP.Flips.IsDiscrepancy sT n K (0 : RDivisor T) E₀.valuation 1 := by
    have h := hval 0 (by simp)
    simpa using h
  obtain ⟨ℓ, hℓ⟩ := Helpers_lem_bcv_add_divisor_avoiding_centres.exists_linearMap_isMultiplicityAlong
    hX (Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' E₀) (E := E₀) rfl
  have hsingle : ∀ R : Mori.PrimeDivisor T, (Finsupp.single R (1 : ℝ) : RDivisor T) ∈
      Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T := fun R =>
    isCartierCombination_single hT R
  set g : Mori.PrimeDivisor T → ℝ := fun R => ℓ ⟨Finsupp.single R 1, hsingle R⟩ with hg
  have hg0 : ∀ R, 0 ≤ g R := fun R => by
    obtain ⟨m, r, L, h⟩ := hℓ ⟨Finsupp.single R 1, hsingle R⟩
    exact h.nonneg (Finsupp.single_nonneg.mpr zero_le_one)
  have hg1 : ∀ R ∈ Ψ.support, (1 - DivisorWithCoeffs.coeff (Finsupp.single R (1 : ℚ) : QDivisor T) P -
      DivisorWithCoeffs.coeff (Finsupp.single R (1 : ℚ) : QDivisor T) Q : ℚ) = 0 → g R = 1 := by
    intro R hR hR0
    have hd := hval (Finsupp.single R 1)
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hR))
    rw [hR0] at hd
    have hq : QDivisor.toRDivisor (Finsupp.single R (1 : ℚ) : QDivisor T) =
        (Finsupp.single R (1 : ℝ) : RDivisor T) := by
      ext S
      rw [QDivisor.coeff_toRDivisor]
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [hq] at hd
    obtain ⟨m, r, L, h⟩ := hℓ ⟨Finsupp.single R 1, hsingle R⟩
    have h' := h0.sub_of_isMultiplicityAlong (D' := (Finsupp.single R (1 : ℝ) : RDivisor T))
      (by simpa using h)
    have := h'.eq (by simpa using hd)
    simp only [hg]
    linarith
  have hgP : g P = 1 := hg1 P hPS (by simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
    hPQ.symm])
  have hgQ : g Q = 1 := hg1 Q hQS (by simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
    hPQ])
  have hΨC : Ψ ∈ Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T :=
    isCartierCombination_of_isSmoothScheme hT Ψ
  have hΨdisc : MMP.Flips.IsDiscrepancy sT n K Ψ E₀.valuation (1 - ℓ ⟨Ψ, hΨC⟩) := by
    obtain ⟨m, r, L, h⟩ := hℓ ⟨Ψ, hΨC⟩
    simpa using h0.sub_of_isMultiplicityAlong (D' := Ψ) (by simpa using h)
  have hlog := hΨ.one_lt_logDiscrepancy n K E₀ hE₀ex _ ⟨_, hΨdisc, rfl⟩
  have hsum : ℓ ⟨Ψ, hΨC⟩ = ∑ R ∈ Ψ.support, Ψ R * g R := by
    have : (⟨Ψ, hΨC⟩ : Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T) =
        ∑ R ∈ Ψ.support, Ψ R • (⟨Finsupp.single R 1, hsingle R⟩ :
          Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule T) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      conv_lhs => rw [← Finsupp.sum_single Ψ]
      simp [Finsupp.sum]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun R _ => by rw [map_smul, smul_eq_mul]
  have hnn : ∀ R, 0 ≤ Ψ R := fun R => hΨ0 R
  have hlow : Ψ P * g P + Ψ Q * g Q ≤ ∑ R ∈ Ψ.support, Ψ R * g R := by
    rw [← Finset.sum_pair (f := fun R => Ψ R * g R) hPQ]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun R _ _ => mul_nonneg (hnn R) (hg0 R)
    intro R hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact hPS
    · exact (Finset.mem_singleton.mp hR) ▸ hQS
  rw [hgP, hgQ, ← hsum] at hlow
  change Ψ P + Ψ Q < 1
  linarith

end MMP.BCHM
