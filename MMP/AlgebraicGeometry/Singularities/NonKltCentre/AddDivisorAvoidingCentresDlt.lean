module
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLc
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SegmentNonKltCentres
public import MMP.AlgebraicGeometry.Singularities.Dlt.GenericLogSmoothCriterion

/-!
# Adding a divisor avoiding the non-klt centres keeps dlt

Let `X` be a normal variety, `𝒦` a compact family of boundaries `Θ` in a finite-dimensional real
affine space of `ℝ`-divisors on `X` with every `(X, Θ)` log canonical, and `H` an effective
`ℝ`-Cartier divisor whose support contains no non-klt centre of any `(X, Θ)`, `Θ ∈ 𝒦`. Then there
is `η₀ > 0` such that `(X, Θ + η H)` is divisorially log terminal for every `0 ≤ η ≤ η₀` and every
`Θ ∈ 𝒦` with `(X, Θ)` divisorially log terminal.

## Main results

* `exists_pos_forall_isDivisoriallyLogTerminal_add_smul_of_isCompact`: the uniform bound `η₀`.

## Implementation notes

The space of `ℝ`-divisors `RDivisor X` carries no topology, so the compact family is given as the
image `f '' C` of a compact set `C` in a finite-dimensional real normed space `E` under an affine
map `f : E →ᵃ[ℝ] RDivisor X`. [BCHM] requires `K_X + Θ` to be `ℝ`-Cartier on a whole
finite-dimensional affine subspace containing the family; no such hypothesis is made here, since
log canonicity of each `(X, f x)`, `x ∈ C`, already makes `K_X + f x` `ℝ`-Cartier, and
`ℝ`-Cartier divisors are closed under affine combinations, so the affine span of `f '' C` serves.
The canonical divisor `K` of dimension `n` is fixed for the whole family. The divisor `H` is an
effective `ℝ`-Cartier divisor, where [BCHM] takes an effective Cartier divisor, and `X` is not
assumed quasi-projective. The base field is any field of characteristic zero, whereas [BCHM] works
over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Restriction

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

private theorem isSmoothScheme_restrictOpen_iff (V : X.Opens) :
    IsSmoothScheme (V.ι ≫ sX) ↔ V ≤ Mori.smoothLocus sX := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  unfold IsSmoothScheme
  rw [smoothLocus_eq_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq,
    ← smoothLocus_eq_smoothLocus]
  constructor
  · intro h x hx
    have : (⟨x, hx⟩ : V) ∈ V.ι ⁻¹ᵁ Mori.smoothLocus sX := h ▸ trivial
    exact this
  · intro h
    exact eq_top_iff.2 fun x _ => h x.2

/-- The restriction of a log pair to a nonempty open subscheme is a log pair. -/
private theorem isLogPair_restrictOpen {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (U : X.Opens)
    [Nonempty U] : IsLogPair (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  have hX := hΔ.isNormalVariety
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  obtain ⟨n, K, hK, m, r, L, hLc, hsum⟩ := hΔ.exists_isCanonicalDivisor
  refine ⟨hX.restrictOpen U, fun P => ?_, n, K.restrictOpen U, hK.restrictOpen hX U, m, r,
    fun j => (L j).restrictOpen U,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc j) U, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hΔ.isEffective _
  · ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    have h1 : ∀ Q : MMP.Mori.PrimeDivisor X,
        (∑ j, r j • (L j).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * ((L j).coeff Q : ℝ) := fun Q => coeff_sum_smul_toRDivisor r L Q
    have h2 : ∀ Q : MMP.Mori.PrimeDivisor U.toScheme,
        (∑ j, r j • ((L j).restrictOpen U).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * (((L j).restrictOpen U).coeff Q : ℝ) := fun Q =>
      coeff_sum_smul_toRDivisor r (fun j => (L j).restrictOpen U) Q
    rw [h1] at key
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen] at key ⊢
    exact key

/-- On an open set missing `Supp H`, the restriction of `H` is zero. -/
private theorem restrictOpen_eq_zero_of_forall_notMem_supp {H : RDivisor X} (U : X.Opens)
    (hH : ∀ x ∈ U, x ∉ H.supp) : DivisorWithCoeffs.restrictOpen U H = 0 := by
  refine DivisorWithCoeffs.ext' fun W => ?_
  rw [DivisorWithCoeffs.coeff_zero, DivisorWithCoeffs.coeff_restrictOpen]
  by_contra hne
  have hmem := DivisorWithCoeffs.support_subset_supp hne
    (MMP.Flips.primeDivisor_genericPoint_mem_support
      (OpenWeilRestriction.primeDivisorMap U.ι W))
  refine hH _ W.genericPoint.2 ?_
  have e := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι W
  exact (congrArg (· ∈ (H.supp : Set X)) e).mp hmem

/-- Log smoothness of `(U, Δ|_U)` passes to a nonempty open `U' ⊆ U`, and it is unchanged when a
divisor with support missing `U'` is added to `Δ`. -/
private theorem isLogSmooth_restrictOpen_add_smul {Δ H : RDivisor X} {η : ℝ}
    (hΔ' : IsLogPair sX (Δ + η • H)) (U U' : X.Opens) [Nonempty U'] (hUU' : U' ≤ U)
    (hU : IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ))
    (hH : ∀ x ∈ U', x ∉ H.supp) :
    IsLogSmooth (U'.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U' (Δ + η • H)) := by
  classical
  have hH0 := restrictOpen_eq_zero_of_forall_notMem_supp U' hH
  have heq : DivisorWithCoeffs.restrictOpen U' (Δ + η • H) =
      DivisorWithCoeffs.restrictOpen U' Δ := by
    refine DivisorWithCoeffs.ext' fun W => ?_
    have h0 := congrArg (fun D => DivisorWithCoeffs.coeff D W) hH0
    simp only [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_zero] at h0 ⊢
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at h0 ⊢
    rw [h0, mul_zero, add_zero]
  refine ⟨isLogPair_restrictOpen hΔ' U', ?_, ?_⟩
  · rw [isSmoothScheme_restrictOpen_iff]
    exact hUU'.trans ((isSmoothScheme_restrictOpen_iff U).mp hU.isSmoothScheme)
  · rw [heq, MMP.Intersection.reducedDivisor_restrictOpen]
    refine isSNCDivisor_restrictOpen_of_forall_mem
      (S := MMP.Intersection.reducedDivisor Δ) ?_ {U} U'
      (fun x hx => ⟨U, rfl, hUU' hx⟩) fun V hV => ?_
    · intro P
      unfold MMP.Intersection.reducedDivisor
      rw [MMP.Intersection.coeff_reducedDivisorOf]
      by_cases h : P ∈ Δ.support <;> simp [h]
    · rw [Set.mem_singleton_iff] at hV
      subst hV
      have := hU.isSNCDivisor
      rwa [MMP.Intersection.reducedDivisor_restrictOpen] at this

end Restriction

/-- **Adding a divisor avoiding the non-klt centres keeps dlt** (BCHM §3.1). Let `X` be a normal
variety over a field of characteristic zero with canonical divisor `K` of dimension `n`, `f` an
affine map from a finite-dimensional real normed space into the `ℝ`-divisors of `X` and `C` a
compact set with `(X, f x)` log canonical for every `x ∈ C`, and let `H` be an effective
`ℝ`-Cartier divisor whose support contains no non-klt centre of any `(X, f x)`, `x ∈ C`. Then
there is `η₀ > 0` such that `(X, f x + η H)` is divisorially log terminal for every `x ∈ C` with
`(X, f x)` divisorially log terminal and every `0 ≤ η ≤ η₀`. -/
@[mmp "lem_bcv_add_divisor_avoiding_centres_dlt"]
public theorem exists_pos_forall_isDivisoriallyLogTerminal_add_smul_of_isCompact
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ᵃ[ℝ] RDivisor X) {C : Set E} (hC : IsCompact C)
    (hlc : ∀ x ∈ C, IsLogCanonical sX n K (f x))
    {H : RDivisor X} (hH : H.IsEffective) (hHC : IsCartierCombination H)
    (hW : ∀ x ∈ C, ∀ W : Set X, IsNonKltCentre sX (f x) W → ¬ W ⊆ (H.supp : Set X)) :
    ∃ η₀ > 0, ∀ x ∈ C, IsDivisoriallyLogTerminal sX (f x) →
      ∀ η ∈ Set.Icc (0 : ℝ) η₀, IsDivisoriallyLogTerminal sX (f x + η • H) := by
  classical
  obtain ⟨η₁, hη₁, hη₁lc⟩ :=
    exists_pos_forall_isLogCanonical_add_smul_of_isCompact f hC hlc hH hHC hW
  refine ⟨η₁ / 2, by positivity, fun x hx hdlt η hη => ?_⟩
  have hηle : η ≤ η₁ := by linarith [hη.2]
  have hlc' := hη₁lc x hx η ⟨hη.1, hηle⟩
  have hpair : IsLogPair sX (f x + η • H) :=
    ⟨hlc'.1.isNormalVariety, fun E => (hlc'.1.isBoundary E).1, n, K, hlc'.2.1, hlc'.2.2.1⟩
  have hlcx := hlc x hx
  have hpair0 : IsLogPair sX (f x) :=
    ⟨hlcx.1.isNormalVariety, fun E => (hlcx.1.isBoundary E).1, n, K, hlcx.2.1, hlcx.2.2.1⟩
  rw [isDivisoriallyLogTerminal_iff_forall_isNonKltCentre hpair hlc'.1.isBoundary]
  intro W hWc ξ hξ
  have hW0 : IsNonKltCentre sX (f x) W := by
    rcases hη.1.eq_or_lt with h0 | hpos
    · rwa [← h0, zero_smul, add_zero] at hWc
    · have hlc₁ := hη₁lc x hx η₁ ⟨hη₁.le, le_rfl⟩
      refine IsNonKltCentre.of_smul_add_smul (Θ₁ := f x + η₁ • H) (Θ₂ := f x) hlc₁ hlcx
        (t := 1 - η / η₁) ?_ ?_ ?_
      · have : η / η₁ < 1 := by
          rw [div_lt_one hη₁]
          linarith [hη.2]
        linarith
      · have : 0 ≤ η / η₁ := div_nonneg hη.1 hη₁.le
        linarith
      · have e : (1 - (1 - η / η₁)) • (f x + η₁ • H) + (1 - η / η₁) • f x = f x + η • H := by
          calc (1 - (1 - η / η₁)) • (f x + η₁ • H) + (1 - η / η₁) • f x
              = f x + (η / η₁ * η₁) • H := by module
            _ = f x + η • H := by rw [div_mul_cancel₀ η hη₁.ne']
        rwa [e]
  obtain ⟨U, hξU, hU⟩ :=
    ((isDivisoriallyLogTerminal_iff_forall_isNonKltCentre hpair0 hlcx.1.isBoundary).mp hdlt)
      W hW0 ξ hξ
  have hξH : ξ ∉ (H.supp : Set X) := fun h =>
    hW x hx W hW0 (by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.2 h) H.supp.isClosed)
  let U' : X.Opens := U ⊓ H.supp.compl
  haveI : Nonempty U' := ⟨⟨ξ, hξU, hξH⟩⟩
  exact ⟨U', ⟨hξU, hξH⟩,
    isLogSmooth_restrictOpen_add_smul hpair U U' inf_le_left hU (fun y hy => hy.2)⟩

end MMP.BCHM
