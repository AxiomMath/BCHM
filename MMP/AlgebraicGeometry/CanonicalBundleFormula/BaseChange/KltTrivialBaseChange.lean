module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationContraction
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationGenericallyFinite
public import MMP.RingTheory.DiscreteValuationRing.SeparableBaseChangeUnramified
public import MMP.RingTheory.IntegralClosureSeparableBaseChange
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Singularities.DivisorialValuationFiniteRestriction
public import MMP.AlgebraicGeometry.Singularities.FiniteLogPullback
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.PltTerminalRestriction

/-!
# Base change of klt-trivial fibrations

Let `f : (X, B) → Y` be a klt-trivial fibration over a field `k` of characteristic zero, with the
form `Ω` and the data `(r, φ, D)`, and let `α : Y' ⟶ Y` be a proper, dominant, generically finite
morphism of `k`-varieties from a normal variety `Y'`. Then the fibration `f' : (X', B') → Y'`
induced by `α`, with `ν_X : X' ⟶ X`, the form `ν_X^* Ω` and the data `(r, ν_X^* φ, α^* D)`, is
again a klt-trivial fibration.

The fibration `f'` is a contraction and `ν_X` is proper, surjective and generically finite, and
`K_{X'} + B' + (1/r) div(ν_X^* φ) = ν_X^* f^* D = f'^* α^* D`. Every divisor `E'` over `X'`
dominating `Y'` restricts to a divisor `E` over `X` dominating `Y` with ramification index one,
because `k(X') = k(X) ⊗_{k(Y)} k(Y')` and the extension `𝒪_{ord_E} ⊗_{k(Y)} k(Y')` is unramified;
hence `a(E', X', B') = a(E, X, B) > -1`. Conversely every extension of `ord_E` to `k(X')` is a
divisor over `X'` dominating `Y'`, and comparing coefficients in a `k(Y)`-basis of `k(Y')` shows
that the `k(Y')`-module of rational functions `c` on `X'` with `ord_{E'}(c) + ⌈a(E', X', B')⌉ ≥ 0`
for every such `E'` is `k(Y')`.

## Main results

* `Flips.IsKltTrivialFibration.of_isInducedFibration`: the fibration induced from a klt-trivial
  fibration by a proper, dominant, generically finite base change is klt-trivial.

## Implementation notes

The induced fibration `Flips.IsInducedFibration` carries an `ℝ`-divisor `B'`, while a klt-trivial
fibration carries a `ℚ`-divisor; the boundaries `B` and `B'` are therefore taken to be
`ℚ`-divisors, regarded as `ℝ`-divisors in the induced fibration. The structure morphism of `X'` is
`ν_X ≫ s_X` and its canonical form is `ν_X^* Ω`, as in `Flips.IsInducedFibration`; that `α` is a
morphism of `k`-varieties is the equation `α ≫ s_Y = s_{Y'}`. The dominance of `f'` (which holds,
`f'` being a contraction) is an instance argument, as the function field extension `f'^*` needs it.
*Generically finite* is the finiteness of `k(Y')` over `k(Y)` through `α^*`. [Ambro2004] works over
`ℂ`; here `k` is any field of characteristic zero.

The proof does not need the ramification index to be one: the log discrepancy of a divisor over
`X'` is a positive multiple of that of its restriction to `X`, so the bound `a(E', X', B') > -1`
follows from the bound `a(E, X, B) > -1`, and the valuations of `X'` that extend `ord_E` are the
localizations of `𝒪_{ord_E} ⊗_{k(Y)} k(Y')`, whose uniformizer is that of `ord_E`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

namespace MMP.Flips.InducedKlt

open WithZero TensorProduct

section Valuation

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

private theorem exists_exp_eq {x : K} (hx : x ≠ 0) : ∃ n : ℤ, v x = exp n := by
  have h : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨Multiplicative.toAdd a, by rw [← ha]; rfl⟩

private theorem isUnit_integer_iff (x : v.integer) : IsUnit x ↔ v (x : K) = 1 :=
  (Valuation.integer.integers v).isUnit_iff_valuation_eq_one

private theorem ne_zero_of_eq_exp_neg_one {g : K} (hg : v g = exp (-1 : ℤ)) : g ≠ 0 := by
  intro h; rw [h, map_zero] at hg; exact (exp_ne_zero hg.symm)

private theorem mem_integer_of_eq_exp_neg_one {g : K} (hg : v g = exp (-1 : ℤ)) :
    g ∈ v.integer := by
  rw [Valuation.mem_integer_iff, hg]; simp [exp_le_exp]

private theorem irreducible_integer_gen {g : K} (hg : v g = exp (-1 : ℤ)) :
    Irreducible (⟨g, mem_integer_of_eq_exp_neg_one v hg⟩ : v.integer) := by
  have hg0 : g ≠ 0 := ne_zero_of_eq_exp_neg_one v hg
  · rw [irreducible_iff]
    refine ⟨?_, fun a b hab => ?_⟩
    · rw [isUnit_integer_iff]
      simp only [hg]
      intro h
      have := exp_injective (h.trans exp_zero.symm)
      omega
    · have h1 : (a : K) * b = g := congrArg Subtype.val hab.symm
      have ha0 : (a : K) ≠ 0 := by rintro h; rw [h, zero_mul] at h1; exact hg0 h1.symm
      have hb0 : (b : K) ≠ 0 := by rintro h; rw [h, mul_zero] at h1; exact hg0 h1.symm
      obtain ⟨i, hi⟩ := exists_exp_eq v ha0
      obtain ⟨j, hj⟩ := exists_exp_eq v hb0
      have hai : v (a : K) ≤ 1 := a.2
      have hbi : v (b : K) ≤ 1 := b.2
      have hsum : i + j = -1 := by
        have := congrArg v h1
        rw [map_mul, hi, hj, hg, ← exp_add] at this
        exact exp_injective this
      rw [hi, ← exp_zero, exp_le_exp] at hai
      rw [hj, ← exp_zero, exp_le_exp] at hbi
      by_cases hi0 : i = 0
      · left; rw [isUnit_integer_iff, hi, hi0, exp_zero]
      · right; rw [isUnit_integer_iff, hj]
        have : j = 0 := by omega
        rw [this, exp_zero]

private theorem isDVR_integer {g : K} (hg : v g = exp (-1 : ℤ)) :
    IsDiscreteValuationRing v.integer := by
  have hg0 : g ≠ 0 := ne_zero_of_eq_exp_neg_one v hg
  have hgi : g ∈ v.integer := mem_integer_of_eq_exp_neg_one v hg
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨g, hgi⟩, irreducible_integer_gen v hg, ?_⟩
  · intro x hx
    have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨m, hm⟩ := exists_exp_eq v hx0
    have hxi : v (x : K) ≤ 1 := x.2
    rw [hm, ← exp_zero, exp_le_exp] at hxi
    refine ⟨(-m).toNat, ?_⟩
    have hgn : v (g ^ (-m).toNat) = exp (-((-m).toNat : ℤ)) := by
      rw [map_pow, hg, ← exp_nsmul]
      congr 1
      simp
    have hgn0 : g ^ (-m).toNat ≠ 0 := pow_ne_zero _ hg0
    have hu : v ((x : K) / g ^ (-m).toNat) = 1 := by
      rw [map_div₀, hm, hgn, ← exp_sub]
      have : m - -((-m).toNat : ℤ) = 0 := by omega
      rw [this, exp_zero]
    have hui : (x : K) / g ^ (-m).toNat ∈ v.integer := by
      rw [Valuation.mem_integer_iff, hu]
    refine ⟨(isUnit_integer_iff v ⟨_, hui⟩).mpr hu |>.unit, ?_⟩
    apply Subtype.ext
    show g ^ (-m).toNat * ((x : K) / g ^ (-m).toNat) = x
    field_simp

/-- A valuation that is `≤ 1` wherever `v` is, and which agrees with `v` at an element of value
`exp (-1)`, is equal to `v`. -/
private theorem eq_of_le_one_of_eq {v' : Valuation K ℤᵐ⁰} {g : K} (hg : v g = exp (-1 : ℤ))
    (hg' : v' g = exp (-1 : ℤ)) (h : ∀ x, v x ≤ 1 → v' x ≤ 1) : v' = v := by
  have hg0 : g ≠ 0 := ne_zero_of_eq_exp_neg_one v hg
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n, hn⟩ := exists_exp_eq v hx
  have hgn : v (g ^ n) = exp (-n) := by
    rw [map_zpow₀, hg, ← exp_zsmul]
    congr 1
    simp
  have hgn' : v' (g ^ n) = exp (-n) := by
    rw [map_zpow₀, hg', ← exp_zsmul]
    congr 1
    simp
  have hgn0 : g ^ n ≠ 0 := zpow_ne_zero _ hg0
  have h1 : v (x * g ^ n) = 1 := by rw [map_mul, hn, hgn, ← exp_add]; simp
  have h2 : v (x * g ^ n)⁻¹ ≤ 1 := by rw [map_inv₀, h1]; simp
  have h1' := h _ h1.le
  have h2' := h _ h2
  rw [map_inv₀] at h2'
  have h3 : v' (x * g ^ n) = 1 := by
    refine le_antisymm h1' ?_
    have hne : v' (x * g ^ n) ≠ 0 := (Valuation.ne_zero_iff v').mpr (mul_ne_zero hx hgn0)
    rwa [inv_le_one₀ (zero_lt_iff.mpr hne)] at h2'
  rw [map_mul, hgn'] at h3
  rw [hn]
  calc v' x = v' x * exp (-n) * exp n := by rw [mul_assoc, ← exp_add]; simp
    _ = exp n := by rw [h3, one_mul]

/-- If `v` takes the value `exp (-1)` somewhere and `v = v₁ ^ e` pointwise, then `e = 1`. -/
private theorem eq_one_of_forall_eq_pow {v₁ : Valuation K ℤᵐ⁰} {g : K}
    (hg : v g = exp (-1 : ℤ)) {e : ℕ} (hvE : ∀ x, v x = v₁ x ^ e) : e = 1 := by
  obtain ⟨j, hj⟩ := exists_exp_eq v₁ (ne_zero_of_eq_exp_neg_one v hg)
  have h2 := hvE g
  rw [hg, hj, ← WithZero.exp_nsmul] at h2
  have h3 := WithZero.exp_injective h2
  simp only [nsmul_eq_mul] at h3
  have h4 : (e : ℤ) * (-j) = 1 := by linarith
  have := Int.eq_one_of_mul_eq_one_right (by positivity) h4
  exact_mod_cast this

end Valuation

section DVRVal

open IsDedekindDomain HeightOneSpectrum

private theorem exists_exp_of_ne_zero {x : ℤᵐ⁰} (hx : x ≠ 0) : ∃ n : ℤ, x = exp n := by
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨Multiplicative.toAdd a, by rw [← ha]; rfl⟩

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem intValuation_unit_mul_pow {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ) (i : ℕ) :
    (IsDiscreteValuationRing.maximalIdeal R).intValuation ((u : R) * ϖ ^ i) =
      exp (-(i : ℤ)) := by
  set v := IsDiscreteValuationRing.maximalIdeal R with hv
  have hmax : v.asIdeal = Ideal.span {ϖ} :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)
  have hne : (u : R) * ϖ ^ i ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero _ hϖ.ne_zero)
  have h1 : v.intValuation ((u : R) * ϖ ^ i) ≤ exp (-(i : ℤ)) := by
    rw [intValuation_le_pow_iff_mem, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left (dvd_refl _) _
  have h2 : ¬ v.intValuation ((u : R) * ϖ ^ i) ≤ exp (-((i + 1 : ℕ) : ℤ)) := by
    rw [intValuation_le_pow_iff_mem, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      pow_succ]
    intro h
    have : ϖ ^ i * ϖ ∣ ϖ ^ i * (u : R) := by rwa [mul_comm (u : R)] at h
    have h3 := (mul_dvd_mul_iff_left (pow_ne_zero i hϖ.ne_zero)).mp this
    exact hϖ.not_isUnit (isUnit_of_dvd_unit h3 u.isUnit)
  have hne' : v.intValuation ((u : R) * ϖ ^ i) ≠ 0 := intValuation_ne_zero v _ hne
  obtain ⟨c, hc⟩ := exists_exp_of_ne_zero hne'
  rw [hc, exp_le_exp] at h1 h2
  rw [hc]
  congr 1
  push_cast at h2
  omega

private theorem dvr_valuation_le_one_iff {T : Type*} [Field T] [Algebra R T]
    [IsFractionRing R T] (x : T) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation T x ≤ 1 ↔
      ∃ r : R, algebraMap R T r = x := by
  set v := IsDiscreteValuationRing.maximalIdeal R with hv
  constructor
  · intro hx
    by_cases h0 : x = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have ha0 : a ≠ 0 := by rintro rfl; simp at h0
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨i, u1, h1⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    obtain ⟨j, u2, h2⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
    rw [map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, h1, h2,
      intValuation_unit_mul_pow hϖ, intValuation_unit_mul_pow hϖ, ← exp_sub,
      ← exp_zero, exp_le_exp] at hx
    have hji : j ≤ i := by omega
    refine ⟨((u1 * u2⁻¹ : Rˣ) : R) * ϖ ^ (i - j), ?_⟩
    have hs' : algebraMap R T s ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R T)]; exact hs0
    rw [eq_div_iff hs', ← map_mul]
    congr 1
    have e1 : ((u2⁻¹ : Rˣ) : R) * (u2 : R) = 1 := by rw [← Units.val_mul]; simp
    have e2 : ϖ ^ i = ϖ ^ (i - j) * ϖ ^ j := by rw [← pow_add]; congr 1; omega
    rw [h2, h1, e2, Units.val_mul]
    linear_combination ((u1 : R) * ϖ ^ (i - j) * ϖ ^ j) * e1
  · rintro ⟨r, rfl⟩
    exact valuation_le_one v r

/-- A discrete valuation ring `R ⊆ T` such that every element of `T` is a fraction of elements of
`R` is the valuation ring of a normalized valuation of `T`. -/
private theorem exists_valuation_of_dvr {T : Type*} [Field T] (ρ : R →+* T)
    (hinj : Function.Injective ρ)
    (hfrac : ∀ x : T, ∃ a s : R, s ≠ 0 ∧ x * ρ s = ρ a) :
    ∃ w : Valuation T ℤᵐ⁰, (∀ x, w x ≤ 1 ↔ x ∈ ρ.range) ∧
      ∀ t : R, Irreducible t → w (ρ t) = exp (-1 : ℤ) := by
  letI : Algebra R T := ρ.toAlgebra
  haveI : IsFractionRing R T :=
    { map_units := fun y => by
        refine (isUnit_iff_ne_zero.mpr ?_)
        change ρ y ≠ 0
        rw [Ne, map_eq_zero_iff _ hinj]
        exact nonZeroDivisors.ne_zero y.2
      surj := fun x => by
        obtain ⟨a, s, hs, h⟩ := hfrac x
        exact ⟨⟨a, ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩⟩, h⟩
      exists_of_eq := fun {x y} h => ⟨1, by simpa using hinj h⟩ }
  refine ⟨(IsDiscreteValuationRing.maximalIdeal R).valuation T, fun x => ?_, fun t ht => ?_⟩
  · rw [dvr_valuation_le_one_iff]
    simp only [RingHom.mem_range]
    rfl
  · have := intValuation_unit_mul_pow ht 1 1
    simp only [Units.val_one, one_mul, pow_one, Nat.cast_one] at this
    rw [show ρ t = algebraMap R T t from rfl, valuation_of_algebraMap, this]

end DVRVal

section Setup

variable {F K M T : Type u} [Field F] [Field K] [Field M] [Field T]
  [Algebra F K] [Algebra F M] [Algebra K T] [Algebra M T]
  (e : K ⊗[F] M ≃+* T)
  (v : Valuation K ℤᵐ⁰) (hF : ∀ a : F, a ≠ 0 → v (algebraMap F K a) = 1)

/-- The valuation ring of `v`, as an `F`-subalgebra of `K`. -/
private def intAlg : Subalgebra F K :=
  { v.integer with
    algebraMap_mem' := fun a => by
      by_cases ha : a = 0
      · subst ha; simp only [map_zero]; exact v.integer.zero_mem
      · show algebraMap F K a ∈ v.integer
        rw [Valuation.mem_integer_iff, hF a ha] }

private theorem mem_intAlg_iff (x : K) : x ∈ intAlg v hF ↔ v x ≤ 1 :=
  Valuation.mem_integer_iff v x

variable {v hF}

private theorem isDVR_intAlg {g : K} (hg : v g = exp (-1 : ℤ)) :
    IsDiscreteValuationRing (intAlg v hF) := isDVR_integer v hg

private theorem isFractionRing_intAlg : IsFractionRing (intAlg v hF) K :=
  (Valuation.integer.integers v).isFractionRing

private theorem integrallyClosedIn_intAlg {g : K} (hg : v g = exp (-1 : ℤ)) :
    IsIntegrallyClosedIn (intAlg v hF) K := by
  haveI := isDVR_intAlg (hF := hF) hg
  haveI := isFractionRing_intAlg (v := v) (hF := hF)
  infer_instance

private theorem essFiniteType_intAlg {k : Type*} [Field k] [Algebra k F] [Algebra k K]
    [IsScalarTower k F K]
    (hS : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
      (φ : S →ₐ[k] K), ∀ x, v x ≤ 1 ↔ x ∈ φ.range) :
    Algebra.EssFiniteType k (intAlg v hF) := by
  obtain ⟨S, _, _, _, φ, hφ⟩ := hS
  let φ' : S →ₐ[k] ((intAlg v hF).restrictScalars k) :=
    φ.codRestrict ((intAlg v hF).restrictScalars k) (fun s => by
      show φ s ∈ intAlg v hF
      rw [mem_intAlg_iff, hφ]; exact ⟨s, rfl⟩)
  have hsurj : Function.Surjective φ' := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ := (hφ x).mp ((mem_intAlg_iff v hF x).mp hx)
    exact ⟨s, Subtype.ext hs⟩
  haveI := Algebra.EssFiniteType.of_surjective φ' hsurj
  exact this

variable [FiniteDimensional F M] [Algebra.IsSeparable F M]

private theorem injective_mapIntAlg {g : K} (hg : v g = exp (-1 : ℤ)) :
    Function.Injective
      (Algebra.TensorProduct.map (Algebra.ofId (intAlg v hF) K) (AlgHom.id F M)) := by
  haveI := integrallyClosedIn_intAlg (hF := hF) hg
  exact (injective_and_range_tensorProductMap_eq_integralClosure (intAlg v hF)).1

variable (v hF) in
/-- The map `𝒪_v ⊗_F M → K ⊗_F M ≃ T`. -/
private def piB : (intAlg v hF ⊗[F] M) →+* T :=
  e.toRingHom.comp
    (Algebra.TensorProduct.map (Algebra.ofId (intAlg v hF) K) (AlgHom.id F M)).toRingHom

private theorem piB_tmul
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    (o : intAlg v hF) (c : M) :
    piB e v hF (o ⊗ₜ[F] c) = algebraMap K T (o : K) * algebraMap M T c := by
  simp only [piB, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
  exact he _ _

private theorem piB_injective {g : K} (hg : v g = exp (-1 : ℤ)) :
    Function.Injective (piB e v hF) :=
  e.injective.comp (injective_mapIntAlg (hF := hF) hg)

private theorem pow_gen_mem {g : K} (hg : v g = exp (-1 : ℤ)) (n : ℕ) :
    g ^ n ∈ intAlg v hF := by
  rw [mem_intAlg_iff, map_pow, hg, ← exp_nsmul, ← exp_zero, exp_le_exp]
  simp

private theorem exists_pow_mul_mem {g : K} (hg : v g = exp (-1 : ℤ)) (a : K) :
    ∃ n : ℕ, g ^ n * a ∈ intAlg v hF := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨m, hm⟩ := exists_exp_eq v ha
  refine ⟨m.toNat, ?_⟩
  rw [mem_intAlg_iff, map_mul, map_pow, hg, hm, ← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
  simp

private theorem exists_denom
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    {g : K} (hg : v g = exp (-1 : ℤ)) (x : T) :
    ∃ (n : ℕ) (b : intAlg v hF ⊗[F] M), algebraMap K T (g ^ n) * x = piB e v hF b := by
  obtain ⟨z, rfl⟩ := e.surjective x
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a c =>
    obtain ⟨n, hn⟩ := exists_pow_mul_mem (hF := hF) hg a
    refine ⟨n, ⟨g ^ n * a, hn⟩ ⊗ₜ[F] c, ?_⟩
    rw [piB_tmul e he, he]
    simp only [map_mul]
    ring
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨n₁, b₁, hb₁⟩ := h₁
    obtain ⟨n₂, b₂, hb₂⟩ := h₂
    refine ⟨n₁ + n₂, (⟨g ^ n₂, pow_gen_mem hg n₂⟩ ⊗ₜ[F] (1 : M)) * b₁ +
      (⟨g ^ n₁, pow_gen_mem hg n₁⟩ ⊗ₜ[F] (1 : M)) * b₂, ?_⟩
    rw [map_add e, (piB e v hF).map_add, (piB e v hF).map_mul, (piB e v hF).map_mul,
      piB_tmul e he, piB_tmul e he, ← hb₁, ← hb₂, pow_add]
    simp only [map_mul, map_one, mul_one]
    ring

section LocalDVR

variable {g : K} (hg : v g = exp (-1 : ℤ))

include hg

private theorem exists_dvr_localization (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal] :
    ∃ _ : IsDomain (Localization.AtPrime m), IsDiscreteValuationRing (Localization.AtPrime m) ∧
      Irreducible (algebraMap (intAlg v hF) (Localization.AtPrime m)
        ⟨g, mem_integer_of_eq_exp_neg_one v hg⟩) := by
  haveI := isDVR_intAlg (hF := hF) hg
  exact MMP.isDiscreteValuationRing_localization_tensorProduct_of_isSeparable (k := F) (L := M)
    (O := intAlg v hF) (t := ⟨g, mem_integer_of_eq_exp_neg_one v hg⟩)
    (irreducible_integer_gen v hg) m

private theorem isUnit_piB_of_notMem (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal]
    (y : m.primeCompl) : IsUnit (piB e v hF y) := by
  have hy : (y : intAlg v hF ⊗[F] M) ≠ 0 := fun h => y.2 (h ▸ m.zero_mem)
  rw [isUnit_iff_ne_zero]
  intro h
  exact hy (piB_injective e hg (h.trans (map_zero _).symm))

/-- The extension `(𝒪_{v} ⊗_F M)_𝔪 → T` of `piB`. -/
private noncomputable def rhoLoc (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal] :
    Localization.AtPrime m →+* T :=
  IsLocalization.lift (M := m.primeCompl) (g := piB e v hF) (isUnit_piB_of_notMem e hg m)

private theorem rhoLoc_algebraMap (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal]
    (b : intAlg v hF ⊗[F] M) :
    rhoLoc e hg m (algebraMap _ (Localization.AtPrime m) b) = piB e v hF b :=
  IsLocalization.lift_eq _ _

private theorem rhoLoc_injective (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal]
    [IsDomain (Localization.AtPrime m)] : Function.Injective (rhoLoc e hg m) := by
  rw [rhoLoc, IsLocalization.lift_injective_iff]
  intro x y
  constructor
  · intro h
    rw [← rhoLoc_algebraMap e hg m x, ← rhoLoc_algebraMap e hg m y, h]
  · intro h; rw [piB_injective e hg h]

private theorem rhoLoc_gen
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal] :
    rhoLoc e hg m (algebraMap (intAlg v hF) (Localization.AtPrime m)
      ⟨g, mem_integer_of_eq_exp_neg_one v hg⟩) = algebraMap K T g := by
  rw [IsScalarTower.algebraMap_apply (intAlg v hF) (intAlg v hF ⊗[F] M),
    rhoLoc_algebraMap]
  have : algebraMap (intAlg v hF) (intAlg v hF ⊗[F] M)
      (⟨g, mem_integer_of_eq_exp_neg_one v hg⟩ : intAlg v hF) =
      (⟨g, mem_integer_of_eq_exp_neg_one v hg⟩ : intAlg v hF) ⊗ₜ[F] (1 : M) := rfl
  rw [this, piB_tmul e he]
  simp

end LocalDVR

section Family

variable {g : K} (hg : v g = exp (-1 : ℤ))

include hg

/-- The normalized valuation of the discrete valuation ring `(𝒪_v ⊗_F M)_𝔪`, inside `T`. -/
private theorem exists_wLoc
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal] :
    ∃ w : Valuation T ℤᵐ⁰, (∀ x, w x ≤ 1 ↔ x ∈ (rhoLoc e hg m).range) ∧
      w (algebraMap K T g) = exp (-1 : ℤ) := by
  obtain ⟨hdom, hDVR, hirr⟩ := exists_dvr_localization (hF := hF) hg m
  have hg0 : g ≠ 0 := ne_zero_of_eq_exp_neg_one v hg
  obtain ⟨w, hw, hw'⟩ := exists_valuation_of_dvr (rhoLoc e hg m) (rhoLoc_injective e hg m)
    (fun x => by
      obtain ⟨n, b, hb⟩ := exists_denom e he hg x
      refine ⟨algebraMap _ _ b, algebraMap (intAlg v hF) (Localization.AtPrime m)
        ⟨g ^ n, pow_gen_mem hg n⟩, ?_, ?_⟩
      · intro h
        have := congrArg (rhoLoc e hg m) h
        rw [IsScalarTower.algebraMap_apply (intAlg v hF) (intAlg v hF ⊗[F] M)
          (Localization.AtPrime m), rhoLoc_algebraMap] at this
        have h1 : algebraMap (intAlg v hF) (intAlg v hF ⊗[F] M)
            (⟨g ^ n, pow_gen_mem hg n⟩ : intAlg v hF) =
            (⟨g ^ n, pow_gen_mem hg n⟩ : intAlg v hF) ⊗ₜ[F] (1 : M) := rfl
        rw [h1, piB_tmul e he] at this
        simp only [map_one, mul_one, map_zero] at this
        exact pow_ne_zero n hg0 ((map_eq_zero _).mp this)
      · rw [rhoLoc_algebraMap, IsScalarTower.algebraMap_apply (intAlg v hF)
          (intAlg v hF ⊗[F] M) (Localization.AtPrime m), rhoLoc_algebraMap]
        have h1 : algebraMap (intAlg v hF) (intAlg v hF ⊗[F] M)
            (⟨g ^ n, pow_gen_mem hg n⟩ : intAlg v hF) =
            (⟨g ^ n, pow_gen_mem hg n⟩ : intAlg v hF) ⊗ₜ[F] (1 : M) := rfl
        rw [h1, piB_tmul e he, ← hb]
        simp [mul_comm])
  exact ⟨w, hw, by rw [← rhoLoc_gen e hg he m]; exact hw' _ hirr⟩

private theorem piB_mem_range_rhoLoc (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal]
    (b : intAlg v hF ⊗[F] M) : piB e v hF b ∈ (rhoLoc e hg m).range :=
  ⟨algebraMap _ _ b, rhoLoc_algebraMap e hg m b⟩

private theorem w_algebraMap_M_eq_one
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal] (w : Valuation T ℤᵐ⁰)
    (hw : ∀ x, w x ≤ 1 ↔ x ∈ (rhoLoc e hg m).range) {c : M} (hc : c ≠ 0) :
    w (algebraMap M T c) = 1 := by
  have h1 : ∀ c' : M, algebraMap M T c' ∈ (rhoLoc e hg m).range := fun c' => by
    have := piB_mem_range_rhoLoc e hg m ((1 : intAlg v hF) ⊗ₜ[F] c')
    simpa [piB_tmul e he] using this
  refine le_antisymm ((hw _).mpr (h1 c)) ?_
  have h2 := (hw _).mpr (h1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : w (algebraMap M T c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap M T).injective]; exact hc
  rwa [inv_le_one₀ (zero_lt_iff.mpr hne)] at h2

private theorem w_algebraMap_K_le_one
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal] (w : Valuation T ℤᵐ⁰)
    (hw : ∀ x, w x ≤ 1 ↔ x ∈ (rhoLoc e hg m).range) {x : K} (hx : v x ≤ 1) :
    w (algebraMap K T x) ≤ 1 := by
  rw [hw]
  have := piB_mem_range_rhoLoc e hg m
    ((⟨x, (mem_intAlg_iff v hF x).mpr hx⟩ : intAlg v hF) ⊗ₜ[F] (1 : M))
  rwa [piB_tmul e he, map_one, mul_one] at this

/-- An element of `T` lying in every `(𝒪_v ⊗_F M)_𝔪` lies in `𝒪_v ⊗_F M`. -/
private theorem mem_range_piB_of_forall_rhoLoc
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c) (c : T)
    (h : ∀ (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal], c ∈ (rhoLoc e hg m).range) :
    c ∈ (piB e v hF).range := by
  let I : Ideal (intAlg v hF ⊗[F] M) :=
    { carrier := {s | ∃ a, piB e v hF a = c * piB e v hF s}
      add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ =>
        ⟨a + b, by rw [map_add, map_add, ha, hb, mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun t x ⟨a, ha⟩ => ⟨t * a, by
        simp only [smul_eq_mul, map_mul]; rw [ha]; ring⟩ }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨r, hr⟩ := h m
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj m.primeCompl r
    have h1 : c * piB e v hF s = piB e v hF a := by
      have := congrArg (rhoLoc e hg m) hs
      rw [map_mul, rhoLoc_algebraMap, rhoLoc_algebraMap, hr] at this
      exact this
    exact s.2 (hIm ⟨a, h1.symm⟩)
  have h1 : (1 : intAlg v hF ⊗[F] M) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := h1
  exact ⟨a, by rw [ha, map_one, mul_one]⟩

set_option synthInstance.maxHeartbeats 200000 in
private theorem exists_essFiniteType_alg {k : Type*} [Field k] [Algebra k F] [Algebra k K]
    [Algebra k M] [Algebra k T] [IsScalarTower k F K] [IsScalarTower k F M]
    [IsScalarTower k K T]
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    (hO : Algebra.EssFiniteType k (intAlg v hF))
    (m : Ideal (intAlg v hF ⊗[F] M)) [m.IsMaximal] :
    ∃ φ : Localization.AtPrime m →ₐ[k] T, (⇑φ = rhoLoc e hg m) ∧
      Algebra.EssFiniteType k (Localization.AtPrime m) := by
  refine ⟨{ rhoLoc e hg m with commutes' := fun c => ?_ }, rfl, ?_⟩
  · show rhoLoc e hg m (algebraMap k (Localization.AtPrime m) c) = algebraMap k T c
    rw [IsScalarTower.algebraMap_apply k (intAlg v hF ⊗[F] M) (Localization.AtPrime m),
      rhoLoc_algebraMap]
    have h1 : algebraMap k (intAlg v hF ⊗[F] M) c =
        (algebraMap k (intAlg v hF) c) ⊗ₜ[F] (1 : M) := rfl
    rw [h1, piB_tmul e he, map_one, mul_one]
    rw [IsScalarTower.algebraMap_apply k K T c]
    rfl
  · haveI : Module.Finite (intAlg v hF) (intAlg v hF ⊗[F] M) :=
      Module.Finite.base_change F _ M
    haveI : Algebra.EssFiniteType (intAlg v hF) (intAlg v hF ⊗[F] M) :=
      Algebra.EssFiniteType.of_finiteType _ _
    haveI : Algebra.EssFiniteType k (intAlg v hF ⊗[F] M) :=
      Algebra.EssFiniteType.comp k (intAlg v hF) _
    haveI : Algebra.EssFiniteType (intAlg v hF ⊗[F] M) (Localization.AtPrime m) :=
      Algebra.EssFiniteType.of_isLocalization _ m.primeCompl
    exact Algebra.EssFiniteType.comp k (intAlg v hF ⊗[F] M) _

set_option synthInstance.maxHeartbeats 200000 in
/-- **A family of valuations of `T = K ⊗_F M` cutting out `𝒪_v ⊗_F M`.** Every member is
normalized (`exp (-1)` at a uniformizer `g` of `v`), trivial on `M`, nonnegative on `𝒪_v`, and has
a valuation ring that is the image of a `k`-algebra essentially of finite type; an element of `T`
that is `≤ 1` for all of them lies in the image of `𝒪_v ⊗_F M`. -/
private theorem exists_valuation_family {k : Type*} [Field k] [Algebra k F] [Algebra k K]
    [Algebra k M] [Algebra k T] [IsScalarTower k F K] [IsScalarTower k F M]
    [IsScalarTower k K T]
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    (hO : Algebra.EssFiniteType k (intAlg v hF)) :
    ∃ W : Set (Valuation T ℤᵐ⁰),
      (∀ w ∈ W, w (algebraMap K T g) = exp (-1 : ℤ) ∧
        (∀ c : M, c ≠ 0 → w (algebraMap M T c) = 1) ∧
        (∀ x : K, v x ≤ 1 → w (algebraMap K T x) ≤ 1) ∧
        ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
          (φ : S →ₐ[k] T), ∀ y, w y ≤ 1 ↔ y ∈ φ.range) ∧
      (∀ y : T, (∀ w ∈ W, w y ≤ 1) → y ∈ (piB e v hF).range) := by
  classical
  refine ⟨{w | ∃ (m : Ideal (intAlg v hF ⊗[F] M)) (_ : m.IsMaximal),
    (∀ x, w x ≤ 1 ↔ x ∈ (rhoLoc e hg m).range) ∧ w (algebraMap K T g) = exp (-1 : ℤ)},
    ?_, ?_⟩
  · rintro w ⟨m, hm, hw, hwg⟩
    refine ⟨hwg, fun c hc => w_algebraMap_M_eq_one e hg he m w hw hc,
      fun x hx => w_algebraMap_K_le_one e hg he m w hw hx, ?_⟩
    obtain ⟨φ, hφ, hess⟩ := exists_essFiniteType_alg e hg he hO m
    exact ⟨Localization.AtPrime m, inferInstance, inferInstance, hess, φ, fun y => by
      rw [hw]
      simp only [RingHom.mem_range, AlgHom.mem_range, hφ]⟩
  · intro y hy
    refine mem_range_piB_of_forall_rhoLoc e hg he y fun m hm => ?_
    obtain ⟨w, hw, hwg⟩ := exists_wLoc e hg he m
    have := hy w ⟨m, hm, hw, hwg⟩
    exact (hw y).mp this

omit hg in
private theorem sum_repr_eq {ι : Type*} [Fintype ι] (b : Module.Basis ι F M)
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c) (c : T) :
    c = ∑ i, algebraMap K T ((Algebra.TensorProduct.basis K b).repr (e.symm c) i) *
      algebraMap M T (b i) := by
  classical
  let bK := Algebra.TensorProduct.basis K b
  have hbK : ∀ i, bK i = (1 : K) ⊗ₜ[F] b i := fun i => Algebra.TensorProduct.basis_apply b i
  have he1 : ∀ (k : K) i, e (k • bK i) = algebraMap K T k * algebraMap M T (b i) :=
    fun k i => by rw [hbK, TensorProduct.smul_tmul', smul_eq_mul, mul_one, he]
  conv_lhs => rw [← e.apply_symm_apply c, ← bK.sum_repr (e.symm c)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => he1 _ i

omit hg in
/-- Coordinates in a basis of `M` over `F` of an element of `T` bounded by `exp n` on a family of
valuations whose joint valuation ring is `𝒪_v ⊗_F M`. -/
private theorem coeff_bound {ι : Type*} [Fintype ι] (b : Module.Basis ι F M)
    (he : ∀ (a : K) (c : M), e (a ⊗ₜ[F] c) = algebraMap K T a * algebraMap M T c)
    {g : K} (hg : v g = exp (-1 : ℤ)) (W : Set (Valuation T ℤᵐ⁰))
    (hWg : ∀ w ∈ W, w (algebraMap K T g) = exp (-1 : ℤ))
    (hW : ∀ y : T, (∀ w ∈ W, w y ≤ 1) → y ∈ (piB e v hF).range)
    (c : T) (n : ℕ) (hc : ∀ w ∈ W, w c ≤ exp (n : ℤ)) (i : ι) :
    v ((Algebra.TensorProduct.basis K b).repr (e.symm c) i) ≤ exp (n : ℤ) := by
  classical
  have hg0 : g ≠ 0 := ne_zero_of_eq_exp_neg_one v hg
  let bK := Algebra.TensorProduct.basis K b
  let bO := Algebra.TensorProduct.basis (intAlg v hF) b
  have hbK : ∀ i, bK i = (1 : K) ⊗ₜ[F] b i := fun i => Algebra.TensorProduct.basis_apply b i
  have hbO : ∀ i, bO i = (1 : intAlg v hF) ⊗ₜ[F] b i := fun i =>
    Algebra.TensorProduct.basis_apply b i
  have he1 : ∀ (k : K) i, e (k • bK i) = algebraMap K T k * algebraMap M T (b i) := fun k i => by
    rw [hbK, TensorProduct.smul_tmul', smul_eq_mul, mul_one, he]
  have hpi1 : ∀ (o : intAlg v hF) i, piB e v hF (o • bO i) =
      algebraMap K T (o : K) * algebraMap M T (b i) := fun o i => by
    rw [hbO, TensorProduct.smul_tmul', smul_eq_mul, mul_one, piB_tmul e he]
  set z := e.symm c
  have hexp : exp (-1 : ℤ) ^ n * exp (n : ℤ) = 1 := by
    rw [← exp_nsmul, ← exp_add]
    simp
  have hy : algebraMap K T (g ^ n) * c ∈ (piB e v hF).range := by
    apply hW
    intro w hw
    rw [map_mul, map_pow, map_pow, hWg w hw]
    calc exp (-1 : ℤ) ^ n * w c ≤ exp (-1 : ℤ) ^ n * exp (n : ℤ) := mul_le_mul' le_rfl (hc w hw)
      _ = 1 := hexp
  obtain ⟨b', hb'⟩ := hy
  have h1 : b' = ∑ j, bO.repr b' j • bO j := (bO.sum_repr b').symm
  have h2 : algebraMap K T (g ^ n) * c = ∑ j, algebraMap K T ((bO.repr b' j : intAlg v hF) : K) *
      algebraMap M T (b j) := by
    rw [← hb']
    conv_lhs => rw [h1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hpi1 _ j
  have h3 : c = ∑ j, algebraMap K T (bK.repr z j) * algebraMap M T (b j) :=
    sum_repr_eq e b he c
  have h4 : e (∑ j, (g ^ n * bK.repr z j) • bK j) =
      e (∑ j, ((bO.repr b' j : intAlg v hF) : K) • bK j) := by
    rw [map_sum, map_sum]
    simp only [he1]
    rw [← h2, h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]; ring
  have h5 := e.injective h4
  have h6 : g ^ n * bK.repr z i = ((bO.repr b' i : intAlg v hF) : K) := by
    have a := congrFun (bK.repr_sum_self (fun j => g ^ n * bK.repr z j)) i
    have a' := congrFun (bK.repr_sum_self (fun j => ((bO.repr b' j : intAlg v hF) : K))) i
    rw [← a, ← a']
    exact congrArg (fun x => bK.repr x i) h5
  have hbi : v ((bO.repr b' i : intAlg v hF) : K) ≤ 1 := (bO.repr b' i).2
  rw [← h6, map_mul, map_pow, hg] at hbi
  calc v (bK.repr z i) = (exp (-1 : ℤ) ^ n * exp (n : ℤ)) * v (bK.repr z i) := by
        rw [hexp, one_mul]
    _ = exp (n : ℤ) * (exp (-1 : ℤ) ^ n * v (bK.repr z i)) := by
        rw [mul_comm (exp (-1 : ℤ) ^ n) (exp (n : ℤ)), mul_assoc]
    _ ≤ exp (n : ℤ) * 1 := mul_le_mul' le_rfl hbi
    _ = exp (n : ℤ) := mul_one _

end Family

end Setup

end MMP.Flips.InducedKlt

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

open scoped WithZero TensorProduct

/-! ### Valuations of divisors over a variety -/

private theorem eq_genericPoint_of_isField_stalk {Y : Scheme.{u}} [IsIntegral Y] (y : Y)
    (h : IsField (Y.presheaf.stalk y)) : y = genericPoint Y := by
  letI := h.toField
  have h1 : y ∈ Set.range (Y.fromSpecStalk y) := ⟨IsLocalRing.closedPoint _, by simp⟩
  have h2 : genericPoint Y ∈ Set.range (Y.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec Y).specializes trivial
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hs : Subsingleton (PrimeSpectrum (Y.presheaf.stalk y)) := inferInstance
  have : a = b := hs.elim _ _
  rw [← ha, ← hb, this]

private theorem isField_stalk_genericPoint (Y : Scheme.{u}) [IsIntegral Y] :
    IsField (Y.presheaf.stalk (genericPoint Y)) :=
  isField_stalk_of_closure_mem_irreducibleComponents Y (genericPoint Y) (by
    rw [irreducibleComponents_eq_singleton]
    simp [(genericPoint_spec Y).def])

section Dominance

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsIntegral Y]

/-- A divisor over `X` whose center on `Y` is the generic point has trivial valuation on `k(Y)`. -/
private theorem divisorOver_valuation_functionFieldMap_eq_one (D : DivisorOver k sX) (f : X ⟶ Y)
    [IsDominant f] (hD : f (D.f D.E.genericPoint) = genericPoint Y) {a : Y.functionField}
    (ha : a ≠ 0) : D.valuation (functionFieldMap f a) = 1 := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  change D.E.divisorialValuation (functionFieldMap D.f (functionFieldMap f a)) = 1
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply D.f f a]
  have hsurj : ∀ y : Y, y = genericPoint Y →
      Function.Surjective (algebraMap (Y.presheaf.stalk y) Y.functionField) := by
    intro y hy
    have hf : IsField (Y.presheaf.stalk y) := hy ▸ isField_stalk_genericPoint Y
    exact IsFractionRing.surjective_iff_isField.mpr hf
  obtain ⟨a', ha'⟩ := hsurj ((D.f ≫ f) D.E.genericPoint) hD a
  rw [← ha', MMP.Mori.functionFieldMap_algebraMap_stalk (D.f ≫ f) D.E.genericPoint a']
  have ha0 : a' ≠ 0 := by
    rintro rfl; rw [map_zero] at ha'; exact ha ha'.symm
  have hunit : IsUnit a' := by
    have hf : IsField (Y.presheaf.stalk ((D.f ≫ f) D.E.genericPoint)) := by
      have : ∀ y : Y, y = genericPoint Y → IsField (Y.presheaf.stalk y) := by
        rintro y rfl; exact isField_stalk_genericPoint Y
      exact this _ hD
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel ha0
    exact isUnit_iff_exists_inv.mpr ⟨b, hb⟩
  have hru : IsUnit (((D.f ≫ f).stalkMap D.E.genericPoint).hom a') := hunit.map _
  haveI := D.E.isDiscreteValuationRing_localRing
  refine le_antisymm ((D.E.divisorialValuation_le_one_iff _).mpr ⟨_, rfl⟩) ?_
  by_contra hlt
  exact (IsLocalRing.notMem_maximalIdeal.mpr hru)
    ((D.E.divisorialValuation_algebraMap_lt_one_iff _).mp (not_le.mp hlt))

/-- Conversely, a divisor over `X` with trivial valuation on `k(Y)` has center the generic point
of `Y`. -/
private theorem divisorOver_center_eq_genericPoint_of_valuation_eq_one (D : DivisorOver k sX)
    (f : X ⟶ Y) [IsDominant f]
    (h : ∀ a : Y.functionField, a ≠ 0 → D.valuation (functionFieldMap f a) = 1) :
    f (D.f D.E.genericPoint) = genericPoint Y := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  by_contra hne
  have hnf : ¬ IsField (Y.presheaf.stalk ((D.f ≫ f) D.E.genericPoint)) := fun hf =>
    hne (eq_genericPoint_of_isField_stalk _ hf)
  obtain ⟨a', ha0, hnu⟩ : ∃ a' : Y.presheaf.stalk ((D.f ≫ f) D.E.genericPoint), a' ≠ 0 ∧
      ¬ IsUnit a' := by
    by_contra hcon
    apply hnf
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
    have : IsUnit a := by
      by_contra hu
      exact hcon ⟨a, ha, hu⟩
    exact isUnit_iff_exists_inv.mp this
  have hff0 : algebraMap (Y.presheaf.stalk ((D.f ≫ f) D.E.genericPoint)) Y.functionField a' ≠ 0 :=
    fun h0 => ha0 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
  have h1 := h _ hff0
  change D.E.divisorialValuation (functionFieldMap D.f (functionFieldMap f _)) = 1 at h1
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply D.f f,
    MMP.Mori.functionFieldMap_algebraMap_stalk (D.f ≫ f) D.E.genericPoint a'] at h1
  haveI := D.E.isDiscreteValuationRing_localRing
  have hnu' : ((D.f ≫ f).stalkMap D.E.genericPoint).hom a' ∈
      IsLocalRing.maximalIdeal (D.E.localRing) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hnu (IsLocalHom.map_nonunit (f := ((D.f ≫ f).stalkMap D.E.genericPoint).hom) a' hu)
  have := (D.E.divisorialValuation_algebraMap_lt_one_iff _).mpr hnu'
  rw [h1] at this
  exact lt_irrefl _ this

end Dominance

section Normalized

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]

/-- A divisor over `X` has a rational function of valuation `exp (-1)`. -/
private theorem divisorOver_exists_valuation_eq_exp_neg_one (D : DivisorOver k sX) :
    ∃ g : X.functionField, D.valuation g = WithZero.exp (-1 : ℤ) := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  haveI := D.E.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D.E.localRing
  obtain ⟨g, hg⟩ := D.isBirationalMorphism.functionFieldMap_bijective.2
    (algebraMap D.E.localRing D.Y.functionField ϖ)
  exact ⟨g, by
    change D.E.divisorialValuation (functionFieldMap D.f g) = _
    rw [hg]; exact D.E.divisorialValuation_algebraMap_of_irreducible hϖ⟩

/-- The local rings of a scheme locally of finite type over a field `k` are essentially of
finite type over `k`. -/
private theorem essFiniteType_stalkAlgebra' {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] (y : Y) :
    letI := stalkAlgebra sY y
    Algebra.EssFiniteType k (Y.presheaf.stalk y) := by
  letI := stalkAlgebra sY y
  have := (sY.base y).isPrime
  have h0 : (algebraMap k (Localization.AtPrime (sY.base y).asIdeal)).EssFiniteType := by
    rw [RingHom.essFiniteType_algebraMap]
    exact Algebra.EssFiniteType.of_isLocalization _ (sY.base y).asIdeal.primeCompl
  have hiso : (Spec.stalkIso (.of k) (sY.base y)).inv.hom.EssFiniteType :=
    (RingHom.FiniteType.of_surjective _
      (asIso (Spec.stalkIso (.of k) (sY.base y)).inv).commRingCatIsoToRingEquiv.surjective
      ).essFiniteType
  have h1 : ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (sY.base y) (by simp)).hom.EssFiniteType := by
    have e := congrArg CommRingCat.Hom.hom
      (Spec.algebraMap_stalkIso_inv (R := .of k) (x := sY.base y))
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at e
    rw [← e]
    exact h0.comp hiso
  have h2 := h1.comp (LocallyOfFiniteType.stalkMap sY y)
  rw [← RingHom.essFiniteType_algebraMap]
  convert h2 using 1
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.presheaf.germ ⊤ y (by simp)).hom = _
  rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.germ_stalkMap]
  rfl

/-- The valuation ring of a divisor over `X` is the image of an essentially finite type
`k`-algebra. -/
private theorem divisorOver_exists_essFiniteType_range (D : DivisorOver k sX) :
    letI := functionFieldAlgebra sX
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
      (φ : S →ₐ[k] X.functionField), ∀ g, D.valuation g ≤ 1 ↔ g ∈ φ.range := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  haveI := D.E.isDiscreteValuationRing_localRing
  haveI : LocallyOfFiniteType (D.f ≫ sX) := D.isNormalVariety.1.toLocallyOfFiniteType
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (D.f ≫ sX)
  let ι : X.functionField ≃ₐ[k] D.Y.functionField :=
    functionFieldAlgEquiv sX D.f D.isBirationalMorphism.functionFieldMap_bijective
  letI := stalkAlgebra (D.f ≫ sX) D.E.genericPoint
  haveI := isScalarTower_stalk_functionField (D.f ≫ sX) D.E.genericPoint
  refine ⟨D.Y.presheaf.stalk D.E.genericPoint, inferInstance, inferInstance,
    essFiniteType_stalkAlgebra' (D.f ≫ sX) D.E.genericPoint,
    ι.symm.toAlgHom.comp (IsScalarTower.toAlgHom k _ D.Y.functionField), fun g => ?_⟩
  have hv : D.valuation g = D.E.divisorialValuation (ι g) := rfl
  rw [hv, PrimeDivisor.divisorialValuation_le_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change ι.symm (algebraMap _ D.Y.functionField a) = g
    rw [ha, AlgEquiv.symm_apply_apply]
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    change algebraMap _ D.Y.functionField a = ι (ι.symm (algebraMap _ D.Y.functionField a))
    rw [AlgEquiv.apply_symm_apply]

/-- The valuation of a divisor over `X` is `≤ 1` on the local ring of its center. -/
private theorem divisorOver_valuation_algebraMap_stalk_le_one (D : DivisorOver k sX)
    (a : X.presheaf.stalk (D.f D.E.genericPoint)) :
    D.valuation (algebraMap _ X.functionField a) ≤ 1 := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  haveI := D.E.isDiscreteValuationRing_localRing
  change D.E.divisorialValuation (functionFieldMap D.f (algebraMap _ X.functionField a)) ≤ 1
  rw [MMP.Mori.functionFieldMap_algebraMap_stalk D.f D.E.genericPoint a]
  exact (D.E.divisorialValuation_le_one_iff _).mpr ⟨_, rfl⟩

/-- The valuation of a divisor over `X` is `< 1` on the maximal ideal of the local ring of its
center. -/
private theorem divisorOver_valuation_algebraMap_stalk_lt_one (D : DivisorOver k sX)
    (a : X.presheaf.stalk (D.f D.E.genericPoint))
    (ha : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (D.f D.E.genericPoint))) :
    D.valuation (algebraMap _ X.functionField a) < 1 := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  haveI := D.E.isDiscreteValuationRing_localRing
  change D.E.divisorialValuation (functionFieldMap D.f (algebraMap _ X.functionField a)) < 1
  rw [MMP.Mori.functionFieldMap_algebraMap_stalk D.f D.E.genericPoint a]
  refine (D.E.divisorialValuation_algebraMap_lt_one_iff _).mpr ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact ((IsLocalRing.mem_maximalIdeal _).mp ha)
    (IsLocalHom.map_nonunit (f := (D.f.stalkMap D.E.genericPoint).hom) a hu)

end Normalized

section Centre

private theorem functionFieldMap_algebraMap_stalkSpecializes_eq {V W : Scheme.{u}} [IsIntegral V]
    [IsIntegral W] (f : V ⟶ W) [IsDominant f] (w : W) (hw : f (genericPoint V) ⤳ w)
    (a : W.presheaf.stalk w) :
    functionFieldMap f (algebraMap _ W.functionField a) =
      (W.presheaf.stalkSpecializes hw ≫ f.stalkMap (genericPoint V)).hom a := by
  have hW : genericPoint W ⤳ w := (genericPoint_spec W).specializes trivial
  change ((W.presheaf.stalkCongr (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
    f.stalkMap (genericPoint V)).hom ((W.presheaf.stalkSpecializes hW).hom a) = _
  rw [← CommRingCat.comp_apply, ← Category.assoc]
  congr 3
  rw [TopCat.Presheaf.stalkCongr_hom]
  exact TopCat.Presheaf.stalkSpecializes_comp ..

/-- A valuation of `k(X')` with valuation ring essentially of finite type over `k`, taking the
value `exp (-1)`, and dominating the local ring of a point of `X` through a proper morphism
`ν : X' ⟶ X` of varieties, is the valuation of a divisor over `X'`. -/
private theorem exists_properDivisorOver_valuation_eq {k : Type u} [Field k] {X X' : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : Mori.IsVariety k sX) (ν : X' ⟶ X) [IsProper ν]
    (hX' : Mori.IsVariety k (ν ≫ sX)) [IsDominant ν]
    (w : Valuation X'.functionField ℤᵐ⁰)
    (hS : letI := functionFieldAlgebra (ν ≫ sX)
      ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
        (φ : S →ₐ[k] X'.functionField), ∀ y, w y ≤ 1 ↔ y ∈ φ.range)
    (hg : ∃ g, w g = WithZero.exp (-1 : ℤ)) (x : X)
    (hle : ∀ a : X.presheaf.stalk x,
      w (functionFieldMap ν (algebraMap _ X.functionField a)) ≤ 1)
    (hlt : ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x),
      w (functionFieldMap ν (algebraMap _ X.functionField a)) < 1) :
    ∃ D : ProperDivisorOver k (ν ≫ sX), D.valuation = w := by
  haveI : AlgebraicGeometry.IsVariety k (ν ≫ sX) := hX'
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsIntegral X' := hX'.toIsIntegral
  letI := functionFieldAlgebra (ν ≫ sX)
  obtain ⟨g₀, hg₀⟩ := hg
  have hS' := hS
  obtain ⟨S, _, _, _, φ, hφ⟩ := hS
  have hk : ∀ c : k, algebraMap k X'.functionField c ∈ w.valuationSubring := fun c => by
    rw [Valuation.mem_valuationSubring_iff, hφ]
    exact ⟨algebraMap k S c, φ.commutes c⟩
  have hw : ν (genericPoint X') ⤳ x := by
    rw [map_genericPoint_of_isDominant ν]
    exact (genericPoint_spec X).specializes trivial
  have hequiv := Valuation.isEquiv_valuation_valuationSubring w
  obtain ⟨x', hx'x, hx'le, hx'lt, -⟩ :=
    (MMP.existsUnique_center_of_isProper hX' hX ν rfl).1 w.valuationSubring hk x hw
      (fun a => by
        rw [← functionFieldMap_algebraMap_stalkSpecializes_eq ν x hw a,
          ValuationSubring.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
        exact hle a)
      (fun a ha => by
        rw [← functionFieldMap_algebraMap_stalkSpecializes_eq ν x hw a,
          ← hequiv.lt_one_iff_lt_one]
        exact hlt a ha)
  obtain ⟨D, -, hDv, -⟩ := exists_properDivisorOver_isProjective_of_dominates_of_essFiniteType
    (ν ≫ sX) hS' hg₀ x'
    (fun a => by
      have := hx'le a
      rwa [ValuationSubring.valuation_le_one_iff, Valuation.mem_valuationSubring_iff] at this)
    (fun a ha => by
      have := hx'lt a ha
      rwa [← hequiv.lt_one_iff_lt_one] at this)
  exact ⟨D, hDv⟩

end Centre

/-! ### Pull-backs of `ℚ`-divisors -/

/-- A dominant morphism from an integral scheme maps the generic point outside the support of every
divisor with coefficients. -/
private theorem notMem_supp_of_isDominant {R : Type*} [Zero R] {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace Y] (f : Y ⟶ X) [IsDominant f]
    (D : DivisorWithCoeffs R X) (Z : irreducibleComponents Y) :
    f (componentGenericPoint Y Z) ∉ D.supp := by
  intro h
  obtain ⟨E, -, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  have hZ : (Z.1 : Set Y) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using Z.2
  have hgen : IsGenericPoint (componentGenericPoint Y Z) Set.univ := by
    have := isGenericPoint_componentGenericPoint Y Z
    rwa [hZ] at this
  have hfgen : closure {f (componentGenericPoint Y Z)} = Set.univ := by
    have := (hgen.image f.continuous).def
    rwa [Set.image_univ, f.denseRange.closure_range] at this
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hmem
  have hall : ∀ y : X, y ≤ E.genericPoint := fun y => by
    refine specializes_iff_mem_closure.mpr ?_
    have hcl : closure {f (componentGenericPoint Y Z)} ⊆ closure {E.genericPoint} :=
      closure_minimal (Set.singleton_subset_iff.mpr hmem) isClosed_closure
    refine hcl ?_
    rw [hfgen]
    trivial
  have hmax : IsMax E.genericPoint := fun y _ => hall y
  have h0 := Order.coheight_eq_zero.mpr hmax
  rw [E.coheight_genericPoint] at h0
  exact one_ne_zero h0

/-- The pull-back of a `ℚ`-Cartier `ℚ`-divisor is `ℚ`-Cartier. -/
private theorem isQCartier_of_isPullback {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {D : QDivisor Y} (hD : D.IsQCartier)
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D.supp}
    {D' : QDivisor X} (h : D.IsPullback f hB D') : D'.IsQCartier := by
  obtain ⟨m₀, hm₀, M, hM, hMc⟩ := hD.exists_pos
  obtain ⟨D'', hD'', hpb⟩ := h m₀ hm₀ M hM hMc
  exact ⟨m₀, by exact_mod_cast hm₀.ne', ⟨D'', hD'', Divisor.IsPullback.isCartier hpb hMc⟩⟩

/-- The `ℚ`-divisor pull-back predicate only depends on the morphism up to equality. -/
private theorem isPullback_congr_hom {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {g g' : X ⟶ Y} (hg : g = g') {D : QDivisor Y}
    {hB : ∀ Z : irreducibleComponents X, g (componentGenericPoint X Z) ∉ D.supp}
    {hB' : ∀ Z : irreducibleComponents X, g' (componentGenericPoint X Z) ∉ D.supp}
    {D' : QDivisor X} (h : D.IsPullback g hB D') : D.IsPullback g' hB' D' := by
  subst hg
  exact h

section QPullback

variable {X X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
  [CompactSpace X'] [IsLocallyNoetherian X] [IsNormal X] (ν : X' ⟶ X) [IsDominant ν]

/-- A `ℚ`-Cartier `ℚ`-divisor `P` whose real pull-back is the `ℝ`-divisor of a `ℚ`-divisor `G` has
`G` as its `ℚ`-pull-back, and `G` is `ℚ`-Cartier. -/
private theorem exists_isPullback_of_isRCartierPullback {P : QDivisor X} (hP : P.IsQCartier)
    {G : QDivisor X'}
    (h : IsRCartierPullback ν (QDivisor.toRDivisor P) (QDivisor.toRDivisor G)) :
    ∃ hB : ∀ Z : irreducibleComponents X', ν (componentGenericPoint X' Z) ∉ P.supp,
      P.IsPullback ν hB G ∧ G.IsQCartier := by
  have hB : ∀ Z : irreducibleComponents X', ν (componentGenericPoint X' Z) ∉ P.supp :=
    fun Z => notMem_supp_of_isDominant ν P Z
  have key : P.IsPullback ν hB G := by
    intro m hm Dm hDm hDmc
    have hBm : ∀ Z : irreducibleComponents X', ν (componentGenericPoint X' Z) ∉ Dm.supp :=
      fun Z => notMem_supp_of_isDominant ν Dm Z
    refine ⟨Dm.pullback hDmc hBm, ?_, Divisor.isPullback_pullback hDmc hBm⟩
    have h1 : IsRCartierPullback ν (Divisor.toRDivisor Dm)
        (Divisor.toRDivisor (Dm.pullback hDmc hBm)) :=
      ⟨1, fun _ => 1, fun _ => Dm, fun _ => Dm.pullback hDmc hBm, fun _ => hDmc,
        by simp, fun _ => ⟨hBm, Divisor.isPullback_pullback hDmc hBm⟩, by simp⟩
    have h2 := IsRCartierPullback.smul_add_smul h h (m : ℝ) 0
    simp only [zero_smul, add_zero] at h2
    have hDmR : Divisor.toRDivisor Dm = (m : ℝ) • QDivisor.toRDivisor P := by
      have := congrArg QDivisor.toRDivisor hDm
      rw [QDivisor.toRDivisor_toQDivisor, map_zsmul] at this
      rw [this, ← Int.cast_smul_eq_zsmul ℝ]
      simp
    rw [hDmR] at h1
    have h3 := IsRCartierPullback.eq ν h1 h2
    ext E
    have h4 := congrArg (fun G : RDivisor X' => G.coeff E) h3
    simp only [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, QDivisor.coeff_toRDivisor,
      smul_eq_mul] at h4
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul]
    exact_mod_cast h4
  exact ⟨hB, key, isQCartier_of_isPullback hP key⟩

/-- Pull-backs compose: if `f' ≫ α = ν ≫ f`, `α^* D = D'` and `(ν ≫ f)^* D = G`, then
`f'^* D' = G`. -/
private theorem isPullback_of_comp_eq {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian Y'] [IsNormal Y'] (f : X ⟶ Y) (α : Y' ⟶ Y) (f' : X' ⟶ Y')
    [IsDominant f'] (hcomm : ν ≫ f = f' ≫ α) {D : QDivisor Y} (hDq : D.IsQCartier)
    {hDα : ∀ Z : irreducibleComponents Y', α (componentGenericPoint Y' Z) ∉ D.supp}
    {D' : QDivisor Y'} (hα : D.IsPullback α hDα D')
    {hDν : ∀ Z : irreducibleComponents X', (ν ≫ f) (componentGenericPoint X' Z) ∉ D.supp}
    {G : QDivisor X'} (hν : D.IsPullback (ν ≫ f) hDν G) :
    ∃ hD' : ∀ Z : irreducibleComponents X', f' (componentGenericPoint X' Z) ∉ D'.supp,
      D'.IsPullback f' hD' G := by
  have hD' : ∀ Z : irreducibleComponents X', f' (componentGenericPoint X' Z) ∉ D'.supp :=
    fun Z => notMem_supp_of_isDominant f' D' Z
  refine ⟨hD', ?_⟩
  have hD'q : D'.IsQCartier := isQCartier_of_isPullback hDq hα
  obtain ⟨G'', hG''⟩ := (hD'q.existsUnique_isPullback hD').exists
  have hcomp : ∀ Z : irreducibleComponents X', (f' ≫ α) (componentGenericPoint X' Z) ∉ D.supp :=
    fun Z => by
      have := hDν Z
      rwa [hcomm] at this
  have h1 : D.IsPullback (f' ≫ α) hcomp G'' := QDivisor.IsPullback.comp hα hG'' hcomp
  have h2 : D.IsPullback (f' ≫ α) hcomp G := isPullback_congr_hom hcomm hν
  have := (hDq.existsUnique_isPullback hcomp).unique h1 h2
  rw [← this]
  exact hG''

end QPullback

/-! ### Forms and canonical divisors -/

/-- The dimension of the source of a generically finite dominant morphism of varieties. -/
private theorem topologicalKrullDim_eq_of_finite_functionField' {k : Type u} [Field k]
    {W W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsIntegral W']
    [LocallyOfFiniteType sW] (φ : W' ⟶ W) [IsDominant φ] [LocallyOfFiniteType (φ ≫ sW)]
    (hfin : letI := functionFieldMapAlgebra φ; Module.Finite W.functionField W'.functionField) :
    topologicalKrullDim W' = topologicalKrullDim W := by
  letI := functionFieldAlgebra sW
  letI := functionFieldAlgebra (φ ≫ sW)
  letI := functionFieldMapAlgebra φ
  haveI := isScalarTower_functionFieldMap sW φ
  haveI : Algebra.IsAlgebraic W.functionField W'.functionField := Algebra.IsAlgebraic.of_finite _ _
  have h1 := trdeg_add_eq k W.functionField (A := W'.functionField)
  rw [(trdeg_eq_zero_iff (R := W.functionField) (A := W'.functionField)).mpr inferInstance,
    add_zero] at h1
  rw [← toENat_trdeg_functionField (sX := φ ≫ sW), ← h1, toENat_trdeg_functionField (sX := sW)]

/-- The pull-back of a nonzero form along a dominant morphism of varieties of the same dimension
is nonzero (characteristic zero). -/
private theorem pullbackRationalPluriForms_ne_zero_of_dim_eq' {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {sX : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType sX] (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {d : ℕ}
    (hX : topologicalKrullDim X = d) (hY : topologicalKrullDim Y = d) {m : ℤ}
    {τ : RationalPluriForms sX d m} (hτ : τ ≠ 0) : pullbackRationalPluriForms sX f τ ≠ 0 := by
  let := functionFieldAlgebra sX
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX f
  intro h0
  have h0' : pullbackFormsAlong hω m τ = 0 := pullbackForms_eq hω m τ ▸ h0
  have h1 : algebraMap X.functionField Y.functionField
      ((ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) m).repr τ ()) = 0 := by
    rw [← repr_pullbackFormsAlong hω m τ, h0']
    simp
  exact repr_ne_zero_of_ne_zero _ hτ ((map_eq_zero_iff _ (algebraMap _ _).injective).mp h1)

/-- A nonzero rational top form on a normal variety of dimension `n` has a canonical divisor. -/
private theorem isCanonicalDivisor_divisorOfForm' {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0) :
    (divisorOfForm ω).IsCanonicalDivisor sX n := by
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor sX hX hn
  exact hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hX hK₀ hω)

/-- A set of a field extension that contains `1` and whose span has dimension one lies in the
image of the base field. -/
private theorem exists_algebraMap_eq_of_finrank_span_eq_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] {S : Set L} (h1 : (1 : L) ∈ S)
    (hf : Module.finrank K (Submodule.span K S) = 1) {c : L} (hc : c ∈ S) :
    ∃ m : K, algebraMap K L m = c := by
  have h1' : (⟨1, Submodule.subset_span h1⟩ : Submodule.span K S) ≠ 0 := fun h =>
    one_ne_zero (congrArg Subtype.val h)
  obtain ⟨m, hm⟩ := (finrank_eq_one_iff_of_nonzero' _ h1').mp hf ⟨c, Submodule.subset_span hc⟩
  exact ⟨m, by have := congrArg Subtype.val hm; simpa [Algebra.smul_def] using this⟩

/-- Conversely, a set containing `1` and lying in the image of the base field has a span of
dimension one. -/
private theorem finrank_span_eq_one_of {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} (h1 : (1 : L) ∈ S) (h : ∀ c ∈ S, ∃ m : K, algebraMap K L m = c) :
    Module.finrank K (Submodule.span K S) = 1 := by
  have hspan : Submodule.span K S = Submodule.span K {(1 : L)} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro c hc
      obtain ⟨m, rfl⟩ := h c hc
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨m, by simp [Algebra.smul_def]⟩
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr h1)
  rw [hspan]
  exact finrank_span_singleton one_ne_zero

namespace ProperDivisorOver

/-! ### Comparison of log discrepancies along a generically finite surjection -/

/-- Surjectivity of the function field map of the first Stein factor. -/
private theorem functionFieldMap_surjective_of_stein {W W' W'' : Scheme.{u}} [IsIntegral W]
    [IsIntegral W'] [IsIntegral W''] (p : W' ⟶ W'') (h : W'' ⟶ W) [IsProper p] [IsDominant p]
    [IsDominant h] (hp : ∀ U : W''.Opens, IsIso (p.app U))
    (hgen : ∀ x : W', (p ≫ h) x = genericPoint W → x = genericPoint W') :
    Function.Surjective (functionFieldMap p) := by
  intro s
  obtain ⟨U', hη', t, rfl⟩ := TopCat.Presheaf.germ_exist W'.presheaf (x := genericPoint W') s
  have hpη : p (genericPoint W') = genericPoint W'' := map_genericPoint_of_isDominant p
  have hhη : h (genericPoint W'') = genericPoint W := map_genericPoint_of_isDominant h
  have hcl : IsClosed (p '' (U'ᶜ : Set W')) :=
    p.isClosedMap _ (U'.isOpen.isClosed_compl)
  let U'' : W''.Opens := ⟨(p '' (U'ᶜ : Set W'))ᶜ, hcl.isOpen_compl⟩
  have hη'' : genericPoint W'' ∈ U'' := by
    rintro ⟨z, hz, hzp⟩
    have : (p ≫ h) z = genericPoint W := by
      rw [Scheme.Hom.comp_apply, hzp, hhη]
    exact hz (hgen z this ▸ hη')
  have hle : p ⁻¹ᵁ U'' ≤ U' := by
    intro z hz
    by_contra hzU
    exact hz ⟨z, hzU, rfl⟩
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (p.app U'')).2
    (W'.presheaf.map (homOfLE hle).op t)
  refine ⟨W''.presheaf.germ U'' (genericPoint W'') hη'' a, ?_⟩
  have hmem : genericPoint W' ∈ p ⁻¹ᵁ U'' := by
    change p (genericPoint W') ∈ U''
    rw [hpη]; exact hη''
  have h1 : (functionFieldMap p) (W''.presheaf.germ U'' (genericPoint W'') hη'' a) =
      W'.presheaf.germ (p ⁻¹ᵁ U'') (genericPoint W') hmem (p.app U'' a) := by
    have h2 := Scheme.Hom.germ_stalkMap_apply p U'' (genericPoint W') (by
      change p (genericPoint W') ∈ U''
      rw [hpη]; exact hη'') a
    rw [← h2]
    unfold functionFieldMap
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    congr 1
    exact TopCat.Presheaf.germ_stalkSpecializes_apply (F := W''.presheaf) hη''
      (specializes_of_eq hpη) a
  rw [h1, ha, ← TopCat.Presheaf.germ_res_apply W'.presheaf (homOfLE hle) (genericPoint W') hmem]

/-- A dominant proper morphism of integral schemes inducing a bijection of function fields is
birational. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective' {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] (g : Y ⟶ Z) [LocallyOfFiniteType g] [IsProper g]
    [IsDominant g] (hbij : Function.Bijective (functionFieldMap g)) :
    MMP.Mori.IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : IsIso (g.stalkMap (genericPoint Y)) := by
    haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := by
    refine isBirational_of_bijOn_of_isIso_stalkMap g ?_ fun x hx => ?_
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr (map_genericPoint_of_isDominant g)
    · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact inferInstance
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- **Stein factorization of a generically finite proper surjection of normal varieties.** The
first factor is proper and birational, the second finite surjective, and the middle scheme a
normal variety. -/
private theorem exists_stein_birational_finite {k : Type u} [Field k]
    {W W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW] [IsIntegral W']
    [IsLocallyNoetherian W'] [IsNormal W'] (hW : IsNormalVariety k sW) (φ : W' ⟶ W)
    [IsProper φ] [Surjective φ] (hW' : IsNormalVariety k (φ ≫ sW))
    (hfin : letI := functionFieldMapAlgebra φ; Module.Finite W.functionField W'.functionField) :
    ∃ (W'' : Scheme.{u}) (p : W' ⟶ W'') (h : W'' ⟶ W), p ≫ h = φ ∧ IsProper p ∧
      IsBirationalMorphism p ∧ IsFinite h ∧ Surjective h ∧ IsNormalVariety k (h ≫ sW) := by
  haveI : AlgebraicGeometry.IsVariety k (φ ≫ sW) := hW'.1
  obtain ⟨W'', p, h, ⟨hS⟩, hP, hSurj, hiso, -, hFin, hvar, -, hnorm, -, -⟩ :=
    MMP.Resolution.Bridges.exists_steinFactorization_of_isVariety (φ ≫ sW) sW φ rfl
  have hcomp : p ≫ h = φ := hS.comp
  subst hcomp
  haveI : IsIntegral W'' := hvar.toIsIntegral
  haveI : IsNormal W'' := hnorm inferInstance
  haveI : LocallyOfFiniteType (h ≫ sW) := hvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType p := by
    haveI : LocallyOfFiniteType (p ≫ h ≫ sW) := by
      rw [← Category.assoc]; infer_instance
    exact locallyOfFiniteType_of_comp p (h ≫ sW)
  haveI : IsDominant p := inferInstance
  haveI hhs : Surjective h := ⟨fun w => by
    obtain ⟨x, rfl⟩ := Surjective.surj (f := p ≫ h) w
    exact ⟨p x, rfl⟩⟩
  haveI : IsDominant h := inferInstance
  haveI : IsDominant (p ≫ h) := inferInstance
  have hdim := topologicalKrullDim_eq_of_finite_functionField' (sW := sW) (p ≫ h) hfin
  letI : W.Over (Spec (.of k)) := ⟨sW⟩
  letI : W'.Over (Spec (.of k)) := ⟨(p ≫ h) ≫ sW⟩
  haveI : (p ≫ h).IsOver (Spec (.of k)) := ⟨rfl⟩
  haveI : LocallyOfFiniteType (W ↘ Spec (.of k)) := hW.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (W' ↘ Spec (.of k)) := hW'.1.toLocallyOfFiniteType
  haveI : QuasiCompact (W ↘ Spec (.of k)) := hW.1.toQuasiCompact
  haveI : QuasiCompact (W' ↘ Spec (.of k)) := hW'.1.toQuasiCompact
  have hgen : ∀ x : W', (p ≫ h) x = genericPoint W → x = genericPoint W' := fun x hx =>
    MMP.GenericCovering.eq_genericPoint_of_apply_eq_genericPoint (K := k) (p ≫ h) hdim hx
  have hbij : Function.Bijective (functionFieldMap p) :=
    ⟨RingHom.injective _, functionFieldMap_surjective_of_stein p h hiso hgen⟩
  exact ⟨W'', p, h, rfl, hP, isBirationalMorphism_of_functionFieldMap_bijective' p hbij,
    hFin, hhs, hvar, hnorm inferInstance⟩

/-- Pull-back of rational forms along `f` (generically finite, equal dimension) and then a
birational `g` is the pull-back along the composite. -/
private theorem pullbackRationalPluriForms_comp_of_dim_eq {k : Type u} [Field k] [CharZero k]
    {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z] {sX : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType sX] (f : Y ⟶ X) (g : Z ⟶ Y) [IsDominant f] [IsDominant g]
    [LocallyOfFiniteType (f ≫ sX)] {d : ℕ} (hX : topologicalKrullDim X = d)
    (hY : topologicalKrullDim Y = d) (hg : Function.Bijective (functionFieldMap g)) {m : ℤ}
    (τ : RationalPluriForms sX d m) :
    pullbackRationalPluriForms (f ≫ sX) g (pullbackRationalPluriForms sX f τ) =
      (pullbackRationalPluriForms sX (g ≫ f) τ : RationalPluriForms (g ≫ f ≫ sX) d m) := by
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldAlgebra (g ≫ f ≫ sX)
  let := functionFieldMapAlgebra f
  let := functionFieldMapAlgebra g
  let := functionFieldMapAlgebra (g ≫ f)
  have := isScalarTower_functionFieldMap sX f
  have := isScalarTower_functionFieldMap (f ≫ sX) g
  have : IsScalarTower k X.functionField Z.functionField :=
    isScalarTower_functionFieldMap sX (g ≫ f)
  have : IsScalarTower X.functionField Y.functionField Z.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply g f a).symm
  obtain ⟨ω0, hω0⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  have hd' : (Algebra.trdeg k Y.functionField).toNat = d :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := f ≫ sX) hY
  obtain ⟨ω1, hω1⟩ := exists_isPullbackGenerator_of_bijective (f ≫ sX) g hg hd'
  have hω' : IsPullbackGenerator Z.functionField
      (topFormsMap k X.functionField Y.functionField d ω0) :=
    MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω1 hω0.2.1 hω0.2.2
  exact MMP.Threefold.Mori.Helpers.pullbackForms_comp hω0 hω' τ

/-- The coefficients of an integral divisor `N` with `N = m G` as `ℚ`-divisors. -/
private theorem coeff_eq_of_toQDivisor_eq_smul' {X : Scheme.{u}} {N : Divisor X} {G : QDivisor X}
    {m : ℕ} (hN : Divisor.toQDivisor N = (m : ℤ) • G) (Γ : MMP.Mori.PrimeDivisor X) :
    (N.coeff Γ : ℝ) = m * (G.coeff Γ : ℝ) := by
  have h1 := congrArg (fun G : QDivisor X => G.coeff Γ) hN
  simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
    Int.cast_natCast] at h1
  exact_mod_cast h1

/-- **A boundary on an intermediate cover.** If `K + D` is `ℚ`-Cartier with pull-back `K' + D'`
along `p ≫ h`, then for every divisor `K''` on the intermediate cover there is `D''` with
`K'' + D''` the pull-back of `K + D` along `h`, and `p^*(K'' + D'') = K' + D'`. -/
private theorem exists_boundary_on_cover {W W'' W' : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral W''] [IsLocallyNoetherian W'']
    [IsNormal W''] [CompactSpace W''] [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W']
    [CompactSpace W'] (p : W' ⟶ W'') (h : W'' ⟶ W) [IsDominant p] [IsDominant h]
    {K : Divisor W} {D : QDivisor W} (hq : (Divisor.toQDivisor K + D).IsQCartier)
    (K'' : Divisor W'') {K' : Divisor W'} {D' : QDivisor W'}
    (hpull : ∃ hB, (Divisor.toQDivisor K + D).IsPullback (p ≫ h) hB
      (Divisor.toQDivisor K' + D')) :
    ∃ D'' : QDivisor W'',
      (∃ hB, (Divisor.toQDivisor K + D).IsPullback h hB (Divisor.toQDivisor K'' + D'')) ∧
      IsRCartierPullback p (Divisor.toRDivisor K'' + QDivisor.toRDivisor D'')
        (Divisor.toRDivisor K' + QDivisor.toRDivisor D') ∧
      IsCartierCombination (Divisor.toRDivisor K'' + QDivisor.toRDivisor D'') := by
  classical
  obtain ⟨hB, hP⟩ := hpull
  obtain ⟨m₀, hm₀, M, hM, hMc⟩ := hq.exists_pos
  have hm₀' : (m₀ : ℤ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hm₀r : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hBh : ∀ Z : irreducibleComponents W'',
      h (componentGenericPoint W'' Z) ∉ (Divisor.toQDivisor K + D).supp := fun Z hZ =>
    MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp h M Z
      (by rwa [← QDivisor.supp_eq_of_toQDivisor_eq hm₀' hM] at hZ)
  obtain ⟨B'', hB''⟩ := (hq.existsUnique_isPullback hBh).exists
  obtain ⟨M'', hM'', hMpb''⟩ := hB'' m₀ hm₀ M hM hMc
  obtain ⟨M', hM', hMpb'⟩ := hP m₀ hm₀ M hM hMc
  have hM''c : M''.IsCartier := hMpb''.isCartier hMc
  obtain ⟨X'', hX''⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant p hM''c
  have hcomp := Divisor.IsPullback.comp hMc hMpb'' hX'' (fun Z =>
    MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp (p ≫ h) M Z)
  have hXeq : X'' = M' := Divisor.IsPullback.eq hMc hcomp hMpb'
  subst hXeq
  have hco := fun {Z : Scheme.{u}} {G : QDivisor Z} {N : Divisor Z}
    (hN : Divisor.toQDivisor N = (m₀ : ℤ) • G) => coeff_eq_of_toQDivisor_eq_smul' hN
  set D'' : QDivisor W'' := B'' - Divisor.toQDivisor K'' with hD''
  have e : Divisor.toQDivisor K'' + D'' = B'' := by rw [hD'']; abel
  have eq1 : Divisor.toRDivisor K'' + QDivisor.toRDivisor D'' =
      ∑ j : Fin 1, (m₀ : ℝ)⁻¹ • Divisor.toRDivisor M'' := by
    ext Γ
    have h2 := hco hM'' Γ
    have h3 : (B''.coeff Γ : ℝ) = (K''.coeff Γ : ℝ) + (D''.coeff Γ : ℝ) := by
      have := congrArg (fun G : QDivisor W'' => G.coeff Γ) e
      simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at this
      rw [← this]; push_cast; ring
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor,
      Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    rw [h2]
    field_simp
    linarith
  have eq2 : Divisor.toRDivisor K' + QDivisor.toRDivisor D' =
      ∑ j : Fin 1, (m₀ : ℝ)⁻¹ • Divisor.toRDivisor X'' := by
    ext Γ
    have h2 := hco hM' Γ
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor,
      Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor]
    push_cast
    field_simp
  refine ⟨D'', ⟨hBh, e ▸ hB''⟩, ⟨1, fun _ => (m₀ : ℝ)⁻¹, fun _ => M'', fun _ => X'',
    fun _ => hM''c, eq1, fun _ => ⟨_, hX''⟩, eq2⟩, 1, fun _ => (m₀ : ℝ)⁻¹, fun _ => M'',
    fun _ => hM''c, ?_⟩
  simpa only [toRDivisor_eq_mapCoeffs] using eq1

/-! #### The dictionary between the two log discrepancies -/

section Dictionary

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A datum computing the discrepancy `a_ω(E, B)`, with `div(ω)` a canonical divisor, computes
the log discrepancy `1 + a_ω(E, B)`. -/
private theorem isLogDiscrepancy_one_add_of_isDiscrepancyWith' {n : ℕ} {B : RDivisor X}
    {ω : RationalPluriForms sX n 1} {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X}
    {E : ProperDivisorOver k sX} {a : ℝ} (hK : (divisorOfForm ω).IsCanonicalDivisor sX n)
    (h : IsDiscrepancyWith sX n B ω r L E a) :
    MMP.Intersection.IsLogDiscrepancy sX n B E.toDivisorOver (1 + a) := by
  obtain ⟨hX, -, hω0, hLc, hsum, L', hpb, rfl⟩ := h
  refine ⟨hX, E.isProper, ω, hω0, ⟨divisorOfForm ω, hK, fun Γ => rfl⟩, m, r, L, L', hLc,
    fun Γ => ?_, hpb, by ring⟩
  simpa only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm,
    coeff_sum_smul_toRDivisor] using congrArg (fun D : RDivisor X => D.coeff Γ) hsum

/-- Every presentation of `div(ω) + B` by Cartier divisors computes a discrepancy on every
proper model. -/
private theorem exists_isDiscrepancyWith' (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {B : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω0 : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + B = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX) : ∃ a, IsDiscrepancyWith sX n B ω r L E a := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : CompactSpace E.Y := by
    have := E.isNormalVariety.1
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨(E.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * ((L' j).coeff E.E : ℝ), hX, hn, hω0,
    hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- A discrepancy computed with a fixed canonical divisor `K` gives the log discrepancy of any
proper model of the valuation. -/
private theorem isLogDiscrepancy_of_isDiscrepancy' [PerfectField k] {n : ℕ} {K : Divisor X}
    {B : RDivisor X} {E : ProperDivisorOver k sX} {a : ℝ}
    (h : IsDiscrepancy sX n K B E.valuation a) :
    MMP.Intersection.IsLogDiscrepancy sX n B E.toDivisorOver (1 + a) := by
  obtain ⟨hK, -, -, E', ω, m, r, L, hv, rfl, hw⟩ := h
  obtain ⟨hX, hn, hω0, hLc, hsum, -⟩ := id hw
  obtain ⟨c, hc⟩ := exists_isDiscrepancyWith' hX hn hω0 hLc hsum E
  obtain rfl := hc.eq hw hv.symm
  exact isLogDiscrepancy_one_add_of_isDiscrepancyWith' hK hc

/-- `Flips.IsLogDiscrepancy` of the valuation of a proper model gives the log discrepancy
of that model. -/
private theorem isLogDiscrepancy_intersection_of_flips [PerfectField k] {n : ℕ} {K : Divisor X}
    {B : RDivisor X} {E : ProperDivisorOver k sX} {b : ℝ}
    (h : IsLogDiscrepancy sX n K B E.valuation b) :
    MMP.Intersection.IsLogDiscrepancy sX n B E.toDivisorOver b := by
  obtain ⟨a, ha, rfl⟩ := h
  exact isLogDiscrepancy_of_isDiscrepancy' ha

end Dictionary

/-! #### Comparison of log discrepancies along the Stein factorization -/

section Comp

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
  (hf : IsBirationalMorphism f) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]

/-- The divisor `(Y', f ∘ g, E)` over `X` of a divisor `(Y', g, E)` over `Y`. -/
private def compDivisorOver' (E : ProperDivisorOver k (f ≫ sX)) :
    ProperDivisorOver k sX where
  Y := E.Y
  f := E.f ≫ f
  isNormalVariety := by
    have h := E.isNormalVariety
    rwa [← Category.assoc] at h
  isBirationalMorphism := by
    haveI := E.isIntegral
    haveI := E.isProper
    exact isBirationalMorphism_comp_of_isBirational f E.f
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hf)
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism E.isBirationalMorphism)
  E := E.E
  isProper := by
    haveI := E.isProper
    infer_instance

/-- The valuation of the composite divisor over `X` is `ord_E ∘ f^*`. -/
private theorem compDivisorOver'_valuation (E : ProperDivisorOver k (f ≫ sX)) :
    haveI : IsDominant f := hf.isDominant
    (compDivisorOver' f hf E).valuation = E.valuation.comap (functionFieldMap f) := by
  haveI : IsDominant f := hf.isDominant
  haveI := E.isIntegral
  haveI := E.isDominant
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  ext a
  change E.E.divisorialValuation _ = E.E.divisorialValuation _
  congr 1
  exact (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply E.f f a).symm

end Comp

/-- **Forward direction of the log discrepancy comparison.** -/
private theorem isLogDiscrepancy_forward {k : Type u} [Field k] [CharZero k]
    {W W'' W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} (h : W'' ⟶ W) (p : W' ⟶ W'')
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    [IsIntegral W''] [IsLocallyNoetherian W''] [IsNormal W''] [CompactSpace W'']
    [LocallyOfFiniteType (h ≫ sW)] [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W']
    [CompactSpace W'] [LocallyOfFiniteType ((p ≫ h) ≫ sW)] [IsProper p] [IsFinite h]
    [Surjective h] [IsDominant p] [IsDominant h]
    (hW : IsNormalVariety k sW) (hW'' : IsNormalVariety k (h ≫ sW))
    (hW' : IsNormalVariety k ((p ≫ h) ≫ sW)) (hpb : IsBirationalMorphism p)
    {n : ℕ} (hn : topologicalKrullDim W = n) (hn'' : topologicalKrullDim W'' = n)
    (hn' : topologicalKrullDim W' = n) {Ω : RationalPluriForms sW n 1} (hΩ : Ω ≠ 0)
    {D : QDivisor W} {D' : QDivisor W'}
    (hq : (Divisor.toQDivisor (divisorOfForm Ω) + D).IsQCartier)
    (hpull : ∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + D).IsPullback (p ≫ h) hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sW (p ≫ h) Ω)) + D'))
    (E' : ProperDivisorOver k ((p ≫ h) ≫ sW)) {v : Valuation W.functionField ℤᵐ⁰}
    (hv : MMP.Intersection.IsNormalizedDivisorialValuation k sW v) {e : ℕ}
    (he : ∀ g : W.functionField, E'.valuation (functionFieldMap (p ≫ h) g) = v g ^ e) {b : ℝ}
    (hb : IsLogDiscrepancy sW n (divisorOfForm Ω) (QDivisor.toRDivisor D) v b) :
    IsLogDiscrepancy ((p ≫ h) ≫ sW) n (divisorOfForm (pullbackRationalPluriForms sW (p ≫ h) Ω))
      (QDivisor.toRDivisor D') E'.valuation (e * b) := by
  classical
  haveI : IsDominant (p ≫ h) := inferInstance
  have hΩ'' : pullbackRationalPluriForms sW h Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq' h hn hn'' hΩ
  have hbij := hpb.functionFieldMap_bijective
  have hd'' : (letI := functionFieldAlgebra (h ≫ sW)
      (Algebra.trdeg k W''.functionField).toNat = n) :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq hn''
  have hΩ' : pullbackRationalPluriForms (h ≫ sW) p (pullbackRationalPluriForms sW h Ω) ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero p hbij hd'' hΩ''
  have hC1 := pullbackRationalPluriForms_comp_of_dim_eq (sX := sW) h p hn hn'' hbij Ω
  have hKeq : divisorOfForm (pullbackRationalPluriForms (h ≫ sW) p
      (pullbackRationalPluriForms sW h Ω)) =
      divisorOfForm (pullbackRationalPluriForms sW (p ≫ h) Ω) := by
    rw [hC1]; rfl
  have hK'' : (divisorOfForm (pullbackRationalPluriForms sW h Ω)).IsCanonicalDivisor
      (h ≫ sW) n := isCanonicalDivisor_divisorOfForm' hW'' hn'' hΩ''
  have hW'a : IsNormalVariety k (p ≫ h ≫ sW) := hW'
  have hK' : (divisorOfForm (pullbackRationalPluriForms (h ≫ sW) p
      (pullbackRationalPluriForms sW h Ω))).IsCanonicalDivisor (p ≫ h ≫ sW) n :=
    isCanonicalDivisor_divisorOfForm' hW'a hn' hΩ'
  obtain ⟨D'', ⟨hB'', hpullh⟩, hRC, hKD''⟩ :=
    exists_boundary_on_cover p h hq (divisorOfForm (pullbackRationalPluriForms sW h Ω)) hpull
  rw [← hKeq] at hRC
  obtain ⟨Dv, hDv, rfl⟩ := hv
  let Ev : ProperDivisorOver k sW := ⟨Dv, hDv⟩
  have hInt : MMP.Intersection.IsLogDiscrepancy sW n (QDivisor.toRDivisor D)
      Ev.toDivisorOver b := isLogDiscrepancy_intersection_of_flips (E := Ev) hb
  let E'' : ProperDivisorOver k (p ≫ h ≫ sW) := E'
  let F := compDivisorOver' p hpb E''
  have hFval : F.valuation = E'.valuation.comap (functionFieldMap p) :=
    compDivisorOver'_valuation p hpb E''
  have he'' : ∀ g : W.functionField, F.valuation (functionFieldMap h g) = Dv.valuation g ^ e := by
    intro g
    rw [hFval]
    change E'.valuation (functionFieldMap p (functionFieldMap h g)) = _
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply p h g]
    exact he g
  have hfin := MMP.Intersection.isLogDiscrepancy_natCast_mul_of_isFinite sW h hW'' hΩ
    (KX := divisorOfForm Ω) (fun Γ => coeff_divisorOfForm Ω Γ)
    (KY := divisorOfForm (pullbackRationalPluriForms sW h Ω))
    (fun Γ => coeff_divisorOfForm _ Γ) hq ⟨hB'', hpullh⟩ (D := Ev.toDivisorOver)
    (D' := F.toDivisorOver) F.isProper he'' hInt
  have hdisc := MMP.Fourfold.isDiscrepancy_of_isLogDiscrepancy hW'' hK'' hKD''
    (E := F) hfin
  rw [hFval] at hdisc
  have hcrep := (isDiscrepancy_comap_functionFieldMap_iff hW'' hΩ'' hK'' hKD'' p hW'a hpb hRC
    hK' E'' (e * b - 1)).mp hdisc
  refine ⟨e * b - 1, ?_, by ring⟩
  rw [← hKeq]
  exact hcrep

/-- A `ℚ`-Cartier `ℚ`-divisor is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isQCartier' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {B : QDivisor X} (hB : B.IsQCartier) :
    IsCartierCombination (QDivisor.toRDivisor B) := by
  obtain ⟨m₀, hm₀, M, hM, hMc⟩ := hB.exists_pos
  have hm₀r : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have key : QDivisor.toRDivisor B = ∑ j : Fin 1, (m₀ : ℝ)⁻¹ • Divisor.toRDivisor M := by
    ext Γ
    have h1 := congrArg (fun G : QDivisor X => G.coeff Γ) hM
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
      Int.cast_natCast] at h1
    have h2 : (M.coeff Γ : ℝ) = m₀ * (B.coeff Γ : ℝ) := by exact_mod_cast h1
    simp only [QDivisor.coeff_toRDivisor, Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
    rw [h2]
    field_simp
  exact ⟨1, fun _ => (m₀ : ℝ)⁻¹, fun _ => M, fun _ => hMc, by
    simpa only [toRDivisor_eq_mapCoeffs] using key⟩

/-- **Core comparison of log discrepancies.** For a proper generically finite surjection
`φ : W' ⟶ W` of normal varieties and a divisor `E'` over `W'`, there are `e ≥ 1` and a
divisorial valuation `v` of `k(W)` with `ord_{E'} ∘ φ^* = v ^ e`, and `b` is the log discrepancy
of `v` over `W` if and only if `e b` is that of `ord_{E'}` over `W'`. -/
private theorem core_comparison {k : Type u} [Field k] [CharZero k]
    {W W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} (φ : W' ⟶ W)
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W'] [CompactSpace W']
    [LocallyOfFiniteType (φ ≫ sW)] [IsProper φ] [Surjective φ] [IsDominant φ]
    (hW : IsNormalVariety k sW) (hW' : IsNormalVariety k (φ ≫ sW))
    (hfin : letI := functionFieldMapAlgebra φ; Module.Finite W.functionField W'.functionField)
    {n : ℕ} {Ω : RationalPluriForms sW n 1} (hΩ : topologicalKrullDim W = n → Ω ≠ 0)
    {D : QDivisor W} {D' : QDivisor W'}
    (hq : (Divisor.toQDivisor (divisorOfForm Ω) + D).IsQCartier)
    (hpull : ∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + D).IsPullback φ hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sW φ Ω)) + D'))
    (E' : ProperDivisorOver k (φ ≫ sW)) :
    ∃ (v : Valuation W.functionField ℤᵐ⁰) (e : ℕ), 0 < e ∧
      MMP.Intersection.IsNormalizedDivisorialValuation k sW v ∧
      (∀ g : W.functionField, E'.valuation (functionFieldMap φ g) = v g ^ e) ∧
      ∀ b : ℝ, IsLogDiscrepancy sW n (divisorOfForm Ω) (QDivisor.toRDivisor D) v b ↔
        IsLogDiscrepancy (φ ≫ sW) n (divisorOfForm (pullbackRationalPluriForms sW φ Ω))
          (QDivisor.toRDivisor D') E'.valuation (e * b) := by
  classical
  obtain ⟨W'', p, h, hph, hP, hpb, hFin, hSurj, hvar⟩ :=
    exists_stein_birational_finite hW φ hW' hfin
  subst hph
  haveI := hP
  haveI := hFin
  haveI := hSurj
  haveI : IsIntegral W'' := hvar.1.toIsIntegral
  haveI : IsNormal W'' := hvar.2
  haveI : LocallyOfFiniteType (h ≫ sW) := hvar.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W'' := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sW)
  haveI : CompactSpace W'' := by
    haveI := hvar.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (h ≫ sW)
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant h := inferInstance
  have hdim' : topologicalKrullDim W' = topologicalKrullDim W :=
    topologicalKrullDim_eq_of_finite_functionField' (sW := sW) (p ≫ h) hfin
  have hW'a : IsNormalVariety k (p ≫ h ≫ sW) := hW'
  have hdim'' : topologicalKrullDim W'' = topologicalKrullDim W' := by
    haveI : AlgebraicGeometry.IsVariety k (h ≫ sW) := hvar.1
    haveI : AlgebraicGeometry.IsVariety k ((p ≫ h) ≫ sW) := hW'.1
    haveI : MMP.Mori.IsVariety k (p ≫ h ≫ sW) := hW'a.1
    exact MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism (h ≫ sW) (p ≫ h ≫ sW)
      hpb
  let E'' : ProperDivisorOver k (p ≫ h ≫ sW) := E'
  let F := compDivisorOver' p hpb E''
  have hFval : F.valuation = E'.valuation.comap (functionFieldMap p) :=
    compDivisorOver'_valuation p hpb E''
  obtain ⟨v, hv, e, he0, hev⟩ := MMP.Fourfold.exists_isNormalizedDivisorialValuation_comap_eq_pow
    k sW h hW.1 hvar.1 F.valuation ⟨F.toDivisorOver, F.isProper, rfl⟩
  have hvφ : ∀ g : W.functionField, E'.valuation (functionFieldMap (p ≫ h) g) = v g ^ e := by
    intro g
    rw [← hev g, hFval]
    change _ = E'.valuation (functionFieldMap p (functionFieldMap h g))
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply p h g]
  refine ⟨v, e, he0, hv, hvφ, fun b => ⟨fun hb => ?_, fun hb' => ?_⟩⟩
  · obtain ⟨a, ⟨hK, -⟩, -⟩ := id hb
    have hn := hK.topologicalKrullDim_eq
    have hn' : topologicalKrullDim W' = n := hdim'.trans hn
    exact isLogDiscrepancy_forward h p hW hvar hW' hpb hn (hdim''.trans hn') hn' (hΩ hn) hq
      hpull E' hv hvφ hb
  · obtain ⟨a', ⟨hK', -⟩, -⟩ := id hb'
    have hn' : topologicalKrullDim W' = n := hK'.topologicalKrullDim_eq
    have hn : topologicalKrullDim W = n := hdim'.symm.trans hn'
    have hn'' : topologicalKrullDim W'' = n := hdim''.trans hn'
    have hK : (divisorOfForm Ω).IsCanonicalDivisor sW n :=
      isCanonicalDivisor_divisorOfForm' hW hn (hΩ hn)
    have hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm Ω) +
        QDivisor.toRDivisor D) := by
      have := isCartierCombination_of_isQCartier' hq
      simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using this
    obtain ⟨Dv, hDv, hvD⟩ := id hv
    obtain ⟨b₀, hb₀⟩ :=
      Helpers_lem_bcv_lc_combination_non_klt_centres.exists_isLogDiscrepancy_of_canonical
        hW hK hKD (⟨Dv, hDv⟩ : ProperDivisorOver k sW)
    have hb₀' : IsLogDiscrepancy sW n (divisorOfForm Ω) (QDivisor.toRDivisor D) v b₀ := by
      rw [hvD]
      exact hb₀
    have hf := isLogDiscrepancy_forward h p hW hvar hW' hpb hn hn'' hn' (hΩ hn) hq hpull E' hv
      hvφ hb₀'
    obtain ⟨a₁, ha₁, hb₁⟩ := hf
    obtain ⟨a₂, ha₂, hb₂⟩ := hb'
    have hae := MMP.Flips.IsDiscrepancy.eq ha₁ ha₂
    have he0' : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
    obtain rfl : b = b₀ := mul_left_cancel₀ he0' (by linarith)
    exact hb₀'

end ProperDivisorOver

/-- The `ℝ`-divisor of a `ℚ`-divisor plus a rational multiple of a divisor. -/
private theorem toRDivisor_add_smul_toQDivisor {X : Scheme.{u}} (G : QDivisor X) (P : Divisor X)
    (r : ℕ) : QDivisor.toRDivisor (G + (r : ℚ)⁻¹ • Divisor.toQDivisor P) =
      (1 : ℝ) • QDivisor.toRDivisor G + (r : ℝ)⁻¹ • Divisor.toRDivisor P := by
  ext E
  simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_add,
    DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, Divisor.coeff_toRDivisor,
    smul_eq_mul]
  push_cast
  ring

private theorem zero_le_ceil_of_neg_one_lt {a : ℝ} (h : -1 < a) : 0 ≤ ⌈a⌉ := by
  have : (-1 : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast h)
  omega

/-- **Base change of klt-trivial fibrations.** Let `f : (X, B) → Y` be a klt-trivial fibration
over a field of characteristic zero with the form `Ω` and the data `(r, φ, D)`, and let
`α : Y' ⟶ Y` be a proper, dominant, generically finite morphism of `k`-varieties from a normal
variety `Y'`. If `f' : (X', B') → Y'`, with `ν_X : X' ⟶ X` and the data `(ν_X^* φ, α^* D)`, is the
fibration induced by `α`, then `f'`, with the form `ν_X^* Ω` and the data
`(r, ν_X^* φ, α^* D)`, is a klt-trivial fibration. -/
@[mmp "lem_cbf_induced_klt_trivial"]
public theorem IsKltTrivialFibration.of_isInducedFibration {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D)
    {Y' : Scheme.{u}} {sY' : Y' ⟶ Spec (.of k)} [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] (hY' : IsNormalVariety k sY') {α : Y' ⟶ Y} (hαs : α ≫ sY = sY')
    [IsProper α] [IsDominant α]
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {f' : X' ⟶ Y'}
    [IsDominant f'] {B' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (hind : IsInducedFibration sX f α n Ω (QDivisor.toRDivisor B) φ D νX f'
      (QDivisor.toRDivisor B') φ' D') :
    IsKltTrivialFibration (νX ≫ sX) sY' f' n (pullbackRationalPluriForms sX νX Ω) B' r φ'
      D' := by
  classical
  obtain ⟨hc, hXv, hYv, hΩ, hK, hKB, hr, hDq, ⟨hD0, hpb⟩, hC1, hC2⟩ := h
  obtain ⟨hZ, e, hν, hf', hRC, hφ', hDα, hpbα⟩ := id hind
  have hcomm : νX ≫ f = f' ≫ α := by
    rw [hν, hf']
    simp only [Category.assoc, pullback.condition]
  have hsX : f ≫ sY = sX := hc.comp_eq
  have hcontr : IsContraction k sY' (νX ≫ sX) f' := by
    have h0 := hind.isContraction hc hY'.1
    have h1 : f' ≫ sY' = νX ≫ sX := by
      rw [← hαs, ← hsX, ← Category.assoc, ← hcomm, Category.assoc]
    rwa [h1] at h0
  have hX'v : IsNormalVariety k (νX ≫ sX) := ⟨hcontr.isVariety_source, inferInstance⟩
  obtain ⟨hprop, hsurj, hfin⟩ := hind.isProper_surjective_finite_functionField hc hα
  haveI := hprop
  haveI := hsurj
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hn' : topologicalKrullDim X' = n :=
    (topologicalKrullDim_eq_of_finite_functionField' (sW := sX) νX hfin).trans hn
  have hΩ' : pullbackRationalPluriForms sX νX Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq' νX hn hn' hΩ
  have hK' := isCanonicalDivisor_divisorOfForm' hX'v hn' hΩ'
  have hRC' : IsRCartierPullback νX
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + B))
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
        + B')) := by
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using hRC
  obtain ⟨hB1, hpull1, hq1⟩ := exists_isPullback_of_isRCartierPullback νX hKB hRC'
  have hD'q : D'.IsQCartier := isQCartier_of_isPullback hDq hpbα
  have hP2q := isQCartier_of_isPullback hDq hpb
  have hprinc : IsRCartierPullback νX (Divisor.toRDivisor (principalDivisor φ))
      (Divisor.toRDivisor (principalDivisor φ')) := by
    have hp := Divisor.isPullback_principalDivisor_functionFieldMap νX φ
    rw [hφ']
    exact ⟨1, fun _ => 1, fun _ => principalDivisor φ, fun _ => principalDivisor _,
      fun _ => Divisor.isCartier_principalDivisor φ, by simp, fun _ => ⟨_, hp⟩, by simp⟩
  have hRC2 : IsRCartierPullback νX
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + B +
        (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor φ)))
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
        + B' + (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor φ'))) := by
    rw [toRDivisor_add_smul_toQDivisor, toRDivisor_add_smul_toQDivisor]
    exact hRC'.smul_add_smul hprinc 1 (r : ℝ)⁻¹
  obtain ⟨hB2, hpull2, -⟩ := exists_isPullback_of_isRCartierPullback νX hP2q hRC2
  have hcompν := QDivisor.IsPullback.comp hpb hpull2
    (fun Z => notMem_supp_of_isDominant (νX ≫ f) D Z)
  obtain ⟨hD', hpullf'⟩ := isPullback_of_comp_eq νX f α f' hcomm hDq hpbα hcompν
  have hcommFF : ∀ a₀ : Y.functionField, functionFieldMap νX (functionFieldMap f a₀) =
      functionFieldMap f' (functionFieldMap α a₀) := fun a₀ => by
    have hcg := MMP.Positivity.DivisorOver.functionFieldMap_congr hcomm
    calc functionFieldMap νX (functionFieldMap f a₀) = functionFieldMap (νX ≫ f) a₀ :=
          MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply νX f a₀
      _ = functionFieldMap (f' ≫ α) a₀ := by rw [hcg]
      _ = functionFieldMap f' (functionFieldMap α a₀) :=
          (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply f' α a₀).symm
  have hcond1 : ∀ E' : ProperDivisorOver k (νX ≫ sX),
      f' (E'.f E'.E.genericPoint) = genericPoint Y' → ∀ a : ℝ,
        IsDiscrepancy (νX ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
          (QDivisor.toRDivisor B') E'.valuation a → -1 < a := by
    intro E' hE' a ha
    obtain ⟨v, e, he0, hv, hvφ, hiff⟩ := ProperDivisorOver.core_comparison νX hXv hX'v hfin
      (fun _ => hΩ) hKB ⟨hB1, hpull1⟩ E'
    obtain ⟨Dv, hDv, hvD⟩ := hv
    let E₁ : ProperDivisorOver k sX := ⟨Dv, hDv⟩
    have hE₁v : E₁.valuation = v := hvD.symm
    have hdom : f (E₁.f E₁.E.genericPoint) = genericPoint Y := by
      refine divisorOver_center_eq_genericPoint_of_valuation_eq_one E₁.toDivisorOver f ?_
      intro a₀ ha₀
      have hα0 : functionFieldMap α a₀ ≠ 0 := fun h0 =>
        ha₀ ((map_eq_zero_iff _ (functionFieldMap α).injective).mp h0)
      have h1 := divisorOver_valuation_functionFieldMap_eq_one E'.toDivisorOver f' hE' hα0
      have h3 : E'.valuation (functionFieldMap νX (functionFieldMap f a₀)) = 1 := by
        rw [hcommFF a₀]
        exact h1
      rw [hvφ] at h3
      show E₁.valuation (functionFieldMap f a₀) = 1
      rw [hE₁v]
      exact (pow_eq_one_iff_left he0.ne').mp h3
    have hlog : IsLogDiscrepancy (νX ≫ sX) n
        (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) (QDivisor.toRDivisor B')
        E'.valuation (1 + a) := ⟨a, ha, rfl⟩
    have hepos : (0 : ℝ) < e := by exact_mod_cast he0
    have hb := (hiff ((1 + a) / e)).mpr (by
      rw [mul_div_cancel₀ _ hepos.ne']; exact hlog)
    obtain ⟨a₁, ha₁, hb₁⟩ := hb
    have ha₁' : -1 < a₁ := hC1 E₁ hdom a₁ (by rw [hE₁v]; exact ha₁)
    have h4 : 0 < (1 + a) / e := by rw [hb₁]; linarith
    have := (div_pos_iff_of_pos_right hepos).mp h4
    linarith
  refine ⟨hcontr, hX'v, hY', hΩ', hK', hq1, hr, hD'q, ⟨hD', hpullf'⟩, hcond1, ?_⟩
  have hone : ∀ E : ProperDivisorOver k sX, f (E.f E.E.genericPoint) = genericPoint Y →
      ∀ a : ℝ, IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) E.valuation a →
        0 ≤ ⌈a⌉ := fun E hE a ha => zero_le_ceil_of_neg_one_lt (hC1 E hE a ha)
  have hone' : ∀ E' : ProperDivisorOver k (νX ≫ sX),
      f' (E'.f E'.E.genericPoint) = genericPoint Y' → ∀ a : ℝ,
        IsDiscrepancy (νX ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
          (QDivisor.toRDivisor B') E'.valuation a → 0 ≤ ⌈a⌉ :=
    fun E' hE' a ha => zero_le_ceil_of_neg_one_lt (hcond1 E' hE' a ha)
  have hSXone : (1 : X.functionField) ∈ {c : X.functionField | ∀ E : ProperDivisorOver k sX,
      f (E.f E.E.genericPoint) = genericPoint Y → ∀ a : ℝ,
        IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) E.valuation a →
          E.valuation c ≤ WithZero.exp ⌈a⌉} := by
    intro E hE a ha
    rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact hone E hE a ha
  have hSX'one : (1 : X'.functionField) ∈ {c : X'.functionField |
      ∀ E' : ProperDivisorOver k (νX ≫ sX), f' (E'.f E'.E.genericPoint) = genericPoint Y' →
        ∀ a : ℝ, IsDiscrepancy (νX ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
          (QDivisor.toRDivisor B') E'.valuation a → E'.valuation c ≤ WithZero.exp ⌈a⌉} := by
    intro E' hE' a ha
    rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact hone' E' hE' a ha
  letI : Algebra Y'.functionField X'.functionField := functionFieldMapAlgebra f'
  refine finrank_span_eq_one_of hSX'one ?_
  intro c hcS
  subst hsX
  subst hαs
  letI : Algebra Y.functionField X.functionField := functionFieldMapAlgebra f
  letI : Algebra Y.functionField Y'.functionField := functionFieldMapAlgebra α
  letI : Algebra X.functionField X'.functionField := functionFieldMapAlgebra νX
  letI : Algebra k Y.functionField := functionFieldAlgebra sY
  letI : Algebra k X.functionField := functionFieldAlgebra (f ≫ sY)
  letI : Algebra k Y'.functionField := functionFieldAlgebra (α ≫ sY)
  letI : Algebra k X'.functionField := functionFieldAlgebra (νX ≫ f ≫ sY)
  haveI : IsScalarTower k Y.functionField X.functionField := isScalarTower_functionFieldMap sY f
  haveI : IsScalarTower k Y.functionField Y'.functionField := isScalarTower_functionFieldMap sY α
  haveI : IsScalarTower k X.functionField X'.functionField :=
    isScalarTower_functionFieldMap (f ≫ sY) νX
  haveI : Module.Finite Y.functionField Y'.functionField := hα
  haveI : CharZero Y.functionField :=
    charZero_of_injective_algebraMap (algebraMap k Y.functionField).injective
  haveI : Algebra.IsSeparable Y.functionField Y'.functionField :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hdomf', hex⟩ := hind.exists_ringEquiv_tensorProduct_functionField hc hα
  obtain ⟨e, he⟩ : ∃ e : X.functionField ⊗[Y.functionField] Y'.functionField ≃+*
      X'.functionField, ∀ (a : X.functionField) (m : Y'.functionField),
      e (a ⊗ₜ[Y.functionField] m) = algebraMap X.functionField X'.functionField a *
        algebraMap Y'.functionField X'.functionField m := hex
  let b := Module.finBasis Y.functionField Y'.functionField
  have hcK : ∀ i, ∃ a : Y.functionField, algebraMap Y.functionField X.functionField a =
      (Algebra.TensorProduct.basis X.functionField b).repr (e.symm c) i := by
    intro i
    refine exists_algebraMap_eq_of_finrank_span_eq_one hSXone hC2 ?_
    intro E hE a ha
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (hone E hE a ha)
    rw [hN]
    obtain ⟨g, hg⟩ := divisorOver_exists_valuation_eq_exp_neg_one E.toDivisorOver
    have hF : ∀ a₀ : Y.functionField, a₀ ≠ 0 →
        E.valuation (algebraMap Y.functionField X.functionField a₀) = 1 := fun a₀ ha₀ =>
      divisorOver_valuation_functionFieldMap_eq_one E.toDivisorOver f hE ha₀
    have hS := divisorOver_exists_essFiniteType_range E.toDivisorOver
    have hO := InducedKlt.essFiniteType_intAlg (k := k) (v := E.valuation) (hF := hF) hS
    obtain ⟨W, hW1, hW2⟩ := InducedKlt.exists_valuation_family e hg he hO
    have hcw : ∀ w ∈ W, w c ≤ WithZero.exp (N : ℤ) := by
      intro w hw
      obtain ⟨hwg, hwM, hwK, hSw⟩ := hW1 w hw
      have hwv : ∀ x : X.functionField,
          w (algebraMap X.functionField X'.functionField x) = E.valuation x := by
        have h1 := InducedKlt.eq_of_le_one_of_eq E.valuation hg
          (v' := w.comap (algebraMap X.functionField X'.functionField)) hwg hwK
        intro x
        exact congrArg (fun u : Valuation X.functionField ℤᵐ⁰ => u x) h1
      have hle : ∀ a₀ : X.presheaf.stalk (E.f E.E.genericPoint),
          w (functionFieldMap νX (algebraMap _ X.functionField a₀)) ≤ 1 := fun a₀ => by
        change w (algebraMap X.functionField X'.functionField _) ≤ 1
        rw [hwv]
        exact divisorOver_valuation_algebraMap_stalk_le_one E.toDivisorOver a₀
      have hlt : ∀ a₀ ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (E.f E.E.genericPoint)),
          w (functionFieldMap νX (algebraMap _ X.functionField a₀)) < 1 := fun a₀ ha₀ => by
        change w (algebraMap X.functionField X'.functionField _) < 1
        rw [hwv]
        exact divisorOver_valuation_algebraMap_stalk_lt_one E.toDivisorOver a₀ ha₀
      obtain ⟨D, hDv⟩ := exists_properDivisorOver_valuation_eq hXv.1 νX hX'v.1 w hSw
        ⟨_, hwg⟩ (E.f E.E.genericPoint) hle hlt
      have hDdom : f' (D.f D.E.genericPoint) = genericPoint Y' := by
        refine divisorOver_center_eq_genericPoint_of_valuation_eq_one D.toDivisorOver f' ?_
        intro a₀ ha₀
        show D.valuation (functionFieldMap f' a₀) = 1
        rw [hDv]
        exact hwM a₀ ha₀
      obtain ⟨v₁, e₁, he₁, hv₁, hvφ₁, hiff₁⟩ := ProperDivisorOver.core_comparison νX hXv hX'v
        hfin (fun _ => hΩ) hKB ⟨hB1, hpull1⟩ D
      have hvE : ∀ x : X.functionField, E.valuation x = v₁ x ^ e₁ := fun x => by
        rw [← hvφ₁ x, hDv]; exact (hwv x).symm
      have he1 : e₁ = 1 := InducedKlt.eq_one_of_forall_eq_pow E.valuation hg hvE
      have hv₁E : v₁ = E.valuation := by
        ext x; rw [hvE x, he1, pow_one]
      have hlogE : IsLogDiscrepancy (f ≫ sY) n (divisorOfForm Ω) (QDivisor.toRDivisor B)
          v₁ (1 + a) := by
        rw [hv₁E]; exact ⟨a, ha, rfl⟩
      obtain ⟨a', ha', hb'⟩ := (hiff₁ (1 + a)).mp hlogE
      rw [he1] at hb'
      have haa : a' = a := by push_cast at hb'; linarith
      have hDisc : IsDiscrepancy (νX ≫ f ≫ sY) n
          (divisorOfForm (pullbackRationalPluriForms (f ≫ sY) νX Ω))
          (QDivisor.toRDivisor B') D.valuation a := by
        rw [← haa]; exact ha'
      have := hcS D hDdom a hDisc
      rw [hDv, hN] at this
      exact this
    exact InducedKlt.coeff_bound e b he hg W (fun w hw => (hW1 w hw).1) hW2 c N hcw i
  choose a ha using hcK
  refine ⟨∑ i, algebraMap Y.functionField Y'.functionField (a i) * b i, ?_⟩
  conv_rhs => rw [InducedKlt.sum_repr_eq e b he c]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← ha i]
  have hF : algebraMap X.functionField X'.functionField (algebraMap Y.functionField X.functionField
      (a i)) = algebraMap Y'.functionField X'.functionField (algebraMap Y.functionField
      Y'.functionField (a i)) := hcommFF (a i)
  rw [hF]

end MMP.Flips
