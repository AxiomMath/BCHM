module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SNC
public import MMP.RingTheory.KrullDimension.LocalizationQuotient

/-!
# Coordinate functions form part of a regular system of parameters

Let `k` be a field, `ι` a finite index set for the variables, and `S, J ⊆ ι`. Let
`R = k[x_i : i ∉ S][x_i^{±1} : i ∈ S]` be the localization of the polynomial ring `k[x_i : i ∈ ι]`
away from `∏_{i ∈ S} x_i`. If `𝔮` is a prime of `R` containing the variables `x_j` for `j ∈ J`,
then the images of the `x_j` (`j ∈ J`) in `R_𝔮` form part of a regular system of parameters of
`R_𝔮` (`Mori.IsRegularSystemOfParameters`), i.e. of a family of `dim R_𝔮` elements generating
the maximal ideal.

## Main results

* `exists_isRegularSystemOfParameters_extending_X`: the coordinates `x_j` with `x_j ∈ 𝔮` extend
  to a regular system of parameters of `R_𝔮`.

## Implementation notes

The statement is made over an arbitrary field `k`, with the variables indexed by an arbitrary
finite type `ι` and the inverted ones forming a finset `S`. The ring `R` is any `k[x]`-algebra
satisfying `IsLocalization.Away (∏ i ∈ S, X i)`, and `R_𝔮` is any `R`-algebra satisfying
`IsLocalization.AtPrime`. No hypothesis `J ⊆ ι \ S` is needed: it follows from `x_j ∈ 𝔮` for
`j ∈ J`, since the `x_i` with `i ∈ S` are units of `R`. That the `x_j` form part of the regular
system of parameters is expressed by an embedding `J ↪ Fin n` into its index set.

The localization `R_𝔮` is also the localization of the polynomial ring `k[x_i : i ∈ ι]` at the
contraction of `𝔮`, so the inverted variables play no role. The proof kills the variables `x_j`
(`j ∈ J`) by a retraction of `k[x_i : i ∈ ι]` onto the polynomial ring in the remaining variables,
takes a regular system of parameters of the corresponding localization of that ring, and appends
the `x_j`; the dimension formula `ringKrullDim_localization_add_ringKrullDim_quotient` for finite
type domains over a field shows that this family has the right length.
-/

namespace MMP

open MvPolynomial IsLocalRing

section Auxiliary

open Classical

variable {k : Type*} [Field k] {ι : Type*} (J : Set ι)

/-- The retraction of `k[x_i : i ∈ ι]` onto the polynomial ring in the variables outside `J`,
killing the variables in `J`. -/
private noncomputable def killVars : MvPolynomial ι k →ₐ[k] MvPolynomial ↥Jᶜ k :=
  aeval fun i => if h : i ∈ J then 0 else X ⟨i, h⟩

/-- The inclusion of the polynomial ring in the variables outside `J`. -/
private noncomputable def includeVars : MvPolynomial ↥Jᶜ k →ₐ[k] MvPolynomial ι k :=
  rename Subtype.val

private lemma killVars_includeVars (p : MvPolynomial ↥Jᶜ k) :
    killVars J (includeVars J p) = p := by
  have : (killVars J).comp (includeVars J) = AlgHom.id k (MvPolynomial ↥Jᶜ k) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have h : (i : ι) ∉ J := i.2
    simp [killVars, includeVars, h]
  exact AlgHom.congr_fun this p

private lemma killVars_X_of_mem {j : ι} (hj : j ∈ J) :
    killVars J (X j : MvPolynomial ι k) = 0 := by
  simp [killVars, hj]

private lemma sub_includeVars_killVars_mem (p : MvPolynomial ι k) :
    p - includeVars J (killVars J p) ∈
      Ideal.span ((fun j => (X j : MvPolynomial ι k)) '' J) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [killVars, includeVars]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact add_mem hp hq
  | mul_X p i hp =>
    by_cases hi : i ∈ J
    · have : p * X i - includeVars J (killVars J (p * X i)) = p * X i := by
        simp [killVars_X_of_mem J hi]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
    · have : p * X i - includeVars J (killVars J (p * X i)) =
          (p - includeVars J (killVars J p)) * X i := by
        simp [killVars, includeVars, hi, sub_mul]
      rw [this]
      exact Ideal.mul_mem_right _ _ hp

end Auxiliary

private lemma ringKrullDim_mvPolynomial_eq_natCard (k : Type*) [Field k] (ι : Type*) [Finite ι] :
    ringKrullDim (MvPolynomial ι k) = (Nat.card ι : ℕ) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp [ENat.card_eq_coe_natCard]

private lemma exists_nat_of_le_natCast {c : WithBot ℕ∞} {N : ℕ} (hbot : c ≠ ⊥) (hle : c ≤ N) :
    ∃ c1 : ℕ, c = c1 := by
  lift c to ℕ∞ using hbot
  have hle' : c ≤ (N : ℕ∞) := by exact_mod_cast hle
  have : c ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top N) hle'
  lift c to ℕ using this
  exact ⟨c, rfl⟩

section Dimension

open Classical

variable {k : Type*} [Field k] {ι : Type*} [Finite ι] (J : Set ι)

/-- The localization of `k[x_i : i ∈ ι]` at a prime `𝔭` containing the variables `x_j`
(`j ∈ J`) has dimension `|J|` more than the localization of the polynomial ring in the variables
outside `J` at the contraction of `𝔭`. -/
private lemma ringKrullDim_localization_eq_add_natCard (𝔭 : Ideal (MvPolynomial ι k))
    [𝔭.IsPrime] (A : Type*) [CommRing A] [Algebra (MvPolynomial ι k) A]
    [IsLocalization.AtPrime A 𝔭] (hJ : ∀ j ∈ J, (X j : MvPolynomial ι k) ∈ 𝔭) :
    ringKrullDim A = ringKrullDim
      (Localization.AtPrime (Ideal.comap (includeVars J (k := k)).toRingHom 𝔭))
      + (Nat.card J : ℕ) := by
  set 𝔭' : Ideal (MvPolynomial ↥Jᶜ k) := Ideal.comap (includeVars J (k := k)).toRingHom 𝔭
  have hI : Ideal.span ((fun j => (X j : MvPolynomial ι k)) '' J) ≤ 𝔭 := by
    rw [Ideal.span_le]; rintro _ ⟨j, hj, rfl⟩; exact hJ j hj
  have hmem : ∀ p : MvPolynomial ι k, p - includeVars J (killVars J p) ∈ 𝔭 :=
    fun p => hI (sub_includeVars_killVars_mem J p)
  have hQ : ringKrullDim (MvPolynomial ι k ⧸ 𝔭) = ringKrullDim (MvPolynomial ↥Jᶜ k ⧸ 𝔭') := by
    apply le_antisymm
    · refine ringKrullDim_le_of_surjective
        (Ideal.quotientMap 𝔭 (includeVars J (k := k)).toRingHom le_rfl) ?_
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨Ideal.Quotient.mk _ (killVars J x), ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
      have := Ideal.neg_mem_iff _ |>.2 (hmem x)
      simpa using this
    · refine ringKrullDim_le_of_surjective
        (Ideal.quotientMap 𝔭' (killVars J (k := k)).toRingHom ?_) ?_
      · intro a ha
        change includeVars J (killVars J a) ∈ 𝔭
        have := hmem a
        have h2 := sub_mem ha this
        simpa using h2
      · intro y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨Ideal.Quotient.mk _ (includeVars J b), ?_⟩
        rw [Ideal.quotientMap_mk]
        simp [killVars_includeVars]
  have hP := ringKrullDim_mvPolynomial_eq_natCard k ι
  have hP' := ringKrullDim_mvPolynomial_eq_natCard k ↥Jᶜ
  have hcard : Nat.card ι = Nat.card J + Nat.card ↥Jᶜ := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.Set.sumCompl J).symm
  have h1 := ringKrullDim_localization_add_ringKrullDim_quotient k 𝔭 A
  have h2 := ringKrullDim_localization_add_ringKrullDim_quotient k 𝔭'
    (Localization.AtPrime 𝔭')
  rw [hP] at h1
  rw [hP', ← hQ] at h2
  have hc_bot : ringKrullDim (MvPolynomial ι k ⧸ 𝔭) ≠ ⊥ := by
    have := ringKrullDim_nonneg_of_nontrivial (R := MvPolynomial ι k ⧸ 𝔭)
    exact ne_bot_of_le_ne_bot (WithBot.coe_ne_bot) this
  have hc_le : ringKrullDim (MvPolynomial ι k ⧸ 𝔭) ≤ (Nat.card ι : ℕ) := by
    rw [← hP]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  obtain ⟨c1, hc1⟩ := exists_nat_of_le_natCast hc_bot hc_le
  rw [hc1] at h1 h2
  refine (ENat.WithBot.add_natCast_cancel (c := c1)).mp ?_
  rw [h1, add_right_comm, h2, hcard]
  push_cast
  rw [add_comm]

end Dimension

/-- The core statement over the polynomial ring: the localization `A` of `k[x_i : i ∈ ι]` at a
prime `𝔭` containing `x_j` for all `j ∈ J` has a regular system of parameters containing the `x_j`
at distinct positions. -/
private theorem exists_isRegularSystemOfParameters_extending_X_aux
    {k : Type*} [Field k] {ι : Type*} [Finite ι] (𝔭 : Ideal (MvPolynomial ι k)) [𝔭.IsPrime]
    (A : Type*) [CommRing A] [Algebra (MvPolynomial ι k) A] [IsLocalization.AtPrime A 𝔭]
    (J : Set ι) (hJ : ∀ j ∈ J, (X j : MvPolynomial ι k) ∈ 𝔭) :
    letI := IsLocalization.AtPrime.isLocalRing A 𝔭
    ∃ (n : ℕ) (z : Fin n → A) (f : J ↪ Fin n), Mori.IsRegularSystemOfParameters z ∧
      ∀ j : J, z (f j) = algebraMap (MvPolynomial ι k) A (X j) := by
  classical
  letI := IsLocalization.AtPrime.isLocalRing A 𝔭
  set ε : MvPolynomial ↥Jᶜ k →+* MvPolynomial ι k := (includeVars J (k := k)).toRingHom with hε
  set 𝔭' : Ideal (MvPolynomial ↥Jᶜ k) := Ideal.comap ε 𝔭
  haveI : 𝔭'.IsPrime := Ideal.comap_isPrime ε 𝔭
  have hdim := ringKrullDim_localization_eq_add_natCard J 𝔭 A hJ
  haveI : IsRegularLocalRing (Localization.AtPrime 𝔭') :=
    IsRegularRing.isRegularLocalRing_localization 𝔭'
  obtain ⟨e, y, hy⟩ := Mori.exists_isRegularSystemOfParameters (Localization.AtPrime 𝔭')
  have hle : 𝔭'.primeCompl ≤ Submonoid.comap ε 𝔭.primeCompl := fun x hx => hx
  let εloc : Localization.AtPrime 𝔭' →+* A :=
    IsLocalization.map (S := Localization.AtPrime 𝔭') A (M := 𝔭'.primeCompl)
      (T := 𝔭.primeCompl) ε hle
  have hcomm : ∀ p, εloc (algebraMap _ (Localization.AtPrime 𝔭') p) =
      algebraMap (MvPolynomial ι k) A (ε p) := fun p => IsLocalization.map_eq _ p
  have hmaxA : Ideal.map (algebraMap (MvPolynomial ι k) A) 𝔭 = maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 A
  have hmaxA' : Ideal.map (algebraMap _ (Localization.AtPrime 𝔭')) 𝔭' =
      maximalIdeal (Localization.AtPrime 𝔭') :=
    IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭' _
  have hI : Ideal.span ((fun j => (X j : MvPolynomial ι k)) '' J) ≤ 𝔭 := by
    rw [Ideal.span_le]; rintro _ ⟨j, hj, rfl⟩; exact hJ j hj
  have hmem : ∀ p : MvPolynomial ι k, p - includeVars J (killVars J p) ∈ 𝔭 :=
    fun p => hI (sub_includeVars_killVars_mem J p)
  let eJ : J ≃ Fin (Nat.card J) := Finite.equivFin J
  let x : Fin (Nat.card J) → A := fun i => algebraMap (MvPolynomial ι k) A (X (eJ.symm i))
  let z : Fin (Nat.card J + e) → A := Fin.append x (fun i => εloc (y i))
  refine ⟨Nat.card J + e, z, eJ.toEmbedding.trans (Fin.castAddEmb e), ⟨?_, ?_⟩, fun j => ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le, Set.range_subset_iff]
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [z, Fin.append_left, x, SetLike.mem_coe]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 _).2 (hJ _ (eJ.symm i).2)
      · simp only [z, Fin.append_right, SetLike.mem_coe]
        have h : maximalIdeal (Localization.AtPrime 𝔭') ≤
            Ideal.comap εloc (maximalIdeal A) := by
          rw [← hmaxA', Ideal.map_le_iff_le_comap]
          intro p hp
          change εloc (algebraMap _ (Localization.AtPrime 𝔭') p) ∈ maximalIdeal A
          rw [hcomm]
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 _).2 hp
        have hyi : y i ∈ maximalIdeal (Localization.AtPrime 𝔭') :=
          hy.1 ▸ Ideal.subset_span ⟨i, rfl⟩
        exact h hyi
    · rw [← hmaxA, Ideal.map_le_iff_le_comap]
      intro a ha
      change algebraMap (MvPolynomial ι k) A a ∈ Ideal.span (Set.range z)
      have hsplit : algebraMap (MvPolynomial ι k) A a =
          algebraMap (MvPolynomial ι k) A (a - includeVars J (killVars J a)) +
          algebraMap (MvPolynomial ι k) A (ε (killVars J a)) := by
        rw [← map_add]
        congr 1
        simp [hε]
      rw [hsplit]
      refine add_mem ?_ ?_
      · have h1 := Ideal.mem_map_of_mem (algebraMap (MvPolynomial ι k) A)
          (sub_includeVars_killVars_mem J a)
        rw [Ideal.map_span] at h1
        refine Ideal.span_mono ?_ h1
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        refine ⟨Fin.castAdd e (eJ ⟨j, hj⟩), ?_⟩
        simp only [z, x, Fin.append_left, Equiv.symm_apply_apply]
      · have hb : killVars J a ∈ 𝔭' := by
          change ε (killVars J a) ∈ 𝔭
          have := sub_mem ha (hmem a)
          simpa [hε] using this
        have h1 : algebraMap _ (Localization.AtPrime 𝔭') (killVars J a) ∈
            Ideal.span (Set.range y) := by
          rw [hy.1, ← hmaxA']
          exact Ideal.mem_map_of_mem _ hb
        have h2 := Ideal.mem_map_of_mem εloc h1
        rw [Ideal.map_span, ← Set.range_comp, hcomm] at h2
        refine Ideal.span_mono ?_ h2
        rintro _ ⟨i, rfl⟩
        exact ⟨Fin.natAdd (Nat.card J) i, by simp only [z, Fin.append_right, Function.comp_apply]⟩
  · rw [hdim, hy.2]
    push_cast
    rw [add_comm]
  · change Fin.append x _ (Fin.castAdd e (eJ j)) = _
    simp only [z, x, Fin.append_left, Equiv.symm_apply_apply]

/-- **Coordinate functions are part of a regular system of parameters.** Let
`R = k[x_i : i ∈ ι][x_i⁻¹ : i ∈ S]`, let `J ⊆ ι`, and let `𝔮` be a prime of `R` containing `x_j`
for every `j ∈ J`. Then the images of the `x_j` (`j ∈ J`) in `R_𝔮` are, at distinct positions,
members of a regular system of parameters of `R_𝔮`. -/
@[mmp "lem_tsr_blow_coordinate_parameters"]
public theorem exists_isRegularSystemOfParameters_extending_X
    {k : Type*} [Field k] {ι : Type*} [Finite ι] (S : Finset ι)
    {R : Type*} [CommRing R] [Algebra (MvPolynomial ι k) R]
    [IsLocalization.Away (∏ i ∈ S, X i : MvPolynomial ι k) R]
    (𝔮 : Ideal R) [𝔮.IsPrime] (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization.AtPrime A 𝔮] (J : Set ι)
    (hJ : ∀ j ∈ J, algebraMap (MvPolynomial ι k) R (X j) ∈ 𝔮) :
    letI := IsLocalization.AtPrime.isLocalRing A 𝔮
    ∃ (n : ℕ) (z : Fin n → A) (f : J ↪ Fin n), Mori.IsRegularSystemOfParameters z ∧
      ∀ j : J, z (f j) = algebraMap R A (algebraMap (MvPolynomial ι k) R (X j)) := by
  letI : Algebra (MvPolynomial ι k) A :=
    ((algebraMap R A).comp (algebraMap (MvPolynomial ι k) R)).toAlgebra
  haveI : IsScalarTower (MvPolynomial ι k) R A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization.AtPrime A (Ideal.comap (algebraMap (MvPolynomial ι k) R) 𝔮) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (∏ i ∈ S, X i : MvPolynomial ι k)) (S := R) A (p := 𝔮)
  exact exists_isRegularSystemOfParameters_extending_X_aux
    (Ideal.comap (algebraMap (MvPolynomial ι k) R) 𝔮) A J hJ

end MMP
