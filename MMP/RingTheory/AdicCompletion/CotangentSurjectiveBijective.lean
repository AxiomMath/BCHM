module
public import Mathlib
public import MMP.Attr

/-!
# Endomorphisms of complete local rings that are surjective on the cotangent space

Let `A` be a complete noetherian local `k`-algebra with residue field `k`, and let `β : A →ₐ[k] A`
be a local endomorphism. If the map that `β` induces on `𝔪_A / 𝔪_A²` is surjective, then `β` is an
automorphism.

Surjectivity of `β` follows by successive approximation: every element of `𝔪_Aⁿ` is the image of an
element of `𝔪_Aⁿ` modulo `𝔪_Aⁿ⁺¹`, and the approximations converge since `A` is `𝔪_A`-adically
complete. Injectivity follows from the stabilization of the chain `ker β ⊆ ker β² ⊆ ⋯` in the
noetherian ring `A`.

## Main results

* `bijective_of_surjective_mapCotangent_maximalIdeal`: a local `k`-algebra endomorphism of a
  complete noetherian local `k`-algebra with residue field `k` is bijective when it is surjective
  on the cotangent space.

## Implementation notes

The base field `k` is arbitrary. That `A` has residue field `k` is expressed as surjectivity of
`k → A ⧸ 𝔪_A`, and locality of `β` as `𝔪_A ≤ β⁻¹(𝔪_A)`. The conclusion that `β` is an automorphism
is expressed as bijectivity of `β`.

## References

* [Stacks Project, Tag 0315](https://stacks.math.columbia.edu/tag/0315)
-/

open IsLocalRing

namespace MMP

/-- A local `k`-algebra endomorphism `β` of a complete noetherian local `k`-algebra `A` with
residue field `k` is bijective as soon as the induced map on `𝔪_A / 𝔪_A²` is surjective. -/
@[mmp "lem_tzn1_qt_complete_surjective"]
public theorem bijective_of_surjective_mapCotangent_maximalIdeal {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    (hk : Function.Surjective (algebraMap k (ResidueField A)))
    (β : A →ₐ[k] A) (hβ : maximalIdeal A ≤ (maximalIdeal A).comap β)
    (hsurj : Function.Surjective ((maximalIdeal A).mapCotangent (maximalIdeal A) β hβ)) :
    Function.Bijective β := by
  classical
  have hβpow : ∀ n : ℕ, ∀ x ∈ maximalIdeal A ^ n, β x ∈ maximalIdeal A ^ n := by
    intro n x hx
    have : (maximalIdeal A ^ n) ≤ (maximalIdeal A ^ n).comap β := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hβ) n
    exact this hx
  have key1 : ∀ a ∈ maximalIdeal A, ∃ y ∈ maximalIdeal A, a - β y ∈ maximalIdeal A ^ 2 := by
    intro a ha
    obtain ⟨t, ht⟩ := hsurj ((maximalIdeal A).toCotangent ⟨a, ha⟩)
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ t
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq] at ht
    refine ⟨y, y.2, ?_⟩
    have := neg_mem ht
    simpa using this
  have key0 : ∀ x : A, ∃ y : A, x - β y ∈ maximalIdeal A := by
    intro x
    obtain ⟨c, hc⟩ := hk (residue A x)
    refine ⟨algebraMap k A c, ?_⟩
    rw [AlgHom.commutes, ← residue_eq_zero_iff, map_sub, ← hc, sub_eq_zero]
    exact (IsScalarTower.algebraMap_apply k A (ResidueField A) c).symm
  have keyn : ∀ n : ℕ, ∀ x ∈ maximalIdeal A ^ n, ∃ y ∈ maximalIdeal A ^ n,
      x - β y ∈ maximalIdeal A ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro x _
      obtain ⟨y, hy⟩ := key0 x
      exact ⟨y, by simp, by simpa using hy⟩
    | succ n ih =>
      intro x hx
      rw [pow_succ'] at hx
      refine Submodule.mul_induction_on (C := fun x => ∃ y ∈ maximalIdeal A ^ (n + 1),
        x - β y ∈ maximalIdeal A ^ (n + 1 + 1)) hx ?_ ?_
      · intro a ha x' hx'
        obtain ⟨y, hy, he⟩ := key1 a ha
        obtain ⟨y', hy', he'⟩ := ih x' hx'
        refine ⟨y * y', ?_, ?_⟩
        · rw [pow_succ']; exact Ideal.mul_mem_mul hy hy'
        · have : a * x' - β (y * y') = β y * (x' - β y') + (a - β y) * x' := by
            rw [map_mul]; ring
          rw [this]
          refine add_mem ?_ ?_
          · rw [pow_succ' _ (n + 1)]
            exact Ideal.mul_mem_mul (by simpa using hβpow 1 y (by simpa using hy)) he'
          · rw [show n + 1 + 1 = 2 + n by ring, pow_add]
            exact Ideal.mul_mem_mul he hx'
      · rintro x₁ x₂ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
        refine ⟨y₁ + y₂, add_mem hy₁ hy₂, ?_⟩
        have : x₁ + x₂ - β (y₁ + y₂) = (x₁ - β y₁) + (x₂ - β y₂) := by
          rw [map_add]; ring
        rw [this]
        exact add_mem h₁ h₂
  have hsurjβ : Function.Surjective β := by
    intro a
    have step : ∀ (n : ℕ) (x : A), a - β x ∈ maximalIdeal A ^ n →
        ∃ x', a - β x' ∈ maximalIdeal A ^ (n + 1) ∧ x' - x ∈ maximalIdeal A ^ n := by
      intro n x hx
      obtain ⟨y, hy, hxy⟩ := keyn n _ hx
      refine ⟨x + y, ?_, by simpa using hy⟩
      rw [map_add, ← sub_sub]; exact hxy
    choose! F hF1 hF2 using step
    let f : ℕ → A := fun n => Nat.rec 0 (fun n x => F n x) n
    have hf : ∀ n, a - β (f n) ∈ maximalIdeal A ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => exact hF1 n _ ih
    have hf2 : ∀ n, f (n + 1) - f n ∈ maximalIdeal A ^ n := fun n => hF2 n _ (hf n)
    have cauchy : ∀ {i j : ℕ}, i ≤ j →
        f i ≡ f j [SMOD (maximalIdeal A ^ i • ⊤ : Submodule A A)] := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => rfl
      | succ j hij ih =>
        refine ih.trans ?_
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
        exact neg_mem (Ideal.pow_le_pow_right hij (hf2 j))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal A) (M := A) inferInstance @cauchy
    refine ⟨L, ?_⟩
    refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal A) |>.mpr fun n => ?_
    have h1 := hL n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have h2 : β L - a = β (L - f n) - (a - β (f n)) := by rw [map_sub]; ring
    rw [h2]
    refine sub_mem (hβpow n _ ?_) (hf n)
    rw [← neg_sub]; exact neg_mem h1
  refine ⟨?_, hsurjβ⟩
  let K : ℕ →o Ideal A := ⟨fun n => RingHom.ker (β ^ n), fun i j hij x hx => by
    have hx' : (β ^ i) x = 0 := hx
    show (β ^ j) x = 0
    rw [show j = (j - i) + i by omega, pow_add, AlgHom.mul_apply, hx', map_zero]⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian (R := A) (M := A)).mpr inferInstance K
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (hsurjβ.iterate N) x
  have hy : y ∈ K (N + 1) := by
    show (β ^ (N + 1)) y = 0
    rw [pow_succ', AlgHom.mul_apply]
    simpa [AlgHom.coe_pow] using hx
  rw [← hN (N + 1) (by omega)] at hy
  have hy' : (β ^ N) y = 0 := hy
  simpa [AlgHom.coe_pow] using hy'

end MMP
