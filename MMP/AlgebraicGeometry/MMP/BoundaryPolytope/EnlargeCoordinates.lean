module
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.Formalized.def_bcv_rational_polytope_euclidean

/-!
# Enlarging the coordinates of a rational polytope of divisors

Let `X` be a scheme, `E₁ : Fin r₁ → PrimeDivisor X` and `E₂ : Fin r₂ → PrimeDivisor X` families of
prime divisors with `Set.range E₁ ⊆ Set.range E₂`, and `P` a set of `ℝ`-divisors on `X`, each
supported on `Set.range E₁`. If the coefficient vectors `fun i => D.coeff (E₁ i)` for `D ∈ P` form
a rational polytope in `Fin r₁ → ℝ`, then the coefficient vectors `fun i => D.coeff (E₂ i)` for
`D ∈ P` form a rational polytope in `Fin r₂ → ℝ`.

## Main results

* `Mori.RDivisor.isRationalPolytope_coeff_image_of_range_subset`: enlarging the set of coordinate
  prime divisors preserves being a rational polytope.

## Implementation notes

A finite set of coordinate prime divisors is represented as the range of a family `E₁` or `E₂`, and
inclusion of coordinate sets as `Set.range E₁ ⊆ Set.range E₂`. The definition of
`Mori.RDivisor.IsRationalPolytope` asks for an injective family of prime divisors, whereas neither
`E₁` nor `E₂` is assumed injective: if `E₂ i = E₂ j` for indices `i ≠ j`, then every coefficient
vector `y : Fin r₂ → ℝ` along `E₂` additionally satisfies `y i = y j`, which is a linear equation
with rational coefficients.

`Mori.RDivisor.isRationalPolytope_coeff_image_of_range_subset` asserts only that the coefficient
vectors along `E₂` form a rational polytope. Support of every `D ∈ P` on `Set.range E₂` follows
from support on `Set.range E₁` together with `Set.range E₁ ⊆ Set.range E₂`.

In [BCHM10], `X` is a normal variety. Since only coefficients of `ℝ`-divisors are involved, `X` is
an arbitrary scheme here.

## References

* [BCHM10] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties
  of log general type*, Definition 3.7.1.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X : Scheme.{u}}

private theorem exists_ratAffineForm_comp {r₁ r₂ : ℕ} (j : Fin r₁ → Fin r₂)
    (f : (Fin r₁ → ℚ) × ℚ) :
    ∃ g : (Fin r₂ → ℚ) × ℚ, ∀ y : Fin r₂ → ℝ,
      MMP.Fourfold.ratAffineForm g y = MMP.Fourfold.ratAffineForm f (y ∘ j) := by
  classical
  refine ⟨(fun k => ∑ i, if j i = k then f.1 i else 0, f.2), fun y => ?_⟩
  simp only [MMP.Fourfold.ratAffineForm, Function.comp]
  congr 1
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [apply_ite Rat.cast, ite_mul]

private theorem isRationalPolyhedron_preimage_inter {r₁ r₂ : ℕ} {Q : Set (Fin r₁ → ℝ)}
    (hQ : MMP.IsRationalPolyhedron Q) (j : Fin r₁ → Fin r₂)
    (L : Finset ((Fin r₂ → ℚ) × ℚ)) :
    MMP.IsRationalPolyhedron
      {y : Fin r₂ → ℝ | y ∘ j ∈ Q ∧ ∀ g ∈ L, MMP.Fourfold.ratAffineForm g y = 0} := by
  classical
  obtain ⟨E, I, hQ⟩ := hQ
  choose pb hpb using exists_ratAffineForm_comp j
  refine ⟨E.image pb ∪ L, I.image pb, ?_⟩
  ext y
  simp only [hQ, Set.mem_setOf_eq, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_⟩
    · rintro g (⟨f, hf, rfl⟩ | hg)
      · rw [hpb]
        exact h1 f hf
      · exact h3 g hg
    · rintro g ⟨f, hf, rfl⟩
      rw [hpb]
      exact h2 f hf
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun f hf => ?_, fun f hf => ?_⟩, fun g hg => h1 g (Or.inr hg)⟩
    · rw [← hpb]
      exact h1 _ (Or.inl ⟨f, hf, rfl⟩)
    · rw [← hpb]
      exact h2 _ ⟨f, hf, rfl⟩

private theorem ratAffineForm_single_sub {r : ℕ} (a b : Fin r) (y : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm (Pi.single a 1 - Pi.single b 1, 0) y = y a - y b := by
  classical
  simp only [MMP.Fourfold.ratAffineForm, Pi.sub_apply, Pi.single_apply, Rat.cast_sub, sub_mul,
    Finset.sum_sub_distrib]
  simp [apply_ite Rat.cast, ite_mul]

private theorem ratAffineForm_single {r : ℕ} (a : Fin r) (y : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm (Pi.single a 1, 0) y = y a := by
  classical
  simp [MMP.Fourfold.ratAffineForm, Pi.single_apply, apply_ite Rat.cast, ite_mul]

/-- The coefficient vectors along `E₂` are cut out of the preimage of those along `E₁` by finitely
many rational affine equations. -/
public theorem RDivisor.exists_coeff_image_eq_preimage_inter
    {r₁ r₂ : ℕ} {E₁ : Fin r₁ → PrimeDivisor X} {E₂ : Fin r₂ → PrimeDivisor X}
    {P : Set (RDivisor X)} (hP : ∀ D ∈ P, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E₁)
    (j : Fin r₁ → Fin r₂) (hj : ∀ i, E₂ (j i) = E₁ i) :
    ∃ L : Finset ((Fin r₂ → ℚ) × ℚ),
      ((fun D : RDivisor X => fun i => D.coeff (E₂ i)) '' P) =
        {y : Fin r₂ → ℝ | y ∘ j ∈ ((fun D : RDivisor X => fun i => D.coeff (E₁ i)) '' P) ∧
          ∀ g ∈ L, MMP.Fourfold.ratAffineForm g y = 0} := by
  classical
  let form : Fin r₂ → (Fin r₂ → ℚ) × ℚ := fun k =>
    if hk : E₂ k ∈ Set.range E₁ then (Pi.single k 1 - Pi.single (j hk.choose) 1, 0)
    else (Pi.single k 1, 0)
  have hform : ∀ k y, MMP.Fourfold.ratAffineForm (form k) y = 0 ↔
      (if hk : E₂ k ∈ Set.range E₁ then y k = y (j hk.choose) else y k = 0) := by
    intro k y
    by_cases hk : E₂ k ∈ Set.range E₁
    · simp only [form, dif_pos hk, ratAffineForm_single_sub, sub_eq_zero]
    · simp only [form, dif_neg hk, ratAffineForm_single]
  have hsupp : ∀ D ∈ P, ∀ k, E₂ k ∉ Set.range E₁ → D.coeff (E₂ k) = 0 := fun D hD k hk =>
    by_contra fun hne => hk (hP D hD _ hne)
  refine ⟨Finset.univ.image form, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, hform]
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨⟨D, hD, funext fun i => by simp [hj]⟩, fun k => ?_⟩
    split_ifs with hk
    · have h2 : E₂ (j hk.choose) = E₂ k := by rw [hj, hk.choose_spec]
      simp [h2]
    · exact hsupp D hD k hk
  · rintro ⟨⟨D, hD, hDy⟩, hk⟩
    refine ⟨D, hD, funext fun k => ?_⟩
    have := hk k
    split_ifs at this with hk'
    · have h4 := congrFun hDy hk'.choose
      simp only [Function.comp, hj] at h4
      change D.coeff (E₂ k) = y k
      rw [← hk'.choose_spec]
      exact h4.trans this.symm
    · rw [this]
      exact hsupp D hD k hk'

/-- If `P` is supported on `Set.range E₁` and its coefficient vectors along `E₁` are bounded, then
so are those along any `E₂`. -/
public theorem RDivisor.isBounded_coeff_image_of_support
    {r₁ r₂ : ℕ} {E₁ : Fin r₁ → PrimeDivisor X} {E₂ : Fin r₂ → PrimeDivisor X}
    {P : Set (RDivisor X)} (hP : ∀ D ∈ P, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E₁)
    (hbd : Bornology.IsBounded ((fun D : RDivisor X => fun i => D.coeff (E₁ i)) '' P)) :
    Bornology.IsBounded ((fun D : RDivisor X => fun i => D.coeff (E₂ i)) '' P) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbd
  refine isBounded_iff_forall_norm_le.2 ⟨max C 0, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun k => ?_
  by_cases hk : E₂ k ∈ Set.range E₁
  · obtain ⟨i, hi⟩ := hk
    have h1 : ‖D.coeff (E₁ i)‖ ≤ ‖(fun i => D.coeff (E₁ i) : Fin r₁ → ℝ)‖ :=
      norm_le_pi_norm (fun i => D.coeff (E₁ i) : Fin r₁ → ℝ) i
    rw [hi] at h1
    exact (h1.trans (hC _ ⟨D, hD, rfl⟩)).trans (le_max_left _ _)
  · have : D.coeff (E₂ k) = 0 := by
      by_contra hne
      exact hk (hP D hD _ hne)
    simp [this]

/-- **Enlarging the set of coordinates of a rational polytope.** Let `P` be a set of
`ℝ`-divisors on `X` supported on the prime divisors `E₁ i`, whose coefficient vectors along `E₁`
form a rational polytope in `Fin r₁ → ℝ`. If every `E₁ i` is some `E₂ j`, then the coefficient
vectors of `P` along `E₂` form a rational polytope in `Fin r₂ → ℝ`. -/
@[mmp "lem_bcv_poly_enlarge"]
public theorem RDivisor.isRationalPolytope_coeff_image_of_range_subset
    {r₁ r₂ : ℕ} {E₁ : Fin r₁ → PrimeDivisor X} {E₂ : Fin r₂ → PrimeDivisor X}
    (hE : Set.range E₁ ⊆ Set.range E₂) {P : Set (RDivisor X)}
    (hP : ∀ D ∈ P, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E₁)
    (h : MMP.IsRationalPolytope ((fun D : RDivisor X => fun i => D.coeff (E₁ i)) '' P)) :
    MMP.IsRationalPolytope ((fun D : RDivisor X => fun i => D.coeff (E₂ i)) '' P) := by
  obtain ⟨hpoly, hbd⟩ := h
  choose j hj using fun i => hE (Set.mem_range_self i)
  obtain ⟨L, key⟩ := RDivisor.exists_coeff_image_eq_preimage_inter hP j hj
  exact ⟨key ▸ isRationalPolyhedron_preimage_inter hpoly j L,
    RDivisor.isBounded_coeff_image_of_support hP hbd⟩

end MMP.Mori
