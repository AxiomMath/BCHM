module
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalPolytope

/-!
# Log canonical boundaries in a translated rational affine subspace form a rational polytope

Let `X` be a normal quasi-projective variety over a field of characteristic zero, `V` a rational
affine subspace of the `ℝ`-divisors on `X` and `A` a `ℚ`-divisor. Then
`𝓛_A(V) = {A + B : B ∈ V, B ≥ 0, (X, A + B) log canonical}` is a rational polytope. Indeed,
`A + V` is again a rational affine subspace because `A` is a `ℚ`-divisor, `𝓛_A(V)` is the subset
of the rational polytope `𝓛(A + V)` cut out by the finitely many rational inequalities
`coeff_P Δ ≥ coeff_P A`, and a rational polyhedron contained in a rational polytope is bounded.

## Main results

* `Mori.RDivisor.IsRationalAffineSubspace.isRationalPolytope_logCanonicalBoundaries`:
  `𝓛_A(V)` is a rational polytope.

## Implementation notes

Log canonicity is computed with a fixed canonical divisor `K` of `X` of dimension `n`, as in
`BCHM.logCanonicalBoundaries`. [BCHM] works over `ℂ`; here `k` is any field of characteristic
zero, which is what the existence of log resolutions requires. [BCHM] assumes `A ≥ 0`; this is
not needed, since log canonicity already forces `0 ≤ A + B ≤ 1` coefficientwise and `B ≥ 0`, so
the coefficients of `B` stay bounded for any `A`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor.IsRationalAffineSubspace

open MMP.BCHM
open scoped Pointwise

section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- `𝓛_A(V)` is the part of `𝓛(A + V)` lying above `A`. -/
private theorem mem_logCanonicalBoundaries_iff_translate (n : ℕ) (K : Divisor X)
    (A : RDivisor X) (V : Set (RDivisor X)) (Δ : RDivisor X) :
    Δ ∈ logCanonicalBoundaries sX n K A V ↔
      Δ ∈ logCanonicalBoundaries sX n K 0 (A +ᵥ V) ∧ ∀ P, A.coeff P ≤ Δ.coeff P := by
  constructor
  · rintro ⟨hmem, hpair, hlc⟩
    obtain ⟨B, ⟨hBV, hBe⟩, rfl⟩ := Set.mem_vadd_set.mp hmem
    have hΔe := hpair.isEffective
    refine ⟨⟨?_, hpair, hlc⟩, ?_⟩
    · refine Set.mem_vadd_set.mpr ⟨A +ᵥ B, ⟨Set.mem_vadd_set.mpr ⟨B, hBV, rfl⟩, hΔe⟩, ?_⟩
      rw [zero_vadd]
    · intro P
      simpa using hBe P
  · rintro ⟨⟨hmem, hpair, hlc⟩, hle⟩
    obtain ⟨B', ⟨hB'V, hB'e⟩, hB'⟩ := Set.mem_vadd_set.mp hmem
    rw [zero_vadd] at hB'
    subst hB'
    obtain ⟨B, hBV, rfl⟩ := Set.mem_vadd_set.mp hB'V
    refine ⟨Set.mem_vadd_set.mpr ⟨B, ⟨hBV, ?_⟩, rfl⟩, hpair, hlc⟩
    intro P
    simpa using hle P

private theorem ratAffineForm_single_sub {r : ℕ} (i : Fin r) (a : ℚ) (x : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm ((Pi.single i (1 : ℚ) : Fin r → ℚ), -a) x = x i - a := by
  unfold MMP.Fourfold.ratAffineForm
  rw [Finset.sum_eq_single i]
  · simp [sub_eq_add_neg]
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

private theorem isRationalPolyhedron_inter_forall {r : ℕ} {N : Set (Fin r → ℝ)}
    (hN : MMP.IsRationalPolyhedron N) {ι : Type*} [Finite ι] (g : ι → (Fin r → ℚ) × ℚ) :
    MMP.IsRationalPolyhedron (N ∩ {x | ∀ i, 0 ≤ MMP.Fourfold.ratAffineForm (g i) x}) := by
  classical
  obtain ⟨E, I, rfl⟩ := hN
  refine ⟨E, I ∪ (Set.finite_range g).toFinset, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union, Set.Finite.mem_toFinset,
    Set.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun f hf => ?_⟩
    rcases hf with hf | ⟨i, rfl⟩
    · exact h2 f hf
    · exact h3 i
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun f hf => h2 f (Or.inl hf)⟩, fun i => h2 _ (Or.inr ⟨i, rfl⟩)⟩

private theorem isRationalAffineSubspace_vadd_toRDivisor (A : QDivisor X) {V : Set (RDivisor X)}
    (hV : RDivisor.IsRationalAffineSubspace V) :
    RDivisor.IsRationalAffineSubspace (QDivisor.toRDivisor A +ᵥ V) := by
  classical
  obtain ⟨p, D₀, D, hVeq⟩ := hV
  refine ⟨p, A + D₀, D, ?_⟩
  rw [hVeq]
  ext Δ
  simp only [Set.mem_vadd_set, Set.mem_range, vadd_eq_add, map_add]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by rw [add_assoc]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, by rw [add_assoc]⟩

private theorem image_coeff_eq_inter_of_le {r : ℕ} (E : Fin r → PrimeDivisor X) (A : QDivisor X)
    {S P : Set (RDivisor X)}
    (hchar : ∀ Δ, Δ ∈ S ↔ Δ ∈ P ∧ ∀ Γ, (A Γ : ℝ) ≤ Δ.coeff Γ)
    (hcov : ∀ D ∈ P, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (h : ∀ Γ, Γ ∉ Set.range E → (A Γ : ℝ) ≤ 0) :
    (fun D : RDivisor X => fun i => D.coeff (E i)) '' S =
      (fun D : RDivisor X => fun i => D.coeff (E i)) '' P ∩
        {x | ∀ i : Fin r, 0 ≤ MMP.Fourfold.ratAffineForm
          ((Pi.single i (1 : ℚ) : Fin r → ℚ), -(A (E i))) x} := by
  ext x
  constructor
  · rintro ⟨Δ, hΔ, rfl⟩
    refine ⟨⟨Δ, ((hchar Δ).1 hΔ).1, rfl⟩, fun i => ?_⟩
    rw [ratAffineForm_single_sub]
    exact sub_nonneg.mpr (((hchar Δ).1 hΔ).2 (E i))
  · rintro ⟨⟨Δ, hΔ, rfl⟩, hx⟩
    refine ⟨Δ, (hchar Δ).2 ⟨hΔ, fun Γ => ?_⟩, rfl⟩
    by_cases hΓ : Γ ∈ Set.range E
    · obtain ⟨i, rfl⟩ := hΓ
      have := hx i
      rw [ratAffineForm_single_sub] at this
      exact sub_nonneg.mp this
    · have h0 : Δ.coeff Γ = 0 := by
        by_contra hne
        exact hΓ (hcov Δ hΔ Γ hne)
      rw [h0]
      exact h Γ hΓ

end Aux

/-- **Shokurov polytopes, translated.** Let `X` be a normal quasi-projective variety over a field
of characteristic zero, `V` a rational affine subspace of the `ℝ`-divisors on `X` and `A` a
`ℚ`-divisor. Then the set `𝓛_A(V)` of log canonical boundaries `A + B`, `B ∈ V`, `B ≥ 0`
(computed with a canonical divisor `K` of `X` of dimension `n`) is a rational polytope. -/
@[mmp "lem_bcv_polytopal_translate"]
public theorem isRationalPolytope_logCanonicalBoundaries {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hXq : IsQuasiProjectiveVariety k sX)
    {V : Set (RDivisor X)} (hV : IsRationalAffineSubspace V) (n : ℕ) (K : Divisor X)
    (A : QDivisor X) :
    RDivisor.IsRationalPolytope (logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V) := by
  classical
  obtain ⟨r, E, hE, hcov, hpoly, hbdd⟩ :=
    isRationalPolytope_logCanonicalBoundaries_zero sX n K
      (isRationalAffineSubspace_vadd_toRDivisor A hV)
  set P := logCanonicalBoundaries sX n K 0 (QDivisor.toRDivisor A +ᵥ V)
  set S := logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V
  have hchar : ∀ Δ, Δ ∈ S ↔ Δ ∈ P ∧ ∀ Γ, (A Γ : ℝ) ≤ Δ.coeff Γ := fun Δ =>
    mem_logCanonicalBoundaries_iff_translate sX n K _ V Δ
  by_cases h : ∀ Γ, Γ ∉ Set.range E → (A Γ : ℝ) ≤ 0
  · refine ⟨r, E, hE, fun Δ hΔ => hcov Δ ((hchar Δ).1 hΔ).1, ?_⟩
    rw [image_coeff_eq_inter_of_le E A hchar hcov h]
    exact ⟨isRationalPolyhedron_inter_forall hpoly _, hbdd.subset Set.inter_subset_left⟩
  · push Not at h
    obtain ⟨Γ, hΓ, hpos⟩ := h
    have hSe : S = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun Δ hΔ => ?_
      have h1 := ((hchar Δ).1 hΔ).2 Γ
      have h0 : Δ.coeff Γ = 0 := by
        by_contra hne
        exact hΓ (hcov Δ ((hchar Δ).1 hΔ).1 Γ hne)
      rw [h0] at h1
      exact absurd h1 (not_le.mpr hpos)
    refine ⟨r, E, hE, fun Δ hΔ => (Set.eq_empty_iff_forall_notMem.mp hSe Δ hΔ).elim, ?_⟩
    rw [hSe, Set.image_empty]
    refine ⟨⟨∅, {((0 : Fin r → ℚ), (-1 : ℚ))}, ?_⟩, Bornology.isBounded_empty⟩
    ext x
    simp [MMP.Fourfold.ratAffineForm]

end MMP.Mori.RDivisor.IsRationalAffineSubspace
