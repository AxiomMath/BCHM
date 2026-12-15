module

public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Dimension.IntegralLocallyOfFiniteType
public import MMP.AlgebraicGeometry.MMP.Flip.RelativePicardNumberOne

/-!
# Divisors linearly trivial over a base, and affine families of boundaries

Let `π : X ⟶ U` be a morphism from a normal scheme. The `ℝ`-divisors on `X` that are
`ℝ`-linearly equivalent to `0` over `U` form a real subspace of the space of `ℝ`-divisors, and
those `ℚ`-linearly equivalent to `0` over `U` form a rational subspace of it; two divisors are
`ℝ`- (resp. `ℚ`-) linearly equivalent over `U` exactly when their difference lies in the
subspace. Every such divisor is `ℝ`-Cartier, as is every `π`-ample `ℝ`-divisor.

For finitely many boundaries `Δᵢ` with `K_X + Δᵢ` `ℝ`-Cartier and an `ℝ`-Cartier divisor `N`, the
discrepancy along a fixed divisor `F` over `X` is affine on the boundaries `∑ wᵢ Δᵢ + t N` with
`∑ wᵢ = 1`: it equals `∑ wᵢ aᵢ - t μ`, where `aᵢ` is the discrepancy of `Δᵢ` and `μ` the
multiplicity of `N` along `F`. Together with the elementary facts that a point of the convex hull
of finitely many vectors is a convex combination of them, and that finitely many linear
inequalities `t m ≤ c` with `c ≥ 0` hold for all small `t ≥ 0` once `m ≤ 0` wherever `c = 0`, this
controls the singularities of small perturbations of a convex family of boundaries.

## Main definitions

* `MMP.Mori.RDivisor.rLinearlyTrivialOver π`: the `ℝ`-divisors `E` with `E ∼_{ℝ,U} 0`.
* `MMP.Mori.RDivisor.qLinearlyTrivialOver π`: the `ℝ`-divisors `E` with `E ∼_{ℚ,U} 0`.

## Main results

* `MMP.Mori.RDivisor.rLinearlyEquivalentOver_iff_sub_mem`,
  `MMP.Mori.RDivisor.qLinearlyEquivalentOver_iff_sub_mem`: `D ∼_{ℝ,U} D'` (resp. `D ∼_{ℚ,U} D'`)
  if and only if `D - D'` lies in the corresponding subspace.
* `MMP.Mori.RDivisor.isCartierCombination_of_mem_rLinearlyTrivialOver`: a divisor
  `ℝ`-linearly trivial over `U` is `ℝ`-Cartier.
* `MMP.Flips.IsSNCDivisor.of_support_subset'`: a reduced divisor supported on an snc divisor is
  snc.
* `MMP.Flips.ProperDivisorOver.exists_isDiscrepancy_sum_smul_add_smul`: the discrepancy along a
  divisor over `X` is affine in the boundary.
* `exists_weights_of_mem_convexHull_range`: points of the convex hull of a finite family are
  convex combinations of it.
* `exists_pos_forall_mul_le`: finitely many inequalities `t * m x ≤ c x` hold for small `t ≥ 0`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1 and Lemma 3.7.3][BCHM]
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

section Elementary

/-- A point of the convex hull of a finite family of vectors is a convex combination of the
family. -/
theorem exists_weights_of_mem_convexHull_range {R ι E : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype ι] [AddCommGroup E] [Module R E] (v : ι → E) {x : E}
    (hx : x ∈ convexHull R (Set.range v)) :
    ∃ w : ι → R, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ x = ∑ i, w i • v i := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
  · by_cases h : i ∈ s <;> simp [h, hw0]
  · simpa [Finset.sum_ite_mem] using hw1
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp [ite_smul, Finset.sum_ite_mem]

/-- Finitely many inequalities `t * m x ≤ c x` with `c x ≥ 0` hold for all small `t ≥ 0`, provided
`m x ≤ 0` whenever `c x = 0`. -/
theorem exists_pos_forall_mul_le {α : Type*} [Finite α] (c m : α → ℝ)
    (hc : ∀ x, 0 ≤ c x) (hm : ∀ x, c x = 0 → m x ≤ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) t₀, t * m x ≤ c x := by
  have h1 : ∀ x, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, t * m x ≤ c x := fun x => by
    rcases le_or_gt (m x) 0 with hx | hx
    · exact ⟨1, one_pos, fun t ht => (mul_nonpos_of_nonneg_of_nonpos ht.1 hx).trans (hc x)⟩
    · have hcx : 0 < c x := (hc x).lt_of_ne fun h => (hm x h.symm).not_gt hx
      exact ⟨c x / m x, div_pos hcx hx, fun t ht => (le_div_iff₀ hx).1 ht.2⟩
  choose ε hε hεt using h1
  cases isEmpty_or_nonempty α
  · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
  · obtain ⟨x₀, hx₀⟩ := Finite.exists_min ε
    exact ⟨ε x₀, hε x₀, fun x t ht => hεt x t ⟨ht.1, ht.2.trans (hx₀ x)⟩⟩

end Elementary

namespace MMP.Mori.RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The real subspace of `ℝ`-divisors `E` on `X` that are `ℝ`-linearly equivalent to `0` over `U`
along `π : X ⟶ U`: `E = ∑ᵢ rᵢ div(φᵢ) + ∑ⱼ sⱼ Lⱼ` with real `rᵢ, sⱼ` and Cartier divisors `Lⱼ`
whose divisorial sheaves are pull-backs of invertible `𝒪_U`-modules. -/
def rLinearlyTrivialOver (π : X ⟶ U) : Submodule ℝ (RDivisor X) where
  carrier := {E | ∃ (k l : ℕ) (r : Fin k → ℝ) (φ : Fin k → (RationalFunctions X)ˣ)
    (s : Fin l → ℝ) (L : Fin l → Divisor X),
    (∀ j, (L j).IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty ((L j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
    E = ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) +
      ∑ j, s j • Divisor.toRDivisor (L j)}
  zero_mem' := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  add_mem' := by
    rintro E E' ⟨k₁, l₁, r₁, φ₁, s₁, L₁, h₁, e₁⟩ ⟨k₂, l₂, r₂, φ₂, s₂, L₂, h₂, e₂⟩
    refine ⟨k₁ + k₂, l₁ + l₂, Fin.append r₁ r₂, Fin.append φ₁ φ₂, Fin.append s₁ s₂,
      Fin.append L₁ L₂, Fin.addCases (fun a => by simpa using h₁ a) (fun b => by simpa using h₂ b),
      ?_⟩
    rw [e₁, e₂, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    abel
  smul_mem' := by
    rintro c E ⟨k, l, r, φ, s, L, h, rfl⟩
    refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, h, ?_⟩
    simp only [smul_add, Finset.smul_sum, smul_eq_mul, mul_smul]

/-- The rational subspace of `ℝ`-divisors `E` on `X` that are `ℚ`-linearly equivalent to `0` over
`U` along `π : X ⟶ U`: `E = ∑ᵢ rᵢ div(φᵢ) + ∑ⱼ sⱼ Lⱼ` with rational `rᵢ, sⱼ` and Cartier divisors
`Lⱼ` whose divisorial sheaves are pull-backs of invertible `𝒪_U`-modules. -/
def qLinearlyTrivialOver (π : X ⟶ U) : Submodule ℚ (RDivisor X) where
  carrier := {E | ∃ (k l : ℕ) (r : Fin k → ℚ) (φ : Fin k → (RationalFunctions X)ˣ)
    (s : Fin l → ℚ) (L : Fin l → Divisor X),
    (∀ j, (L j).IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty ((L j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
    E = ∑ i, (r i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i)) +
      ∑ j, (s j : ℝ) • Divisor.toRDivisor (L j)}
  zero_mem' := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  add_mem' := by
    rintro E E' ⟨k₁, l₁, r₁, φ₁, s₁, L₁, h₁, e₁⟩ ⟨k₂, l₂, r₂, φ₂, s₂, L₂, h₂, e₂⟩
    refine ⟨k₁ + k₂, l₁ + l₂, Fin.append r₁ r₂, Fin.append φ₁ φ₂, Fin.append s₁ s₂,
      Fin.append L₁ L₂, Fin.addCases (fun a => by simpa using h₁ a) (fun b => by simpa using h₂ b),
      ?_⟩
    rw [e₁, e₂, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    abel
  smul_mem' := by
    rintro c E ⟨k, l, r, φ, s, L, h, rfl⟩
    refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, h, ?_⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    simp only [smul_add, Finset.smul_sum, Rat.cast_mul, mul_smul]

variable {π : X ⟶ U}

/-- `D ∼_{ℝ,U} D'` if and only if `D - D'` is `ℝ`-linearly trivial over `U`. -/
theorem rLinearlyEquivalentOver_iff_sub_mem {D D' : RDivisor X} :
    D.RLinearlyEquivalentOver π D' ↔ D - D' ∈ rLinearlyTrivialOver π := Iff.rfl

/-- `D ∼_{ℚ,U} D'` if and only if `D - D'` is `ℚ`-linearly trivial over `U`. -/
theorem qLinearlyEquivalentOver_iff_sub_mem {D D' : RDivisor X} :
    D.QLinearlyEquivalentOver π D' ↔ D - D' ∈ qLinearlyTrivialOver π := Iff.rfl

theorem mem_rLinearlyTrivialOver_iff {E : RDivisor X} :
    E ∈ rLinearlyTrivialOver π ↔ E.RLinearlyEquivalentOver π 0 := by
  rw [rLinearlyEquivalentOver_iff_sub_mem, sub_zero]

theorem mem_qLinearlyTrivialOver_iff {E : RDivisor X} :
    E ∈ qLinearlyTrivialOver π ↔ E.QLinearlyEquivalentOver π 0 := by
  rw [qLinearlyEquivalentOver_iff_sub_mem, sub_zero]

/-- A divisor `ℚ`-linearly trivial over `U` is `ℝ`-linearly trivial over `U`. -/
theorem mem_rLinearlyTrivialOver_of_mem_qLinearlyTrivialOver {E : RDivisor X}
    (h : E ∈ qLinearlyTrivialOver π) : E ∈ rLinearlyTrivialOver π := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  exact ⟨k, l, fun i => (r i : ℝ), φ, fun j => (s j : ℝ), L, hL, e⟩

/-- `ℚ`-linear equivalence over `U` implies `ℝ`-linear equivalence over `U`. -/
theorem QLinearlyEquivalentOver.rLinearlyEquivalentOver {D D' : RDivisor X}
    (h : D.QLinearlyEquivalentOver π D') : D.RLinearlyEquivalentOver π D' :=
  mem_rLinearlyTrivialOver_of_mem_qLinearlyTrivialOver h

/-- A divisor `ℝ`-linearly trivial over `U` is `ℝ`-Cartier. -/
theorem isCartierCombination_of_mem_rLinearlyTrivialOver {E : RDivisor X}
    (h : E ∈ rLinearlyTrivialOver π) : MMP.Flips.IsCartierCombination E := by
  obtain ⟨k, l, r, φ, s, L, hL, rfl⟩ := h
  let C := Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule X
  have hcart : ∀ L : Divisor X, L.IsCartier → Divisor.toRDivisor L ∈ C := fun L hL =>
    ⟨1, fun _ => 1, fun _ => L, fun _ => hL, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  exact C.add_mem
    (C.sum_mem fun i _ => C.smul_mem _ (hcart _ (Divisor.isCartier_principalDivisor _)))
    (C.sum_mem fun j _ => C.smul_mem _ (hcart _ (hL j).1))

/-- The difference of two divisors `ℝ`-linearly equivalent over `U` is `ℝ`-Cartier. -/
theorem RLinearlyEquivalentOver.isCartierCombination_sub {D D' : RDivisor X}
    (h : D.RLinearlyEquivalentOver π D') : MMP.Flips.IsCartierCombination (D - D') :=
  isCartierCombination_of_mem_rLinearlyTrivialOver h

end MMP.Mori.RDivisor

namespace MMP.Flips

open MMP.Mori

/- `MMP.Flips.IsSNCDivisor.of_support_subset` states the same in two modules that declare the
same name and so cannot be imported together; importing either here would break the importers
of the other. -/
/-- A reduced effective divisor whose components are among those of an snc divisor is snc: the
regular systems of parameters witnessing that `D` is snc witness it for `D'`. -/
theorem IsSNCDivisor.of_support_subset' {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} {D D' : Divisor Y} (hD : IsSNCDivisor sY D)
    (hD' : ∀ P, D'.coeff P = 0 ∨ D'.coeff P = 1) (h : D'.support ⊆ D.support) :
    IsSNCDivisor sY D' := by
  refine ⟨hD', fun E hE => hD.2.1 E (h hE), fun p hp => ?_⟩
  obtain ⟨n, z, j, hz, hj, hloc⟩ := hD.2.2 p hp
  exact ⟨n, z, fun E => j ⟨E.1, h E.2.1, E.2.2⟩, hz,
    fun a b hab => Subtype.ext (Subtype.mk.inj (hj hab)), fun E => hloc ⟨E.1, h E.2.1, E.2.2⟩⟩

/-- **The discrepancy along a divisor over `X` is affine in the boundary.** For finitely many
boundaries `Δ i` with `K + Δ i` `ℝ`-Cartier and an `ℝ`-Cartier divisor `N`, the discrepancy of
`∑ wᵢ Δᵢ + t N` along `F` (`∑ wᵢ = 1`) is `∑ wᵢ aᵢ - t μ`, where `aᵢ` is the discrepancy of `Δ i`
and `μ` the multiplicity of `N` along `F`: the multiplicity along `F` is a linear form on the
`ℝ`-Cartier divisors, and the discrepancies of two boundaries differ by the multiplicity of their
difference. -/
theorem ProperDivisorOver.exists_isDiscrepancy_sum_smul_add_smul {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ}
    {K : Divisor X} (hX : IsNormalVariety k sX) (hK : K.IsCanonicalDivisor sX n) {ι : Type*}
    [Fintype ι] [Nonempty ι] (Δ : ι → RDivisor X)
    (hKΔ : ∀ i, IsCartierCombination (Divisor.toRDivisor K + Δ i)) {N : RDivisor X}
    (hN : IsCartierCombination N) (F : ProperDivisorOver k sX) :
    ∃ (a : ι → ℝ) (μ : ℝ), (∀ i, IsDiscrepancy sX n K (Δ i) F.valuation (a i)) ∧
      (∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
        IsMultiplicityAlong sX N r L F.valuation F μ) ∧
      ∀ (w : ι → ℝ) (t : ℝ), ∑ i, w i = 1 → ∀ b : ℝ,
        IsDiscrepancy sX n K (∑ i, w i • Δ i + t • N) F.valuation b →
          b = ∑ i, w i * a i - t * μ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨ℓ, hℓ⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_linearMap_isMultiplicityAlong hX
      (Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' F) (E := F) rfl
  obtain ⟨a₀, ha₀⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX hK (hKΔ i₀) F
  let cs := Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule X
  have hdiff : ∀ Θ : RDivisor X, IsCartierCombination (Divisor.toRDivisor K + Θ) →
      Θ - Δ i₀ ∈ cs := fun Θ hΘ => by
    simpa only [add_sub_add_left_eq_sub] using cs.sub_mem (x := Divisor.toRDivisor K + Θ) hΘ
      (hKΔ i₀)
  have hdisc : ∀ (Θ : RDivisor X) (hΘ : IsCartierCombination (Divisor.toRDivisor K + Θ)),
      IsDiscrepancy sX n K Θ F.valuation (a₀ - ℓ ⟨Θ - Δ i₀, hdiff Θ hΘ⟩) := fun Θ hΘ => by
    obtain ⟨m, r, L, hμ⟩ := hℓ ⟨Θ - Δ i₀, hdiff Θ hΘ⟩
    exact ha₀.sub_of_isMultiplicityAlong hμ
  refine ⟨fun i => a₀ - ℓ ⟨Δ i - Δ i₀, hdiff (Δ i) (hKΔ i)⟩, ℓ ⟨N, hN⟩,
    fun i => hdisc (Δ i) (hKΔ i), hℓ ⟨N, hN⟩, fun w t hw b hb => ?_⟩
  have hmem : (⟨∑ i, w i • Δ i + t • N - Δ i₀, hdiff _ hb.2.1⟩ : cs) =
      ∑ i, w i • (⟨Δ i - Δ i₀, hdiff (Δ i) (hKΔ i)⟩ : cs) + t • (⟨N, hN⟩ : cs) := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    abel
  rw [hb.eq (hdisc _ hb.2.1), hmem, map_add, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul, Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul, hw]
  ring

end MMP.Flips
