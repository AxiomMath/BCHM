module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.MultiplicityLinearForm

/-!
Helpers of card `lem_bcv_linear_ample`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_linear_ample` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_linear_ample

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
open scoped WithZero




section Generic

/-- A point of the convex hull of finitely many vectors is a convex combination of them. -/
theorem exists_weights_of_mem_convexHull_range {ι : Type*} [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (v : ι → E) {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ x = ∑ i, w i • v i := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
  · by_cases h : i ∈ s <;> simp [h, hw0]
  · simpa [Finset.sum_ite_mem] using hw1
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp [ite_smul, Finset.sum_ite_mem]

/-- The maximal irreducible subsets of a closed subset of a Noetherian space are finitely many. -/
theorem finite_maximal_irreducible {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.NoetherianSpace Y] {C : Set Y} (hC : IsClosed C) :
    {T : Set Y | Maximal (fun T' : Set Y => IsIrreducible T' ∧ T' ⊆ C) T}.Finite := by
  classical
  obtain ⟨S, hSfin, hScl, hSirr, hSC⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  refine hSfin.subset fun T hT => ?_
  obtain ⟨⟨hTirr, hTC⟩, hmax⟩ := hT
  have h1 := (isIrreducible_iff_sUnion_isClosed.1 hTirr) hSfin.toFinset
    (fun z hz => hScl z (hSfin.mem_toFinset.1 hz)) (by simpa [hSC] using hTC)
  obtain ⟨z, hz, hTz⟩ := h1
  have hz' := hSfin.mem_toFinset.1 hz
  have : z ⊆ T := hmax ⟨hSirr z hz', hSC ▸ Set.subset_sUnion_of_mem hz'⟩ hTz
  rwa [Set.Subset.antisymm hTz this]

/-- Finitely many linear inequalities `t * m x ≤ c x` hold for all small `t ≥ 0`, provided
`m x ≤ 0` whenever `c x = 0`. -/
theorem exists_pos_forall_mul_le {α : Type*} [Finite α] (c m : α → ℝ)
    (hc : ∀ x, 0 ≤ c x) (hm : ∀ x, c x = 0 → m x ≤ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) t₀, t * m x ≤ c x := by
  classical
  haveI := Fintype.ofFinite α
  have h1 : ∀ x, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, t * m x ≤ c x := by
    intro x
    by_cases hx : m x ≤ 0
    · exact ⟨1, one_pos, fun t ht => (mul_nonpos_of_nonneg_of_nonpos ht.1 hx).trans (hc x)⟩
    · push Not at hx
      have hcx : 0 < c x := lt_of_le_of_ne (hc x) fun h => by linarith [hm x h.symm]
      refine ⟨c x / m x, div_pos hcx hx, fun t ht => ?_⟩
      have := (le_div_iff₀ hx).1 ht.2
      linarith
  choose ε hε hεt using h1
  by_cases hα : Nonempty α
  · obtain ⟨x₀, -, hx₀⟩ := (Finset.univ : Finset α).exists_min_image ε Finset.univ_nonempty
    exact ⟨ε x₀, hε x₀, fun x t ht => hεt x t ⟨ht.1, ht.2.trans (hx₀ x (Finset.mem_univ x))⟩⟩
  · rw [not_nonempty_iff] at hα
    exact ⟨1, one_pos, fun x => isEmptyElim x⟩

end Generic

section Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- An integral scheme locally of finite type over a field has finite, natural, dimension. -/
theorem exists_nat_topologicalKrullDim_eq {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IsIntegral X] : ∃ n : ℕ, topologicalKrullDim X = n := by
  have h := topologicalKrullDim_lt_top_of_isIntegral k f (𝟙 X)
  have hbot : topologicalKrullDim X ≠ ⊥ := fun hb =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty X).mp hb).false (Classical.arbitrary X)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hbot
  induction a using ENat.recTopCoe with
  | top =>
    rw [← ha] at h
    exact absurd h (lt_irrefl _)
  | coe a => exact ⟨a, ha.symm⟩



end Geometry

section Centres

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]



/-- A reduced effective divisor with components among those of an snc divisor is snc. -/
theorem isSNCDivisor_of_support_subset' {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    {D D' : Divisor Y} (hD : IsSNCDivisor sY D)
    (hD' : ∀ P, D'.coeff P = 0 ∨ D'.coeff P = 1) (h : D'.support ⊆ D.support) :
    IsSNCDivisor sY D' := by
  refine ⟨hD', fun E hE => hD.2.1 E (h hE), fun p hp => ?_⟩
  obtain ⟨n, z, j, hz, hj, hloc⟩ := hD.2.2 p hp
  refine ⟨n, z, fun E => j ⟨E.1, h E.2.1, E.2.2⟩, hz, fun a b hab => ?_, fun E => ?_⟩
  · exact Subtype.ext (Subtype.mk.inj (hj hab))
  · exact hloc ⟨E.1, h E.2.1, E.2.2⟩




/-- **The discrepancy along a divisor over `X` is affine in the boundary.** For finitely many
boundaries `Δ i` with `K + Δ i` `ℝ`-Cartier and an `ℝ`-Cartier divisor `N`, the discrepancy of
`∑ wᵢ Δᵢ + t N` along `F` (`∑ wᵢ = 1`) is `∑ wᵢ aᵢ - t μ`, where `aᵢ` is the discrepancy of `Δ i`
and `μ` the multiplicity of `N` along `F`. -/
theorem exists_discrepancy_formula {n : ℕ} {K : Divisor X} (hX : IsNormalVariety ℂ sX)
    (hK : K.IsCanonicalDivisor sX n) {ι : Type*} [Fintype ι] [Nonempty ι] (Δ : ι → RDivisor X)
    (hKΔ : ∀ i, IsCartierCombination (Divisor.toRDivisor K + Δ i)) {N : RDivisor X}
    (hN : IsCartierCombination N) (F : MMP.Flips.ProperDivisorOver ℂ sX) :
    ∃ (a : ι → ℝ) (μ : ℝ), (∀ i, IsDiscrepancy sX n K (Δ i) F.valuation (a i)) ∧
      (∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
        IsMultiplicityAlong sX N r L F.valuation F μ) ∧
      ∀ (w : ι → ℝ) (t : ℝ), ∑ i, w i = 1 → ∀ b : ℝ,
        IsDiscrepancy sX n K (∑ i, w i • Δ i + t • N) F.valuation b →
          b = ∑ i, w i * a i - t * μ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hFc := Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' F
  obtain ⟨ℓ, hℓ⟩ :=
    MMP.Flips.exists_linearMap_isMultiplicityAlong hX hFc
      (E := F) rfl
  obtain ⟨a₀, ha₀⟩ :=
    MMP.Flips.exists_isDiscrepancy_of_isCartierCombination
      hX hK (hKΔ i₀) F
  let cs := MMP.Flips.cartierSubmodule ℝ X
  have hdiff : ∀ Θ : RDivisor X, IsCartierCombination (Divisor.toRDivisor K + Θ) →
      Θ - Δ i₀ ∈ cs := fun Θ hΘ => by
    have := cs.sub_mem (show Divisor.toRDivisor K + Θ ∈ cs from hΘ)
      (show Divisor.toRDivisor K + Δ i₀ ∈ cs from hKΔ i₀)
    rwa [add_sub_add_left_eq_sub] at this
  have hdisc : ∀ (Θ : RDivisor X) (hΘ : IsCartierCombination (Divisor.toRDivisor K + Θ)),
      IsDiscrepancy sX n K Θ F.valuation (a₀ - ℓ ⟨Θ - Δ i₀, hdiff Θ hΘ⟩) := fun Θ hΘ => by
    obtain ⟨m, r, L, hμ⟩ := hℓ ⟨Θ - Δ i₀, hdiff Θ hΘ⟩
    exact ha₀.sub_of_isMultiplicityAlong hμ
  have hNcs : N ∈ cs := hN
  refine ⟨fun i => a₀ - ℓ ⟨Δ i - Δ i₀, hdiff (Δ i) (hKΔ i)⟩, ℓ ⟨N, hNcs⟩,
    fun i => hdisc (Δ i) (hKΔ i), hℓ ⟨N, hNcs⟩, fun w t hw b hb => ?_⟩
  have hb' := hb.eq (hdisc _ hb.2.1)
  rw [hb']
  have hmem : (⟨∑ i, w i • Δ i + t • N - Δ i₀, hdiff _ hb.2.1⟩ : cs) =
      ∑ i, w i • (⟨Δ i - Δ i₀, hdiff (Δ i) (hKΔ i)⟩ : cs) + t • (⟨N, hNcs⟩ : cs) := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    abel
  rw [hmem, map_add, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul, Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul]
  rw [hw]
  ring


end Centres

section LinearEquivalence

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The `ℝ`-subspace of divisors that are `ℝ`-linearly equivalent to `0` over `U`. -/
def relSubOver (π : X ⟶ U) : Submodule ℝ (RDivisor X) where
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
      Fin.append L₁ L₂, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simpa only [Fin.append_left] using h₁ a
      · simpa only [Fin.append_right] using h₂ b
    · rw [e₁, e₂, Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      abel
  smul_mem' := by
    rintro c E ⟨k, l, r, φ, s, L, h, e⟩
    refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, h, ?_⟩
    rw [e, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp only [smul_eq_mul, mul_smul]

/-- The `ℚ`-subspace of divisors that are `ℚ`-linearly equivalent to `0` over `U`. -/
def qRelSubOver (π : X ⟶ U) : Submodule ℚ (RDivisor X) where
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
      Fin.append L₁ L₂, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simpa only [Fin.append_left] using h₁ a
      · simpa only [Fin.append_right] using h₂ b
    · rw [e₁, e₂, Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      abel
  smul_mem' := by
    rintro c E ⟨k, l, r, φ, s, L, h, e⟩
    refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, h, ?_⟩
    have hc : ∀ (q : ℚ) (E : RDivisor X), q • E = (q : ℝ) • E := fun q E =>
      (Rat.cast_smul_eq_qsmul ℝ q E).symm
    rw [hc, e, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp only [Rat.cast_mul, mul_smul]



theorem mem_relSubOver_of_mem_qRelSubOver {π : X ⟶ U} {E : RDivisor X}
    (h : E ∈ qRelSubOver π) : E ∈ relSubOver π := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  exact ⟨k, l, fun i => (r i : ℝ), φ, fun j => (s j : ℝ), L, hL, e⟩

/-- A divisor `ℝ`-linearly equivalent to `0` over `U` is an `ℝ`-Cartier divisor. -/
theorem isCartierCombination_of_mem_relSubOver {π : X ⟶ U} {E : RDivisor X}
    (h : E ∈ relSubOver π) : IsCartierCombination E := by
  obtain ⟨k, l, r, φ, s, L, hL, rfl⟩ := h
  have hcart : ∀ L : Divisor X, L.IsCartier → Divisor.toRDivisor L ∈
      MMP.Flips.cartierSubmodule ℝ X := fun L hL =>
    ⟨1, fun _ => 1, fun _ => L, fun _ => hL, by simp [toRDivisor_eq_mapCoeffs]⟩
  exact (MMP.Flips.cartierSubmodule ℝ X).add_mem
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (hcart _ (Divisor.isCartier_principalDivisor _)))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcart _ (hL j).1))

/-- The `ℝ`-divisor of a `π`-ample `ℚ`-divisor is an `ℝ`-Cartier divisor. -/
theorem isCartierCombination_of_isRelativelyAmple {π : X ⟶ U} {C : QDivisor X}
    (h : IsRelativelyAmple π (QDivisor.toRDivisor C)) :
    IsCartierCombination (QDivisor.toRDivisor C) := by
  obtain ⟨m, r, L, -, -, hL, hD⟩ := h
  exact ⟨m, r, L, fun j => (hL j).1, by rw [hD]; simp [toRDivisor_eq_mapCoeffs]⟩

end LinearEquivalence


end Helpers_lem_bcv_linear_ample
