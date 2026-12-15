module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealCompare
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
public import MMP.AlgebraicGeometry.IdealSheafFppfDescent

/-!
# Étale descent of weighted section ideals

For an ideal sheaf `I` on a scheme `S`, `d : ℕ` and `e : ℤ`, write `J_e(I, d)` for
`weightedSectionIdeal I d e`: over an affine open `U`, its sections are the `g ∈ 𝒪_S(U)` with
`g^d` in the integral closure of `I^e(U)` (all of `𝒪_S(U)` when `e ≤ 0`). For a morphism
`f : T ⟶ S`, write `I 𝒪_T` for the extension `AlgebraicGeometry.Scheme.IdealSheafData.comap I f`
of `I` along `f`.

Let `c : X ⟶ V` be a surjective étale morphism of schemes, `r₁, r₂ : P ⟶ X` the two projections of
a pullback square of `c` along itself, `K'` an ideal sheaf on `X` and `d ≥ 1`. If `J_d(K', d)` has
the same extensions along `r₁` and `r₂`, then there is an ideal sheaf `K` on `V` with
`K 𝒪_X = J_d(K', d)`. Every such `K` satisfies `J_e(K 𝒪_X, d) = J_e(K, d) 𝒪_X = J_e(K', d)` for
every `e ∈ ℤ`, and `K' = 𝒪_X ↔ K 𝒪_X = 𝒪_X ↔ K = 𝒪_V`.

## Main results

* `exists_comap_eq_weightedSectionIdeal_of_etale`: étale descent of `J_d(K', d)` along `c`, with
  the comparison of `J_e` for `K`, `K 𝒪_X` and `K'`, and of the unit ideals.

## Implementation notes

* The projections `r₁, r₂` may come from any pullback square `IsPullback r₁ r₂ c c`, not
  necessarily the chosen `pullback c c`.
* Ideal sheaves are the quasi-coherent ideal sheaves `AlgebraicGeometry.Scheme.IdealSheafData` on
  an arbitrary scheme. On a noetherian scheme these are exactly the coherent ideal sheaves, so `K`
  is coherent when `V` is noetherian.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- For `d ≥ 1`, an ideal sheaf `K` is contained in `weightedSectionIdeal K d d`. -/
private theorem le_weightedSectionIdeal_self_aux {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) : K ≤ weightedSectionIdeal K d d := by
  refine Scheme.IdealSheafData.le_def.2 fun U g hg => ?_
  have h : g ^ d ∈ (K ^ d).ideal U := by
    rw [Scheme.IdealSheafData.ideal_pow]; exact Ideal.pow_mem_pow hg d
  have h1 := ((coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hd).1 (d : ℤ) U)
  have hg' : g ∈ ((weightedSectionIdeal K d (d : ℤ)).ideal U : Set Γ(X, U)) := by
    rcases subsingleton_or_nontrivial Γ(X, U) with hs | hn
    · rw [Subsingleton.elim g 0]; exact zero_mem _
    rw [h1]
    refine ⟨Polynomial.X - Polynomial.C (g ^ d), Polynomial.monic_X_sub_C _, by simp, fun i => ?_⟩
    rw [Int.toNat_natCast, Polynomial.natDegree_X_sub_C]
    rcases Nat.lt_or_ge 1 i with hi | hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
      · exact zero_mem _
      · rw [Polynomial.natDegree_X_sub_C]; exact hi
    · interval_cases i
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, Nat.sub_zero, pow_one]
        exact Ideal.neg_mem_iff _ |>.2 h
      · simp
  exact hg'

/-- **Étale descent of weighted section ideals.** Let `c : X ⟶ V` be surjective étale, `r₁, r₂`
the projections of a pullback square of `c` along itself, `K'` an ideal sheaf on `X`, `d ≥ 1`, and
write `J_e(K', d) = weightedSectionIdeal K' d e`. If the extensions of `J_d(K', d)` along `r₁` and
`r₂` agree, then there is an ideal sheaf `K` on `V` with `K.comap c = J_d(K', d)`, and for it
`J_e(K.comap c, d) = (J_e(K, d)).comap c = J_e(K', d)` for all `e ∈ ℤ`, and
`K' = ⊤ ↔ K.comap c = ⊤ ↔ K = ⊤`. -/
@[mmp "lem_tzn1_al_descent_sections"]
public theorem exists_comap_eq_weightedSectionIdeal_of_etale {X V P : Scheme.{u}} (c : X ⟶ V)
    [Etale c] [Surjective c] {r₁ r₂ : P ⟶ X} (hr : IsPullback r₁ r₂ c c)
    (K' : X.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (h : (weightedSectionIdeal K' d d).comap r₁ = (weightedSectionIdeal K' d d).comap r₂) :
    ∃ K : V.IdealSheafData, K.comap c = weightedSectionIdeal K' d d ∧
      (∀ e : ℤ, weightedSectionIdeal (K.comap c) d e = (weightedSectionIdeal K d e).comap c ∧
        (weightedSectionIdeal K d e).comap c = weightedSectionIdeal K' d e) ∧
      (K' = ⊤ ↔ K.comap c = ⊤) ∧ (K.comap c = ⊤ ↔ K = ⊤) := by
  set L := weightedSectionIdeal K' d d
  obtain ⟨K, hK⟩ : ∃ K : V.IdealSheafData, K.comap c = L := by
    refine exists_comap_eq_of_comap_fst_eq_comap_snd c L ?_
    have e1 : (pullback.fst c c) = hr.isoPullback.inv ≫ r₁ := by simp
    have e2 : (pullback.snd c c) = hr.isoPullback.inv ≫ r₂ := by simp
    rw [e1, e2, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h]
  have hK'L : K' ≤ L := le_weightedSectionIdeal_self_aux K' hd
  have hLL : L ≤ weightedSectionIdeal L d d := le_weightedSectionIdeal_self_aux L hd
  have h1 : ∀ e : ℤ, weightedSectionIdeal L d e = weightedSectionIdeal K' d e := fun e =>
    le_antisymm (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd le_rfl e)
      (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd (hK'L.trans hLL) e)
  have h2 : ∀ e : ℤ, weightedSectionIdeal (K.comap c) d e = (weightedSectionIdeal K d e).comap c :=
    fun e => weightedSectionIdeal_comap_of_smooth c K hd e
  refine ⟨K, hK, fun e => ⟨h2 e, ?_⟩, ?_, ?_⟩
  · rw [← h2 e, hK, h1 e]
  · have := (weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq (𝟙 X) hd hd
      (K := K') (K' := K.comap c) (fun e => by rw [hK, h1 e])).2
    simpa [Scheme.IdealSheafData.comap_id] using this
  · constructor
    · intro hT
      rw [← Scheme.IdealSheafData.support_eq_bot_iff]
      have := congrArg Scheme.IdealSheafData.support hT
      rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_top] at this
      refine eq_bot_iff.2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := Scheme.Hom.surjective c x
      have hy : y ∈ K.support.preimage c.continuous := hx
      rw [this] at hy
      exact hy.elim
    · rintro rfl
      exact Scheme.IdealSheafData.comap_top c

end MMP

end
