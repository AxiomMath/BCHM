module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bcv_poly_rational_coordinates`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_poly_rational_coordinates` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_poly_rational_coordinates

variable {ι : Type*} [Fintype ι]



/-- Expansion of a real vector in a rational basis, in coordinates given by the dual basis. -/
lemma eq_sum_repr_smul [DecidableEq ι] {κ : Type*} [Fintype κ]
    (B : Module.Basis κ ℚ (ι → ℚ)) (y : ι → ℝ) :
    y = ∑ k, (∑ j, ((B.repr (Pi.single j 1) k : ℚ) : ℝ) * y j) • fun i => ((B k i : ℚ) : ℝ) := by
  have h : ∀ i j, ∑ k, B.repr (Pi.single j 1) k * B k i = (Pi.single j 1 : ι → ℚ) i := by
    intro i j
    have := congrFun (B.sum_repr (Pi.single j 1)) i
    simpa [Finset.sum_apply] using this
  have h' : ∀ i j, ∑ k, ((B.repr (Pi.single j 1) k : ℚ) : ℝ) * (B k i : ℝ) =
      (((Pi.single j 1 : ι → ℚ) i : ℚ) : ℝ) := by
    intro i j
    have := congrArg (fun q : ℚ => (q : ℝ)) (h i j)
    simpa using this
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc y i = ∑ j, y j * (((Pi.single j 1 : ι → ℚ) i : ℚ) : ℝ) := by
        simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    _ = ∑ j, ∑ k, ((B.repr (Pi.single j 1) k : ℚ) : ℝ) * (B k i : ℝ) * y j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← h' i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- The coordinates of a rational vector in the basis `B` are given by the dual-basis forms. -/
lemma sum_repr_mul_cast [DecidableEq ι] {κ : Type*}
    (B : Module.Basis κ ℚ (ι → ℚ)) (q : ι → ℚ) (k : κ) :
    ∑ j, ((B.repr (Pi.single j 1) k : ℚ) : ℝ) * (q j : ℝ) = ((B.repr q k : ℚ) : ℝ) := by
  have : ∀ x, (Pi.single x (q x) : ι → ℚ) = q x • (Pi.single x 1 : ι → ℚ) := by
    intro x; ext z; simp [Pi.single_apply]
  conv_rhs => rw [← Finset.univ_sum_single q]
  simp [map_sum, this, mul_comm]

/-- A rational subspace of `ℚ^ι` is spanned by the first `m` vectors of a basis of `ℚ^ι` indexed
by `Fin |ι|`, and the later coordinates of its elements vanish. -/
lemma exists_adapted_basis (U : Submodule ℚ (ι → ℚ)) :
    ∃ (m : ℕ) (_ : m ≤ Fintype.card ι) (B : Module.Basis (Fin (Fintype.card ι)) ℚ (ι → ℚ)),
      (∀ k : Fin (Fintype.card ι), (k : ℕ) < m → B k ∈ U) ∧
      (∀ u ∈ U, ∀ k : Fin (Fintype.card ι), m ≤ (k : ℕ) → B.repr u k = 0) := by
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let bU := Module.finBasis ℚ U
  let bU' := Module.finBasis ℚ U'
  have hmm : Module.finrank ℚ U + Module.finrank ℚ U' = Fintype.card ι := by
    simpa using Submodule.finrank_add_eq_of_isCompl hU'
  let B0 : Module.Basis (Fin (Module.finrank ℚ U) ⊕ Fin (Module.finrank ℚ U')) ℚ (ι → ℚ) :=
    (bU.prod bU').map (Submodule.prodEquivOfIsCompl U U' hU')
  let σ : Fin (Module.finrank ℚ U) ⊕ Fin (Module.finrank ℚ U') ≃ Fin (Fintype.card ι) :=
    finSumFinEquiv.trans (finCongr hmm)
  have hl : ∀ i, B0 (Sum.inl i) = (bU i : ι → ℚ) := by
    intro i; simp [B0]
  have hσl : ∀ i, ((σ (Sum.inl i) : Fin _) : ℕ) = i := by intro i; simp [σ]
  have hσr : ∀ i, ((σ (Sum.inr i) : Fin _) : ℕ) = Module.finrank ℚ U + i := by
    intro i; simp [σ]
  refine ⟨Module.finrank ℚ U, by omega, B0.reindex σ, ?_, ?_⟩
  · intro k hk
    obtain ⟨x, rfl⟩ := σ.surjective k
    cases x with
    | inl i => simp [hl]
    | inr i => rw [hσr] at hk; omega
  · intro u hu k hk
    obtain ⟨x, rfl⟩ := σ.surjective k
    cases x with
    | inl i => rw [hσl] at hk; omega
    | inr i =>
      simp only [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
      have key : ∀ v : U, B0.repr (v : ι → ℚ) (Sum.inr i) = 0 := by
        intro v
        have : (v : ι → ℚ) = ∑ j, bU.repr v j • B0 (Sum.inl j) := by
          simp only [hl]
          have h2 := congrArg Subtype.val (bU.sum_repr v)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
          exact h2.symm
        rw [this]
        simp [map_sum, Finsupp.single_apply]
      exact key ⟨u, hu⟩

end Helpers_lem_bcv_poly_rational_coordinates
