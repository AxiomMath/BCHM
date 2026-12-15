module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_bcv_rational_affine_intersection`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_rational_affine_intersection` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_rational_affine_intersection

open Matrix
variable {ι : Type*}




/-- A real vector `c` in the kernel of a rational matrix `A` is a finite real combination of
rational vectors in the kernel of `A`: expand the coordinates of `c` in a `ℚ`-basis of their
`ℚ`-span, and use the `ℚ`-linear independence of that basis. -/
lemma exists_rat_family {σ κ : Type*} [Fintype σ] (A : Matrix κ σ ℚ) (c : σ → ℝ)
    (hc : (A.map ((↑) : ℚ → ℝ)) *ᵥ c = 0) :
    ∃ (m : ℕ) (q : Fin m → σ → ℚ) (b : Fin m → ℝ), (∀ l, A *ᵥ q l = 0) ∧
      ∀ s, c s = ∑ l, b l * (q l s : ℝ) := by
  classical
  let M : Submodule ℚ ℝ := Submodule.span ℚ (Set.range c)
  haveI : FiniteDimensional ℚ M := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  let bs := Module.finBasis ℚ M
  let cM : σ → M := fun s => ⟨c s, Submodule.subset_span ⟨s, rfl⟩⟩
  have hcs : ∀ s, c s = ∑ l, ((bs.repr (cM s) l : ℚ) : ℝ) * (bs l : ℝ) := by
    intro s
    have := congrArg Subtype.val (bs.sum_repr (cM s))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at this
    push_cast at this
    exact this.symm
  refine ⟨_, fun l s => bs.repr (cM s) l, fun l => (bs l : ℝ), ?_, ?_⟩
  · intro l
    funext k
    have h1 : ∑ l, (∑ s, A k s * bs.repr (cM s) l) • bs l = 0 := by
      apply Subtype.ext
      have := congrFun hc k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def]
      push_cast
      simp only [hcs, Finset.mul_sum] at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have h2 := Fintype.linearIndependent_iff.1 bs.linearIndependent _ h1 l
    simpa [Matrix.mulVec, dotProduct] using h2
  · intro s
    rw [hcs]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

/-- The real kernel of a rational matrix is spanned by finitely many rational vectors, which are
independent of the real vector in the kernel. -/
lemma exists_finite_rat_basis {σ κ : Type*} [Fintype σ] (A : Matrix κ σ ℚ) :
    ∃ (r : ℕ) (β : Fin r → σ → ℚ), (∀ i, A *ᵥ β i = 0) ∧
      ∀ c : σ → ℝ, (A.map ((↑) : ℚ → ℝ)) *ᵥ c = 0 →
        ∃ t : Fin r → ℝ, ∀ s, c s = ∑ i, t i * (β i s : ℝ) := by
  classical
  let S : Submodule ℚ (σ → ℚ) := LinearMap.ker (Matrix.mulVecLin A)
  let bS := Module.finBasis ℚ S
  refine ⟨_, fun i => (bS i : σ → ℚ), fun i => (bS i).2, ?_⟩
  intro c hc
  obtain ⟨m, q, b, hq, hcq⟩ := exists_rat_family A c hc
  have hq' : ∀ l, q l ∈ S := fun l => LinearMap.mem_ker.2 (by simpa using hq l)
  refine ⟨fun i => ∑ l, b l * (bS.repr ⟨q l, hq' l⟩ i : ℚ), fun s => ?_⟩
  have hqs : ∀ l s, (q l s : ℝ) =
      ∑ i, ((bS.repr ⟨q l, hq' l⟩ i : ℚ) : ℝ) * (((bS i : S) : σ → ℚ) s : ℝ) := by
    intro l s
    have := congrArg (fun x : S => ((x : σ → ℚ) s : ℝ)) (bS.sum_repr ⟨q l, hq' l⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    push_cast at this
    exact this.symm
  rw [hcq]
  simp only [hqs, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma cast_mulVec_eq_zero {σ κ : Type*} [Fintype σ] (A : Matrix κ σ ℚ) (q : σ → ℚ)
    (h : A *ᵥ q = 0) : (A.map ((↑) : ℚ → ℝ)) *ᵥ (fun s => (q s : ℝ)) = 0 := by
  funext k
  have := RingHom.map_mulVec (Rat.castHom ℝ) A q k
  rw [h] at this
  have h3 : ((A.map (Rat.castHom ℝ)) *ᵥ ((Rat.castHom ℝ) ∘ q)) k = 0 := by
    rw [← this]; simp
  exact h3

lemma eval_affine {p : ℕ} (d₀ : ι → ℚ) (d : Fin p → ι → ℚ) (t : Fin p → ℝ) (k : ι) :
    ((fun j => (d₀ j : ℝ)) + ∑ i, t i • fun j => (d i j : ℝ)) k
      = (d₀ k : ℝ) + ∑ i, t i * (d i k : ℝ) := by
  simp [Finset.sum_apply]

end Helpers_lem_bcv_rational_affine_intersection
