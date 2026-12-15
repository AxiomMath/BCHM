module
public import MMP.NumberTheory.DiophantineApproximation.ClosedSubgroupIntegralFunctional

/-!
# Kronecker's theorem

Let `t ∈ ℝ^ι`, `ι` finite, be such that `a ⬝ t ∉ ℤ` for every nonzero integral vector `a ∈ ℤ^ι`.
Then the subgroup `{m t + c | m ∈ ℤ, c ∈ ℤ^ι}` of `ℝ^ι` is dense. Equivalently, the image of `t`
in the torus `ℝ^ι / ℤ^ι` generates a dense cyclic subgroup.

## Main results

* `dense_zsmul_add_intCast`: if `∑ i, a i * t i ∉ ℤ` for every nonzero `a : ι → ℤ`,
  then `{m • t + c | m ∈ ℤ, c : ι → ℤ}` is dense in `ι → ℝ`.

## Implementation notes

The space `ℝ^ι` is modelled as `ι → ℝ` for a finite index type `ι`; the Euclidean space `ℝ^n`
is the case `ι = Fin n`. Integral vectors `c : ι → ℤ` enter `ι → ℝ` through the coordinatewise
cast, and the dot product `a ⬝ t` is written as the sum `∑ i, a i * t i`. Density follows without
the structure theory of compact connected abelian Lie groups: the closure of
`{m t + c | m ∈ ℤ, c ∈ ℤ^ι}` is a closed subgroup of `ℝ^ι` containing `ℤ^ι`, and every proper
closed subgroup of `ℝ^ι` containing `ℤ^ι` is annihilated modulo `ℤ` by a nonzero integral linear
form.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 3.7.6
-/

namespace MMP.BCHM

/-- **Kronecker's theorem.** If `t ∈ ℝ^ι` satisfies `a ⬝ t ∉ ℤ` for every nonzero `a ∈ ℤ^ι`, then
`{m t + c | m ∈ ℤ, c ∈ ℤ^ι}` is dense in `ℝ^ι`. -/
@[mmp "lem_bcv_conv_kronecker"]
public theorem dense_zsmul_add_intCast {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (ht : ∀ a : ι → ℤ, a ≠ 0 → ∀ z : ℤ, ∑ i, (a i : ℝ) * t i ≠ z) :
    Dense {x : ι → ℝ | ∃ (m : ℤ) (c : ι → ℤ), x = m • t + fun i => (c i : ℝ)} := by
  classical
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {x : ι → ℝ | ∃ (m : ℤ) (c : ι → ℤ), x = m • t + fun i => (c i : ℝ)}
      add_mem' := by
        rintro x y ⟨m, c, rfl⟩ ⟨n, d, rfl⟩
        refine ⟨m + n, c + d, ?_⟩
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_eq_mul, Pi.add_apply,
          Int.cast_add, zsmul_eq_mul]
        ring
      zero_mem' := ⟨0, 0, by ext i; simp⟩
      neg_mem' := by
        rintro x ⟨m, c, rfl⟩
        refine ⟨-m, -c, ?_⟩
        ext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_smul,
          Int.cast_neg, neg_add] }
  have hG : (G : Set (ι → ℝ)) =
      {x : ι → ℝ | ∃ (m : ℤ) (c : ι → ℤ), x = m • t + fun i => (c i : ℝ)} := rfl
  rw [← hG]
  by_contra hD
  have hne : G.topologicalClosure ≠ ⊤ := by
    intro h
    apply hD
    intro x
    have : x ∈ (G.topologicalClosure : Set (ι → ℝ)) := by rw [h]; trivial
    rwa [AddSubgroup.topologicalClosure_coe] at this
  obtain ⟨a, ha, hmem⟩ := AddSubgroup.exists_ne_zero_forall_dotProduct_mem_range_intCast
    G.topologicalClosure (AddSubgroup.isClosed_topologicalClosure G)
    (fun z => G.le_topologicalClosure ⟨0, z, by ext i; simp⟩) hne
  have htH : t ∈ G.topologicalClosure :=
    G.le_topologicalClosure ⟨1, 0, by ext i; simp⟩
  obtain ⟨z, hz⟩ := hmem t htH
  exact ht a ha z (by simpa [dotProduct] using hz.symm)

end MMP.BCHM
