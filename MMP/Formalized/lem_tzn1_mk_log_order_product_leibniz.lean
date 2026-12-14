module
public import Mathlib
public import MMP.Attr

/-!
# The Leibniz rule for a composite of derivations

Let `A` be a (not necessarily commutative or associative) semiring and `δ₁, …, δₖ : A → A`
additive maps, each satisfying the Leibniz rule `δᵢ (x * y) = δᵢ x * y + x * δᵢ y`. Then the
composite `δ₁ ∘ ⋯ ∘ δₖ` satisfies the general Leibniz rule
`(δ₁ ∘ ⋯ ∘ δₖ) (x * y) = ∑_{S ⊆ {1, …, k}} δ_S x * δ_{Sᶜ} y`,
where `δ_T` is the composite of the `δᵢ`, `i ∈ T`, taken in increasing order of `i`, and the
empty composite is the identity.

## Main results

* `foldr_finRange_apply_mul`: the general Leibniz rule for `δ₁ ∘ ⋯ ∘ δₖ`.

## Implementation notes

* The index set `{1, …, k}` is `Fin k`. The composite `δ_T` of the `δᵢ`, `i ∈ T`, in increasing
  order, applied to `x`, is `((List.finRange k).filter (· ∈ T)).foldr (fun i a ↦ δ i a) x`; for
  `T = univ` this is `(List.finRange k).foldr (fun i a ↦ δ i a) x = δ 0 (δ 1 (⋯ (δ (k-1) x)))`.
* The rule is stated in [ATW_relative] for a commutative ring; the proof uses neither
  commutativity, associativity, a unit nor negation, so it is stated for a
  `NonUnitalNonAssocSemiring`. Additivity is bundled by taking `δ i : A →+ A`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

@[expose] public section

namespace MMP

private theorem filter_map_mem {k : ℕ} (S : Finset (Fin k)) :
    (List.finRange (k+1)).filter (fun i => i ∈ S.map (Fin.succEmb k)) =
      ((List.finRange k).filter (· ∈ S)).map Fin.succ := by
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  simp [Function.comp_def]

private theorem filter_map_mem' {k : ℕ} (S : Finset (Fin k)) :
    (List.finRange (k+1)).filter (fun i => i ∈ insert 0 (S.map (Fin.succEmb k))) =
      0 :: ((List.finRange k).filter (· ∈ S)).map Fin.succ := by
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  simp [Function.comp_def]

private theorem filter_map_not {k : ℕ} (S : Finset (Fin k)) :
    (List.finRange (k+1)).filter (fun i => i ∉ S.map (Fin.succEmb k)) =
      0 :: ((List.finRange k).filter (· ∉ S)).map Fin.succ := by
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  simp [Function.comp_def]

private theorem filter_map_not' {k : ℕ} (S : Finset (Fin k)) :
    (List.finRange (k+1)).filter (fun i => i ∉ insert 0 (S.map (Fin.succEmb k))) =
      ((List.finRange k).filter (· ∉ S)).map Fin.succ := by
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  simp [Function.comp_def]

private theorem sum_finset_succ {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin (k+1)) → M) :
    ∑ T, f T = ∑ S : Finset (Fin k), f (S.map (Fin.succEmb k)) +
      ∑ S : Finset (Fin k), f (insert 0 (S.map (Fin.succEmb k))) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin (k+1)) => 0 ∈ T)]
  rw [add_comm]
  congr 1
  · refine Finset.sum_nbij' (fun T => Finset.univ.filter (fun j : Fin k => j.succ ∈ T))
      (fun S => S.map (Fin.succEmb k)) ?_ ?_ ?_ ?_ ?_
    · intro T _; simp
    · intro S _; simp
    · intro T hT
      simp at hT
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [hT]
      · intro i; simp
    · intro S _; ext j; simp
    · intro T hT
      simp at hT
      congr 1
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [hT]
      · intro i; simp
  · refine Finset.sum_nbij' (fun T => Finset.univ.filter (fun j : Fin k => j.succ ∈ T))
      (fun S => insert 0 (S.map (Fin.succEmb k))) ?_ ?_ ?_ ?_ ?_
    · intro T _; simp
    · intro S _; simp
    · intro T hT
      simp at hT
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [hT]
      · intro i; simp
    · intro S _; ext j; simp
    · intro T hT
      simp at hT
      congr 1
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [hT]
      · intro i; simp

/-- *General Leibniz rule for a composite of derivations*: if `δ₀, …, δ_{k-1}` are additive
self-maps of a semiring `A`, each satisfying the Leibniz rule, then
`(δ₀ ∘ ⋯ ∘ δ_{k-1}) (x * y) = ∑_S δ_S x * δ_{Sᶜ} y`, where `S` runs over the subsets of `Fin k`
and `δ_T` is the composite of the `δ i`, `i ∈ T`, in increasing order of `i`. -/
@[mmp "lem_tzn1_mk_log_order_product_leibniz"]
public theorem foldr_finRange_apply_mul {A : Type*} [NonUnitalNonAssocSemiring A] {k : ℕ}
    (δ : Fin k → A →+ A) (hδ : ∀ i x y, δ i (x * y) = δ i x * y + x * δ i y) (x y : A) :
    (List.finRange k).foldr (fun i a ↦ δ i a) (x * y) =
      ∑ S : Finset (Fin k),
        ((List.finRange k).filter (· ∈ S)).foldr (fun i a ↦ δ i a) x *
          ((List.finRange k).filter (· ∉ S)).foldr (fun i a ↦ δ i a) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_finset_succ]
    simp only [filter_map_mem, filter_map_mem', filter_map_not, filter_map_not',
      List.foldr_cons, List.foldr_map]
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map,
      ih (fun i => δ i.succ) (fun i => hδ i.succ), map_sum]
    simp only [hδ, Finset.sum_add_distrib]
    rw [add_comm]

end MMP

end
