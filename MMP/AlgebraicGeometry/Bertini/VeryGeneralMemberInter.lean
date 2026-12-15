module
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMember

/-!
# Intersections of sets containing a very general member

Let `X` be a normal variety over an algebraically closed field `k` and `A₀` a `ℚ`-divisor on `X`.
If each set `𝒢 i` of `ℚ`-divisors, for `i` in a nonempty countable index type, contains a very
general member of the class of `A₀` (`BCHM.ContainsVeryGeneralMember`), then the intersection
`⋂ i, 𝒢 i` contains a very general member of the class of `A₀`. For each `m ≥ 2` such that `m A₀`
is a Cartier divisor `H` with `𝒪_X(H)` very ample, the set of points `A'` of `|m A₀|` with
`(1 / m) A' ∈ ⋂ i, 𝒢 i` is the intersection over `i` of the sets of points `A'` with
`(1 / m) A' ∈ 𝒢 i`. A set is very general (`IsVeryGeneral`) when it contains every closed point
outside a countable union of proper closed subsets, so a countable intersection of very general
sets is very general.

## Main results

* `BCHM.containsVeryGeneralMember_iInter`: a nonempty countable intersection of sets each
  containing a very general member of the class of `A₀` contains a very general member of the
  class of `A₀`.

## Implementation notes

The index type `ι` of `BCHM.containsVeryGeneralMember_iInter` may be any nonempty countable type,
since a countable intersection of very general sets is very general. [BCHM] proves the finite case
`ι := Fin r` with `r ≥ 1`: if each of finitely many sets `𝒢₁, …, 𝒢ᵣ` contains a very general
member of the class of `A₀`, then `𝒢₁ ∩ ⋯ ∩ 𝒢ᵣ` contains a very general member of the class of
`A₀`. Nonemptiness of `ι` is needed: for the empty family the intersection is the set of all
`ℚ`-divisors, and the whole of `|m A₀|` is not very general when `|m A₀|` is empty, since an
empty space has no proper closed subset.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

private theorem isVeryGeneral_of_iInter_subset {T : Type*} [TopologicalSpace T]
    {ι : Sort*} [Countable ι] [Nonempty ι] {S : ι → Set T} {S' : Set T}
    (h : ∀ i, MMP.IsVeryGeneral (S i)) (hS : ⋂ i, S i ⊆ S') : MMP.IsVeryGeneral S' := by
  choose Z hZ hZS using h
  obtain ⟨e, he⟩ := exists_surjective_nat (PProd ι ℕ)
  refine ⟨fun n => Z (e n).1 (e n).2, fun n => hZ _ _, ?_⟩
  intro x hx
  apply hS
  rw [Set.mem_iInter]
  intro i
  apply hZS i
  refine ⟨hx.1, ?_⟩
  intro hmem
  apply hx.2
  rw [Set.mem_iUnion] at hmem ⊢
  obtain ⟨j, hj⟩ := hmem
  obtain ⟨n, hn⟩ := he ⟨i, j⟩
  refine ⟨n, ?_⟩
  rw [hn]
  exact hj

/-- **Intersections of sets containing a very general member.** If each set `𝒢 i` of `ℚ`-divisors
on `X`, for `i` in a nonempty countable index type, contains a very general member of the class of
`A₀`, then their intersection `⋂ i, 𝒢 i` contains a very general member of the class of `A₀`. -/
@[mmp "lem_bnv_member_intersection"]
public theorem containsVeryGeneralMember_iInter {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [IsIntegral X] {A₀ : QDivisor X} {ι : Sort*} [Countable ι] [Nonempty ι]
    {𝒢 : ι → Set (QDivisor X)} (h : ∀ i, ContainsVeryGeneralMember sX A₀ (𝒢 i)) :
    ContainsVeryGeneralMember sX A₀ (⋂ i, 𝒢 i) := by
  intro m hm H hH hC hV hfin
  refine isVeryGeneral_of_iInter_subset
    (S := fun i => _) (fun i => h i m hm H hH hC hV hfin) ?_
  intro p hp hcl σ hσ hσp
  rw [Set.mem_iInter]
  intro i
  exact (Set.mem_iInter.1 hp i) hcl σ hσ hσp

end MMP.BCHM
