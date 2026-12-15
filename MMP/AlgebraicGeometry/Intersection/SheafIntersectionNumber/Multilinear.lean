module

public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import MMP.AlgebraicGeometry.Divisor.CartierDivisorSheafSections
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

/-!
# Multilinearity of cohomological intersection numbers

Let `X` be a proper scheme over a field `k`, `i : Z ⟶ X` a closed subscheme of dimension at
most `d`, and `L₁, …, L_d` invertible sheaves on `X`. The intersection number
`(L₁ ⋯ L_d · Z) = ∑_{I ⊆ {1, …, d}} (-1)^{|I|} χ(Z, 𝒪_Z(-∑_{j ∈ I} L_j))` is additive in the
Cartier divisor of each slot, `(⋯ 𝒪_X(B + B') ⋯ · Z) = (⋯ 𝒪_X(B) ⋯ · Z) + (⋯ 𝒪_X(B') ⋯ · Z)`,
and depends only on the isomorphism classes of the sheaves `L_j`.

## Main results

* `Mori.sheafIntersectionNumber_update_sheaf_add_and_congr_iso`: additivity in a Cartier slot
  together with invariance under isomorphisms of the invertible sheaves.

## Implementation notes

[KollarMori] states additivity in the first slot for a family of Cartier divisors `L_j`, and
invariance for the sheaves `𝒪_X(L_j)`. Both are stated here for an arbitrary family of
invertible sheaves: additivity in an arbitrary slot `j`, where the sheaf `𝒪_X(B + B')` of a
Cartier divisor is put, and invariance for any two families of pairwise isomorphic invertible
sheaves. The statement of [KollarMori] is the case where every `L_j` is `𝒪_X(D_j)` and `j` is
the first slot.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.33–1.36
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Mori

/-- **Multilinearity of intersection numbers.** Let `X` be a proper `k`-scheme and `i : Z ⟶ X` a
closed subscheme of dimension at most `d`.
1. For invertible sheaves `L₁, …, L_d` on `X`, a slot `j` and Cartier divisors `B, B'`,
   `(⋯ 𝒪_X(B + B') ⋯ · Z) = (⋯ 𝒪_X(B) ⋯ · Z) + (⋯ 𝒪_X(B') ⋯ · Z)`, the sheaf in slot `j`
   being replaced.
2. `(L₁ ⋯ L_d · Z)` depends only on the isomorphism classes of the `L_j`: if `L_j ≅ M_j` for
   every `j`, then `(L₁ ⋯ L_d · Z) = (M₁ ⋯ M_d · Z)`. -/
@[mmp "lem_mmp_foundation_cohomological_intersection_multilinear"]
public theorem sheafIntersectionNumber_update_sheaf_add_and_congr_iso (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) :
    (∀ (L : Fin d → X.Modules) [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
      (j : Fin d) (B B' : X.CartierDivisor),
      @sheafIntersectionNumber k _ X Z f _ i _ d hd
          (Function.update L j (MMP.CartierDivisor.sheaf (B + B'))) (isInvertible_update L j _) =
        @sheafIntersectionNumber k _ X Z f _ i _ d hd
            (Function.update L j (MMP.CartierDivisor.sheaf B)) (isInvertible_update L j _) +
          @sheafIntersectionNumber k _ X Z f _ i _ d hd
            (Function.update L j (MMP.CartierDivisor.sheaf B')) (isInvertible_update L j _)) ∧
    (∀ (L M : Fin d → X.Modules)
      [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
      [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M q)],
      (∀ q, Nonempty (L q ≅ M q)) →
        sheafIntersectionNumber k f i d hd L = sheafIntersectionNumber k f i d hd M) := by
  refine ⟨fun L _ j B B' => ?_, fun L M _ _ e => ?_⟩
  · have := isInvertible_update L j (MMP.CartierDivisor.sheaf (B + B'))
    have := isInvertible_update L j (MMP.CartierDivisor.sheaf B)
    have := isInvertible_update L j (MMP.CartierDivisor.sheaf B')
    rw [Snapper.sheafIntersectionNumber_eq_intersectionNumber,
      Snapper.sheafIntersectionNumber_eq_intersectionNumber,
      Snapper.sheafIntersectionNumber_eq_intersectionNumber]
    refine intersectionNumber_tensor k f i d hd j _ _ _ (fun q hq ↦ ?_) (fun q hq ↦ ?_) ?_
    · simp [Function.update_of_ne hq]
    · simp [Function.update_of_ne hq]
    · exact eqToIso (by simp) ≪≫ (MMP.CartierDivisorSheaf.sheafMulIso B B').symm ≪≫
        eqToIso (by simp only [Function.update_self]; rfl)
  · classical
    rw [Snapper.sheafIntersectionNumber_eq_intersectionNumber,
      Snapper.sheafIntersectionNumber_eq_intersectionNumber]
    let G : Finset (Fin d) → Fin d → X.Modules := fun s q => if q ∈ s then M q else L q
    have hG : ∀ s q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (G s q) := by
      intro s q
      by_cases h : q ∈ s
      · simp only [G, if_pos h]; infer_instance
      · simp only [G, if_neg h]; infer_instance
    have key : ∀ s : Finset (Fin d),
        AlgebraicGeometry.intersectionNumber k f i d hd (G ∅) =
          AlgebraicGeometry.intersectionNumber k f i d hd (G s) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s has ih =>
        refine ih.trans (AlgebraicGeometry.intersectionNumber_eq_of_iso_at k f i d hd _ _ a
          (fun q hq => ?_) ?_)
        · simp [G, Finset.mem_insert, hq]
        · exact eqToIso (by simp [G, has]) ≪≫ (e a).some ≪≫ eqToIso (by simp [G])
    have h0 : G ∅ = L := funext fun q => by simp [G]
    have h1 : G Finset.univ = M := funext fun q => by simp [G]
    rw [← AlgebraicGeometry.intersectionNumber_congr_family k f i d hd h0,
      ← AlgebraicGeometry.intersectionNumber_congr_family k f i d hd h1]
    exact key Finset.univ

end MMP.Mori
