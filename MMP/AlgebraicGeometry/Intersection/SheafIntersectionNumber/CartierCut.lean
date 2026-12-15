module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.CartierRestriction
public import MMP.AlgebraicGeometry.Chow.CycleClassDegree

/-!
# Cutting an intersection number by an effective Cartier divisor in the last slot

Let `X` be proper over a field `k`, `i : Z ⟶ X` a closed subscheme of dimension at most `d + 1`,
`L₁, …, L_{d+1}` invertible sheaves on `X`, and `D` an effective Cartier divisor on `Z` with
`L_{d+1}|_Z ≅ 𝒪_Z(D)`. Then the intersection number `(L₁ ⋯ L_{d+1} · Z)` equals `(L₁ ⋯ L_d · D)`,
the latter computed along the closed immersion `D ⟶ Z ⟶ X`.

## Main results

* `Mori.sheafIntersectionNumber_eq_of_isEffective_last`: cutting down by an effective Cartier
  divisor of the subscheme that represents the last invertible sheaf.

## Implementation notes

In Kollár–Mori, *Birational geometry of algebraic varieties*, the `L_j` are Cartier divisors on
`X`; here they enter through their invertible sheaves `𝒪_X(L_j)`, as in
`Mori.sheafIntersectionNumber`; this is more general, since only the sheaves matter. The divisor
`D` of `Z` is a Cartier divisor on `Z` (an element of `Z.CartierDivisor`) that is effective, and
its closed subscheme is `CartierDivisor.subscheme D hD`. The variant with the cut in the first
slot is `Mori.sheafIntersectionNumber_eq_of_isEffective`.

## References

* J. Kollár, S. Mori, *Birational geometry of algebraic varieties*, 1.33–1.34
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Cutting down by an effective Cartier divisor (last slot).** Let `X` be proper over a field
`k`, `i : Z ⟶ X` a closed subscheme of dimension at most `d + 1`, `L₁, …, L_{d+1}` invertible
sheaves on `X`, and `D` an effective Cartier divisor on `Z` with `L_{d+1}|_Z ≅ 𝒪_Z(D)`. Then
`(L₁ ⋯ L_{d+1} · Z) = (L₁ ⋯ L_d · D)`, the right side computed along `D ⟶ Z ⟶ X`. -/
@[mmp "lem_mmp_foundation_cohomological_intersection_cartier_cut"]
public theorem sheafIntersectionNumber_eq_of_isEffective_last (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ (d + 1 : ℕ)) (L : Fin (d + 1) → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    (D : Z.CartierDivisor) (hD : MMP.Intersection.IsEffective D)
    (e : (Scheme.Modules.pullback i).obj (L (Fin.last d)) ≅ MMP.CartierDivisor.sheaf D) :
    sheafIntersectionNumber k f i (d + 1) hd L =
      sheafIntersectionNumber k f ((MMP.CartierDivisor.subscheme D hD).subschemeι ≫ i) d
        (topologicalKrullDim_subscheme_le_of_isEffective k f i d hd D hD)
        fun t : Fin d => L t.castSucc := by
  set σ : Equiv.Perm (Fin (d + 1)) := (finRotate (d + 1)).symm with hσ
  have h0 : σ 0 = Fin.last d := by
    rw [hσ, Equiv.symm_apply_eq]; simp
  have hs : ∀ t : Fin d, σ t.succ = t.castSucc := fun t => by
    rw [hσ, Equiv.symm_apply_eq]
    exact Fin.ext (by
      rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last t).ne]; simp)
  have hperm : sheafIntersectionNumber k f i (d + 1) hd (fun j => L (σ j)) =
      sheafIntersectionNumber k f i (d + 1) hd L := by
    rw [Snapper.sheafIntersectionNumber_eq_intersectionNumber,
      Snapper.sheafIntersectionNumber_eq_intersectionNumber]
    exact AlgebraicGeometry.intersectionNumber_comp_perm k f i (d + 1) hd L σ
  rw [← hperm]
  have e' : (Scheme.Modules.pullback i).obj ((fun j => L (σ j)) 0) ≅
      MMP.CartierDivisor.sheaf D := by
    simpa only [h0] using e
  rw [sheafIntersectionNumber_eq_of_isEffective k f i d hd (fun j => L (σ j)) D hD e']
  exact sheafIntersectionNumber_congr_sheaves k f _ d _ (funext fun t => by simp only [hs])

end MMP.Mori
