module
public import MMP.AlgebraicGeometry.Intersection.InvertibleSheafCurveDegree
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections

/-!
# A Riemann–Roch inequality on a curve

Let `k` be a field, `X` a `k`-scheme with structure morphism `sX : X ⟶ Spec k` and `i : C ⟶ X` a
morphism from a scheme `C` of dimension at most one such that `i ≫ sX` is proper (for instance the
inclusion of a closed subscheme of dimension at most one of a proper `k`-scheme). For an invertible
sheaf `L` on `X`, write `L|_C` for the pull-back `i^* L`, `𝒪_C` for the structure sheaf of `C`,
`hⁿ(C, -)` for the `k`-dimension of the `n`-th cohomology, `χ(C, -)` for the Euler characteristic
and `deg_C L` for `Mori.degreeOn`. The cohomology of `L|_C` vanishes in degrees `≥ 2`, so
`χ(C, L|_C) = h⁰(C, L|_C) - h¹(C, L|_C) ≤ h⁰(C, L|_C)`. Since `deg_C L = χ(C, L|_C) - χ(C, 𝒪_C)`
(`Mori.degreeOn_eq_eulerCharacteristic_sub`), it follows that `h⁰(C, L|_C) ≥ deg_C L + χ(C, 𝒪_C)`.

## Main results

* `Mori.degreeOn_add_eulerChar_le_finrank_cohomologyOverField_zero`: the inequality
  `deg_C L + χ(C, 𝒪_C) ≤ h⁰(C, L|_C)`.

## Implementation notes

The curve is a morphism `i : C ⟶ X` with `i ≫ sX` proper and `topologicalKrullDim C ≤ 1`, the
hypotheses of `Mori.degreeOn`; a closed subscheme of dimension at most one of a proper `k`-scheme
is the case of a closed immersion `i`, for which properness of `i ≫ sX` is found by instance
search. Neither the closed-immersion condition nor properness of `X` enters the argument.

The Euler characteristic `χ(C, 𝒪_C)` is written as the finite sum `∑ᶠ n, (-1)ⁿ hⁿ(C, 𝒪_C)`, which
equals `AlgebraicGeometry.eulerCharacteristic` of `𝒪_C` by
`AlgebraicGeometry.eulerCharacteristic_eq_finsum` once the coherence of `𝒪_C` is supplied. The
`k`-dimension `h⁰(C, L|_C)` is the `finrank` of `AlgebraicGeometry.cohomologyOverField` in degree
`0` of the pull-back `i^* L`.

## References

* [Kollár, Mori, *Birational geometry of algebraic varieties*, Notation 0.4, 1.34][KM98]
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Riemann–Roch inequality on a curve.** Let `X` be a scheme over a field `k` with structure
morphism `sX`, `i : C ⟶ X` a morphism from a scheme `C` of dimension at most one which is proper
over `k`, and `L` an invertible sheaf on `X`. Then `deg_C L + χ(C, 𝒪_C) ≤ h⁰(C, L|_C)`, where
`χ(C, 𝒪_C) = ∑ₙ (-1)ⁿ hⁿ(C, 𝒪_C)` and all dimensions are over `k`. -/
@[mmp "lem_nud_growth_movable_curve_riemann_roch"]
public theorem degreeOn_add_eulerChar_le_finrank_cohomologyOverField_zero (k : Type u) [Field k]
    {X C : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (i : C ⟶ X) [IsProper (i ≫ sX)]
    (hdim : topologicalKrullDim C ≤ 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    degreeOn k sX i hdim L +
        ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
          (Module.finrank k
            (cohomologyOverField k (i ≫ sX) (SheafOfModules.unit C.ringCatSheaf) n) : ℤ) ≤
      (Module.finrank k
        (cohomologyOverField k (i ≫ sX) ((Scheme.Modules.pullback i).obj L) 0) : ℤ) := by
  haveI : LocallyOfFiniteType (i ≫ sX) := (inferInstance : IsProper (i ≫ sX)).toLocallyOfFiniteType
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  haveI hP : SheafOfModules.IsCoherent ((Scheme.Modules.pullback i).obj L) :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible C _
  haveI hO : SheafOfModules.IsCoherent (SheafOfModules.unit C.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have hz : ∀ (F : C.Modules) [F.IsCoherent] (n : ℕ), 2 ≤ n →
      Module.finrank k (cohomologyOverField k (i ≫ sX) F n) = 0 := by
    intro F _ n hn
    obtain ⟨-, hv⟩ := MMP.finiteDimensional_and_isZero_cohomologyOverField_of_isProper k
      (i ≫ sX) F
    have hsupp : topologicalKrullDim (SheafOfModules.supp F) ≤ 1 :=
      (topologicalKrullDim_subspace_le C _).trans hdim
    have h := hv n (lt_of_le_of_lt hsupp (by exact_mod_cast hn))
    haveI := ModuleCat.isZero_iff_subsingleton.mp h
    exact Module.finrank_zero_of_subsingleton
  rw [degreeOn_eq_invertibleCurveDegree, invertibleCurveDegree]
  have hfin : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      (-1 : ℤ) ^ n * (Module.finrank k
        (cohomologyOverField k (i ≫ sX) ((Scheme.Modules.pullback i).obj L) n) : ℤ) = 0 := by
    intro n hn
    have : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    rw [hz _ n this]; simp
  rw [sub_add_cancel, finsum_eq_sum_of_support_subset
    (fun n : ℕ => (-1 : ℤ) ^ n * (Module.finrank k
        (cohomologyOverField k (i ≫ sX) ((Scheme.Modules.pullback i).obj L) n) : ℤ))
    (s := ({0, 1} : Finset ℕ))
    (fun n hn => by
      by_contra h
      exact hn (hfin n h))]
  simp

end MMP.Mori
