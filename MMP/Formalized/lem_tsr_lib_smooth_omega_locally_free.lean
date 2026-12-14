module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic

/-!
# Differentials of a smooth open subscheme of a variety

Let `X` be an irreducible scheme locally of finite type over a field `k`, of dimension `n`
(for instance a variety of dimension `n` over `ℂ`), and let `U ⊆ X` be an open subscheme which is
smooth over `k`. Every point of `X` has local dimension `n`, so `U ⟶ Spec k` is smooth of
relative dimension `n`. Hence the sheaf of relative differentials `Ω_{U/k}` is a finite locally
free `𝒪_U`-module of rank `n`, and its top exterior power `Ω^n_{U/k} = ⋀ⁿ Ω_{U/k}` is finite
locally free of rank one.

## Main results

* `isFiniteLocallyFreeOfRank_relativeDifferentials_of_smooth_opens`: `Ω_{U/k}` is locally free of
  rank `n` and `Ω^n_{U/k}` is locally free of rank one.

## Implementation notes

The result is stated over an arbitrary field `k`, assuming only that `X` is irreducible and
locally of finite type over `k`, as every variety is. These hypotheses give that every point of
`X`, hence of the open `U`, has local dimension `dim X`, which is the relative dimension of the
smooth morphism `U ⟶ Spec k`.

## References

* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- **Differentials of a smooth open subscheme of a variety.** Let `X` be an irreducible scheme
of dimension `n`, locally of finite type over a field `k`, and `U ⊆ X` an open subscheme smooth
over `k`. Then `Ω_{U/k}` is a finite locally free `𝒪_U`-module of rank `n`, and
`Ω^n_{U/k} = ⋀ⁿ Ω_{U/k}` is finite locally free of rank one. -/
@[mmp "lem_tsr_lib_smooth_omega_locally_free"]
public theorem isFiniteLocallyFreeOfRank_relativeDifferentials_of_smooth_opens {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IrreducibleSpace X] [LocallyOfFiniteType f]
    {n : ℕ} (hn : topologicalKrullDim X = n) (U : X.Opens) [Smooth (U.ι ≫ f)] :
    SheafOfModules.IsFiniteLocallyFreeOfRank (Scheme.Hom.relativeDifferentials (U.ι ≫ f)) n ∧
      SheafOfModules.IsFiniteLocallyFreeOfRank
        (Scheme.Hom.relativeDifferentialForms (U.ι ≫ f) n) 1 := by
  haveI : SmoothOfRelativeDimension n (U.ι ≫ f) := by
    refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq _ n fun x => ?_
    have heq : ((U.ι ≫ f) ⁻¹' {(U.ι ≫ f) x}) = (Set.univ : Set U) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    let e : (U.ι ≫ f).fiber ((U.ι ≫ f) x) ≃ₜ U :=
      ((U.ι ≫ f).fiberHomeo _).trans ((Homeomorph.setCongr heq).trans (Homeomorph.Set.univ U))
    rw [topologicalKrullDimAt_eq_of_homeomorph e,
      ← U.ι.isOpenEmbedding.topologicalKrullDimAt_eq,
      ← AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f, hn]
  haveI := Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials (U.ι ≫ f) n
  refine ⟨this, ?_⟩
  have h := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower
    (Scheme.Hom.relativeDifferentials (U.ι ≫ f)) n n
  rw [Nat.choose_self] at h
  exact h

end MMP
