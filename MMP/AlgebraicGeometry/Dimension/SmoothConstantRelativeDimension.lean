module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic

/-!
# Smooth morphisms of varieties have constant relative dimension

Let $k$ be a field, let $Y$ be an irreducible scheme smooth over $k$ of topological Krull dimension
$d_Y$, and let $z : V \to Y$ be a smooth morphism from an irreducible scheme $V$ of topological
Krull dimension $d_V$. Then the sheaf of relative differentials $\Omega_{V/Y}$ is a finite locally
free $\mathcal{O}_V$-module of constant rank $d_V - d_Y$.

## Main results

* `isFiniteLocallyFreeOfRank_relativeDifferentials_of_smooth_of_irreducible`: $\Omega_{V/Y}$ is
  finite locally free of rank $d_V - d_Y$.

## Implementation notes

A variety over $k$ is modelled as an irreducible scheme smooth over $k$. Irreducibility of $V$ and
$Y$, together with smoothness of $Y \to \operatorname{Spec} k$ and of $z$, gives that every point
of $V$ (resp. $Y$) has local dimension $d_V$ (resp. $d_Y$). The subtraction $d_V - d_Y$ is
truncated subtraction in $\mathbb{N}$; it agrees with the integer difference, since $d_Y \le d_V$
for a smooth (hence flat) morphism with nonempty source.

## References

* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
* [Stacks Project, Tag 02K4](https://stacks.math.columbia.edu/tag/02K4)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- **Smooth morphisms of varieties have constant relative dimension.** Let `fY : Y ⟶ Spec k` be
smooth with `Y` irreducible of dimension `dY`, and let `z : V ⟶ Y` be smooth with `V` irreducible
of dimension `dV`. Then `Ω_{V/Y}` is finite locally free of rank `dV - dY`. -/
@[mmp "lem_tsr_res2_smooth_constant_dimension"]
public theorem isFiniteLocallyFreeOfRank_relativeDifferentials_of_smooth_of_irreducible
    {k : Type u} [Field k] {V Y : Scheme.{u}} (fY : Y ⟶ Spec (.of k)) [Smooth fY]
    [IrreducibleSpace Y] [IrreducibleSpace V] (z : V ⟶ Y) [Smooth z] {dV dY : ℕ}
    (hV : topologicalKrullDim V = dV) (hY : topologicalKrullDim Y = dY) :
    SheafOfModules.IsFiniteLocallyFreeOfRank (Scheme.Hom.relativeDifferentials z) (dV - dY) := by
  haveI : LocallyOfFiniteType (z ≫ fY) := inferInstance
  haveI : Smooth (z ≫ fY) := inferInstance
  have hc : IsLocallyConstant fun v : V =>
      topologicalKrullDimAt (z.fiber (z v)) (z.asFiber v) :=
    isLocallyConstant_fiberDimensionAt z (syntomic_of_smooth z)
  obtain ⟨v₀, -⟩ := (IrreducibleSpace.isIrreducible_univ V).nonempty
  set d : ℕ := Module.finrank (ToType (V.sheaf.presheaf.stalk v₀))
    (ToType (TopCat.Presheaf.stalk (Scheme.Hom.relativeDifferentials z).val.presheaf v₀)) with hd
  have hpre : _root_.IsPreconnected (Set.univ : Set V) :=
    IsPreirreducible.isPreconnected (IrreducibleSpace.isIrreducible_univ V).2
  have hz : ∀ v : V, topologicalKrullDimAt (z.fiber (z v)) (z.asFiber v) = d := fun v =>
    (hc.apply_eq_of_isPreconnected hpre (Set.mem_univ v) (Set.mem_univ v₀)).trans
      (finrank_stalk_relativeDifferentials_eq_fiberDimensionAt z v₀).symm
  haveI hzd : SmoothOfRelativeDimension d z :=
    Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq z d hz
  haveI hfd : SmoothOfRelativeDimension dY fY := by
    refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq _ dY fun x => ?_
    have heq : (fY ⁻¹' {fY x}) = (Set.univ : Set Y) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    let e : fY.fiber (fY x) ≃ₜ Y :=
      (fY.fiberHomeo _).trans ((Homeomorph.setCongr heq).trans (Homeomorph.Set.univ Y))
    rw [topologicalKrullDimAt_eq_of_homeomorph e,
      ← AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y fY, hY]
  haveI hcd : SmoothOfRelativeDimension (d + dY) (z ≫ fY) :=
    smoothOfRelativeDimension_comp d dY z fY
  have hdim : (dV : WithBot ℕ∞) = ((d + dY : ℕ) : WithBot ℕ∞) := by
    rw [← hV]
    have heq : ((z ≫ fY) ⁻¹' {(z ≫ fY) v₀}) = (Set.univ : Set V) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    let e : (z ≫ fY).fiber ((z ≫ fY) v₀) ≃ₜ V :=
      ((z ≫ fY).fiberHomeo _).trans ((Homeomorph.setCongr heq).trans (Homeomorph.Set.univ V))
    have h1 := fiberDimensionAt_eq_of_smoothOfRelativeDimension (z ≫ fY) (d + dY) v₀
    rw [topologicalKrullDimAt_eq_of_homeomorph e,
      ← AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k V
        (z ≫ fY)] at h1
    exact h1
  have h2 : dV = d + dY := by exact_mod_cast hdim.symm.symm
  have h3 : dV - dY = d := by omega
  rw [h3]
  exact Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials z d

end MMP
