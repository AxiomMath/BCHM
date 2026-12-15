module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.InvertibleSheafOfEffective
public import MMP.AlgebraicGeometry.Divisor.CartierMovingLemma
public import MMP.AlgebraicGeometry.Dimension.EffectiveCartierPureDimension

/-!
# Components of the zero scheme of a section have codimension one

Let `Y` be an integral scheme locally of finite type over a field `k`, `M` an invertible
`𝒪_Y`-module and `σ ∈ Γ(Y, M)` a global section whose zero scheme `Z(σ)` is not all of `Y`.
Then every irreducible component `T` of `Z(σ)` has dimension `dim Y - 1`.

At the generic point `t` of `T` a local equation `g ∈ 𝒪_{Y,t}` of `σ` is a nonzero non-unit,
and the maximal ideal of `𝒪_{Y,t}` is minimal over `(g)`; by Krull's principal ideal theorem
`dim 𝒪_{Y,t} = 1`. Writing `κ(t)` for the residue field at `t` and `k(Y)` for the function
field of `Y`, the formula `dim 𝒪_{Y,t} + trdeg_k κ(t) = trdeg_k k(Y) = dim Y`, valid for an
integral scheme locally of finite type over `k`, then gives `dim T = trdeg_k κ(t) = dim Y - 1`.

## Main results

* `Mori.topologicalKrullDim_add_one_of_maximal_zeroScheme`: an irreducible component `T` of
  the support of `Z(σ)` satisfies `dim T + 1 = dim Y`.

## Implementation notes

The zero scheme `Z(σ)` is `AlgebraicGeometry.zeroScheme Y M σ`, an ideal sheaf on `Y`; the
condition `Z(σ) ≠ Y` is that this ideal sheaf is not `⊥`. An irreducible component of `Z(σ)`
is a maximal irreducible subset of its support, a closed subset of `Y`. Dimensions are
`topologicalKrullDim`, valued in `WithBot ℕ∞`; the conclusion `dim T + 1 = dim Y` avoids
truncated subtraction, and no hypothesis `dim Y ≥ 1` is needed (when `dim Y = 0` the zero
scheme is empty). The field `k` need not be algebraically closed.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], I.1.11A and II.Ex.3.20.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Mori

/-- **Components of the zero scheme of a section have codimension one.** Let `Y` be an integral
scheme locally of finite type over a field `k`, `M` an invertible sheaf on `Y` and `σ ∈ Γ(Y, M)`
with zero scheme `Z(σ) ≠ Y`. Then every irreducible component `T` of `Z(σ)` satisfies
`dim T + 1 = dim Y`. -/
@[mmp "lem_nud_principal_divisor_dimension"]
public theorem topologicalKrullDim_add_one_of_maximal_zeroScheme {k : Type u} [Field k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [LocallyOfFiniteType sY]
    (M : Y.Modules) [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    (σ : Γ(M, ⊤)) (hσ : zeroScheme Y M σ ≠ ⊥) {T : Set Y}
    (hT : Maximal (fun S : Set Y => IsIrreducible S ∧ S ⊆ (zeroScheme Y M σ).support) T) :
    topologicalKrullDim T + 1 = topologicalKrullDim Y := by
  letI : Y.Over (Spec (.of k)) := ⟨sY⟩
  have hne : σ ≠ 0 := by
    rintro rfl
    exact hσ (Stacks.Divisors.zeroScheme_zero_eq_bot M)
  set t := Stacks.SheafOfModules.sectionsOfTop M σ with ht
  have hevaltop : t.eval (Opposite.op ⊤) = σ := Stacks.SheafOfModules.sectionsOfTop_eval_top _ σ
  have hne' : t.eval (Opposite.op ⊤) ≠ 0 := by rwa [hevaltop]
  have hreg := isRegularSection_of_eval_top_ne_zero _ _ hne'
  have hZc := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y _ _).2 hreg
  rw [hevaltop] at hZc
  set D := zeroScheme Y M σ with hD
  have hTc : IsClosed T := by
    have h2 : closure T ⊆ D.support :=
      closure_minimal hT.1.2 (D.support.isClosed)
    have : T = closure T := hT.eq_of_subset ⟨hT.1.1.closure, h2⟩ subset_closure
    rw [this]; exact isClosed_closure
  obtain ⟨z, hz⟩ := QuasiSober.sober hT.1.1 hTc
  have hzD : z ∈ D.support := hT.1.2 (hz.def ▸ subset_closure rfl)
  have hmax : ∀ y ∈ D.support, y ⤳ z → y = z := by
    intro y hy hyz
    have h1 : T ⊆ closure {y} := hz.def ▸ specializes_iff_closure_subset.mp hyz
    have h2 : closure {y} ⊆ D.support := closure_minimal (by simpa using hy) D.support.isClosed
    have h3 : closure {y} ⊆ T :=
      hT.2 ⟨isIrreducible_singleton.closure, h2⟩ h1
    have hyT : y ∈ T := h3 (subset_closure rfl)
    rw [← hz.def] at hyT
    exact (hyz.antisymm (specializes_iff_mem_closure.mpr hyT)).eq
  haveI : LocallyOfFiniteType (Y ↘ Spec (.of k)) := ‹LocallyOfFiniteType sY›
  have hcoh : Order.coheight z = 1 :=
    MMP.coheight_eq_one_of_isEffectiveCartierDivisor k hZc hzD hmax
  have hsum := MMP.height_add_coheight_eq_krullDim k z
  have hkd : topologicalKrullDim Y = Order.krullDim Y :=
    Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints
  rw [hcoh, ← hkd] at hsum
  have hdim : topologicalKrullDim T = (Order.height z : ℕ∞) := by
    rw [← hz.def, MMP.topologicalKrullDim_closure_singleton_eq_height]
  rw [hdim, ← hsum]
  norm_cast

end MMP.Mori
