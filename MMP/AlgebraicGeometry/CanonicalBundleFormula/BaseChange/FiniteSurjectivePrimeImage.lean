module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import StacksFrontier.AlgebraicGeometry.Spaces.SteinFactorizationFiniteFibres
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

/-!
# Images of prime divisors under finite surjective morphisms

Let `k` be a field, let `Y₁` and `Y₂` be varieties over `k`, and let `τ : Y₂ ⟶ Y₁` be a finite
surjective morphism. The image under `τ` of a prime divisor of `Y₂` is a prime divisor of `Y₁`.

A finite morphism is closed and preserves the dimensions of closed subsets, and a finite surjective
morphism satisfies `topologicalKrullDim Y₂ = topologicalKrullDim Y₁`. Hence for a prime divisor
`P₂` of `Y₂` the set `τ '' P₂.support` is an irreducible closed subset of codimension one of `Y₁`,
namely the support of a prime divisor `P₁` of `Y₁`, and `τ` maps the generic point of `P₂` to the
generic point of `P₁`.

## Main results

* `Mori.PrimeDivisor.exists_support_eq_image_of_isFinite`: for a finite surjective morphism
  `τ : Y₂ ⟶ Y₁` of varieties and a prime divisor `P₂` of `Y₂`, the set `τ '' P₂.support` is the
  support of a prime divisor `P₁` of `Y₁`, and `τ P₂.genericPoint = P₁.genericPoint`.

## Implementation notes

For a finite morphism `τ : Y₂ ⟶ Y₁` to a variety `Y₁` over `k` with structure morphism `sY₁`, the
scheme `Y₂` is only assumed integral: since `τ` is finite, `τ ≫ sY₁` is separated and of finite
type, so `Y₂` is a variety over `k` via `τ ≫ sY₁`. A prime divisor is determined by its support
(an integral closed subscheme carries its reduced structure), so
`exists_support_eq_image_of_isFinite` expresses that the image of a prime divisor `P₂` of `Y₂` is a
prime divisor as the existence of a prime divisor `P₁` of `Y₁` with `P₁.support = τ '' P₂.support`.

## References

* [The Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.PrimeDivisor

/-- Let `g : Y ⟶ X` be a finite morphism of integral schemes, where `X` is locally of finite type
over a field, with `topologicalKrullDim Y = topologicalKrullDim X ≠ ⊤`. Then
`Order.coheight (g y) = Order.coheight y` for every point `y` of `Y`. -/
private theorem coheight_map_eq_aux {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [IsIntegral Y] [LocallyOfFiniteType sX] (g : Y ⟶ X) [IsFinite g]
    (hdim : topologicalKrullDim Y = topologicalKrullDim X) (hfin : topologicalKrullDim X ≠ ⊤)
    (y : Y) : Order.coheight (g y) = Order.coheight y := by
  have hY := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight (g ≫ sX) y
  have hX := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX (g y)
  have htr := MMP.Flips.trdeg_residueField_add (g ≫ sX) sX g rfl y
  have hfinres : (g.residueFieldMap y).hom.Finite :=
    finite_residueFieldMap_of_surjective_of_locallyOfFiniteType (𝟙 Y) g
      (fun x => ⟨x, rfl⟩) y
  let : Algebra (X.residueField (g y)) (Y.residueField y) := (g.residueFieldMap y).hom.toAlgebra
  have : Module.Finite (X.residueField (g y)) (Y.residueField y) := hfinres
  have halg : Algebra.trdeg (X.residueField (g y)) (Y.residueField y) = 0 :=
    trdeg_eq_zero
  rw [halg, add_zero] at htr
  have hcl : topologicalKrullDim (closure {y} : Set Y) =
      topologicalKrullDim (closure {g y} : Set X) := by
    rw [topologicalKrullDim_closure_singleton_eq_trdeg k Y (g ≫ sX),
      topologicalKrullDim_closure_singleton_eq_trdeg k X sX, ← htr]
  rw [hcl, hdim, ← hX] at hY
  obtain ⟨a, ha⟩ : ∃ a : ℕ∞, topologicalKrullDim (closure {g y} : Set X) = a :=
    WithBot.ne_bot_iff_exists.mp (by
      rw [topologicalKrullDim_closure_singleton_eq_trdeg k X sX]; exact WithBot.coe_ne_bot)
      |>.imp fun a h => h.symm
  rw [ha, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at hY
  have hatop : a ≠ ⊤ := by
    intro h
    rw [← hX, ha, h, ← WithBot.coe_add, top_add] at hfin
    exact hfin rfl
  exact (WithTop.add_left_cancel hatop hY).symm

/-- **Images of prime divisors under finite surjective morphisms.** Let `τ : Y₂ ⟶ Y₁` be a finite
surjective morphism of varieties over `k` and `P₂` a prime divisor of `Y₂`. Then `τ '' P₂.support`
is the support of a prime divisor `P₁` of `Y₁`, and `τ P₂.genericPoint = P₁.genericPoint`. -/
@[mmp "lem_cbf_finite_base_change_prime_image"]
public theorem exists_support_eq_image_of_isFinite {k : Type u} [Field k]
    {Y₁ : Scheme.{u}} {sY₁ : Y₁ ⟶ Spec (.of k)} (hY₁ : IsVariety k sY₁)
    {Y₂ : Scheme.{u}} [IsIntegral Y₂] (τ : Y₂ ⟶ Y₁) [IsFinite τ] [Surjective τ]
    (P₂ : PrimeDivisor Y₂) :
    ∃ P₁ : PrimeDivisor Y₁, P₁.support = τ '' P₂.support ∧
      τ P₂.genericPoint = P₁.genericPoint := by
  haveI := hY₁
  haveI : CompactSpace Y₁ := QuasiCompact.compactSpace_of_compactSpace sY₁
  haveI : IsDominant τ := inferInstance
  have hdim : topologicalKrullDim Y₂ = topologicalKrullDim Y₁ :=
    topologicalKrullDim_eq_of_isFinite_of_isDominant τ
  have hfin : topologicalKrullDim Y₁ ≠ ⊤ := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sY₁
  have h1 : Order.coheight (τ P₂.genericPoint) = 1 := by
    rw [coheight_map_eq_aux sY₁ τ hdim hfin, P₂.coheight_genericPoint]
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1, ?_, ?_⟩
  · rw [PrimeDivisor.support_eq_closure, AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne,
      PrimeDivisor.support_eq_closure]
    apply le_antisymm
    · apply closure_minimal
      · exact Set.singleton_subset_iff.mpr ⟨_, subset_closure rfl, rfl⟩
      · exact (Scheme.Hom.isClosedMap τ) _ isClosed_closure
    · have := image_closure_subset_closure_image (f := τ) (s := {P₂.genericPoint})
        τ.continuous
      rwa [Set.image_singleton] at this
  · exact (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1).symm

end MMP.Mori.PrimeDivisor
