module
public import MMP.AlgebraicGeometry.Dimension.EffectiveCartierPureDimension
public import MMP.AlgebraicGeometry.Dimension.VarietyDimensionFormula

/-!
# Local dimension of an equidimensional scheme at a closed point

Let `F` be a scheme locally of finite type over a field `k` and `d` a natural number such that
every irreducible component of `F` has dimension `d`. Then the local ring `𝒪_{F,x}` at every
closed point `x ∈ F` has Krull dimension `d`.

The minimal primes of `𝒪_{F,x}` correspond to the irreducible components `C` of `F` through `x`,
and `𝒪_{F,x}` modulo such a prime is the local ring at `x` of `C` with its reduced induced
structure. That subscheme is integral and locally of finite type over `k`, so its local ring at
the closed point `x` has dimension `dim C = d`. Taking the supremum over the components through
`x` gives `dim 𝒪_{F,x} = d`.

## Main results

* `ringKrullDim_stalk_eq_of_forall_mem_irreducibleComponents`: if all irreducible components
  of `F` have dimension `d`, then `dim 𝒪_{F,x} = d` at every closed point `x`.

## Implementation notes

Dimensions of spaces are `topologicalKrullDim` and dimensions of local rings are `ringKrullDim`,
both valued in `WithBot ℕ∞`. Abramovich and Karu state the result for a separated scheme of
finite type over `ℂ`; the argument uses only that `F` is locally of finite type over a field, so
the statement is made in that generality. A closed point is a point `x` with `{x}` closed.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000)](https://arxiv.org/abs/alg-geom/9707012)
-/

open AlgebraicGeometry TopologicalSpace Order CategoryTheory

universe u

namespace MMP

/-- Every chain of generizations of a point `x` has length at most the dimension of the
irreducible component through its top element. -/
private lemma coheight_le_of_forall {F : Scheme.{u}} {d : ℕ}
    (hd : ∀ C ∈ irreducibleComponents F, topologicalKrullDim C = d) (x : F) :
    coheight x ≤ d := by
  rw [coheight_le_iff]
  intro p _
  set z := p.last
  have hC := irreducibleComponent_mem_irreducibleComponents z
  have hsub : closure ({z} : Set F) ⊆ irreducibleComponent z :=
    closure_minimal (by simpa using mem_irreducibleComponent)
      (isClosed_of_mem_irreducibleComponents _ hC)
  have h1 : topologicalKrullDim (closure ({z} : Set F)) ≤
      topologicalKrullDim (irreducibleComponent z) :=
    (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
  rw [topologicalKrullDim_closure_singleton_eq_height, hd _ hC] at h1
  have h2 : (p.length : ℕ∞) ≤ height z := length_le_height_last
  have : ((p.length : ℕ∞) : WithBot ℕ∞) ≤ ((height z : ℕ∞) : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr h2
  have := this.trans h1
  exact_mod_cast this

/-- A closed point of an irreducible component `C`, with `C` given its reduced induced structure
(an integral scheme locally of finite type over `k`), has coheight at least `dim C`. -/
private lemma le_coheight_of_mem {k : Type u} [Field k] {F : Scheme.{u}} (f : F ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {C : Set F} (hC : C ∈ irreducibleComponents F) {x : F} (hxC : x ∈ C)
    (hx : IsClosed ({x} : Set F)) :
    topologicalKrullDim C ≤ ((coheight x : ℕ∞) : WithBot ℕ∞) := by
  let Z : Closeds F := ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  haveI : IsReduced I.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z
  haveI : IrreducibleSpace I.subscheme := Subtype.irreducibleSpace hC.1
  haveI : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hsupp : (I.support : Set F) = C := Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  obtain ⟨x', hx'⟩ : x ∈ Set.range I.subschemeι := by
    rwa [I.range_subschemeι, hsupp]
  let g : I.subscheme ⟶ Spec (.of k) := I.subschemeι ≫ f
  haveI : LocallyOfFiniteType g := inferInstance
  have hcl : IsClosed ({x'} : Set I.subscheme) := by
    rw [I.subschemeι.isClosedEmbedding.isClosed_iff_image_isClosed, Set.image_singleton, hx']
    exact hx
  have hform := (dimension_formula_of_isGenericPoint g
    (W := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩)
    (η := genericPoint I.subscheme) (genericPoint_spec _)).2.2.1 x' hcl
  rw [ringKrullDim_stalk_eq_coheight, topologicalKrullDim_subscheme_eq_support, hsupp] at hform
  rw [← hform]
  have : coheight x' ≤ coheight x := by
    rw [coheight_le_iff]
    intro p hp
    let q := p.map (fun a : I.subscheme => I.subschemeι a) (strictMono_of_isClosedImmersion _)
    have h1 : (q.length : ℕ∞) ≤ coheight q.head := length_le_coheight_head
    have h2 : coheight q.head ≤ coheight x := by
      refine coheight_anti ?_
      rw [LTSeries.head_map, ← hx']
      exact (le_iff_of_isClosedImmersion _).2 hp
    exact h1.trans h2
  exact_mod_cast this

/-- **Local dimension of an equidimensional scheme.** Let `F` be a scheme locally of finite type
over a field `k` all of whose irreducible components have dimension `d`. Then
`dim 𝒪_{F,x} = d` at every closed point `x ∈ F`. -/
@[mmp "lem_tsr_wsc_local_dimension"]
public theorem ringKrullDim_stalk_eq_of_forall_mem_irreducibleComponents {k : Type u} [Field k]
    {F : Scheme.{u}} (f : F ⟶ Spec (.of k)) [LocallyOfFiniteType f] {d : ℕ}
    (hd : ∀ C ∈ irreducibleComponents F, topologicalKrullDim C = d)
    {x : F} (hx : IsClosed ({x} : Set F)) :
    ringKrullDim (F.presheaf.stalk x) = d := by
  rw [ringKrullDim_stalk_eq_coheight]
  refine le_antisymm ?_ ?_
  · exact_mod_cast coheight_le_of_forall hd x
  · have hC := irreducibleComponent_mem_irreducibleComponents x
    have h := le_coheight_of_mem f hC (mem_irreducibleComponent (x := x)) hx
    rwa [hd _ hC] at h

end MMP
