module

public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionDominant
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

/-!
# Geometric integrality of the generic fibre from the function-field extension

Let `g : Z ⟶ S` be a dominant morphism of integral schemes over a field `k` of characteristic
zero, and suppose that `k(S)` is algebraically closed in `k(Z)`. Then the generic fibre
`Z_η ⟶ Spec k(S)` of `g` is geometrically integral.

The generic fibre is integral, and its function field is `k(Z)` as a `k(S)`-algebra. In
characteristic zero the residue field `k(S)` is perfect, so the reduced fibre is geometrically
reduced (Stacks 020I). The fibre is irreducible with generic point the image of the generic point
of `Z`, so it is geometrically irreducible as soon as its function field is a geometrically
irreducible extension of `k(S)` (Stacks 054Q). That holds because `k(S)` is algebraically closed
in it (Stacks 037P). Geometric reducedness and geometric irreducibility together are geometric
integrality (Stacks 05DY).

## Main results

* `geometricallyIntegral_fiberToSpecResidueField_genericPoint_of_algebraicClosure_eq_bot`:
  the generic fibre of a dominant morphism of integral schemes in characteristic zero is
  geometrically integral when the base function field is algebraically closed in the function
  field of the source.

## Implementation notes

The lemma is usually stated for varieties over `ℂ`. The proof uses neither finiteness nor
separatedness, so `Z` and `S` are only assumed integral and `g` dominant. The ground field `k`
enters only through the structure morphism `S ⟶ Spec k` and `CharZero k`, which make the
residue field `k(S)` of characteristic zero. The extension `k(S) → k(Z)` is
`AlgebraicGeometry.functionFieldMap g`. "`k(S)` is algebraically closed in `k(Z)`" is the
equation `algebraicClosure k(S) k(Z) = ⊥`: the relative algebraic closure of `k(S)` in `k(Z)` is
`k(S)` itself. The generic fibre over `k(S)` is
`g.fiberToSpecResidueField (genericPoint S)`, and geometric integrality is Mathlib's
`AlgebraicGeometry.GeometricallyIntegral`.

## References

* [Stacks Project, Tag 037P](https://stacks.math.columbia.edu/tag/037P)
* [Stacks Project, Tag 020I](https://stacks.math.columbia.edu/tag/020I)
* [Stacks Project, Tag 054Q](https://stacks.math.columbia.edu/tag/054Q)
* [Stacks Project, Tag 05DY](https://stacks.math.columbia.edu/tag/05DY)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Algebraically closed in the function field implies geometrically integral generic fibre.**
Let `g : Z ⟶ S` be a dominant morphism of integral schemes, `S` over a field `k` of
characteristic zero. If `k(S)` is algebraically closed in `k(Z)`, then the generic fibre
`Z_η ⟶ Spec k(S)` of `g` is geometrically integral. -/
@[mmp "lem_msp_stacks_geometrically_integral_fibre"]
public theorem geometricallyIntegral_fiberToSpecResidueField_genericPoint_of_algebraicClosure_eq_bot
    {k : Type u} [Field k] [CharZero k] {Z S : Scheme.{u}} [IsIntegral Z] [IsIntegral S]
    (sS : S ⟶ Spec (.of k)) (g : Z ⟶ S) [IsDominant g]
    (h : letI := (functionFieldMap g).toAlgebra
      algebraicClosure S.functionField Z.functionField = ⊥) :
    GeometricallyIntegral (g.fiberToSpecResidueField (genericPoint S)) := by
  letI := (functionFieldMap g).toAlgebra
  have hη : g (genericPoint Z) = genericPoint S := map_genericPoint_of_isDominant g
  haveI : CharZero (S.residueField (genericPoint S)) :=
    charZero_of_injective_ringHom
      (f := ((Scheme.ΓSpecIso (.of k)).inv ≫ sS.appTop ≫ S.Γevaluation (genericPoint S)).hom)
      (RingHom.injective _)
  haveI : PerfectField (S.residueField (genericPoint S)) := PerfectField.ofCharZero
  haveI : GeometricallyReduced (g.fiberToSpecResidueField (genericPoint S)) :=
    geometricallyReduced_of_isReduced (k := S.residueField (genericPoint S)) _
  haveI : GeometricallyIrreducible (g.fiberToSpecResidueField (genericPoint S)) := by
    rw [← hη]
    set x := genericPoint Z
    haveI := g.irreducibleSpace_fiber_genericPoint
    letI : Algebra (S.residueField (g x)) ((g.fiber (g x)).residueField (g.asFiber x)) :=
      ((Scheme.ΓSpecIso (S.residueField (g x))).inv ≫
        (g.fiberToSpecResidueField (g x)).appTop ≫
          (g.fiber (g x)).Γevaluation (g.asFiber x)).hom.toAlgebra
    refine ((geometricallyIrreducible_tfae_functionField (S.residueField (g x)) (g.fiber (g x))
      (g.fiberToSpecResidueField (g x)) (g.asFiber x)
      g.isGenericPoint_asFiber_genericPoint).out 1 2).mpr ?_
    refine Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot _ _ ?_
    let φ := genericResidueEquivOfDominant g
    let ψ : Z.functionField →+* (g.fiber (g x)).residueField (g.asFiber x) :=
      (g.fiberResidueFieldHom x).hom.comp (genericResidueEquiv Z).toRingHom
    have hψ : Function.Bijective ψ :=
      (g.bijective_fiberResidueFieldHom x).comp (genericResidueEquiv Z).bijective
    have hcomm : (algebraMap (S.residueField (g x))
          ((g.fiber (g x)).residueField (g.asFiber x))).comp φ.toRingHom =
        ψ.comp (algebraMap S.functionField Z.functionField) := by
      have h1 := congrArg CommRingCat.Hom.hom (g.fiberResidueFieldHom_algebraMap x)
      simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp] at h1
      rw [h1, RingHom.comp_assoc, residueFieldMap_comp_genericResidueEquivOfDominant,
        RingHom.algebraMap_toAlgebra]
      rfl
    refine eq_bot_iff.mpr fun b hb => ?_
    obtain ⟨a, rfl⟩ := hψ.2 b
    have ha : IsAlgebraic S.functionField a :=
      (isAlgebraic_ringHom_iff_of_comp_eq φ ψ hψ.1 hcomm).mp (mem_algebraicClosure_iff.mp hb)
    have hmem : a ∈ (⊥ : IntermediateField S.functionField Z.functionField) :=
      h ▸ mem_algebraicClosure_iff.mpr ha
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hmem
    exact IntermediateField.mem_bot.mpr ⟨φ c, DFunLike.congr_fun hcomm c⟩
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end MMP

end
