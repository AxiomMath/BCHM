module
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# The pull-back of a principal divisor along a dominant morphism

Let $f \colon Y \to X$ be a dominant morphism of normal integral Noetherian schemes and $\varphi$ a
nonzero rational function on $X$. The principal divisor $\operatorname{div}_X(\varphi)$ is a
Cartier divisor with the single local equation $\varphi$ on all of $X$, and since $f$ is dominant
it maps the generic point of $Y$ to the generic point of $X$, outside the support of
$\operatorname{div}_X(\varphi)$. The pull-back $f^* \operatorname{div}_X(\varphi)$ is the principal
divisor $\operatorname{div}_Y(f^*\varphi)$ of the image $f^*\varphi$ of $\varphi$ under the map of
function fields $K(X) \to K(Y)$ induced by $f$.

## Main results

* `Mori.Divisor.isPullback_principalDivisor_functionFieldMap`:
  $f^* \operatorname{div}_X(\varphi) = \operatorname{div}_Y(f^*\varphi)$.

## Implementation notes

The rational function $f^*\varphi$ is the image of $\varphi$ under the map of function fields
`functionFieldMap f`, transported to the rings of rational functions of the integral schemes $X$
and $Y$ through `rationalFunctionsEquivFunctionField`. The hypothesis of `Divisor.IsPullback` that
$f$ maps the generic point of $Y$ outside the support of $\operatorname{div}_X(\varphi)$ is
supplied by dominance, through `Flips.map_componentGenericPoint_notMem_supp_of_isDominant`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4(5)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **The pull-back of a principal divisor is principal.** For a dominant morphism `f : Y ⟶ X` of
normal integral Noetherian schemes and a nonzero rational function `φ` on `X`, the pull-back of
the Cartier divisor $\operatorname{div}_X(\varphi)$ along `f` is
$\operatorname{div}_Y(f^*\varphi)$, where $f^*\varphi$ is the image of `φ` under the map of
function fields induced by `f`. -/
@[mmp "lem_nak_pullback_principal"]
public theorem Divisor.isPullback_principalDivisor_functionFieldMap {X Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] (φ : (RationalFunctions X)ˣ) :
    (principalDivisor φ).IsPullback f
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _)
      (principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
          ((functionFieldMap f).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ)) := by
  have hB := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f (principalDivisor φ)
  have key : pullbackRationalFunction f φ hB = Units.map
        ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
          ((functionFieldMap f).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ := by
    refine Units.ext (funext fun Z => ?_)
    obtain ⟨a, ha⟩ := (Divisor.isLocalEquation_principalDivisor φ ⊤).exists_unit_stalk trivial
      (hB Z) (mem_pointComponent _)
    change ((pullbackComponent f hB (Divisor.isLocalEquation_principalDivisor φ ⊤) Z trivial :
      (Y.presheaf.stalk (componentGenericPoint Y Z))ˣ) :
        Y.presheaf.stalk (componentGenericPoint Y Z)) = _
    rw [pullbackComponent_eq hB (Divisor.isLocalEquation_principalDivisor φ ⊤) trivial
      (mem_pointComponent _) a ha]
    letI := (RationalFunctions.isField_stalk Y Z).toField
    apply RingHom.injective (Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes
      (Set.mem_univ (componentGenericPoint Y Z)))).hom
    change _ = (Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes
      (Set.mem_univ (componentGenericPoint Y Z)))).hom
      ((rationalFunctionsEquivFunctionField Y).symm
        (functionFieldMap f (rationalFunctionsEquivFunctionField X φ)) Z)
    rw [Helpers_lem_voc_sections_non_positive.stalkSpecializes_rationalFunctionsEquivFunctionField_symm]
    change algebraMap (Y.presheaf.stalk (componentGenericPoint Y Z)) Y.functionField
      ((f.stalkMap (componentGenericPoint Y Z)).hom (a : X.presheaf.stalk _)) = _
    rw [← functionFieldMap_algebraMap_stalk, ← algebraMap_stalkSpecializes
      ((isGenericPoint_componentGenericPoint X (pointComponent (f (componentGenericPoint Y Z)))).specializes
        (mem_pointComponent _))]
    change functionFieldMap f ((X.presheaf.stalkSpecializes _).hom
      ((stalkToRationalFunctions X (mem_pointComponent _)).hom
        (a : X.presheaf.stalk (f (componentGenericPoint Y Z))))) = _
    rw [ha]
    have := Helpers_lem_voc_sections_non_positive.stalkSpecializes_rationalFunctionsEquivFunctionField_symm
      (pointComponent (f (componentGenericPoint Y Z))) (rationalFunctionsEquivFunctionField X φ)
    rw [RingEquiv.symm_apply_apply] at this
    rw [this]
  have := Divisor.isPullback_principalDivisor (f := f) φ hB
  rwa [key] at this

end MMP.Mori
