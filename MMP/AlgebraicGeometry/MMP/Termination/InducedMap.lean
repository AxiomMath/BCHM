module
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform

/-!
# The map induced on a non-contracted prime divisor

Let `φ : X ⤏ Y` be a rational map, `O` its domain of definition and `S` a prime divisor of `X`
whose birational transform `T = φ_*S` is a prime divisor of `Y`. Then `φ` is defined at the
generic point of `S`, so `S ∩ O` is a dense open subset of `S`, and the restriction
`φ|_{S ∩ O} : S ∩ O → Y` lands in `T`. Since `S ∩ O` is reduced and `T` carries its reduced
structure, this restriction factors through the closed immersion `T ⟶ Y`. The resulting rational
map `φ_S : S ⤏ T` is the *induced map*.

## Main definitions

* `BCHM.RationalMap.inducedMap`: the rational map `φ_S : S ⤏ T` represented by
  `φ|_{S ∩ O} : S ∩ O → T`.

## Implementation notes

The prime divisors `S` and `T` are regarded as schemes through their reduced closed subscheme
structures `S.idealSheaf.subscheme` and `T.idealSheaf.subscheme`. The condition `T = φ_*S` is
`Mori.RationalMap.transformPrimeDivisor φ S = some T`. The construction only requires that `X`
is reduced and `Y` is separated, which make the restriction of `φ` to its whole domain of
definition `O` a morphism (`AlgebraicGeometry.Scheme.RationalMap.toPartialMap`), and that
`φ_*S = T`; it applies in particular to a birational map of normal varieties which is a morphism
in codimension one.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*]
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.BCHM.RationalMap

open MMP.Mori

variable {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated]

/-- **The induced map on a non-contracted prime divisor.** Let `φ : X ⤏ Y` be a rational map
from a reduced scheme to a separated scheme, with domain of definition `O`, and `S` a prime
divisor of `X` whose birational transform `φ_*S` is the prime divisor `T` of `Y`. The *induced
map* `φ_S : S ⤏ T` is the rational map represented by the restriction `φ|_{S ∩ O} : S ∩ O → T`
of `φ` to the dense open subset `S ∩ O` of `S`. -/
@[expose, mmp "def_bsl_induced_map"]
public noncomputable def inducedMap (φ : X ⤏ Y) {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (h : Mori.RationalMap.transformPrimeDivisor φ S = some T) :
    S.idealSheaf.subscheme ⤏ T.idealSheaf.subscheme :=
  haveI := S.integral
  Scheme.PartialMap.toRationalMap
  { domain := S.idealSheaf.subschemeι ⁻¹ᵁ φ.toPartialMap.domain
    dense_domain := (S.idealSheaf.subschemeι ⁻¹ᵁ φ.toPartialMap.domain).isOpen.dense
      ⟨genericPoint S.idealSheaf.subscheme,
        (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h).1⟩
    hom := IsClosedImmersion.lift T.idealSheaf.subschemeι
      (S.idealSheaf.subschemeι.resLE φ.toPartialMap.domain _ le_rfl ≫ φ.toPartialMap.hom) (by
        rw [Scheme.IdealSheafData.ker_subschemeι,
          (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h).2]
        have hrange : Set.range (S.idealSheaf.subschemeι.resLE φ.toPartialMap.domain _ le_rfl ≫
            φ.toPartialMap.hom) ⊆ Mori.RationalMap.transform φ S.idealSheaf.support := by
          refine subset_trans ?_ (Mori.RationalMap.image_subset_transform φ.toPartialMap
            φ.toRationalMap_toPartialMap S.idealSheaf.support)
          rintro _ ⟨x, rfl⟩
          refine ⟨S.idealSheaf.subschemeι.resLE φ.toPartialMap.domain _ le_rfl x, ?_, rfl⟩
          change (S.idealSheaf.subschemeι.resLE φ.toPartialMap.domain _ le_rfl ≫
            φ.toPartialMap.domain.ι) x ∈ (S.idealSheaf.support : Set X)
          rw [Scheme.Hom.resLE_comp_ι, ← Scheme.IdealSheafData.range_subschemeι]
          exact ⟨_, rfl⟩
        rw [← Scheme.IdealSheafData.map_bot, ← Scheme.nilradical_eq_bot,
          ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal]
        refine Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp ?_
        intro y hy
        refine closure_minimal ?_ (Mori.RationalMap.transform φ S.idealSheaf.support).isClosed hy
        rintro _ ⟨z, -, rfl⟩
        exact hrange ⟨z, rfl⟩) }

end MMP.BCHM.RationalMap
