module

public import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison

/-!
# Orders of pulled-back local equations

Let `f : Y ⟶ X` be a dominant morphism of normal integral locally Noetherian schemes and `C` a
divisor on `X` such that `f` maps the generic point of `Y` outside `Supp C`. If `φ` is a local
equation of `C` on an open `U` and `E` is a prime divisor of `Y` meeting `f⁻¹(U)`, the order
`v_E(f^* φ)` of the pulled-back local equation (`MMP.Mori.pullbackComponent`) is the order at the
generic point of `E` of the rational function `f^*φ ∈ k(Y)`. This identifies the coefficients of
a pull-back `MMP.Mori.Divisor.IsPullback` with orders of rational functions in the sense of
`AlgebraicGeometry.Scheme.ord`.

## Main results

* `MMP.Mori.PrimeDivisor.ordUnit_pullbackComponent_eq_ord`: `v_E(f^* φ) = ord_{η_E}(f^* φ)`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- The order along a prime divisor `E` of `Y` of the pull-back `f^*_i φ` of a local equation
`φ` is the order of `f^*φ ∈ k(Y)` at the generic point of `E`; here `φ` is read in the function
field `k(X)` through the (unique) irreducible component `Z` of `X`. -/
theorem PrimeDivisor.ordUnit_pullbackComponent_eq_ord {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} [IsDominant f] {C : Divisor X}
    (hC : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ C.supp) {U : X.Opens}
    {φ : (RationalFunctions X)ˣ} (hφ : C.IsLocalEquation U φ) (E : PrimeDivisor Y)
    (hE : (E.support ∩ f ⁻¹ᵁ U).Nonempty) (Z : irreducibleComponents X) :
    E.ordUnit (pullbackComponent f hC hφ E.component (E.map_componentGenericPoint_mem f hE)) =
      Y.ord (functionFieldMap f
        (MMP.Threefold.Mori.Helpers.evalFF Z (φ : RationalFunctions X))) E.genericPoint := by
  classical
  have hZp := E.map_componentGenericPoint_mem f hE
  have hW := mem_pointComponent (f (componentGenericPoint Y E.component))
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZp (hC _) hW
  rw [pullbackComponent_eq hC hφ hZp hW a ha]
  set u := Units.map (f.stalkMap (componentGenericPoint Y E.component)).hom.toMonoidHom a
  -- the rational function on `Y` equal to `u` on the component of `E`
  let ψ : (RationalFunctions Y)ˣ :=
    (RationalFunctions.unitsEquiv Y).symm (Function.update 1 E.component u)
  have hψZ : (ψ : RationalFunctions Y) E.component = u := by
    simp [ψ, RationalFunctions.unitsEquiv]
  rw [show E.ordUnit u = E.ord ψ from
      (E.ord_eq_ordUnit ψ ▸ congrArg E.ordUnit (Units.ext hψZ).symm),
    MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  congr 1
  obtain rfl : Z = pointComponent (f (componentGenericPoint Y E.component)) :=
    Subsingleton.elim (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents) _ _
  change (Y.presheaf.stalkSpecializes _).hom ((ψ : RationalFunctions Y) E.component) =
    functionFieldMap f ((X.presheaf.stalkSpecializes _).hom ((φ : RationalFunctions X) _))
  rw [hψZ, ← ha]
  change _ = functionFieldMap f ((stalkToRationalFunctions X hW ≫
    X.presheaf.stalkSpecializes _).hom a)
  rw [stalkToRationalFunctions, TopCat.Presheaf.stalkSpecializes_comp]
  exact (functionFieldMap_algebraMap_stalk f (componentGenericPoint Y E.component) a.val).symm

end MMP.Mori
