module
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RootFunction
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlops

/-!
# The root function of a fibre power

Let `X` be an integral scheme, `φ` a unit of its rational functions and `X̃` the normalization of
`X` in the extension of its function field obtained by adjoining a `b`-th root of `φ`. For an
integral scheme `V` with a dominant morphism `ρ : V ⟶ X̃`, let `ψ_V` be the root function
`Flips.rootFunction b φ ρ` of `ρ`. For a morphism `h : V ⟶ T` and `s : ℕ`, let
`V^{(s)} = V ×_T ⋯ ×_T V` be the `s`-th fibre power of `h`, with projections `p_1, …, p_s`. The
root function of the fibre power is the unit `ψ^{(s)} = ∏_{i=1}^s p_i^* ψ_V` of the rational
functions of `V^{(s)}`.

## Main definitions

* `Flips.fibrePowerRootFunction`: the root function `ψ^{(s)} = ∏ᵢ p_i^* ψ_V` of the fibre power
  `V^{(s)}`.

## Implementation notes

The fibre power is `Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)` with projections
`p_i = Limits.WidePullback.π _ i`. It need not be integral, so its rational functions are those of
`Mori.RationalFunctions`, the product of the local rings at the generic points of its irreducible
components, and the pull-back `p_i^*` is `Flips.rationalFunctionsPullbackHom` on global sections.
This pull-back is defined for a morphism mapping generic points of irreducible components to
generic points (`Flips.MapsGenericPointsToGenericPoints`), which is an argument of the definition;
it holds when `h` is flat, since then its base changes `p_i` are flat. The definition depends only
on `h` and `ρ`. It is stated over an arbitrary base, whereas [Ambro2004] works over `ℂ`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- The root function of the `s`-th fibre power of `h : V ⟶ T`: the product over `i : Fin s` of the
pull-backs, along the projections `WidePullback.π _ i`, of the root function `rootFunction b φ ρ`
of `ρ`, as a unit of the rational functions of `widePullback T (fun _ : Fin s => V) (fun _ => h)`.
The pull-back is `rationalFunctionsPullbackHom`, defined since each projection maps generic points
of irreducible components to generic points (`hp`). -/
@[mmp "def_msp_power_root"]
public noncomputable def fibrePowerRootFunction {X : Scheme.{u}} [IsIntegral X] (b : ℕ)
    (φ : (RationalFunctions X)ˣ)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {V : Scheme.{u}} [IsIntegral V]
    (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization) [IsDominant ρ]
    {T : Scheme.{u}} (h : V ⟶ T) (s : ℕ)
    (hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i)) :
    (RationalFunctions (widePullback T (fun _ : Fin s => V) (fun _ => h)))ˣ :=
  ∏ i, Units.map
    (((rationalFunctionsPresheafTopEquiv _).toRingHom.comp
      ((rationalFunctionsPullbackHom (hp i) (V := ⊤) (U' := ⊤) (fun _ _ => trivial)).comp
        (rationalFunctionsPresheafTopEquiv V).symm.toRingHom)).toMonoidHom)
    (rootFunction b φ ρ)

end MMP.Flips

end
