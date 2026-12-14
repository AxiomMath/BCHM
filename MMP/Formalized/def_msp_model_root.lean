module
public import MMP.AlgebraicGeometry.Divisor.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
# The root function of a semistable root model

Let `X` be an integral scheme, `b : ℕ` and `φ` a unit of the rational functions of `X` such that
`t^b - φ` is irreducible over `k(X)`, so that `L = k(X)[t]/(t^b - φ)` is a field, with the class
`ψ ∈ L` of `t`. Let `π : X̃ → X` be the normalization of `X` in `L`, the relative normalization of
`j : Spec L → Spec k(X) → X`. For a dominant morphism `ρ : V → X̃` from an integral scheme `V` (the
morphism `ρ` of a semistable root model `IsSemistableRootModel`), the *root function* of `ρ` is
`ψ_V = ρ^* ψ ∈ k(V)^×`.

## Main definitions

* `rootFunction`: the root function `ψ_V = ρ^* ψ` of a dominant morphism `ρ : V → X̃`.

## Implementation notes

The root function only depends on `X`, `b`, `φ`, `V` and `ρ`, so it is defined for any dominant
morphism `ρ : V → X̃` of integral schemes, without the rest of the semistable root model. The
function field of `X̃` is identified with `L` through the morphism `Spec L → X̃` of the
normalization, `AlgebraicGeometry.Scheme.Hom.toNormalization` applied to `j`: its map of function
fields `k(X̃) → k(Spec L) = L` is an isomorphism (the normalization of `X` in `L` has function
field `L`), and `ψ` regarded as an element of `k(X̃)` is the preimage of `ψ` under it, taken with
`Function.invFun`. It is then pulled back along `ρ` by the map of function fields `k(X̃) → k(V)`
induced by the dominant morphism `ρ`, and `ψ_V` is regarded as a unit of the rational functions
`Mori.RationalFunctions V`, the convention of `Mori.principalDivisor`. The unit `ψ` is non-zero
since `ψ^b = φ ≠ 0` and `b ≠ 0` (a constant polynomial is not irreducible).

In [Ambro2004] the construction is made over `ℂ` for a klt-trivial fibration with normalized data
`(b, φ, D)`; there `t^b - φ` is irreducible, `X̃` and `V` are varieties, and `ρ` is dominant. Here
these properties are the instance arguments of `rootFunction`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- The *root function* `ψ_V = ρ^* ψ ∈ k(V)^×` of a dominant morphism `ρ : V → X̃` of integral
schemes, where `X̃` is the normalization of `X` in the field `L = k(X)[t]/(t^b - φ)` and `ψ ∈ L`
is the class of `t`, regarded as a rational function on `X̃` through `Spec L → X̃`. -/
@[mmp "def_msp_model_root"]
public noncomputable def rootFunction {X : Scheme.{u}} [IsIntegral X] (b : ℕ)
    (φ : (RationalFunctions X)ˣ)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {V : Scheme.{u}} [IsIntegral V]
    (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization) [IsDominant ρ] :
    (RationalFunctions V)ˣ :=
  let p := Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)
  have hψ : AdjoinRoot.root p ≠ 0 := by
    intro h
    have hb : b ≠ 0 := by
      rintro rfl
      have : Irreducible (C (1 - rationalFunctionsEquivFunctionField X φ)) := by
        simpa [p, map_sub] using (Fact.out : Irreducible p)
      exact Polynomial.not_irreducible_C _ this
    have hpow : AdjoinRoot.root p ^ b =
        AdjoinRoot.of p (rationalFunctionsEquivFunctionField X φ) := by
      have := AdjoinRoot.eval₂_root p
      simpa [p, sub_eq_zero] using this
    rw [h, zero_pow hb, eq_comm, map_eq_zero_iff _ (AdjoinRoot.of p).injective] at hpow
    exact (φ.map (rationalFunctionsEquivFunctionField X).toMonoidHom).ne_zero hpow
  haveI : IsDomain (CommRingCat.of (AdjoinRoot p)) := inferInstanceAs (IsDomain (AdjoinRoot p))
  haveI hL : IsIntegral (Spec (CommRingCat.of (AdjoinRoot p))) := inferInstance
  haveI : IrreducibleSpace (Spec (CommRingCat.of (AdjoinRoot p))) := inferInstance
  letI : Algebra (CommRingCat.of (AdjoinRoot p))
      (Spec (CommRingCat.of (AdjoinRoot p))).functionField :=
    @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ _
  let ψ : (Spec (CommRingCat.of (AdjoinRoot p))).functionFieldˣ :=
    Units.map (algebraMap (CommRingCat.of (AdjoinRoot p)) _).toMonoidHom (Units.mk0 _ hψ)
  let ψX : (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).normalization.functionFieldˣ :=
    Function.invFun (Units.map (functionFieldMap (Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField (AdjoinRoot p))) ≫
        X.fromSpecStalk (genericPoint X)).toNormalization).toMonoidHom) ψ
  Units.map (rationalFunctionsEquivFunctionField V).symm.toMonoidHom
    (Units.map (functionFieldMap ρ).toMonoidHom ψX)

end MMP.Flips
