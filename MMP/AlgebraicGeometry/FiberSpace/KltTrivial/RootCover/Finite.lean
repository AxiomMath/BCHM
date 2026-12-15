module
public import MMP.AlgebraicGeometry.Normalization.FiniteFieldExtension

/-!
# The root cover is finite

Let `X` be a variety over a field `k` and `p` an irreducible polynomial over its function field
`k(X)`, so that `L = k(X)[t]/(p)` is a finite field extension of `k(X)`. The normalization
`π : X̃ ⟶ X` of `X` in `L` is a finite surjective morphism, `X̃` is normal, and there is an
isomorphism `ι : k(X̃) ≃+* L` making `π` a normalization of `X` in `L`; in particular `X̃` is a
normal `k`-variety with function field `L`. For `p = t^b - a` irreducible, `π` is the root cover
of `X` obtained by adjoining a `b`-th root of `a`.

## Main results

* `Flips.isFinite_surjective_isNormal_normalization_adjoinRoot`: the normalization of a variety
  in `k(X)[t]/(p)`, `p` irreducible, is finite and surjective, from a normal variety with function
  field `k(X)[t]/(p)`; in particular the root cover is.

## Implementation notes

In [Ambro2004] the result is stated over `ℂ` for the root cover `L = ℂ(X)[t]/(t^b - φ)` of a
klt-trivial fibration, where `L` is a field and is finite over `ℂ(X)`. Both properties hold for
`k(X)[t]/(p)` with `p` any irreducible polynomial over the function field of a variety over any
field `k`, which is the generality used here: the hypothesis `Fact (Irreducible p)` provides the
`Field` instance on `AdjoinRoot p`, and irreducibility of `t^b - a` is equivalent to
`k(X)[t]/(t^b - a)` being a field (`AdjoinRoot.isField_iff_irreducible`). Neither normality of
`X` nor a fibration structure is needed. "A normal variety with function field `L`" is expressed
by `IsNormal` together with `Resolution.IsNormalizationInExtension`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace MMP.Flips

/-- Let `X` be a variety over `k` and `p` an irreducible polynomial over `k(X)`, so that
`L = k(X)[t]/(p)` is a finite field extension of `k(X)`. The normalization `π : X̃ ⟶ X` of `X`
in `L` is finite and surjective, `X̃` is normal, and there is `ι : k(X̃) ≃+* L` making `π` a
normalization of `X` in `L`; in particular `X̃` is a `k`-variety with function field `L`. -/
@[mmp "lem_msp_root_cover_finite"]
public theorem isFinite_surjective_isNormal_normalization_adjoinRoot {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of k)) [IsVariety k sX]
    (p : X.functionField[X]) [Fact (Irreducible p)] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization ∧
      Function.Surjective (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AdjoinRoot p))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization ∧
      IsNormal (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
        X.fromSpecStalk (genericPoint X)).normalization ∧
      ∃ ι : (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
          X.fromSpecStalk (genericPoint X)).normalization.functionField ≃+* AdjoinRoot p,
        MMP.Resolution.IsNormalizationInExtension
          ((Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) sX (AdjoinRoot p)
          (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization ι := by
  have hp0 : p ≠ 0 := (Fact.out : Irreducible p).ne_zero
  haveI : FiniteDimensional X.functionField (AdjoinRoot p) := (AdjoinRoot.powerBasis hp0).finite
  exact MMP.Scheme.isFinite_surjective_isNormal_fromNormalizationIn sX (AdjoinRoot p)

end MMP.Flips
