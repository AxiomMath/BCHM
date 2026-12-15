module
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.FunctionFieldAlgClosed
public import MMP.AlgebraicGeometry.Geometrically.IntegralGenericFibreAlgClosure

/-!
# The generic fibre of a semistable root model is geometrically integral

Let `f : (X, B) → Y` be a fibration with root cover `π : X̃ → X` (the normalization of `X` in
`L = k(X)[t]/(t^b - φ)`), and let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model of
`f` (`Flips.IsSemistableRootModel`). Then the generic fibre `V_η ⟶ Spec k(T)` of
`h : V ⟶ T` is geometrically integral over `k(T)`.

The proof: `h` is surjective, being weakly semistable, hence dominant; `k(T)` is algebraically
closed in `k(V)` through `h^*`, because `V` is birational to the component of `X̃ ×_Y T`
dominating `T` and the generic fibre of `X̃ ⟶ Y` is geometrically integral. The generic fibre is
then geometrically integral by
`geometricallyIntegral_fiberToSpecResidueField_genericPoint_of_algebraicClosure_eq_bot`.

## Main results

* `Flips.IsSemistableRootModel.geometricallyIntegral_fiberToSpecResidueField`: the generic fibre
  of `h` over `k(T)` is geometrically integral.

## Implementation notes

[Ambro2004] states the lemma for a klt-trivial fibration of complex normal projective varieties
with normalized data `(b, φ, D)`. The argument only uses, beyond the model, the hypotheses under
which the generic fibre of the root cover `X̃ ⟶ Y` is geometrically integral
(`Flips.IsNormalizedData.geometricallyIntegral_fiberToSpecResidueField_normalization`):
`f` is dominant with `f.app U` an isomorphism for every open `U ⊆ Y` (`f_* 𝒪_X = 𝒪_Y`, part of
`f` being a contraction), `(b, φ)` is normalized for `f` with `b ≥ 1`, `t^b - 1` splits over
`k(X)` (which replaces `μ_b ⊆ ℂ ⊆ ℂ(X)`), and the ground field `k` has characteristic zero. The
lemma is stated under exactly these hypotheses.

The generic fibre of `h` over `k(T)` is `h.fiberToSpecResidueField (genericPoint T)`, and
geometric integrality is Mathlib's `AlgebraicGeometry.GeometricallyIntegral`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- **The generic fibre of a semistable root model is geometrically integral.** Let
`f : X ⟶ Y` be a dominant morphism with `f.app U` an isomorphism for every open `U`, `(b, φ)`
normalized for `f` with `b ≥ 1`, `t^b - 1` split over `k(X)`, and `k` of characteristic zero.
For a semistable root model `(T, ω_T, α, Σ_T, V, h, ρ, ν)` of `f`, the generic fibre of
`h : V ⟶ T` is geometrically integral over `k(T)`. -/
@[mmp "lem_msp_model_generic_fibre"]
public theorem IsSemistableRootModel.geometricallyIntegral_fiberToSpecResidueField
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν)
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits) :
    GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T)) := by
  haveI : IsIntegral V := hM.isNormalVariety_V.1.toIsIntegral
  haveI : Surjective h := hM.isWeaklySemistableWithReducedFibres.surjective
  haveI : IsDominant h := ⟨(Scheme.Hom.surjective h).denseRange⟩
  exact MMP.geometricallyIntegral_fiberToSpecResidueField_genericPoint_of_algebraicClosure_eq_bot
    sT h (hM.algebraicClosure_functionField_eq_bot hf hφ hb hsplit)

end MMP.Flips

end
