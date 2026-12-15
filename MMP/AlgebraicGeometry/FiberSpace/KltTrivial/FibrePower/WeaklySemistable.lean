module
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.GenericFibreGeometricallyIntegral
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePower

/-!
# Fibre powers of a semistable root model are weakly semistable

Let `f : X → Y` be a morphism of normal integral schemes over an algebraically closed field `k`
of characteristic zero, `b ≥ 1` an integer and `φ` a unit of the function field `k(X)`. If
`h : V → T`, together with a divisor `Σ_T` on `T`, is a semistable root model of `f` defined by
`(b, φ)` (`MMP.Flips.IsSemistableRootModel`), then for every `s ≥ 1` the structure morphism
`h^{(s)} : V^{(s)} = V ×_T ⋯ ×_T V → T` of the `s`-th fibre power of `h` is weakly semistable
with respect to `Σ_T` (`MMP.IsWeaklySemistableWithReducedFibres`).

## Main results

* `MMP.Flips.IsSemistableRootModel.isWeaklySemistableWithReducedFibres_widePullback_base`:
  `h^{(s)}` is weakly semistable with respect to `Σ_T`.

## Implementation notes

The fibre power `V^{(s)}` is the wide pullback
`CategoryTheory.Limits.widePullback T (fun _ : Fin s => V)` of `s` copies of `h`, and `h^{(s)}` is
`CategoryTheory.Limits.WidePullback.base`; `s ≥ 1` is the instance argument `NeZero s`.

The morphism `f` is assumed dominant with `f.app U` an isomorphism for every open `U ⊆ Y`, and
`(b, φ)` is assumed normalized for `f` (`MMP.Flips.IsNormalizedData`).

## References

* F. Ambro, *Shokurov's boundary property*, J. Differential Geom. 67 (2004), §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- **Fibre powers of a semistable root model are weakly semistable.** Let `k` be algebraically
closed of characteristic zero, `f : X ⟶ Y` a dominant morphism with `f.app U` an isomorphism for
every open `U`, and `b ≥ 1` an integer and `φ` a unit of `k(X)` normalized for `f`. For a
semistable root model of `f` defined by `(b, φ)`, with morphism `h : V ⟶ T` and divisor `Σ_T` on
`T`, and `s ≥ 1`, the structure morphism `V ×_T ⋯ ×_T V ⟶ T` of the `s`-fold fibre power of `h`
is weakly semistable with respect to `Σ_T`. -/
@[mmp "lem_msp_power_weakly_semistable"]
public theorem IsSemistableRootModel.isWeaklySemistableWithReducedFibres_widePullback_base
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X]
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
    (s : ℕ) [NeZero s] :
    IsWeaklySemistableWithReducedFibres sT SigmaT (WidePullback.base (fun _ : Fin s => h)) := by
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : k[X])).map
      (algebraMap k X.functionField)
    simpa [Polynomial.map_sub, Polynomial.map_pow] using this
  exact hM.isWeaklySemistableWithReducedFibres.widePullback_base
    (hM.geometricallyIntegral_fiberToSpecResidueField hf hφ hb hsplit) s

end MMP.Flips

end
