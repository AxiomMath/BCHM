module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# The relative canonical divisor of a semistable root model

Let `f : (X, B) → Y` be a klt-trivial fibration (`IsKltTrivialFibration`) over a field `k` with
normalized data `(b, φ, D)` (`IsNormalizedData`), so that `K_X + B + (1/b) div_X(φ) = f^* D`, where
`K_X = div_X(Ω)` (`divisorOfForm`) for a rational top form `Ω` on `X`. Let `π : X̃ → X` be the root
cover, the normalization of `X` in `k(X)[t]/(t^b - φ)`. A semistable root model of `f`
(`IsSemistableRootModel`) consists, among other data, of a smooth projective variety `T` with a
rational top form `ω_T`, a normal projective variety `V`, and morphisms `h : V → T` and
`ρ : V → X̃`. The *relative canonical divisor* of the model is the divisor
`K_{V/T} = div_V((π ∘ ρ)^* Ω) - h^* div_T(ω_T)`
on `V`. Here `(π ∘ ρ)^* Ω` is the pull-back of the rational top form `Ω` along the dominant
morphism `π ∘ ρ : V → X`, and `h^* div_T(ω_T)` is the pull-back of the Cartier divisor
`div_T(ω_T)` along the dominant morphism `h : V → T` (every divisor on the smooth variety `T` is
Cartier).

## Main definitions

* `relativeCanonicalDivisor`: the divisor `div_V(p^* Ω) - h^* div_T(ω_T)` on `V`, for dominant
  morphisms `p : V → X` and `h : V → T` and rational top forms `Ω` on `X`, `ω_T` on `T` with
  `div_T(ω_T)` Cartier.

## Implementation notes

The divisor depends only on the morphism `p = π ∘ ρ : V → X` (`ρ ≫ π` in diagrammatic order), the
morphism `h : V → T` and the two forms, so it is defined for any such data. Writing
`sX : X ⟶ Spec k` for the structure morphism of `X`, the relative canonical divisor of a semistable
root model (`IsSemistableRootModel`) is `relativeCanonicalDivisor sX Ω ωT hωT (ρ ≫ π) h`. The
pull-back `p^* Ω` is `pullbackRationalPluriForms`, a rational form on `V` for the `k`-structure
`p ≫ sX`, and needs `p` dominant. The pull-back of `div_T(ω_T)` is `Divisor.pullback`, which needs
`div_T(ω_T)` Cartier (the hypothesis `hωT`, which holds for smooth `T`) and the generic point of
`V` to map outside its support, which holds as `h` is dominant.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]

/-- The *relative canonical divisor* `K_{V/T} = div_V(p^* Ω) - h^* div_T(ω_T)` on `V`, for a
rational top form `Ω` on `X`, a rational top form `ω_T` on `T` whose divisor is Cartier, and
dominant morphisms `p : V ⟶ X` and `h : V ⟶ T` of integral schemes. For a semistable root model
(`IsSemistableRootModel`) of a klt-trivial fibration with normalized data `(b, φ, D)`, with
`K_X = div_X(Ω)`, root cover `π : X̃ ⟶ X` (the normalization of `X` in `k(X)[t]/(t^b - φ)`) and
morphisms `h : V ⟶ T` and `ρ : V ⟶ X̃`, it is taken with `p = ρ ≫ π`. -/
@[mmp "def_msp_model_relative_canonical"]
public noncomputable def relativeCanonicalDivisor {n nT : ℕ} (Ω : RationalPluriForms sX n 1)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (ωT : RationalPluriForms sT nT 1)
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] (h : V ⟶ T) [IsDominant h] :
    Divisor V :=
  divisorOfForm (pullbackRationalPluriForms sX p Ω) -
    (divisorOfForm ωT).pullback hωT (map_componentGenericPoint_notMem_supp_of_isDominant h _)

end MMP.Flips

end
