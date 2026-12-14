module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# The boundary of a semistable root model

Let `X` be a normal integral scheme of finite type over a field `k`, let `Ω` be a rational top form
on `X` and `B` a `ℚ`-divisor on `X` such that `K_X + B` is `ℚ`-Cartier, where `K_X = div_X(Ω)`. For
a dominant morphism `p : V → X` from a normal integral scheme `V`, the *crepant boundary* is the
`ℚ`-divisor
`B_V = p^*(K_X + B) - div_V(p^* Ω)`
on `V`, where `p^*(K_X + B)` is the pull-back of the `ℚ`-Cartier divisor `K_X + B` and `p^* Ω` is
the pull-back of the rational top form `Ω`. With `K_V = div_V(p^* Ω)`, the crepant boundary
satisfies `K_V + B_V = p^*(K_X + B)`.

Let `f : (X, B) → Y` be a klt-trivial fibration (`Flips.IsKltTrivialFibration`) with data
`(b, φ, D)`, so that `K_X + B + (1/b) div_X(φ) = f^*D`, normalized in the sense of
`Flips.IsNormalizedData`. Let `π : X̃ → X` be the normalization of `X` in `k(X)[t]/(t^b - φ)`, and
let `ρ : V → X̃` be a semistable root model of `f` (`Flips.IsSemistableRootModel`) with total space
`V`. The *boundary* of a semistable root model `ρ : V → X̃` of `f` is the crepant boundary for
`p = π ∘ ρ`, which is `ρ ≫ π` in diagrammatic order.

## Main definitions

* `Flips.crepantBoundary`: the `ℚ`-divisor `p^*(div_X(Ω) + B) - div_V(p^* Ω)` on `V`, for a
  dominant morphism `p : V → X` of normal integral schemes, a rational top form `Ω` on `X` and a
  `ℚ`-divisor `B` on `X` with `div_X(Ω) + B` `ℚ`-Cartier.

## Implementation notes

The pull-back of `K_X + B` is `Mori.QDivisor.pullback`, which requires `K_X + B` to be `ℚ`-Cartier
and the generic point of `V` to map outside the support of `K_X + B`; the generic point of `V` maps
to the generic point of `X` because `p` is dominant. The pull-back `p^* Ω` is
`Mori.pullbackRationalPluriForms`, a rational form on `V` for the `k`-structure `p ≫ s_X`, where
`s_X : X → Spec k` is the structure morphism of `X`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The *crepant boundary* `B_V = p^*(K_X + B) - div_V(p^* Ω)` on `V`, for a rational top form
`Ω` on `X` with `K_X = div_X(Ω)`, a `ℚ`-divisor `B` on `X` with `K_X + B` `ℚ`-Cartier, and a
dominant morphism `p : V ⟶ X` of normal integral schemes; it satisfies
`div_V(p^* Ω) + B_V = p^*(K_X + B)`. For a klt-trivial fibration `f : (X, B) → Y` with root cover
`π : X̃ ⟶ X` and a semistable root model `ρ : V ⟶ X̃` of `f`, the crepant boundary for `p = ρ ≫ π`
is the boundary of the semistable root model `ρ`. -/
@[mmp "def_msp_model_boundary"]
public noncomputable def crepantBoundary {n : ℕ} (Ω : RationalPluriForms sX n 1)
    (B : QDivisor X) (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] : QDivisor V :=
  (Divisor.toQDivisor (divisorOfForm Ω) + B).pullback (f := p) hB (fun Z hZ => by
    obtain ⟨E, -, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp hZ
    exact map_componentGenericPoint_notMem_supp_of_isDominant p (Finsupp.single E 1) Z
      (DivisorWithCoeffs.support_subset_supp (by rw [DivisorWithCoeffs.coeff_single_self]; exact one_ne_zero) hmem)) -
    Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX p Ω))

end MMP.Flips

end
