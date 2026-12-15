module
public import MMP.AlgebraicGeometry.FiberSpace.HorizontalPrimeDivisor
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
# Horizontal sections of a `ℚ`-divisor

Let `f : X ⟶ Y` be a dominant morphism of normal varieties and `L` a `ℚ`-divisor on `X`. The
*horizontal sections* of `L` are the rational functions `ψ ∈ k(X)` that are zero or satisfy
`coeff_Q (div ψ + L) ≥ 0` for every prime divisor `Q` of `X` horizontal over `Y`: the conditions
defining `H⁰(X, 𝒪_X(L))` are imposed along the horizontal prime divisors only. They form a
`k(Y)`-vector subspace `V(f, L)` of `k(X)`, `k(Y)` acting through `f^* : k(Y) → k(X)`: a
pulled-back rational function `f^* c` is regular along every horizontal `Q`, since `f` maps the
generic point of `Q` to the generic point of `Y`, so multiplying by it does not create poles
along `Q`.

## Main definitions

* `Flips.horizontalSections`: the `k(Y)`-subspace `V(f, L)` of `k(X)`.

## Implementation notes

The condition along `Q` is written with the divisorial valuation `v_Q` of `k(X)`
(`Mori.PrimeDivisor.divisorialValuation`, with `v_Q(ψ) = exp (-ord_Q ψ)` for `ψ ≠ 0`) as
`v_Q(ψ) ≤ exp ⌊L_Q⌋`. For `ψ ≠ 0` this says `-ord_Q ψ ≤ ⌊L_Q⌋`, which, `ord_Q ψ` being an
integer, is `ord_Q ψ + L_Q ≥ 0`, the coefficient of `div ψ + L` along `Q`; for `ψ = 0` it always
holds, so `0` lies in `V(f, L)` without a separate condition.

The definition is stated for a locally Noetherian normal integral scheme `X` (so that `v_Q` is
defined), an integral scheme `Y` and a dominant `f` (so that `f^*` is defined). The
`k(Y)`-module structure on `k(X)` is `Mori.functionFieldMapAlgebra f`. Horizontality is
`Mori.PrimeDivisor.IsHorizontal`: `f(Q)` is dense in `Y`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- The *horizontal sections* `V(f, L)` of a `ℚ`-divisor `L` on `X` over a dominant morphism
`f : X ⟶ Y`: the `k(Y)`-subspace of `k(X)` (with `k(Y)` acting through `f^*`) of the rational
functions `ψ` with `ψ = 0` or `coeff_Q (div ψ + L) ≥ 0` for every prime divisor `Q` of `X`
horizontal over `Y`, written as `v_Q(ψ) ≤ exp ⌊L_Q⌋` with the divisorial valuation `v_Q`. -/
@[mmp "def_cbf_horizontal_sections"]
public def horizontalSections {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (L : QDivisor X) :
    letI := functionFieldMapAlgebra f
    Submodule Y.functionField X.functionField :=
  letI := functionFieldMapAlgebra f
  { carrier := {ψ | ∀ Q : Mori.PrimeDivisor X, Mori.PrimeDivisor.IsHorizontal f Q →
        Q.divisorialValuation ψ ≤ WithZero.exp ⌊L.coeff Q⌋}
    add_mem' := fun {a b} ha hb Q hQ =>
      ((Q.divisorialValuation).map_add a b).trans (max_le (ha Q hQ) (hb Q hQ))
    zero_mem' := fun Q _ => by simp
    smul_mem' := fun c ψ hψ Q hQ => by
      have hgen : f Q.genericPoint = genericPoint Y := by
        have hs : (Q.support : Set X) = closure {Q.genericPoint} :=
          AlgebraicGeometry.PrimeDivisor.support_eq_closure Q
        have h1 : Dense (closure {f Q.genericPoint} : Set Y) := by
          have hQ' : Dense (f '' (Q.support : Set X)) := hQ
          rw [hs] at hQ'
          exact hQ'.mono ((image_closure_subset_closure_image f.continuous).trans (by simp))
        have h2 : IsGenericPoint (f Q.genericPoint) (Set.univ : Set Y) := by
          simpa [IsGenericPoint, dense_iff_closure_eq] using h1.closure_eq
        exact ((genericPoint_spec Y).eq h2).symm
      have hc : Q.divisorialValuation (functionFieldMap f c) ≤ 1 := by
        have key : ∀ (y : Y), y = genericPoint Y → ∀ c : Y.functionField,
            ∃ a : Y.presheaf.stalk y, algebraMap _ Y.functionField a = c := by
          rintro y rfl c
          refine ⟨c, ?_⟩
          change (Y.presheaf.stalkSpecializes _).hom c = c
          rw [TopCat.Presheaf.stalkSpecializes_refl]
          rfl
        obtain ⟨a, rfl⟩ := key _ hgen c
        rw [functionFieldMap_algebraMap_stalk]
        exact (Q.divisorialValuation_le_one_iff _).2 ⟨_, rfl⟩
      rw [Algebra.smul_def, map_mul]
      calc Q.divisorialValuation (algebraMap Y.functionField X.functionField c) *
            Q.divisorialValuation ψ ≤ 1 * WithZero.exp ⌊L.coeff Q⌋ :=
            mul_le_mul' hc (hψ Q hQ)
        _ = WithZero.exp ⌊L.coeff Q⌋ := one_mul _ }

/-- `ψ` is a horizontal section iff `v_Q(ψ) ≤ exp ⌊L_Q⌋` for every horizontal prime divisor `Q`. -/
@[simp]
public theorem mem_horizontalSections_iff {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (L : QDivisor X) (ψ : X.functionField) :
    ψ ∈ horizontalSections f L ↔
      ∀ Q : Mori.PrimeDivisor X, Mori.PrimeDivisor.IsHorizontal f Q →
        Q.divisorialValuation ψ ≤ WithZero.exp ⌊L.coeff Q⌋ := Iff.rfl

end MMP.Flips

end
