module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegreeIntegral
public import MMP.AlgebraicGeometry.Intersection.SheafIntersectionNumber.Multilinear

/-!
# Invariance of hyperplane degree under `ℝ`-linear equivalence

Let `X` be a smooth proper variety of dimension `n` over a field `k` and let `H` be a divisor on
`X`. For an `ℝ`-divisor `D` on `X`, write `deg_H(D) = (D · H^{n-1})` for its degree against `H`.
If `D` and `D'` are `ℝ`-divisors on `X` with `D ∼_ℝ D'`, then `deg_H(D) = deg_H(D')`. Indeed,
`deg_H` is `ℝ`-linear and vanishes on the principal divisor `div(φ)` of every rational function
`φ` on `X`, because `(div(φ) · H^{n-1})` depends only on the line bundle `𝒪_X(div φ) ≅ 𝒪_X`.

## Main results

* `RDivisor.RLinearlyEquivalent.hyperplaneDegree_eq`: `D ∼_ℝ D'` implies `deg_H(D) = deg_H(D')`.

## Implementation notes

The degree `RDivisor.hyperplaneDegree` is taken in the generality in which it is defined: any base
field and a proper (not necessarily projective) smooth variety, with an arbitrary divisor `H`.
`ℝ`-linear equivalence `RDivisor.RLinearlyEquivalent` requires `X` to be quasi-compact, which is
recorded as the hypothesis `CompactSpace X`; it holds for every `X` proper over `k`, but is not
found by instance search from properness of the structure morphism `X ⟶ Spec k`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

section Helpers

open MMP.Mori

/-- A scheme of dimension at most zero has no prime divisor. -/
private theorem isEmpty_primeDivisor_of_topologicalKrullDim_le_zero {X : Scheme.{u}}
    (h : topologicalKrullDim X ≤ 0) : IsEmpty (PrimeDivisor X) := by
  refine ⟨fun P => ?_⟩
  let _ : PartialOrder X := specializationOrder X
  have hn : Order.krullDim X ≤ 0 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm.trans_le h
  have h1 := Order.coheight_le_krullDim P.genericPoint
  rw [PrimeDivisor.coheight_genericPoint P] at h1
  exact absurd (h1.trans hn) (by decide)

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX]
  [IsProper sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- The degree of a principal divisor vanishes. -/
private theorem hyperplaneDegree_principalDivisor (n : ℕ) (hn : topologicalKrullDim X ≤ n)
    (H : Divisor X) (φ : (RationalFunctions X)ˣ) :
    hyperplaneDegree sX n hn H (Divisor.toRDivisor (principalDivisor φ)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · haveI := isEmpty_primeDivisor_of_topologicalKrullDim_le_zero (X := X) (by simpa using hn)
    have : Subsingleton (RDivisor X) := inferInstanceAs (Subsingleton (PrimeDivisor X →₀ ℝ))
    rw [Subsingleton.elim (Divisor.toRDivisor (principalDivisor φ)) 0, map_zero]
  · have hc : ∀ D : Divisor X, D.IsCartier :=
      fun D => (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 D
    have hlin : (principalDivisor φ).LinearlyEquivalent (0 : Divisor X) :=
      Divisor.linearlyEquivalent_principalDivisor_zero φ
    have key : Divisor.intersectionNumberOn k sX (𝟙 X) n hn
        (fun j => if (j : ℕ) = 0 then principalDivisor φ else H) (fun _ => hc _) =
        Divisor.intersectionNumberOn k sX (𝟙 X) n hn
        (fun j => if (j : ℕ) = 0 then (0 : Divisor X) else H) (fun _ => hc _) := by
      haveI := QuasiCompact.compactSpace_of_compactSpace sX
      haveI := fun j => (hc ((fun j : Fin n =>
        if (j : ℕ) = 0 then principalDivisor φ else H) j)).isInvertibleModule_divisorialSheaf
      haveI := fun j => (hc ((fun j : Fin n =>
        if (j : ℕ) = 0 then (0 : Divisor X) else H) j)).isInvertibleModule_divisorialSheaf
      unfold Divisor.intersectionNumberOn
      refine (sheafIntersectionNumber_update_sheaf_add_and_congr_iso k sX (𝟙 X) n hn).2 _ _ ?_
      intro q
      by_cases hq : (q : ℕ) = 0
      · simp only [hq, if_true]
        exact ⟨hlin.divisorialSheafIso⟩
      · simp only [hq, if_false]
        exact ⟨Iso.refl _⟩
    have h1 := hyperplaneDegree_toRDivisor sX n hn hn₀ H (principalDivisor φ)
    have h0 := hyperplaneDegree_toRDivisor sX n hn hn₀ H 0
    rw [map_zero, map_zero] at h0
    rw [h1, key]
    exact h0.symm

end Helpers

/-- `ℝ`-linearly equivalent `ℝ`-divisors have the same degree against a hyperplane class:
`D ∼_ℝ D'` implies `deg_H(D) = deg_H(D')`. -/
@[mmp "lem_nak_degree_linear_equivalence"]
public theorem RLinearlyEquivalent.hyperplaneDegree_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsProper sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (n : ℕ) (hn : topologicalKrullDim X ≤ n) (H : Divisor X)
    {D D' : RDivisor X} (h : D.RLinearlyEquivalent D') :
    hyperplaneDegree sX n hn H D = hyperplaneDegree sX n hn H D' := by
  obtain ⟨m, r, φ, hφ⟩ := h
  rw [← sub_eq_zero, ← map_sub, hφ, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, hyperplaneDegree_principalDivisor sX n hn H (φ i), smul_zero]

end MMP.Mori.RDivisor

end
