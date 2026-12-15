module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.CartierRestriction
public import MMP.AlgebraicGeometry.Intersection.DegreeZeroCurveVanishing
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegree

/-!
# The hyperplane degree of an integral divisor is an intersection number

Let `X` be a smooth proper variety of dimension `n ≥ 1` over a field `k` and `H` a divisor on `X`.
For a divisor `B` on `X` with integer coefficients, the hyperplane degree
`RDivisor.hyperplaneDegree` of `B`, regarded as an `ℝ`-divisor, against `H` is the intersection
number `(B · H^{n-1}) = (B · H ⋯ H · X)` of the Cartier divisors `B, H, …, H` on `X`. In particular
this degree is an integer.

## Main results

* `RDivisor.hyperplaneDegree_toRDivisor`: the hyperplane degree of `B` against `H` is
  `(B · H^{n-1})`.

## Implementation notes

The degree `RDivisor.hyperplaneDegree` takes a bound `topologicalKrullDim X ≤ n` rather than the
dimension itself; the identity holds for every such `n ≥ 1`, by additivity of the intersection
number in its first slot. The hypothesis `0 < n` is needed: for `n = 0` there is no slot for `B`,
the right-hand side is `χ(X, 𝒪_X)`, while `X` has no prime divisors and the left-hand side is `0`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.33–1.34
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

section Helpers

open MMP.Mori

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsProper sX]
  [IsLocallyNoetherian X] [IsNormal X] (i : Z ⟶ X) [IsClosedImmersion i]

/-- Intersection numbers of Cartier divisors are additive in each slot. -/
private theorem intersectionNumberOn_update_add' (d : ℕ) (hd : topologicalKrullDim Z ≤ d)
    (D : Fin d → Divisor X) (hD : ∀ j, (D j).IsCartier) (j : Fin d) {A B : Divisor X}
    (hA : A.IsCartier) (hB : B.IsCartier) (hAB : D j = A + B) :
    Divisor.intersectionNumberOn k sX i d hd D hD =
      Divisor.intersectionNumberOn k sX i d hd (Function.update D j A)
          (by intro t; rcases eq_or_ne t j with rfl | h <;> simp_all) +
        Divisor.intersectionNumberOn k sX i d hd (Function.update D j B)
          (by intro t; rcases eq_or_ne t j with rfl | h <;> simp_all) := by
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  haveI := fun j => (hD j).isInvertibleModule_divisorialSheaf
  haveI := hA.isInvertibleModule_divisorialSheaf
  haveI := hB.isInvertibleModule_divisorialSheaf
  unfold Divisor.intersectionNumberOn
  simp only [Snapper.sheafIntersectionNumber_eq_intersectionNumber]
  rw [intersectionNumber_update_tensor k sX i d hd j (fun t => (D t).divisorialSheaf)
    A.divisorialSheaf B.divisorialSheaf
    (eqToIso (congrArg Divisor.divisorialSheaf hAB) ≪≫ (hA.divisorialSheafTensorIso hB).symm)]
  haveI := isInvertible_update (fun t => (D t).divisorialSheaf) j A.divisorialSheaf
  haveI := isInvertible_update (fun t => (D t).divisorialSheaf) j B.divisorialSheaf
  have hA' : ∀ t, (Function.update D j A t).IsCartier := by
    intro t; rcases eq_or_ne t j with rfl | h <;> simp_all
  have hB' : ∀ t, (Function.update D j B t).IsCartier := by
    intro t; rcases eq_or_ne t j with rfl | h <;> simp_all
  haveI := fun t => (hA' t).isInvertibleModule_divisorialSheaf
  haveI := fun t => (hB' t).isInvertibleModule_divisorialSheaf
  congr 1
  · refine intersectionNumber_congr_family k sX i d hd ?_
    funext t; rcases eq_or_ne t j with rfl | h <;> simp [*]
  · refine intersectionNumber_congr_family k sX i d hd ?_
    funext t; rcases eq_or_ne t j with rfl | h <;> simp [*]

end Helpers

/-- For a divisor `B` on a smooth proper variety `X` of dimension `n ≥ 1`, its degree against `H`
is the intersection number `(B · H^{n-1}) = (B · H ⋯ H · X)`; in particular it is an integer. -/
@[mmp "lem_nak_degree_integral"]
public theorem hyperplaneDegree_toRDivisor {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsProper sX] [IsLocallyNoetherian X]
    [IsNormal X] (n : ℕ) (hn : topologicalKrullDim X ≤ n) (hn₀ : 0 < n) (H B : Divisor X) :
    hyperplaneDegree sX n hn H (Divisor.toRDivisor B) =
      (Divisor.intersectionNumberOn k sX (𝟙 X) n hn
        (fun j => if (j : ℕ) = 0 then B else H)
        (fun _ => (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 _) : ℝ) := by
  classical
  have hc : ∀ D : Divisor X, D.IsCartier :=
    fun D => (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 D
  let j0 : Fin n := ⟨0, hn₀⟩
  let fam : Divisor X → Fin n → Divisor X := fun A j => if (j : ℕ) = 0 then A else H
  let I : Divisor X → ℤ := fun A =>
    Divisor.intersectionNumberOn k sX (𝟙 X) n hn (fam A) (fun _ => hc _)
  have hI_add : ∀ A B, I (A + B) = I A + I B := by
    intro A B
    have h := intersectionNumberOn_update_add' sX (𝟙 X) n hn (fam (A + B)) (fun _ => hc _) j0
      (hc A) (hc B) (by simp [fam, j0])
    have e : ∀ C, Function.update (fam (A + B)) j0 C = fam C := by
      intro C
      funext j
      by_cases hj : j = j0
      · subst hj
        simp [fam, j0]
      · have : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
        simp [Function.update_of_ne hj, fam, this]
    simp only [e] at h
    exact h
  let φ : Divisor X →+ ℤ := AddMonoidHom.mk' I hI_add
  let ψ : Divisor X →+ ℝ :=
    (hyperplaneDegree sX n hn H).toAddMonoidHom.comp (Divisor.toRDivisor : Divisor X →+ RDivisor X)
  have key : ψ = (Int.castAddHom ℝ).comp φ := by
    refine Finsupp.addHom_ext fun P c => ?_
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul]
    congr 1
    simp only [ψ, φ, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe]
    have hs : Divisor.toRDivisor (Finsupp.single P (1 : ℤ)) = Finsupp.single P (1 : ℝ) := by
      ext E
      rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [hs]
    simp only [hyperplaneDegree, Finsupp.linearCombination_single, one_smul]
    rfl
  exact DFunLike.congr_fun key B

end MMP.Mori.RDivisor

end
