module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RationalOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RationalConfiguration

/-!
# Supports of members of real and rational linear systems

Let `π : X ⟶ U` be a morphism from a normal variety `X` and `D` a `ℚ`-divisor on `X`. For every
member `D'` of the real linear system `|D/U|_ℝ` there is a member `D''` of the rational linear
system `|D/U|_ℚ` with `Supp D'' = Supp D'`.

## Main results

* `Mori.QDivisor.exists_mem_rationalLinearSystemOver_support_eq`: for every `D' ∈ |D/U|_ℝ`
  there is `D'' ∈ |D/U|_ℚ` with `Supp D'' = Supp D'`.

## Implementation notes

`Mori.QDivisor.exists_mem_rationalLinearSystemOver_support_eq` holds for `X` a locally Noetherian,
quasi-compact normal scheme, `U` an arbitrary scheme and `π` any morphism; these are the hypotheses
under which `Mori.RDivisor.realLinearSystemOver` and `Mori.QDivisor.rationalLinearSystemOver` are
defined. [BCHM] takes `π` to be a projective morphism of normal complex varieties; projectivity is
not used. The `ℚ`-divisor `D` enters `|D/U|_ℝ` through `Mori.QDivisor.toRDivisor`. Equality of
supports is stated as equality of the finite sets of prime divisors with nonzero coefficient
(`Finsupp.support`); it implies equality of the closed subsets `Mori.DivisorWithCoeffs.supp`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.5][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace QDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- If `D'` lies in the real linear system `|D/U|_ℝ` of a `ℚ`-divisor `D`, then some member `D''`
of the rational linear system `|D/U|_ℚ` satisfies `Supp D'' = Supp D'`. -/
@[mmp "lem_bpr_same"]
public theorem exists_mem_rationalLinearSystemOver_support_eq (π : X ⟶ U) (D : QDivisor X)
    {D' : RDivisor X} (hD' : D' ∈ RDivisor.realLinearSystemOver π D.toRDivisor) :
    ∃ D'' ∈ D.rationalLinearSystemOver π, D''.support = D'.support := by
  classical
  obtain ⟨hnn, k, l, r, φ, s, L, hL, heq⟩ := hD'
  obtain ⟨C, x, y, hC0, hC1, hC2⟩ := RDivisor.exists_qDivisor_approx_of_sub_eq_sum
    (N := 1) φ L ![D.toRDivisor, D'] (fun i _ => r i) (fun j _ => s j)
    (by
      intro j
      simpa [Fin.fin_one_eq_zero j] using heq)
    {0} (by
      intro j hj
      rw [Set.mem_singleton_iff.1 hj]
      exact ⟨D, rfl⟩) (ε := 1) one_pos
  have hC0' : C 0 = D := QDivisor.toRDivisor_injective (by simpa using hC0 0 rfl)
  have hsign : ∀ P, SignType.sign ((C 1).coeff P) = SignType.sign (D'.coeff P) := by
    intro P
    simpa using (hC1 1).2 P
  have hcoeff : ∀ P, (C 1).coeff P = (C 1) P := fun P => rfl
  have hcoeff' : ∀ P, D'.coeff P = D' P := fun P => rfl
  refine ⟨C 1, ⟨?_, ?_⟩, ?_⟩
  · intro P
    have hd : 0 ≤ D' P := by simpa using hnn P
    have h2 := hsign P
    rw [hcoeff, hcoeff'] at h2
    have h3 : 0 ≤ SignType.sign ((C 1) P) := by rw [h2]; exact sign_nonneg_iff.2 hd
    simpa using sign_nonneg_iff.1 h3
  · refine ⟨k, l, fun i => x i 0, φ, fun j => y j 0, L, hL, ?_⟩
    have h := hC2 0
    rw [hC0'] at h
    refine Finsupp.ext fun P => ?_
    have h' := congrArg (fun E : QDivisor X => ((E P : ℚ) : ℝ)) h
    simp only [Fin.succ_zero_eq_one, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, Pi.add_apply, smul_eq_mul, Rat.cast_sub,
      Rat.cast_add, Rat.cast_sum, Rat.cast_mul] at h'
    have e1 : ∀ E : Divisor X, ((Divisor.toQDivisor E) P : ℝ) = (Divisor.toRDivisor E) P :=
      fun E => by
        rw [← QDivisor.toRDivisor_toQDivisor E]; rfl
    simp only [e1] at h'
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, Pi.add_apply, smul_eq_mul]
    exact h'
  · ext P
    simp only [Finsupp.mem_support_iff]
    have h2 := hsign P
    rw [hcoeff, hcoeff'] at h2
    rw [← not_iff_not, not_not, not_not, ← sign_eq_zero_iff (a := (C 1) P),
      ← sign_eq_zero_iff (a := D' P), h2]

end QDivisor

end MMP.Mori
