module

public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.RationalAmpleCombination

/-!
# Relatively ample `ℚ`-divisors over an affine base are ample

Let `X` be a normal, locally noetherian, quasi-compact scheme and `f : X ⟶ Y` a morphism to an
affine scheme. Suppose the `ℝ`-divisor of a `ℚ`-divisor `A` is `f`-ample, meaning it is a
positive real combination `∑ aⱼ Aⱼ` of `f`-ample Cartier divisors `Aⱼ`. Then `A` is an ample
`ℚ`-divisor: some positive multiple `mA` is a Cartier divisor whose divisorial sheaf is ample.

## Main results

* `QDivisor.isAmple_of_isRelativelyAmple`: a `ℚ`-divisor `A` on `X` whose `ℝ`-divisor is
  `f`-ample, in the sense of `Flips.IsRelativelyAmple`, for a morphism `f` to an affine scheme, is
  ample in the sense of `QDivisor.IsAmple`.

## Implementation notes

The real coefficients `aⱼ` are replaced by positive rationals `uⱼ` with `A = ∑ uⱼ Aⱼ`, using
`exists_pos_rat_solution_of_pos_real_solution`: the real solutions of a linear system with
rational coefficients form a rational affine subspace, in which rational points are dense.
Clearing denominators gives a positive integral combination of the `Aⱼ`, which is ample because
over an affine base `f`-ampleness of a Cartier divisor is ampleness, and positive tensor powers
and tensor products of ample invertible sheaves are ample.
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.QDivisor

universe u

section AmpleSums

open Stacks.Ample Stacks.RelativeVeryAmple

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The sum of two ample Cartier divisors is ample. -/
private theorem isAmple_add {A B : Divisor X} (hA : A.IsCartier) (hB : B.IsCartier)
    (hAa : A.IsAmple hA) (hBa : B.IsAmple hB) : (A + B).IsAmple (hA.add hB) := by
  haveI := hA.isInvertibleModule_divisorialSheaf
  haveI := hB.isInvertibleModule_divisorialSheaf
  haveI := (hA.add hB).isInvertibleModule_divisorialSheaf
  haveI := Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules X A.divisorialSheaf
    B.divisorialSheaf
  exact (isAmple_congr _ _ (hA.divisorialSheafTensorIso hB)).mp
    (Stacks.Ample.IsAmple.tensorModules hAa hBa)

/-- A finite nonempty sum of ample Cartier divisors is an ample Cartier divisor. -/
private theorem exists_isAmple_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → Divisor X) (hg : ∀ j ∈ s, ∃ hL : (g j).IsCartier, (g j).IsAmple hL) :
    ∃ hL : (∑ j ∈ s, g j).IsCartier, (∑ j ∈ s, g j).IsAmple hL := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    obtain ⟨h1, h1'⟩ := hg a (Finset.mem_cons_self a s)
    obtain ⟨h2, h2'⟩ := ih fun j hj => hg j (Finset.mem_cons_of_mem hj)
    exact ⟨h1.add h2, isAmple_add h1 h2 h1' h2'⟩

/-- A positive multiple of an ample Cartier divisor is ample. -/
private theorem isAmple_nsmul' {L : Divisor X} (hL : L.IsCartier) (hLa : L.IsAmple hL)
    (n : ℕ) (hn : 0 < n) : (n • L).IsAmple (hL.nsmul n) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using hLa
    · convert isAmple_add (hL.nsmul n) hL (ih hn') hLa using 2
      rw [succ_nsmul]

/-- A Cartier divisor ample over an affine base is ample. -/
private theorem isAmple_of_isRelativelyAmpleCartier {Y : Scheme.{u}} [IsAffine Y] {f : X ⟶ Y}
    {L : Divisor X} (h : MMP.Flips.IsRelativelyAmpleCartier f L) :
    ∃ hL : L.IsCartier, L.IsAmple hL := by
  obtain ⟨hL, hamp⟩ := h
  haveI := hL.isInvertibleModule_divisorialSheaf
  exact ⟨hL, Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))⟩

end AmpleSums

/-- **A rational ample divisor is an ample `ℚ`-divisor.** If `f : X ⟶ Y` is a morphism to an
affine scheme and the `ℝ`-divisor of the `ℚ`-divisor `A` is `f`-ample (a positive real
combination of `f`-ample Cartier divisors), then some positive multiple of `A` is an ample
Cartier divisor. -/
@[mmp "lem_ami_rational_ample_multiple"]
public theorem isAmple_of_isRelativelyAmple {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] [IsAffine Y] {f : X ⟶ Y} {A : QDivisor X}
    (hA : MMP.Flips.IsRelativelyAmple f (QDivisor.toRDivisor A)) : A.IsAmple := by
  classical
  obtain ⟨m, r, L, hm, hr, hL, hD⟩ := hA
  have hcoeff : ∀ P, (A.coeff P : ℝ) = ∑ j, r j * ((L j).coeff P : ℤ) := by
    intro P
    have := congrArg (fun E : RDivisor X => E.coeff P) hD
    rw [show (QDivisor.toRDivisor A).coeff P = (A.coeff P : ℝ) from rfl] at this
    rw [this, DivisorWithCoeffs.coeff_apply, Finset.sum_apply']
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  obtain ⟨q, hq, hqD⟩ := MMP.exists_pos_rat_solution_of_pos_real_solution
    (fun P j => ((L j).coeff P : ℚ)) A.coeff r hr (by exact_mod_cast hcoeff)
  set N : ℕ := ∏ j, (q j).den
  have hN : 0 < N := Finset.prod_pos fun j _ => (q j).den_pos
  have hk : ∀ j, ∃ k : ℕ, 0 < k ∧ (N : ℚ) * q j = k := by
    intro j
    set z : ℤ := (q j).num * ∏ i ∈ Finset.univ.erase j, ((q i).den : ℤ)
    have hz : 0 < z := mul_pos (Rat.num_pos.2 (hq j))
      (Finset.prod_pos fun i _ => by exact_mod_cast (q i).den_pos)
    refine ⟨z.toNat, by omega, ?_⟩
    rw [show ((z.toNat : ℕ) : ℚ) = (z : ℚ) by exact_mod_cast Int.toNat_of_nonneg hz.le]
    simp only [z, N, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    rw [Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ (fun i => ((q i).den : ℚ))
      (Finset.mem_univ j), mul_right_comm, Rat.den_mul_eq_num]
  choose k hk0 hkq using hk
  obtain ⟨hLs, hLa⟩ := exists_isAmple_sum (s := Finset.univ)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => k j • L j) fun j _ => by
      obtain ⟨hc, ha⟩ := isAmple_of_isRelativelyAmpleCartier (hL j)
      exact ⟨hc.nsmul _, isAmple_nsmul' hc ha _ (hk0 j)⟩
  refine ⟨N, hN, ∑ j, k j • L j, ?_, hLs, hLa⟩
  ext P
  change (((∑ j, k j • L j).coeff P : ℤ) : ℚ) = (N : ℚ) * A.coeff P
  rw [hqD P, DivisorWithCoeffs.coeff_apply, Finset.sum_apply', Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, hkq j]
  simp [DivisorWithCoeffs.coeff_apply]

end MMP.Mori.QDivisor
