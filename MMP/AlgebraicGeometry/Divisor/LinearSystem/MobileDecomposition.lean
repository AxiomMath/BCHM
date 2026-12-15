module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.MobileOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.MobileCombination

/-!
# Mobile decomposition of a member of a real linear system

Let `π : X ⟶ U` be a morphism from a normal variety `X` and `D ≥ 0` an `ℝ`-divisor on `X`. Some
member of the real linear system `|D/U|_ℝ` decomposes as `∑ₖ λₖ Mₖ + F`, where the `Mₖ ≥ 0` are
integral divisors mobile over `U`, the `λₖ` are positive reals, and `F ≥ 0` is an `ℝ`-divisor with
every component contained in the stable base locus `𝐁(D/U)`.

## Main results

* `exists_mobile_add_fixed_mem_realLinearSystemOver`: some member of `|D/U|_ℝ` is `∑ₖ λₖ Mₖ + F`
  with the `Mₖ` mobile over `U` and `F` supported in `𝐁(D/U)`.

## Implementation notes

The source statement assumes `π` projective and works over `ℂ`. Here neither projectivity of `π`
nor a base field is assumed: `X` is a locally Noetherian, quasi-compact normal scheme and `U` is
an arbitrary scheme, with `|D/U|_ℝ` given by `realLinearSystemOver`. The components of `F` are
the prime divisors in the support of `F`, and a prime divisor `P` is contained in `𝐁(D/U)` when
the support of the ideal sheaf of `P` is below `𝐁(D/U)` in the lattice of closed subsets of `X`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Proposition 3.5.4
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- For an effective `ℝ`-divisor `D` on `X` and a morphism `π : X ⟶ U`, there are effective
integral divisors `M₁, …, M_r` mobile over `U`, positive reals `λ₁, …, λ_r` and an effective
`ℝ`-divisor `F` all of whose components are contained in the stable base locus `𝐁(D/U)`, such
that `∑ₖ λₖ Mₖ + F` lies in the real linear system `|D/U|_ℝ`. -/
@[mmp "prop_bpr_mobile"]
public theorem exists_mobile_add_fixed_mem_realLinearSystemOver (π : X ⟶ U) {D : RDivisor X}
    (hD : 0 ≤ D) :
    ∃ (r : ℕ) (M : Fin r → Divisor X) (c : Fin r → ℝ) (F : RDivisor X),
      (∀ k, 0 ≤ M k ∧ Divisor.IsMobileOver π (M k)) ∧ (∀ k, 0 < c k) ∧ 0 ≤ F ∧
      (∀ P ∈ F.support, P.idealSheaf.support ≤ stableBaseLocusOver π D) ∧
      ∑ k, c k • Divisor.toRDivisor (M k) + F ∈ realLinearSystemOver π D := by
  classical
  have hmiss : ∀ P : PrimeDivisor X, ¬ P.idealSheaf.support ≤ stableBaseLocusOver π D →
      ∃ C ∈ realLinearSystemOver π D, C P = 0 := by
    intro P hP
    by_contra hcon
    push Not at hcon
    apply hP
    intro x hx
    unfold stableBaseLocusOver
    rw [← SetLike.mem_coe]
    simp only [Closeds.coe_iInf, Set.mem_iInter]
    intro C hC
    exact (DivisorWithCoeffs.mem_supp_iff (D := C) (x := x)).2 ⟨P, hcon C hC, hx⟩
  have hrefl : RLinearlyEquivalentOver π D D :=
    ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  have htrans : ∀ {A B A' B' : RDivisor X}, RLinearlyEquivalentOver π A B →
      A - B = A' - B' → RLinearlyEquivalentOver π A' B' := by
    rintro A B A' B' ⟨k, l, r, φ, s, L, hL, h⟩ he
    exact ⟨k, l, r, φ, s, L, hL, by rw [← he]; exact h⟩
  set T : Finset (PrimeDivisor X) :=
    D.support.filter (fun P => ¬ P.idealSheaf.support ≤ stableBaseLocusOver π D) with hT
  choose! C hC hC0 using hmiss
  let Dfam : Fin (T.card + 1) → RDivisor X :=
    Fin.cases (motive := fun _ => RDivisor X) D (fun j => C (T.equivFin.symm j).1)
  have hDfam0 : Dfam 0 = D := rfl
  have hDfams : ∀ j : Fin T.card, Dfam j.succ = C (T.equivFin.symm j).1 := fun j => rfl
  have hmem : ∀ j, Dfam j ∈ realLinearSystemOver π D := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ⟨hD, hrefl⟩
    · rw [hDfams]
      exact hC _ (Finset.mem_filter.1 (T.equivFin.symm j).2).2
  set E : RDivisor X := Finset.univ.inf' Finset.univ_nonempty Dfam with hEdef
  have hEle : ∀ j, E ≤ Dfam j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hE0 : 0 ≤ E := Finset.le_inf' _ _ (fun j _ => (hmem j).1)
  have hmeet : Finset.univ.inf' Finset.univ_nonempty (fun j => Dfam j - E) = 0 := by
    apply le_antisymm
    · have hpt : ∀ (f : Fin (T.card + 1) → RDivisor X) (P : PrimeDivisor X),
          (Finset.univ.inf' Finset.univ_nonempty f) P =
            Finset.univ.inf' Finset.univ_nonempty (fun j => f j P) := fun f P =>
        Finset.apply_inf'_eq_inf'_comp _ (fun g : RDivisor X => g P)
          (fun x y => Finsupp.inf_apply x y P)
      intro P
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty (α := Fin (T.card + 1))) (fun j => Dfam j P)
      have hEP : E P = Dfam j P := by rw [hEdef, hpt]; exact hj
      rw [hpt]
      refine (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
      simp [hEP]
    · exact Finset.le_inf' _ _ (fun j _ => sub_nonneg.2 (hEle j))
  obtain ⟨r, M, c, hM0, hMob, hcpos, hsum⟩ :=
    exists_isMobileOver_sum_smul_mem_realLinearSystemOver π (fun j => Dfam j - E)
      (fun j => sub_nonneg.2 (hEle j))
      (fun j => htrans (hmem j).2 (by rw [hDfam0]; abel)) hmeet
  obtain ⟨hs1, hs2⟩ := hsum
  refine ⟨r, M, c, E, fun k => ⟨hM0 k, hMob k⟩, hcpos, hE0, ?_, ?_⟩
  · intro P hP
    by_contra hnot
    have hEP : E P ≠ 0 := Finsupp.mem_support_iff.1 hP
    have hle0 : E P ≤ D P := hEle 0 P
    have hge : 0 ≤ E P := hE0 P
    have hDP : P ∈ D.support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      exact hEP (le_antisymm (h0 ▸ hle0) hge)
    have hPT : P ∈ T := Finset.mem_filter.2 ⟨hDP, hnot⟩
    have h1 : E P ≤ Dfam (T.equivFin ⟨P, hPT⟩).succ P := hEle _ P
    rw [hDfams, Equiv.symm_apply_apply, hC0 P (Finset.mem_filter.1 hPT).2] at h1
    exact hEP (le_antisymm h1 hge)
  · refine ⟨add_nonneg hs1 hE0, htrans hs2 ?_⟩
    rw [hDfam0]
    abel

end RDivisor

end MMP.Mori
