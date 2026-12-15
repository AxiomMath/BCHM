module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfPlFlips
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.BigKltAmplePart
public import MMP.AlgebraicGeometry.MMP.Induction.SmoothModelAmpleBoundary
public import MMP.AlgebraicGeometry.MMP.Induction.MobileFixedComponentModel
public import MMP.AlgebraicGeometry.MMP.Induction.GeneralAmpleBoundaryReplacement
public import MMP.AlgebraicGeometry.MMP.Induction.LogTerminalModelsLogSmooth

/-!
# Existence of pl-flips and special finiteness imply existence of log terminal models

Let `n ≥ 1`. If existence of pl-flips (`BCHM.ExistenceOfPlFlips`) and special finiteness
(`BCHM.SpecialFiniteness`) hold in dimension `n`, then existence of log terminal models
(`BCHM.ExistenceOfLogTerminalModels`) holds in dimension `n`.

The proof reduces, by a log resolution and a choice of general ample divisors, to a dlt pair
`(X, Δ)` whose log canonical divisor is effective with support in the reduced part of the
boundary; one then runs the minimal model program with scaling of an ample divisor. Existence of
pl-flips supplies the flips, and special finiteness shows that, after finitely many steps, every
step is an isomorphism near the transform of the reduced boundary, which forces the program to
terminate with a log terminal model.

## Main results

* `BCHM.ExistenceOfPlFlips.existenceOfLogTerminalModels`: for `n ≥ 1`, existence of pl-flips and
  special finiteness in dimension `n` imply existence of log terminal models in dimension `n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.ExistenceOfPlFlips

open MMP.Mori MMP.Flips

section Aux

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_symm_aux {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) : RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_trans_aux {π : X ⟶ U} {A B C : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π B C) :
    RDivisor.RLinearlyEquivalentOver π A C := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← sub_add_sub_cancel A B C, h1, h2]
    abel

end Aux

/-- Prime divisors of a `ℚ`-divisor whose support is contained in the support of an
`ℝ`-divisor (as closed sets) are components of the latter. -/
private theorem support_subset_of_supp_le_aux {Z : Scheme.{0}} {H : QDivisor Z} {Φ : RDivisor Z}
    (h : H.supp ≤ Φ.supp) : H.support ⊆ Φ.support := by
  intro P hP
  have hgp : P.genericPoint ∈ P.idealSheaf.support := by
    change P.genericPoint ∈ (P.support : Set Z)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have h1 : P.idealSheaf.support ≤ H.supp :=
    DivisorWithCoeffs.support_subset_supp (Finsupp.mem_support_iff.1 hP)
  obtain ⟨E', hE', hxE'⟩ := DivisorWithCoeffs.mem_supp_iff.1 (h (h1 hgp))
  have hEP : P = E' :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (MMP.Mori.PrimeDivisor.eq_genericPoint_of_mem_support E' hxE' P.coheight_genericPoint)
  subst hEP
  exact Finsupp.mem_support_iff.2 (by simpa [DivisorWithCoeffs.coeff_apply] using hE')

/-- For `n ≥ 1`, if existence of pl-flips (`BCHM.ExistenceOfPlFlips`) and special finiteness
(`BCHM.SpecialFiniteness`) hold in dimension `n`, then existence of log terminal models
(`BCHM.ExistenceOfLogTerminalModels`) holds in dimension `n`. -/
@[mmp "lem_bsl_b_to_c"]
public theorem existenceOfLogTerminalModels {n : ℕ} (hn : 1 ≤ n) (hA : ExistenceOfPlFlips n)
    (hB : SpecialFiniteness n) : ExistenceOfLogTerminalModels n := by
  intro U sU _ hU X sX _ _ _ _ _ π hπ K Δ hΔ hΔbig D hD0 hKD
  have hD0' : 0 ≤ D := DivisorWithCoeffs.isEffective_iff_nonneg.1 hD0
  obtain ⟨A, B, hAe, hAq, hAamp, hB0, hkltAB, hbigAB, hrle, hT1⟩ :=
    MMP.Flips.IsKawamataLogTerminal.exists_isRelativelyAmple_add_of_isBigOver hU hπ hΔ hΔbig
  have hA0 : 0 ≤ A := DivisorWithCoeffs.isEffective_iff_nonneg.1 hAe
  obtain ⟨Z, f, hZI, hZL, hZN, hZC, hZF, hZv, hZsm, hfproj, hfbir, KZ, Φ, DZ, H, hkltZ, hΦbig,
      hDZ0, hlinZ, hHamp, hHΦ0, hHsupp, hT2⟩ :=
    MMP.BCHM.exists_smooth_model_isRelativelyAmple_le_boundary hU hπ hA0 hAamp hAq hB0 hkltAB
      hbigAB hD0' (rLE_trans_aux hrle hKD)
  haveI := hZI
  haveI := hZL
  haveI := hZN
  haveI := hZC
  haveI := hZF
  have hπZ : (f ≫ π) ≫ sU = f ≫ sX := by rw [Category.assoc, hπ]
  obtain ⟨Y, g, hYI, hYL, hYN, hYC, hYF, hYsm, hgproj, hgbir, S, KY, ΦY, DY, HY, hS, hkltY,
      hΦYS, hDYS, hHYS, hDY0, hlinY, hHYamp, hHYΦ, hcomp, hT3⟩ :=
    MMP.Flips.IsKawamataLogTerminal.exists_model_isRelativelyNef_or_le_stableBaseLocusOver hU
      hZsm hπZ hkltZ hΦbig hDZ0 hlinZ hHamp (sub_nonneg.1 hHΦ0)
      (support_subset_of_supp_le_aux hHsupp)
  haveI := hYI
  haveI := hYL
  haveI := hYN
  haveI := hYC
  haveI := hYF
  haveI : IsDominant (f ≫ π) := hΦbig.2.1
  haveI : IsDominant g := hgbir.isDominant
  have hπY : (g ≫ f ≫ π) ≫ sU = g ≫ f ≫ sX := by rw [Category.assoc, hπZ]
  haveI hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  have hπp : IsGrothendieckProjective (g ≫ f ≫ π) := MMP.isProjective_comp hgproj hΦbig.1
  obtain ⟨A', B', hA'e, hA'amp, hdisj, hsnc, hB'0, hB'S, hklt', hfloor, hrle', hT4⟩ :=
    MMP.Flips.IsKawamataLogTerminal.exists_isRelativelyAmple_disjoint_isSNCDivisor hU hYsm hπY
      hπp hS hkltY hΦYS hHYamp hHYΦ hHYS
  obtain ⟨W, hWL, hWN, sW, πW, φ, hπW, hφ⟩ :=
    MMP.BCHM.ExistenceOfPlFlips.exists_isLogTerminalModel_of_isSNCDivisor hn hA hB hU hYsm hπY
      hπp hS (DivisorWithCoeffs.isEffective_iff_nonneg.1 hA'e) hA'amp hdisj hsnc hB'0 hB'S
      hklt' hfloor hDY0 hDYS (rLE_trans_aux hrle' hlinY) hcomp
  obtain ⟨W₂, hW₂L, hW₂N, sW₂, πW₂, φ₂, hπW₂, hφ₂⟩ := hT4 ⟨W, hWL, hWN, sW, πW, φ, hπW, hφ⟩
  obtain ⟨W₃, hW₃L, hW₃N, sW₃, πW₃, φ₃, hπW₃, hφ₃⟩ :=
    hT3 ⟨W₂, hW₂L, hW₂N, sW₂, πW₂, φ₂, hπW₂, hφ₂⟩
  haveI := hW₃L
  haveI := hW₃N
  obtain ⟨W₄, hW₄L, hW₄N, sW₄, πW₄, φ₄, hπW₄, hφ₄⟩ := hT2 W₃ sW₃ πW₃ φ₃ hπW₃ hφ₃
  exact hT1 ⟨W₄, hW₄L, hW₄N, sW₄, πW₄, φ₄, hπW₄, hφ₄⟩

end MMP.BCHM.ExistenceOfPlFlips
