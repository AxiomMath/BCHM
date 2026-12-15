module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardRelativeLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepBirationalContraction
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepPrimeDivisors
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepTargetProjective
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedDecomposition
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
# An ample decomposition across a step of the minimal model program

Let `φ : X ⤏ Y` be a step of the minimal model program for `K_X + Δ` over `U`, given by the
contraction `f : X ⟶ Z`, the morphism `πZ : Z ⟶ U` and `fY : Y ⟶ Z`, so that the structure morphism
of `Y` is `fY ≫ πZ`. Let `A` be an `ℝ`-divisor on `X` which is big over `U`, and `T j` subsets of
`X` indexed by a finite type `ι`, none of which is contained in the augmented base locus `𝐁₊(A/U)`.
Then there are an `ℝ`-Cartier divisor `H` on `Y`, ample over `U`, and an effective `ℝ`-divisor `D`
on `X` with `T j ⊄ Supp D` for every `j` and `φ_* A ∼_{ℝ,U} H + φ_* D`.

On `X` one writes `A ∼_{ℝ,U} C_X + D_X` with `C_X` ample over `U` and `T j ⊄ Supp D_X`. A Cartier
divisor `H_Y` on `Y`, ample over `U`, has a strict transform `H'` on `X` with `φ_* H' = H_Y`, which
is `ℝ`-Cartier since `X` is `ℚ`-factorial. For small `δ > 0` the divisor `C_X - δ H'` is still
ample over `U`, so it has a member `C''` of `|(C_X - δ H')/U|_ℝ` avoiding the `T j`; then
`D = C'' + D_X` and `H = δ H_Y` work, since push-forward along the birational contraction `φ`
preserves `ℝ`-linear equivalence over `U`.

## Main results

* `BCHM.IsMMPStep.exists_isRelativelyAmple_rLinearlyEquivalentOver_add_transformDivisor`:
  the decomposition `φ_* A ∼_{ℝ,U} H + φ_* D` with `H` ample over `U` and `T j ⊄ Supp D`.

## Implementation notes

The varieties are over `ℂ`, so the schemes live in `Scheme.{0}`; the instances on `X` and `Y` are
those under which `BCHM.IsMMPStep` is stated. The push-forward `φ_*` of `ℝ`-divisors is the
birational transform `Mori.RationalMap.transformDivisor`. Ampleness of `H` over `U` is
`Flips.IsRelativelyAmple`, which includes that `H` is `ℝ`-Cartier.

In [BCHM] the `T j` are irreducible and closed. Here they are arbitrary subsets of `X`. Since
`𝐁₊(A/U)` and `Supp D` are closed, a subset is not contained in either exactly when some point of
it is not, and the closure of a point is irreducible and closed, so this form follows from the
irreducible closed one.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

section Aux

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_refl' {π : X ⟶ U} (A : RDivisor X) :
    RDivisor.RLinearlyEquivalentOver π A A :=
  ⟨0, 0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, by simp⟩

private theorem rLE_symm' {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) : RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_congr' {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [e]; exact h⟩

private theorem rLE_trans' {π : X ⟶ U} {A B C : RDivisor X}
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

private theorem rLE_add' {π : X ⟶ U} {A B C E : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π C E) :
    RDivisor.RLinearlyEquivalentOver π (A + C) (B + E) := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have : A + C - (B + E) = (A - B) + (C - E) := by abel
    rw [this, h1, h2]
    abel

private theorem notMem_supp_add' {D E : RDivisor X} {ζ : X} (hD : ζ ∉ (D.supp : Set X))
    (hE : ζ ∉ (E.supp : Set X)) : ζ ∉ ((D + E).supp : Set X) := by
  intro h
  obtain ⟨P, hP, hζP⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  rw [DivisorWithCoeffs.coeff_add] at hP
  have hP' : D.coeff P ≠ 0 ∨ E.coeff P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP (by rw [hcon.1, hcon.2, add_zero])
  rcases hP' with h' | h'
  · exact hD (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, h', hζP⟩)
  · exact hE (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, h', hζP⟩)

end Aux

/-- Let `φ : X ⤏ Y` be a step of the minimal model program for `K + Δ` over `U` whose target has
structure morphism `fY ≫ πZ`, let `A` be an `ℝ`-divisor on `X` big over `U`, and let `T j` be
subsets of `X` indexed by a finite type `ι`, none contained in `𝐁₊(A/U)`. Then there are an
`ℝ`-divisor `H` on `Y`, relatively ample for `fY ≫ πZ`, and an `ℝ`-divisor `D ≥ 0` on `X` with no
`T j` contained in `Supp D` and `φ_* A ∼_{ℝ,U} H + φ_* D`. -/
@[mmp "lem_bcv_scaling_one_step_ample_decomposition"]
public theorem IsMMPStep.exists_isRelativelyAmple_rLinearlyEquivalentOver_add_transformDivisor
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    {A : RDivisor X} (hA : A.IsBigOver π) {ι : Type*} [Finite ι] {T : ι → Set X}
    (hT : ∀ j, ¬ T j ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X)) :
    ∃ H : RDivisor Y, MMP.Flips.IsRelativelyAmple (fY ≫ πZ) H ∧
      ∃ D : RDivisor X, 0 ≤ D ∧ (∀ j, ¬ T j ⊆ (D.supp : Set X)) ∧
        RDivisor.RLinearlyEquivalentOver (fY ≫ πZ) (MMP.Mori.RationalMap.transformDivisor φ A)
          (H + MMP.Mori.RationalMap.transformDivisor φ D) := by
  classical
  have hc := h.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hUn : IsNormalVariety ℂ sU := hc.isNormalVariety_base
  haveI : IsNormal U := hUn.2
  haveI hUp : MMP.Mori.IsProjectiveVariety ℂ sU := h.isProjectiveVariety_base
  haveI hUq : MMP.Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  haveI : IsIntegral U := hUn.1.toIsIntegral
  haveI : LocallyOfFiniteType sU := inferInstance
  haveI : QuasiCompact sU := inferInstance
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  have hπs : π ≫ sU = sX := hc.comp_eq_source
  haveI : IsProper π := AlgebraicGeometry.IsProjective.isProper hA.1
  obtain ⟨C, hCQ, hCamp, DX, hDX0, hAC, hDXT⟩ :=
    RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp hXn.1 hUq hπs hA hT
  obtain ⟨hYn, hYp⟩ := h.isNormalVariety_and_isProjectiveVariety
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI hπYproj : IsProjective (fY ≫ πZ) :=
    h.isGrothendieckProjective.comp hc.isGrothendieckProjective_target
  haveI : IsProper (fY ≫ πZ) := AlgebraicGeometry.IsProjective.isProper hπYproj
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, h.comp_eq]
  haveI : QuasiCompact sY := hYn.1.toQuasiCompact
  obtain ⟨HY, hHY⟩ := (MMP.Flips.relativelyAmple_basics sY sU hYn hUn (fY ≫ πZ) hπYs).1 hπYproj
  choose P hP using fun Q => (h.existsUnique_transformPrimeDivisor_eq_some Q).exists
  set HYr : RDivisor Y := Divisor.toRDivisor HY with hHYr
  let H' : RDivisor X := ∑ Q ∈ HYr.support, Finsupp.single (P Q) (HYr Q)
  have hH'tr : MMP.Mori.RationalMap.transformDivisor φ H' = HYr := by
    show MMP.Mori.RationalMap.transformDivisorₗ ℝ φ H' = HYr
    rw [map_sum]
    simp only [MMP.Mori.RationalMap.transformDivisorₗ_apply,
      MMP.Mori.RationalMap.transformDivisor_single_of_eq_some (hP _)]
    exact Finsupp.sum_single HYr
  have hH'c : MMP.Flips.IsCartierCombination H' := h.isQFactorial.isCartierCombination H'
  obtain ⟨δ₀, hδ₀, hamp⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX sU hXn hUn
    π hπs hCamp (ι := Unit) (fun _ => H') (fun _ => hH'c)
  have h1 := hamp (fun _ => -(δ₀ / 2)) (fun _ => by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  have hne : ∀ j, (T j \ (DX.supp : Set X)).Nonempty := fun j => by
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 (hDXT j)
    exact ⟨x, hx, hx'⟩
  obtain ⟨C'', ⟨hC''0, hC''l⟩, hC''T⟩ :=
    MMP.Flips.IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp hXn hUq
      hπs h1 (fun j => T j \ (DX.supp : Set X)) hne
  have hD0 : 0 ≤ C'' + DX := add_nonneg hC''0 hDX0
  have hDT : ∀ j, ¬ T j ⊆ ((C'' + DX).supp : Set X) := by
    intro j hsub
    apply hC''T j
    intro x hx
    by_contra hxC
    exact notMem_supp_add' hxC hx.2 (hsub hx.1)
  have ha : RDivisor.RLinearlyEquivalentOver π (QDivisor.toRDivisor C)
      (C'' + (δ₀ / 2) • H') := by
    have := rLE_add' (rLE_symm' hC''l) (rLE_refl' ((δ₀ / 2) • H'))
    refine rLE_congr' this ?_
    module
  have hb := rLE_trans' hAC (rLE_add' ha (rLE_refl' DX))
  have hAX : RDivisor.RLinearlyEquivalentOver π A ((δ₀ / 2) • H' + (C'' + DX)) :=
    rLE_congr' hb (by abel)
  have hlin := RDivisor.RLinearlyEquivalentOver.transformDivisor_of_isBirationalContractionOver
    sU hXn hYn hπs hπYs h.isBirationalContractionOver hAX
  refine ⟨(δ₀ / 2) • HYr, ⟨1, fun _ => δ₀ / 2, fun _ => HY, le_rfl, fun _ => by positivity,
    fun _ => hHY, by simp [hHYr]⟩, C'' + DX, hD0, hDT, ?_⟩
  have hlinφ : MMP.Mori.RationalMap.transformDivisor φ ((δ₀ / 2) • H' + (C'' + DX)) =
      (δ₀ / 2) • HYr + MMP.Mori.RationalMap.transformDivisor φ (C'' + DX) := by
    have := map_add (MMP.Mori.RationalMap.transformDivisorₗ ℝ φ) ((δ₀ / 2) • H') (C'' + DX)
    rw [map_smul] at this
    simpa [MMP.Mori.RationalMap.transformDivisorₗ_apply, hH'tr] using this
  rw [hlinφ] at hlin
  exact hlin

end MMP.BCHM
