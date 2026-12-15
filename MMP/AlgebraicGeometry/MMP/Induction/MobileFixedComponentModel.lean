module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus
public import MMP.AlgebraicGeometry.Divisor.FreePart.MobileFreePart
public import MMP.AlgebraicGeometry.MMP.Induction.StableBaseLocusExceptionalExcess
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.MobileDecomposition
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalAntiampleDivisor
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
import all MMP.AlgebraicGeometry.MMP.Induction.SmoothModelAmpleBoundary
import all MMP.AlgebraicGeometry.MMP.MinimalModel.KltBigBoundaryLogResolution
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# A model on which the effective divisor has nef or fixed components

Let `U` be a normal projective complex variety, `π_Z : Z ⟶ U` a projective morphism from a smooth
variety `Z`, `(Z, Φ)` a klt pair with `Φ` big over `U`, `D_Z ≥ 0` an `ℝ`-divisor with
`K_Z + Φ ∼_{ℝ,U} D_Z`, and `H` a `π_Z`-ample `ℚ`-divisor with `H ≤ Φ` and `Supp H ⊆ Supp Φ`.
Then there is a projective birational morphism `g : Y ⟶ Z` from a smooth variety `Y`, with a
reduced snc divisor `𝒮` on `Y`, a klt pair `(Y, Φ_Y)`, an `ℝ`-divisor `D_Y ≥ 0` with
`K_Y + Φ_Y ∼_{ℝ,U} D_Y` and a `π_Y`-ample `ℚ`-divisor `H_Y ≤ Φ_Y` (where `π_Y = π_Z ∘ g`), such
that `Φ_Y`, `D_Y` and `H_Y` are supported on `𝒮`, every component of `D_Y` is nef over `U` or
contained in the stable base locus `𝐁(D_Y/U)`, and a log terminal model of `K_Y + Φ_Y` over `U`
yields one of `K_Z + Φ`.

The model is a log resolution on which the mobile parts of `D_Z` become free: the components of
the free parts are nef over `U`, and the remaining components of `D_Y` are exceptional over `Z` or
strict transforms of fixed components of `D_Z`, hence lie in `𝐁(D_Y/U)`.

## Main results

* `Flips.IsKawamataLogTerminal.exists_model_isRelativelyNef_or_le_stableBaseLocusOver`: the
  existence of a smooth model on which every component of `D_Y` is nef over `U` or contained in
  `𝐁(D_Y/U)`, and whose log terminal models yield those of `K_Z + Φ`.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`, as in `BCHM.ExistenceOfLogTerminalModels`; `π_Z` is a
morphism over `ℂ`, `π_Z ≫ s_U = s_Z`, and `Y` has structure morphism `g ≫ s_Z`. The pair `(Z, Φ)`
being klt is `Flips.IsKawamataLogTerminal` with respect to a canonical divisor `K` of dimension
`n`; it contains that `Z` is a normal variety, and smoothness is `Mori.IsSmoothScheme`. Bigness of
`Φ` over `U` contains the projectivity of `π_Z`, which is therefore not a separate hypothesis. The
canonical divisor `K_Y` of `Y` is part of the conclusion.

A component of `D_Y` is a prime divisor `P` with `coeff_P D_Y ≠ 0`; it is nef over `U` if the
`ℝ`-divisor `Finsupp.single P 1` is nef along `π_Y`, and contained in `𝐁(D_Y/U)` if
`P.idealSheaf.support ≤ Mori.RDivisor.stableBaseLocusOver π_Y D_Y`, as in
`BCHM.RationalMap.IsNeutralModel.isLogTerminalModel`. "Supported on `𝒮`" is the inclusion of
supports of finitely supported functions on prime divisors; a reduced snc divisor is
`Flips.IsSNCDivisor`, which contains reducedness. The transfer of log terminal models is an
implication between two existentials of the shape of the conclusion of
`BCHM.ExistenceOfLogTerminalModels`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori MMP.BCHM

section Aux

section RLinearlyEquivalentOver

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rle_refl_aux (π : X ⟶ U) (A : RDivisor X) :
    RDivisor.RLinearlyEquivalentOver π A A :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

private theorem rle_symm_aux {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) : RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rle_trans_aux {π : X ⟶ U} {A B C : RDivisor X}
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

private theorem rle_add_right_aux {π : X ⟶ U} {A B : RDivisor X} (C : RDivisor X)
    (h : RDivisor.RLinearlyEquivalentOver π A B) :
    RDivisor.RLinearlyEquivalentOver π (A + C) (B + C) := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [add_sub_add_right_eq_sub]; exact h⟩

private theorem rle_add_aux {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (h' : RDivisor.RLinearlyEquivalentOver π A' B') :
    RDivisor.RLinearlyEquivalentOver π (A + A') (B + B') := by
  refine rle_trans_aux (rle_add_right_aux A' h) ?_
  rw [add_comm B A', add_comm B B']
  exact rle_add_right_aux B h'

private theorem rle_smul_aux {π : X ⟶ U} {A B : RDivisor X} (c : ℝ)
    (h : RDivisor.RLinearlyEquivalentOver π A B) :
    RDivisor.RLinearlyEquivalentOver π (c • A) (c • B) := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, hL, ?_⟩
  rw [← smul_sub, h, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [mul_smul]

private theorem rle_sum_aux {ι : Type*} {π : X ⟶ U} (s : Finset ι) (f g : ι → RDivisor X)
    (h : ∀ i ∈ s, RDivisor.RLinearlyEquivalentOver π (f i) (g i)) :
    RDivisor.RLinearlyEquivalentOver π (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rle_refl_aux π 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact rle_add_aux (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end RLinearlyEquivalentOver

/-- A finite set of prime divisors is the set of components of a reduced divisor. -/
private theorem exists_reduced_divisor_of_finset {X : Scheme.{0}}
    (T : Finset (MMP.Mori.PrimeDivisor X)) :
    ∃ Γ : Divisor X, (∀ P, Γ.coeff P = 0 ∨ Γ.coeff P = 1) ∧ ∀ P, Γ.coeff P = 1 ↔ P ∈ T := by
  classical
  have hc : ∀ P, (∑ E ∈ T, Finsupp.single E (1 : ℤ) : Divisor X).coeff P =
      if P ∈ T then 1 else 0 := by
    intro P
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  refine ⟨∑ E ∈ T, Finsupp.single E (1 : ℤ), fun P => ?_, fun P => ?_⟩
  · rw [hc]; split_ifs <;> simp
  · rw [hc]; split_ifs with h <;> simp [h]

/-- A reduced divisor with components among those of an snc divisor is snc. -/
private theorem isSNCDivisor_of_support_subset_aux {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    {D D' : Divisor Y} (hD : IsSNCDivisor sY D)
    (hD' : ∀ P, D'.coeff P = 0 ∨ D'.coeff P = 1) (h : D'.support ⊆ D.support) :
    IsSNCDivisor sY D' := by
  refine ⟨hD', fun E hE => hD.2.1 E (h hE), fun p hp => ?_⟩
  obtain ⟨n, z, j, hz, hj, hloc⟩ := hD.2.2 p hp
  refine ⟨n, z, fun E => j ⟨E.1, h E.2.1, E.2.2⟩, hz, fun a b hab => ?_, fun E => ?_⟩
  · exact Subtype.ext (Subtype.mk.inj (hj hab))
  · exact hloc ⟨E.1, h E.2.1, E.2.2⟩

private theorem sub_mul_nonneg_aux (a b s : ℝ) (hb : 0 ≤ b) (hab : a ≤ b) (hs0 : 0 < s)
    (hs1 : s ≤ 1) : 0 ≤ b - s * a := by
  rcases le_total a 0 with hx | hx
  · nlinarith
  · nlinarith

/-- A nonnegative divisor is a nonnegative `ℝ`-divisor. -/
private theorem toRDivisor_nonneg_aux {Y : Scheme.{0}} {N : Divisor Y} (h : 0 ≤ N) :
    0 ≤ Divisor.toRDivisor N := fun P => by
  have h0 : 0 ≤ N P := h P
  show 0 ≤ (Divisor.toRDivisor N) P
  rw [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
  exact_mod_cast h0

/-- Exceptionality of a prime divisor for the rational map of a morphism is the notion of
exceptionality over `X`. -/
private theorem isExceptionalPrimeDivisor_iff_isExceptional_aux {k : Type} [Field k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) (E : Mori.PrimeDivisor Y) :
    IsExceptionalPrimeDivisor sX f E ↔
      RationalMap.IsExceptional (X := Y) f.toRationalMap E := by
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hY
    hf E]
  exact (DivisorOver.isExceptional_iff_two_le_coheight hX
    (⟨Y, f, hY, hf, E⟩ : DivisorOver k sX)).symm

end Aux

/-- **A model on which the effective divisor has nef or fixed components.** Let `U` be a normal
projective complex variety, `π_Z : Z ⟶ U` a morphism over `ℂ` from a smooth variety `Z`, `K` a
canonical divisor of `Z` of dimension `n`, `(Z, Φ)` a klt pair with `Φ` big over `U`, `D_Z ≥ 0`
with `K + Φ ∼_{ℝ,U} D_Z`, and `H` a `π_Z`-ample `ℚ`-divisor with `H ≤ Φ` and
`Supp H ⊆ Supp Φ`. Then there are a projective birational morphism `g : Y ⟶ Z` from a smooth
variety `Y`, a reduced snc divisor `𝒮`, a canonical divisor `K_Y`, `ℝ`-divisors `Φ_Y` and
`D_Y ≥ 0` and a `ℚ`-divisor `H_Y` on `Y` such that, for `π_Y = g ≫ π_Z`: `(Y, Φ_Y)` is klt;
`Φ_Y`, `D_Y` and `H_Y` are supported on `𝒮`; `K_Y + Φ_Y ∼_{ℝ,U} D_Y`; `H_Y` is `π_Y`-ample with
`H_Y ≤ Φ_Y`; every component of `D_Y` is nef over `U` or contained in `𝐁(D_Y/U)`; and if
`K_Y + Φ_Y` has a log terminal model over `U`, then so does `K + Φ`. -/
@[mmp "lem_bsl_b_to_c_mobile_model"]
public theorem IsKawamataLogTerminal.exists_model_isRelativelyNef_or_le_stableBaseLocusOver
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {Z : Scheme.{0}} {sZ : Z ⟶ Spec (.of ℂ)} [IsIntegral Z] [IsLocallyNoetherian Z]
    [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ] (hZs : IsSmoothScheme sZ)
    {πZ : Z ⟶ U} (hπZ : πZ ≫ sU = sZ)
    {n : ℕ} {K : Divisor Z} {Φ : RDivisor Z} (hklt : IsKawamataLogTerminal sZ n K Φ)
    (hΦbig : Φ.IsBigOver πZ)
    {DZ : RDivisor Z} (hDZ : 0 ≤ DZ)
    (hlin : (Divisor.toRDivisor K + Φ).RLinearlyEquivalentOver πZ DZ)
    {H : QDivisor Z} (hH : IsRelativelyAmple πZ (QDivisor.toRDivisor H))
    (hHΦ : QDivisor.toRDivisor H ≤ Φ) (hHsupp : H.support ⊆ Φ.support) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Z) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y)
      (_ : IsNormal Y) (_ : CompactSpace Y) (_ : LocallyOfFiniteType (g ≫ sZ)),
      IsSmoothScheme (g ≫ sZ) ∧ IsGrothendieckProjective g ∧ IsBirationalMorphism g ∧
      ∃ (S : Divisor Y) (KY : Divisor Y) (ΦY DY : RDivisor Y) (HY : QDivisor Y),
        IsSNCDivisor (g ≫ sZ) S ∧
        IsKawamataLogTerminal (g ≫ sZ) n KY ΦY ∧
        ΦY.support ⊆ S.support ∧ DY.support ⊆ S.support ∧ HY.support ⊆ S.support ∧
        0 ≤ DY ∧
        (Divisor.toRDivisor KY + ΦY).RLinearlyEquivalentOver (g ≫ πZ) DY ∧
        IsRelativelyAmple (g ≫ πZ) (QDivisor.toRDivisor HY) ∧
        QDivisor.toRDivisor HY ≤ ΦY ∧
        (∀ P : Mori.PrimeDivisor Y, DY.coeff P ≠ 0 →
          IsRelativelyNef ℂ (g ≫ sZ) (g ≫ πZ) (Finsupp.single P 1) ∨
            P.idealSheaf.support ≤ RDivisor.stableBaseLocusOver (g ≫ πZ) DY) ∧
        ((∃ (W : Scheme.{0}) (_ : IsLocallyNoetherian W) (_ : IsNormal W)
            (sW : W ⟶ Spec (.of ℂ)) (πW : W ⟶ U) (φ : Y.RationalMap W),
            πW ≫ sU = sW ∧ RationalMap.IsLogTerminalModel (g ≫ sZ) sW (g ≫ πZ) πW n KY ΦY φ) →
          ∃ (W : Scheme.{0}) (_ : IsLocallyNoetherian W) (_ : IsNormal W)
            (sW : W ⟶ Spec (.of ℂ)) (πW : W ⟶ U) (φ : Z.RationalMap W),
            πW ≫ sU = sW ∧ RationalMap.IsLogTerminalModel sZ sW πZ πW n K Φ φ) := by
  classical
  have hZn : IsNormalVariety ℂ sZ := hklt.1.isNormalVariety
  haveI hZv : Mori.IsVariety ℂ sZ := hZn.1
  have hn : topologicalKrullDim Z = n := hklt.2.1.topologicalKrullDim_eq
  haveI hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  have hUn : IsNormalVariety ℂ sU := ⟨hUv, inferInstance⟩
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  have hπproj : IsGrothendieckProjective πZ := hΦbig.1
  have hZproj : Mori.IsProjectiveVariety ℂ sZ :=
    Mori.IsProjectiveVariety.of_isProjective hU hπproj hπZ
  have hZq : Mori.IsQuasiProjectiveVariety ℂ sZ := by
    haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sZ := hZproj
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sZ
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU := by
    haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sU := hU
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hΦ0 : 0 ≤ Φ := Finsupp.le_def.2 fun P => (hklt.1.isBoundary P).1
  have hcartZ : ∀ D' : Divisor Z, D'.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hZs
  have hCCZ : ∀ D' : RDivisor Z, IsCartierCombination D' :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcartZ
  obtain ⟨r, M, c, F, hM, hc, hF0, hFbase, hmem⟩ :=
    RDivisor.exists_mobile_add_fixed_mem_realLinearSystemOver πZ hDZ
  obtain ⟨Γ, hΓ01, hΓiff⟩ := exists_reduced_divisor_of_finset
    (Φ.support ∪ F.support ∪ Finset.univ.biUnion fun k => (M k).support)
  have hΓΦ : ∀ P : Mori.PrimeDivisor Z, Φ P ≠ 0 → Γ.coeff P = 1 := fun P hP =>
    (hΓiff P).2 (Finset.mem_union.2 (Or.inl (Finset.mem_union.2
      (Or.inl (Finsupp.mem_support_iff.2 hP)))))
  have hΓF : ∀ P : Mori.PrimeDivisor Z, F P ≠ 0 → Γ.coeff P = 1 := fun P hP =>
    (hΓiff P).2 (Finset.mem_union.2 (Or.inl (Finset.mem_union.2
      (Or.inr (Finsupp.mem_support_iff.2 hP)))))
  obtain ⟨Y, g, hlog0, hgproj, hLN, hCY, hNY, hQC, hbir, Fk, N, Gk, hFk, hN01, hGk, hNL, hNnef,
      S, hS01, hSiff, hSsnc⟩ :=
    MMP.BCHM.Divisor.IsMobileOver.exists_isLogResolution_rLinearlyEquivalentOver_sub (k := ℂ)
      hZv hZs hU hπproj hπZ (fun k => (hM k).1) (fun k => (hM k).2) hΓ01
  haveI := hLN
  haveI := hCY
  haveI := hNY
  haveI := hQC
  obtain ⟨-, hYvar, hYsm, hgP, -⟩ := id hlog0
  haveI := hgP
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (g ≫ sZ) := hYvar.toLocallyOfFiniteType
  haveI : IsDominant g := hbir.isDominant
  have hYn : IsNormalVariety ℂ (g ≫ sZ) := ⟨hYvar, hNY⟩
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := hZn.isSeparated.1
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := hYn.isSeparated.1
  have hYproj : IsGrothendieckProjective (g ≫ πZ) := MMP.isProjective_comp hgproj hπproj
  haveI : IsProper (g ≫ πZ) := hYproj.isProper
  have hcartY : ∀ D' : Divisor Y, D'.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hYsm
  have hCCY : ∀ D' : RDivisor Y, IsCartierCombination D' :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcartY
  have hQF : MMP.Fourfold.IsQFactorial sZ := ⟨hZn, fun G => ⟨1, one_pos, hcartZ _⟩⟩
  have hAmpleZ : HasAmpleInvertibleSheaf Z :=
    (hasAmpleInvertibleSheaf_iff Z).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sZ
        ((isQuasiProjectiveVariety_iff ℂ sZ).1 hZq).2)
  have hgm : IsProjectiveMorphism g :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf g hAmpleZ).1 hgproj
  obtain ⟨Fg, e, he, hFg0, hFgex, D, hDc, hDQ, hDamp⟩ :=
    MMP.Mori.exists_isRelativelyAmple_neg_smul_of_isExceptional sZ (g ≫ sZ) hQF hYn g rfl hgm hbir
  haveI : QuasiCompact g := by haveI := hgproj.isProper; infer_instance
  have hDamp' : IsRelativelyAmpleCartier g (-D) :=
    MMP.Flips.isRelativelyAmpleCartier_of_isRelativelyAmple hDc.neg hDamp
  have hDcoeff : ∀ Q : Mori.PrimeDivisor Y, (D.coeff Q : ℚ) = e * Fg.coeff Q := fun Q => by
    simpa using congrArg (fun G : QDivisor Y => G.coeff Q) hDQ
  have hD0 : 0 ≤ D := fun Q => by
    have h2 : (0 : ℚ) ≤ Fg.coeff Q := by simpa [DivisorWithCoeffs.coeff_apply] using hFg0 Q
    have h3 : (0 : ℚ) ≤ D.coeff Q := by rw [hDcoeff]; positivity
    simpa [DivisorWithCoeffs.coeff_apply] using (by exact_mod_cast h3 : (0 : ℤ) ≤ D.coeff Q)
  have hDexc : ∀ Q : Mori.PrimeDivisor Y, D.coeff Q ≠ 0 → IsExceptionalPrimeDivisor sZ g Q := by
    intro Q hQ
    refine (isExceptionalPrimeDivisor_iff_isExceptional_aux hZn hYn hbir Q).2 (hFgex Q ?_)
    intro h0
    have h1 := hDcoeff Q
    have h0' : Fg.coeff Q = 0 := h0
    rw [h0', mul_zero] at h1
    exact hQ (by exact_mod_cast h1)
  set FR : RDivisor Y := Divisor.toRDivisor D with hFRdef
  have hFR0 : 0 ≤ FR := toRDivisor_nonneg_aux hD0
  have hFRcoeff : ∀ P : Mori.PrimeDivisor Y, FR.coeff P ≠ 0 ↔ D.coeff P ≠ 0 := by
    intro P
    rw [hFRdef, Divisor.coeff_toRDivisor]
    exact_mod_cast Iff.rfl
  have hFRamp : IsRelativelyAntiAmple g FR := by
    refine ⟨1, fun _ => 1, fun _ => -D, le_rfl, fun _ => one_pos, fun _ => hDamp', ?_⟩
    simp [hFRdef]
  have hFRexc : ∀ P : Mori.PrimeDivisor Y, FR.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor sZ g P := by
    intro P
    refine ⟨fun h => hDexc P ((hFRcoeff P).1 h), fun h => ?_⟩
    exact IsRelativelyAntiAmple.coeff_ne_zero_of_isExceptionalPrimeDivisor hZv hFR0 hFRamp h
  have hFsupp : (FR.supp : Set Y) = Flips.exceptionalSet g :=
    supp_eq_flipsExceptionalSet hZn hYn hbir hDc hD0 hDamp' fun P =>
      (hFRcoeff P).symm.trans (hFRexc P)
  have hSmem : ∀ Q : Mori.PrimeDivisor Y, S.coeff Q = 1 → Q ∈ S.support := fun Q h => by
    rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, h]
    exact one_ne_zero
  have hSexc : ∀ Q : Mori.PrimeDivisor Y, IsExceptionalPrimeDivisor sZ g Q → Q ∈ S.support :=
    fun Q h => hSmem Q ((hSiff Q).2 (Or.inr (Or.inl h)))
  have hSstr : ∀ (Q : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor Z),
      g Q.genericPoint = P.genericPoint → Γ.coeff P = 1 → Q ∈ S.support := by
    intro Q P hPQ hΓP
    refine hSmem Q ((hSiff Q).2 (Or.inl ?_))
    have h := coeff_birationalInverseTransform_of_map_eq hZn hYn hbir hPQ (Divisor.toRDivisor Γ)
    rw [DivisorWithCoeffs.coeff_apply, h, ← DivisorWithCoeffs.coeff_apply,
      Divisor.coeff_toRDivisor, hΓP]
    norm_num
  have hSN : ∀ (Q : Mori.PrimeDivisor Y) (i : Fin r), (N i).coeff Q ≠ 0 → Q ∈ S.support :=
    fun Q i h => hSmem Q ((hSiff Q).2 (Or.inr (Or.inr ⟨i, Or.inr h⟩)))
  have hlogΦ : MMP.Flips.IsLogResolution sZ Φ g := by
    have hp : ∀ Q : Mori.PrimeDivisor Y,
        ((birationalInverseTransform g hbir Φ).coeff Q ≠ 0 ∨ IsExceptionalPrimeDivisor sZ g Q) →
          Q ∈ S.support := by
      rintro Q (h | h)
      · by_cases hQ : IsExceptionalPrimeDivisor sZ g Q
        · exact hSexc Q hQ
        · obtain ⟨P, hP⟩ := exists_map_eq_of_not_isExceptional hZn hYn hbir hQ
          have h1 := coeff_birationalInverseTransform_of_map_eq hZn hYn hbir hP Φ
          rw [DivisorWithCoeffs.coeff_apply, h1] at h
          exact hSstr Q P hP (hΓΦ P h)
      · exact hSexc Q h
    obtain ⟨G', hG'01, hG'iff⟩ := exists_reduced_divisor_of_finset
      (S.support.filter fun Q => ((birationalInverseTransform g hbir Φ).coeff Q ≠ 0 ∨
        IsExceptionalPrimeDivisor sZ g Q))
    refine ⟨hklt.1, hYvar, hYsm, hgP, hbir, G', hG'01, fun Q => ?_, ?_⟩
    · rw [hG'iff Q, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hp Q h, h⟩⟩
    · refine isSNCDivisor_of_support_subset_aux hSsnc hG'01 ?_
      intro Q hQ
      have h1 : G'.coeff Q = 1 := by
        rcases hG'01 Q with h | h
        · exact absurd (by rw [← DivisorWithCoeffs.coeff_apply]; exact h)
            (Finsupp.mem_support_iff.1 hQ)
        · exact h
      exact (Finset.mem_filter.1 ((hG'iff Q).1 h1)).1
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hZn hklt.2.1
  obtain ⟨σ, hσ0, hσω⟩ := exists_toPluriForms_eq_aux hω0
  have hσω0 : σ.toPluriForms sZ ≠ 0 := hσω ▸ hω0
  have hσK : formDivisor sZ σ = K := by
    refine Finsupp.ext fun P => ?_
    have : (formDivisor sZ σ) P = P.ordForm (σ.toPluriForms sZ) := rfl
    rw [this, hσω]; exact hω P
  subst hσK
  have hK' : (divisorOfForm (σ.toPluriForms sZ)).IsCanonicalDivisor sZ n := hklt.2.1
  obtain ⟨hKZc, hpush⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hZn hσω0 hK' g hYn hbir
  have hCC : IsCartierCombination (Divisor.toRDivisor (formDivisor sZ σ) + Φ) := hklt.2.2.1
  obtain ⟨ΔY, hΔY⟩ := exists_isCrepantBoundaryWith_aux (sX := sZ) g hn hσ0 hCC
  obtain ⟨pK, hpK⟩ := (existsUnique_isRCartierPullback g hCC).exists
  have hdec := hΔY.add_posPart_eq_add_negPart hpK
  set KZ : Divisor Y := divisorOfForm (pullbackRationalPluriForms sZ g (σ.toPluriForms sZ))
    with hKZdef
  have hΦ₀E : ∀ G : Mori.PrimeDivisor Y, (ΔY⁺).coeff G = 0 ∨ (ΔY⁻).coeff G = 0 := by
    intro G
    have h1 : (ΔY⁺) G = max (ΔY G) 0 := by simp [posPart_def, Finsupp.sup_apply]
    have h2 : (ΔY⁻) G = max (-ΔY G) 0 := by simp [negPart_def, Finsupp.sup_apply]
    simp only [DivisorWithCoeffs.coeff_apply, h1, h2]
    rcases le_total (ΔY G) 0 with h | h
    · left; exact max_eq_right h
    · right; exact max_eq_right (by linarith)
  have hEex : ∀ G : Mori.PrimeDivisor Y, (ΔY⁻).coeff G ≠ 0 → IsExceptionalPrimeDivisor sZ g G :=
    fun G hG => IsCrepantBoundaryWith.isExceptionalPrimeDivisor_of_coeff_negPart_ne_zero hZn hYn
      hbir hΔY hΦ0 hG
  have hΦ₀push : RationalMap.transformDivisor (X := Y) g.toRationalMap ΔY⁺ = Φ :=
    IsCrepantBoundaryWith.transformDivisor_posPart hZn hYn hbir hΔY hΦ0
  obtain ⟨η, hη0, hηkb⟩ :=
    MMP.BCHM.IsLogResolution.exists_forall_isKawamataLogTerminal_isBigOver_add_smul
      hZq hUq hπZ hklt hΦ0 hΦbig hlogΦ hgproj hKZc (Φ₀ := ΔY⁺) (E := ΔY⁻) (G := pK)
      (posPart_nonneg ΔY) (negPart_nonneg ΔY) hΦ₀E hpK hdec hΦ₀push hEex hFR0 hFsupp
  obtain ⟨hkltΦY, -⟩ := hηkb η hη0 le_rfl
  have hnon : ∀ Q : Mori.PrimeDivisor Y, ¬ IsExceptionalPrimeDivisor sZ g Q →
      ∃ P : Mori.PrimeDivisor Z, g Q.genericPoint = P.genericPoint ∧ ΔY Q = Φ P ∧
        ∀ (D' : RDivisor Z) (G' : RDivisor Y), IsRCartierPullback g D' G' → G' Q = D' P := by
    intro Q hQ
    obtain ⟨P, hPeq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hZn hn g hYn hbir hQ
    have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hZn g hYn.1 hbir hPeq
    refine ⟨P, hPeq, ?_, fun D' G' hG' =>
      IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hZn hYn hbir hG' hinv⟩
    exact IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hZn hYn hbir hΔY
      hinv
  obtain ⟨pF, hpF⟩ := (existsUnique_isRCartierPullback g (hCCZ F)).exists
  have hpD'' : IsRCartierPullback g (∑ k, c k • Divisor.toRDivisor (M k) + F)
      (∑ k, c k • Gk k + pF) :=
    MMP.Fourfold.isRCartierPullback_add
      (MMP.Fourfold.isRCartierPullback_sum _ _ _ fun k _ =>
        MMP.Fourfold.isRCartierPullback_smul _ (hGk k)) hpF
  have hlinD'' : RDivisor.RLinearlyEquivalentOver πZ (Divisor.toRDivisor (formDivisor sZ σ) + Φ)
      (∑ k, c k • Divisor.toRDivisor (M k) + F) := rle_trans_aux hlin (rle_symm_aux hmem.2)
  have hlinpK : RDivisor.RLinearlyEquivalentOver (g ≫ πZ) pK (∑ k, c k • Gk k + pF) :=
    RDivisor.RLinearlyEquivalentOver.pullback hlinD'' hpK hpD''
  set E : RDivisor Y := ΔY⁻ + η • FR with hEdef
  set ΦY : RDivisor Y := ΔY⁺ + η • FR with hΦYdef
  set DY : RDivisor Y := ∑ k, c k • Divisor.toRDivisor (N k) +
    (∑ k, c k • Divisor.toRDivisor (Fk k) + pF + E) with hDYdef
  have hE0 : 0 ≤ E := add_nonneg (negPart_nonneg ΔY) (smul_nonneg hη0.le hFR0)
  have hKYeq : Divisor.toRDivisor KZ + ΦY = pK + E := by
    rw [hΦYdef, hEdef, ← add_assoc, hdec]; abel
  have hNG : ∀ k, RDivisor.RLinearlyEquivalentOver (g ≫ πZ) (Gk k)
      (Divisor.toRDivisor (N k) + Divisor.toRDivisor (Fk k)) := by
    intro k
    have h1 := rle_add_right_aux (Divisor.toRDivisor (Fk k)) (hNL k)
    rw [sub_add_cancel] at h1
    exact rle_symm_aux h1
  have hsumG : RDivisor.RLinearlyEquivalentOver (g ≫ πZ) (∑ k, c k • Gk k)
      (∑ k, c k • Divisor.toRDivisor (N k) + ∑ k, c k • Divisor.toRDivisor (Fk k)) := by
    have h1 := rle_sum_aux (π := g ≫ πZ) Finset.univ (fun k => c k • Gk k)
      (fun k => c k • (Divisor.toRDivisor (N k) + Divisor.toRDivisor (Fk k)))
      (fun k _ => rle_smul_aux (c k) (hNG k))
    simpa only [smul_add, Finset.sum_add_distrib] using h1
  have hlinY : RDivisor.RLinearlyEquivalentOver (g ≫ πZ) (Divisor.toRDivisor KZ + ΦY) DY := by
    have h3 := rle_add_right_aux E (rle_trans_aux hlinpK (rle_add_right_aux pF hsumG))
    rw [← hKYeq] at h3
    convert h3 using 1
    rw [hDYdef]; abel
  have hDYQ : ∀ Q : Mori.PrimeDivisor Y, DY Q =
      ∑ k, c k * (Divisor.toRDivisor (N k)) Q +
        (∑ k, c k * (Divisor.toRDivisor (Fk k)) Q + pF Q + (ΔY⁻ Q + η * FR Q)) := by
    intro Q
    rw [hDYdef, hEdef]
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hN0 : ∀ k, 0 ≤ N k := fun k Q => by
    have := hN01 k Q
    change 0 ≤ (N k).coeff Q
    omega
  have hFc : MMP.Fourfold.RDivisor.IsRCartier F := by
    have h := hpF
    obtain ⟨m₁, r₁, L₁, L₁', hL₁, hD₁, hpb₁, hG₁⟩ := h
    exact ⟨m₁, r₁, L₁, hL₁, fun Γ => by rw [hD₁, MMP.Flips.coeff_sum_smul_toRDivisor]⟩
  have hpF0 : 0 ≤ pF := (MMP.Fourfold.isEffective_of_isRCartierPullback g hFc hF0).2 _ hpF
  have hDY0 : 0 ≤ DY := by
    have h1 : 0 ≤ ∑ k, c k • Divisor.toRDivisor (N k) :=
      Finset.sum_nonneg fun k _ => smul_nonneg (hc k).le (toRDivisor_nonneg_aux (hN0 k))
    have h2 : 0 ≤ ∑ k, c k • Divisor.toRDivisor (Fk k) :=
      Finset.sum_nonneg fun k _ => smul_nonneg (hc k).le (toRDivisor_nonneg_aux (hFk k).2.1)
    exact add_nonneg h1 (add_nonneg (add_nonneg h2 hpF0) hE0)
  have hDYcls : ∀ Q : Mori.PrimeDivisor Y, DY Q ≠ 0 →
      (∃ k, (N k).coeff Q ≠ 0) ∨ IsExceptionalPrimeDivisor sZ g Q ∨
        ∃ P : Mori.PrimeDivisor Z, g Q.genericPoint = P.genericPoint ∧ F P ≠ 0 := by
    intro Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨hNQ, hNE, hFP⟩ := hcon
    apply hQ
    rw [hDYQ]
    have h1 : ∀ k, (Divisor.toRDivisor (N k)) Q = 0 := fun k => by
      rw [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hNQ k]; simp
    have h2 : ∀ k, (Divisor.toRDivisor (Fk k)) Q = 0 := fun k => by
      have : (Fk k).coeff Q = 0 := by
        by_contra h
        exact hNE ((hFk k).2.2 Q h)
      rw [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, this]; simp
    have h3 : ΔY⁻ Q = 0 := by
      by_contra h
      exact hNE (hEex Q h)
    have h4 : FR Q = 0 := by
      by_contra h
      exact hNE ((hFRexc Q).1 h)
    have h5 : pF Q = 0 := by
      obtain ⟨P, hP, -, hpb⟩ := hnon Q hNE
      rw [hpb F pF hpF]
      exact hFP P hP
    simp [h1, h2, h3, h4, h5]
  have hEexc : ∀ Q ∈ E.support, IsExceptionalPrimeDivisor sZ g Q := by
    intro Q hQ
    by_contra hQe
    have h4 : FR Q = 0 := by
      by_contra h
      exact hQe ((hFRexc Q).1 h)
    have h3 : ΔY⁻ Q = 0 := by
      by_contra h
      exact hQe (hEex Q h)
    exact (Finsupp.mem_support_iff.1 hQ) (by rw [hEdef]; simp [h3, h4])
  have hexcE : ∀ Q : Mori.PrimeDivisor Y, IsExceptionalPrimeDivisor sZ g Q → Q ∈ E.support := by
    intro Q hQ
    have h4 : 0 < FR Q := lt_of_le_of_ne (hFR0 Q) (Ne.symm ((hFRexc Q).2 hQ))
    have h3 : 0 ≤ ΔY⁻ Q := negPart_nonneg ΔY Q
    refine Finsupp.mem_support_iff.2 ?_
    rw [hEdef]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have := mul_pos hη0 h4
    intro h
    linarith
  have hbl := RDivisor.le_stableBaseLocusOver_of_isRCartierPullback_add_exceptional hZn hYn hbir
    πZ (KZ := formDivisor sZ σ) (ΘZ := Φ) (KY := KZ) (ΘY := ΦY) (G := pK) (E := E) hpK hKYeq hE0
    hEexc hexcE hlin hlinY
  have hposΔ : ∀ Q : Mori.PrimeDivisor Y, (ΔY⁺) Q = max (ΔY Q) 0 := fun Q => by
    simp [posPart_def, Finsupp.sup_apply]
  have hFR0Q : ∀ Q : Mori.PrimeDivisor Y, ¬ IsExceptionalPrimeDivisor sZ g Q → FR Q = 0 :=
    fun Q hQ => by
      by_contra h
      exact hQ ((hFRexc Q).1 h)
  have hΦYsupp : ΦY.support ⊆ S.support := by
    intro Q hQ
    by_cases hQe : IsExceptionalPrimeDivisor sZ g Q
    · exact hSexc Q hQe
    · have h4 := hFR0Q Q hQe
      obtain ⟨P, hP, hΔP, -⟩ := hnon Q hQe
      have hQ' := Finsupp.mem_support_iff.1 hQ
      have h5 : ΦY Q = Φ P := by
        rw [hΦYdef]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h4, mul_zero, add_zero]
        rw [hposΔ, hΔP]
        exact max_eq_left (hΦ0 P)
      rw [h5] at hQ'
      exact hSstr Q P hP (hΓΦ P hQ')
  have hDYsupp : DY.support ⊆ S.support := by
    intro Q hQ
    rcases hDYcls Q (Finsupp.mem_support_iff.1 hQ) with ⟨k, hk⟩ | hE | ⟨P, hP, hFP⟩
    · exact hSN Q k hk
    · exact hSexc Q hE
    · exact hSstr Q P hP (hΓF P hFP)
  have hcomp : ∀ Q : Mori.PrimeDivisor Y, DY.coeff Q ≠ 0 →
      IsRelativelyNef ℂ (g ≫ sZ) (g ≫ πZ) (Finsupp.single Q 1) ∨
        Q.idealSheaf.support ≤ RDivisor.stableBaseLocusOver (g ≫ πZ) DY := by
    intro Q hQ
    rcases hDYcls Q hQ with ⟨k, hk⟩ | hE | ⟨P, hP, hFP⟩
    · exact Or.inl (hNnef k Q hk)
    · exact Or.inr (hbl.1 Q hE)
    · exact Or.inr (hbl.2 P Q (hFbase P (Finsupp.mem_support_iff.2 hFP))
        ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff g Q P).2 hP))
  obtain ⟨m, hm, L, hLeq, hLc⟩ := (MMP.Fourfold.isQCartier_of_isSmoothScheme hZs H).exists_pos
  have hgen : ∀ Zc : irreducibleComponents Y, g (componentGenericPoint Y Zc) ∉ L.supp :=
    map_componentGenericPoint_notMem_supp_of_isDominant g L
  obtain ⟨L', hL'⟩ := hLc.exists_isPullback (f := g) hgen
  have hg : IsRCartierPullback g (QDivisor.toRDivisor H)
      ((1 / (m : ℝ)) • Divisor.toRDivisor L') :=
    isRCartierPullback_of_zsmul_eq g hm hLc hLeq.symm ⟨hgen, hL'⟩
  set gH : RDivisor Y := (1 / (m : ℝ)) • Divisor.toRDivisor L' with hgHdef
  obtain ⟨ε₀, hε₀, hamp₀⟩ := IsRCartierPullback.exists_isRelativelyAmple_sub_smul
    sU sZ (g ≫ sZ) hπZ rfl hπproj hgproj hH hg (F := Divisor.toQDivisor D) (e := 1) le_rfl
    (D := D) (one_nsmul _).symm hDamp'
  rw [QDivisor.toRDivisor_toQDivisor] at hamp₀
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ (g ≫ sZ) sU hYn hUn
    (g ≫ πZ) (by rw [Category.assoc, hπZ]) hamp₀ (fun _ : Unit => FR) (fun _ => hCCY FR)
  obtain ⟨t, htlo, hthi⟩ := exists_rat_btwn (show ε₀ - δ < ε₀ by linarith)
  have hamp1 : IsRelativelyAmple (g ≫ πZ) (gH - (t : ℝ) • FR) := by
    have h := hδ (fun _ => ε₀ - (t : ℝ)) (fun _ => by rw [abs_lt]; constructor <;> linarith)
    have e : gH - (t : ℝ) • FR = (gH - ε₀ • FR) + ∑ i : Unit, (ε₀ - (t : ℝ)) • FR := by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      module
    rw [e]
    exact h
  obtain ⟨s₀, hs₀0, hs₀1, hs₀⟩ :=
    exists_pos_le_one_forall_mul_le (gH - (t : ℝ) • FR) FR hη0 (fun a => hFR0 a)
  obtain ⟨s, hs0, hs1⟩ := exists_rat_btwn hs₀0
  have hs0' : (0 : ℝ) < s := hs0
  have hs1' : (s : ℝ) ≤ 1 := (hs1.trans_le hs₀1).le
  let gQ : QDivisor Y := ((m : ℚ)⁻¹) • Divisor.toQDivisor L'
  let HY : QDivisor Y := (s : ℚ) • (gQ - (t : ℚ) • Divisor.toQDivisor D)
  have hFR : ∀ Q, FR Q = ((D Q : ℤ) : ℝ) := fun Q => rfl
  have hHR : QDivisor.toRDivisor HY = (s : ℝ) • (gH - (t : ℝ) • FR) := by
    refine Finsupp.ext fun Q => ?_
    have h1 := coeff_inv_smul_toQDivisor_aux m L' Q
    have h2 : (Divisor.toRDivisor L') Q = ((L' Q : ℤ) : ℝ) := rfl
    have h4 : (Divisor.toQDivisor D).coeff Q = (D.coeff Q : ℚ) := Divisor.coeff_toQDivisor D Q
    change (((HY Q : ℚ)) : ℝ) = _
    have h5 : HY Q = (s : ℚ) * (((m : ℚ)⁻¹ * (L' Q : ℚ)) - (t : ℚ) * (D Q : ℚ)) := by
      change (s : ℚ) * ((gQ Q) - (t : ℚ) * ((Divisor.toQDivisor D) Q)) = _
      have h6 : gQ Q = (m : ℚ)⁻¹ * (L' Q : ℚ) := h1
      rw [h6]
      have h7 : (Divisor.toQDivisor D) Q = (D Q : ℚ) := h4
      rw [h7]
    rw [h5]
    simp only [hgHdef, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, h2, hFR]
    push_cast
    ring
  have hHamp : IsRelativelyAmple (g ≫ πZ) (QDivisor.toRDivisor HY) := by
    rw [hHR]
    exact isRelativelyAmple_smul_aux hamp1 hs0'
  have hΦH : 0 ≤ ΦY - QDivisor.toRDivisor HY := by
    rw [hHR]
    intro Q
    show 0 ≤ (ΦY - (s : ℝ) • (gH - (t : ℝ) • FR)) Q
    rw [hΦYdef]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hΓQ : 0 ≤ (ΔY⁺) Q := posPart_nonneg ΔY Q
    by_cases hQ : IsExceptionalPrimeDivisor sZ g Q
    · have hFQ : 0 < FR Q := lt_of_le_of_ne (hFR0 Q) (Ne.symm ((hFRexc Q).2 hQ))
      have h1 := hs₀ Q hFQ
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      have hηF : 0 ≤ η * FR Q := mul_nonneg hη0.le hFQ.le
      rcases le_total 0 (gH Q - (t : ℝ) * FR Q) with hx | hx
      · have := mul_le_mul_of_nonneg_right hs1.le hx
        nlinarith
      · have := mul_nonpos_of_nonneg_of_nonpos hs0'.le hx
        nlinarith
    · have hF0Q := hFR0Q Q hQ
      obtain ⟨P, hPeq, hΦP, hpb⟩ := hnon Q hQ
      have hgP : gH Q = (QDivisor.toRDivisor H) P := hpb _ _ hg
      have h3 : (ΔY⁺) Q = Φ P := by
        rw [hposΔ, hΦP]
        exact max_eq_left (hΦ0 P)
      rw [hF0Q, h3, hgP]
      have hHP : (QDivisor.toRDivisor H) P ≤ Φ P := Finsupp.le_def.1 hHΦ P
      have h0 := hΦ0 P
      simp only [mul_zero, sub_zero, add_zero]
      exact sub_mul_nonneg_aux _ _ _ h0 hHP hs0' hs1'
  have hHYΦ : QDivisor.toRDivisor HY ≤ ΦY := sub_nonneg.1 hΦH
  have hHYsupp : HY.support ⊆ S.support := by
    intro Q hQ
    have hQ' : (QDivisor.toRDivisor HY) Q ≠ 0 := by
      intro h0
      apply Finsupp.mem_support_iff.1 hQ
      have : (((HY Q : ℚ)) : ℝ) = 0 := h0
      exact_mod_cast this
    by_cases hQe : IsExceptionalPrimeDivisor sZ g Q
    · exact hSexc Q hQe
    · have hF0Q := hFR0Q Q hQe
      obtain ⟨P, hPeq, -, hpb⟩ := hnon Q hQe
      have hgP : gH Q = (QDivisor.toRDivisor H) P := hpb _ _ hg
      rw [hHR] at hQ'
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, hF0Q, mul_zero, sub_zero,
        hgP] at hQ'
      have hHP : (QDivisor.toRDivisor H) P ≠ 0 := fun h0 => hQ' (by rw [h0, mul_zero])
      have hHP' : H P ≠ 0 := fun h0 => hHP (by
        change ((H P : ℚ) : ℝ) = 0
        rw [h0]; simp)
      exact hSstr Q P hPeq (hΓΦ P (Finsupp.mem_support_iff.1
        (hHsupp (Finsupp.mem_support_iff.2 hHP'))))
  refine ⟨Y, g, inferInstance, hLN, hNY, hCY, inferInstance, hYsm, hgproj, hbir, S, KZ, ΦY, DY,
    HY, hSsnc, hkltΦY, hΦYsupp, hDYsupp, hHYsupp, hDY0, hlinY, hHamp, hHYΦ, hcomp, ?_⟩
  rintro ⟨W, hWl, hWn, sW, πW, φ, hπW, hφ⟩
  obtain ⟨ψ, hψ⟩ := exists_comp_eq (φ := g.toRationalMap) hbir φ
  exact ⟨W, hWl, hWn, sW, πW, ψ, hπW,
    RationalMap.IsLogTerminalModel.of_isLogResolution hZq hUq hπproj hπZ hπW hklt hΦ0 hlogΦ
      hgproj (posPart_nonneg ΔY) (negPart_nonneg ΔY) hΦ₀E hpK hdec hΦ₀push hEex hFR0 hFsupp hη0
      hφ hψ⟩

end MMP.Flips
