module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffectiveAbsolute
public import MMP.AlgebraicGeometry.Positivity.EffectiveAmpleAvoidingPoints
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Kodaira's lemma for real divisors

Let `X` be a smooth projective variety over `ℂ` and `D` a big `ℝ`-divisor on `X`. Then there
are an integer `m ≥ 1`, an effective ample Cartier divisor `H` and an effective `ℝ`-divisor `E`
on `X` with `D ∼_ℚ (1/m) H + E`.

## Main results

* `Mori.RDivisor.IsBigOver.exists_qLinearlyEquivalent_inv_smul_add_nonneg`: a big `ℝ`-divisor
  `D` satisfies `D ∼_ℚ (1/m) H + E` with `m ≥ 1`, `H` effective ample Cartier and `E` effective.

## Implementation notes

`X` lives in `Scheme.{0}`, since it is a variety over `ℂ`. Smoothness of `X` is
`AlgebraicGeometry.IsSmoothVariety` of the structure morphism `sX : X ⟶ Spec ℂ`. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` follow from it; they are assumed
because `Mori.RDivisor.IsBigOver` is stated under them. Bigness is `Mori.RDivisor.IsBigOver`
along `sX`; it contains the projectivity of `sX`, so `X` being projective is not a separate
hypothesis. Ampleness of `H` is `Flips.IsRelativelyAmpleCartier` along `sX`, which includes that
`H` is Cartier, and effectivity is `0 ≤ H`. The proof uses the smoothness of `X` only through the
normality of `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1(7)][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

section Aux

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X] [CompactSpace X]

/-- `𝒪_X(mA) ≅ 𝒪_X(A)^{⊗ m}` for a Cartier divisor `A`. -/
private noncomputable def nsmulSheafIso {A : Divisor X} (hA : A.IsCartier) (m : ℕ) :
    haveI := hA.isInvertibleModule_divisorialSheaf
    (m • A).divisorialSheaf ≅ Stacks.Ample.tensorPowModule X A.divisorialSheaf (m : ℤ) := by
  haveI := hA.isInvertibleModule_divisorialSheaf
  induction m with
  | zero =>
    exact eqToIso (by rw [zero_smul]) ≪≫ Divisor.divisorialSheafZeroIso ≪≫
      (Stacks.Ample.tensorPowModuleZeroIso X A.divisorialSheaf).symm
  | succ n ih =>
    exact eqToIso (by rw [succ_nsmul]) ≪≫
      ((hA.nsmul n).divisorialSheafTensorIso hA).symm ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso ih).app _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso
        (Stacks.Ample.tensorPowModuleOneIso X A.divisorialSheaf).symm ≪≫
      Stacks.Ample.tensorPowModuleAddIso X A.divisorialSheaf (n : ℤ) 1 ≪≫
      eqToIso (by push_cast; rfl)

/-- The coefficient of a finite sum of divisors is the sum of the coefficients. -/
private theorem coeff_finsetSum {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → DivisorWithCoeffs R X) (P : PrimeDivisor X) :
    (∑ i ∈ s, f i).coeff P = ∑ i ∈ s, (f i).coeff P := by
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]

/-- A prime divisor is not the generic point of an integral scheme. -/
private theorem genericPoint_ne_genericPoint_aux (P : PrimeDivisor X) :
    P.genericPoint ≠ genericPoint X := by
  intro h
  have h1 : Order.coheight P.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  rw [h] at h1
  have : Order.coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y _
    exact (genericPoint_spec X).specializes (Set.mem_univ y)
  rw [this] at h1
  exact zero_ne_one h1

/-- A Cartier divisor which is ample over an affine base has an ample divisorial sheaf. -/
private theorem isAmple_divisorialSheaf_aux {S : Scheme.{u}} [IsAffine S] {f : X ⟶ S}
    {L : Divisor X} (h : MMP.Flips.IsRelativelyAmpleCartier f L) :
    haveI := h.1.isInvertibleModule_divisorialSheaf
    Stacks.Ample.IsAmple X L.divisorialSheaf := by
  obtain ⟨hL, hamp⟩ := h
  haveI := hL.isInvertibleModule_divisorialSheaf
  exact Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))

/-- On a normal integral scheme with an ample Cartier divisor `H`, every prime divisor `P` is
contained in the support of the divisor of zeros of a section of some `𝒪_X(nH)`: there are `n` and
a rational function `φ` with `div φ + nH ≥ 0` and coefficient at least one along `P`. -/
private theorem exists_nsmul_principalDivisor_nonneg_one_le_coeff {H : Divisor X}
    (hH : H.IsCartier)
    (hamp : haveI := hH.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X H.divisorialSheaf) (P : PrimeDivisor X) :
    ∃ (n : ℕ) (φ : (RationalFunctions X)ˣ), 0 ≤ principalDivisor φ + n • H ∧
      1 ≤ (principalDivisor φ + n • H).coeff P := by
  haveI := hH.isInvertibleModule_divisorialSheaf
  have hη : genericPoint X ∈ (closure {P.genericPoint} : Set X)ᶜ := by
    intro h
    exact genericPoint_ne_genericPoint_aux P
      ((specializes_iff_mem_closure.mpr h).antisymm
        ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
  obtain ⟨n, -, s, -, hηs, hsW⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite
      H.divisorialSheaf hamp (Set.finite_singleton (genericPoint X))
      ⟨(closure {P.genericPoint})ᶜ, isClosed_closure.isOpen_compl⟩
      (Set.singleton_subset_iff.2 hη)
  haveI := (hH.nsmul n).isInvertibleModule_divisorialSheaf
  let e := nsmulSheafIso hH n
  let σ : (n • H).divisorialSubmodule ⊤ := e.inv.app ⊤ s
  have hnv : Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf σ =
      Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ))
        s :=
    (Stacks.CokernelSupport.nonvanishingLocus_iso_app e.symm s)
  have hηnv : genericPoint X ∈ Stacks.Ample.nonvanishingLocus
      (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ)) s := by
    rw [← Stacks.AmpleTheory.coe_powNonvanishingOpen]
    exact hηs rfl
  have hσ : σ ≠ 0 := by
    intro h0
    have h1 : genericPoint X ∈ Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf σ := by
      rw [hnv]; exact hηnv
    have h4 : ∀ t : Γ((n • H).divisorialSheaf, ⊤), t = 0 →
        genericPoint X ∉ Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf t := by
      intro t ht
      rw [ht, Stacks.Ample.nonvanishingLocus_zero]
      exact id
    exact h4 σ h0 h1
  have hPnv : P.genericPoint ∉ Stacks.Ample.nonvanishingLocus
      (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ)) s := by
    intro h
    rw [← Stacks.AmpleTheory.coe_powNonvanishingOpen] at h
    exact hsW h (subset_closure rfl)
  have hPsupp : P.genericPoint ∈ (((n • H).zeroDivisor σ hσ).supp : Set X) := by
    by_contra hnot
    apply hPnv
    rw [← hnv, Divisor.nonvanishingLocus_eq_compl_supp_zeroDivisor (hH.nsmul n) σ hσ]
    exact hnot
  refine ⟨n, (Divisor.isUnit_sectionToRationalFunctions hσ).unit, ?_, ?_⟩
  · rw [← Divisor.zeroDivisor_eq (n • H) σ hσ]
    exact (n • H).zeroDivisor_nonneg σ hσ
  · rw [← Divisor.zeroDivisor_eq (n • H) σ hσ]
    obtain ⟨E, hE, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hPsupp
    have hEP : E = P := by
      refine AlgebraicGeometry.PrimeDivisor.genericPoint_injective ?_
      by_contra hne
      have hspec : E.genericPoint ⤳ P.genericPoint := by
        rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact hPE
      have hlt : P.genericPoint < E.genericPoint :=
        lt_iff_le_not_ge.2 ⟨hspec, fun h => hne (hspec.antisymm h).eq⟩
      have h1 := Order.coheight_add_one_le hlt
      rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint,
        AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at h1
      exact absurd h1 (by decide)
    subst hEP
    have hnn := (n • H).zeroDivisor_nonneg σ hσ E
    have : ((n • H).zeroDivisor σ hσ).coeff E ≠ 0 := hE
    change (0 : ℤ) ≤ ((n • H).zeroDivisor σ hσ).coeff E at hnn
    omega

/-- `div (φ ^ n) = n • div φ`. -/
private theorem principalDivisor_pow_aux (φ : (RationalFunctions X)ˣ) (n : ℕ) :
    principalDivisor (φ ^ n) = n • principalDivisor φ := by
  induction n with
  | zero => simp [principalDivisor_one]
  | succ n ih => rw [pow_succ, principalDivisor_mul, ih, succ_nsmul]

/-- For an ample Cartier divisor `H` and a divisor `F ≥ 0`, there are `n` and `ψ` with
`F ≤ div ψ + nH` coefficientwise. -/
private theorem exists_principalDivisor_add_nsmul_coeff_ge {H : Divisor X} (hH : H.IsCartier)
    (hamp : haveI := hH.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X H.divisorialSheaf) (F : Divisor X) (hF : 0 ≤ F) :
    ∃ (n : ℕ) (ψ : (RationalFunctions X)ˣ), ∀ P : PrimeDivisor X,
      F.coeff P ≤ (principalDivisor ψ + n • H).coeff P := by
  classical
  have key : ∀ s : Finset (PrimeDivisor X), ∃ (n : ℕ) (ψ : (RationalFunctions X)ˣ),
      0 ≤ principalDivisor ψ + n • H ∧
        ∀ P ∈ s, ((F.coeff P).toNat : ℤ) ≤ (principalDivisor ψ + n • H).coeff P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 1, by simp [principalDivisor_one], fun P hP => by simp at hP⟩
    | insert a s ha ih =>
      obtain ⟨n, ψ, h0, hs⟩ := ih
      obtain ⟨na, ψa, ha0, ha1⟩ :=
        exists_nsmul_principalDivisor_nonneg_one_le_coeff hH hamp a
      set c := (F.coeff a).toNat with hc
      have hEq : principalDivisor (ψ * ψa ^ c) + (n + c * na) • H =
          (principalDivisor ψ + n • H) + c • (principalDivisor ψa + na • H) := by
        rw [principalDivisor_mul, principalDivisor_pow_aux, add_nsmul, mul_smul, smul_add]
        abel
      refine ⟨n + c * na, ψ * ψa ^ c, ?_, ?_⟩
      · rw [hEq]
        exact add_nonneg h0 (nsmul_nonneg ha0 c)
      · intro P hP
        rw [hEq]
        have hcoe : ∀ (A B : Divisor X) (j : ℕ) (Q : PrimeDivisor X),
            (A + j • B).coeff Q = A.coeff Q + (j : ℤ) * B.coeff Q := by
          intro A B j Q
          simp [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul]
        rw [hcoe]
        have hB : 0 ≤ (principalDivisor ψa + na • H).coeff P := ha0 P
        have hA : 0 ≤ (principalDivisor ψ + n • H).coeff P := h0 P
        rcases Finset.mem_insert.1 hP with rfl | hPs
        · have : (0 : ℤ) ≤ (c : ℤ) * ((principalDivisor ψa + na • H).coeff P - 1) :=
            mul_nonneg (by positivity) (by omega)
          nlinarith
        · have := hs P hPs
          have : (0 : ℤ) ≤ (c : ℤ) * (principalDivisor ψa + na • H).coeff P :=
            mul_nonneg (by positivity) hB
          omega
  obtain ⟨n, ψ, h0, hs⟩ := key F.support
  refine ⟨n, ψ, fun P => ?_⟩
  by_cases hP : P ∈ F.support
  · exact (Int.self_le_toNat _).trans (hs P hP)
  · have : F.coeff P = 0 := Finsupp.notMem_support_iff.mp hP
    rw [this]
    exact h0 P

/-- `div ψ + nA` is `f`-ample for an `f`-ample Cartier divisor `A` over an affine base, `n ≥ 1`
and a rational function `ψ`. -/
private theorem isRelativelyAmpleCartier_principalDivisor_add_nsmul {S : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {A : Divisor X} (hA : MMP.Flips.IsRelativelyAmpleCartier f A) {n : ℕ}
    (hn : 0 < n) (ψ : (RationalFunctions X)ˣ) :
    MMP.Flips.IsRelativelyAmpleCartier f (principalDivisor ψ + n • A) := by
  obtain ⟨hAc, hamp⟩ := id hA
  haveI := hAc.isInvertibleModule_divisorialSheaf
  have hL : Stacks.Ample.IsAmple X A.divisorialSheaf := isAmple_divisorialSheaf_aux hA
  have hMc : (n • A).IsCartier := hAc.nsmul n
  haveI := hMc.isInvertibleModule_divisorialSheaf
  let e : (n • A).divisorialSheaf ≅ Stacks.Ample.tensorPowModule X A.divisorialSheaf (n : ℤ) :=
    nsmulSheafIso hAc n
  have hlin : (principalDivisor ψ + n • A).LinearlyEquivalent (n • A) :=
    ⟨ψ, by abel⟩
  have hHc : (principalDivisor ψ + n • A).IsCartier :=
    (Divisor.isCartier_principalDivisor _).add hMc
  haveI := hHc.isInvertibleModule_divisorialSheaf
  have hHL : Stacks.Ample.IsAmple X (principalDivisor ψ + n • A).divisorialSheaf :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ (hlin.divisorialSheafIso ≪≫ e)).2
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple _ n hn hL)
  refine ⟨hHc, fun U hU => ?_⟩
  haveI : QuasiCompact f := quasiCompact_of_compactSpace f
  have hc : IsCompact (f ⁻¹' (U : Set S)) :=
    QuasiCompact.isCompact_preimage (f := f) U U.isOpen hU.isCompact
  haveI : IsIso (⊤ : X.Opens).ι := by
    rw [← Scheme.topIso_hom]; infer_instance
  exact Stacks.RelativeAmpleComposition.isAmple_restrict_of_le (le_top) _
    (Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso _ _ hHL)
    (isCompact_iff_compactSpace.1 hc)

end Aux

/-- **Kodaira's lemma for real divisors.** Let `X` be a smooth projective variety over `ℂ` with
structure morphism `sX` and `D` a big `ℝ`-divisor on `X` (big over `Spec ℂ` along `sX`). Then
there are an integer `m ≥ 1`, an effective ample Cartier divisor `H` and an `ℝ`-divisor `E ≥ 0`
with `D ∼_ℚ (1/m) H + E`. -/
@[mmp "lem_nak_big_kodaira"]
public theorem IsBigOver.exists_qLinearlyEquivalent_inv_smul_add_nonneg {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D : RDivisor X} (hD : D.IsBigOver sX) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ H : Divisor X, 0 ≤ H ∧ MMP.Flips.IsRelativelyAmpleCartier sX H ∧
      ∃ E : RDivisor X, 0 ≤ E ∧
        D.QLinearlyEquivalent ((m : ℝ)⁻¹ • Divisor.toRDivisor H + E) := by
  classical
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  obtain ⟨ε, hε, H₀, hH₀, B, hB, k, r, φ, hDB⟩ :=
    hD.exists_rLinearlyEquivalent_smul_add_nonneg hXv
  have hH₀c : H₀.IsCartier := hH₀.1
  have hamp := isAmple_divisorialSheaf_aux hH₀
  let F : Divisor X :=
    ∑ i, (principalDivisor (φ i)).mapCoeffs (fun x : ℤ => |x|) (by simp)
  have hFc : ∀ P, F.coeff P = ∑ i, |(principalDivisor (φ i)).coeff P| := by
    intro P
    rw [coeff_finsetSum]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hF0 : 0 ≤ F := fun P => by
    change (0 : ℤ) ≤ F.coeff P
    rw [hFc]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨n₁, ψ₁, hψ₁⟩ := exists_principalDivisor_add_nsmul_coeff_ge hH₀c hamp F hF0
  obtain ⟨m₀, hm₀, M, -, hMeff, ⟨χ, hχ⟩, -⟩ :=
    hH₀.exists_isEffective_linearlyEquivalent_nsmul_disjoint_supp (T := (∅ : Set X))
      Set.finite_empty
  have hM0 : 0 ≤ M := DivisorWithCoeffs.isEffective_iff_nonneg.1 hMeff
  have hMeq : M = principalDivisor χ + m₀ • H₀ := sub_eq_iff_eq_add.1 hχ
  set c : ℕ := n₁ + m₀ with hc
  have hcpos : 0 < c := by omega
  set g : (RationalFunctions X)ˣ := ψ₁ * χ with hg
  set H₁ : Divisor X := principalDivisor g + c • H₀ with hH₁
  have hH₁eq : H₁ = (principalDivisor ψ₁ + n₁ • H₀) + M := by
    rw [hH₁, hg, hc, hMeq, principalDivisor_mul, add_nsmul]
    abel
  have hH₁F : ∀ P, F.coeff P ≤ H₁.coeff P := by
    intro P
    rw [hH₁eq, DivisorWithCoeffs.coeff_add]
    have := hM0 P
    have h2 : (0 : ℤ) ≤ M.coeff P := this
    have := hψ₁ P
    omega
  have hH₁0 : 0 ≤ H₁ := fun P => by
    have h1 : (0 : ℤ) ≤ F.coeff P := hF0 P
    have h2 := hH₁F P
    change (0 : ℤ) ≤ H₁.coeff P
    omega
  have hH₁c : ∀ P, H₁.coeff P = (principalDivisor g).coeff P + (c : ℤ) * H₀.coeff P := by
    intro P
    simp [hH₁, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul]
  set b : ℚ := ε / (2 * c) with hbdef
  have hbpos : 0 < b := by
    have : (0 : ℚ) < c := by exact_mod_cast hcpos
    positivity
  have hbR : (b : ℝ) * (2 * c) = ε := by
    have : (0 : ℚ) < c := by exact_mod_cast hcpos
    have h : b * (2 * c) = ε := by rw [hbdef]; field_simp
    exact_mod_cast h
  have hbR0 : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hq : ∀ i, ∃ q : ℚ, r i - b < q ∧ (q : ℝ) < r i := fun i =>
    exists_rat_btwn (by linarith)
  choose q hq1 hq2 using hq
  have hnum : 0 < b.num := Rat.num_pos.2 hbpos
  set p : ℕ := b.num.toNat with hp
  have hppos : 0 < p := by omega
  have hpR : (p : ℝ) = (b.num : ℝ) := by
    have : ((p : ℤ)) = b.num := Int.toNat_of_nonneg hnum.le
    exact_mod_cast this
  have hbfrac : (b : ℝ) = (p : ℝ) / (b.den : ℝ) := by
    rw [hpR]; exact Rat.cast_def b
  have hden : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  have hHamp : MMP.Flips.IsRelativelyAmpleCartier sX (p • H₁) := by
    have hEq : p • H₁ = principalDivisor (g ^ p) + (p * c) • H₀ := by
      rw [hH₁, smul_add, principalDivisor_pow_aux, mul_smul]
    rw [hEq]
    exact isRelativelyAmpleCartier_principalDivisor_add_nsmul hH₀ (Nat.mul_pos hppos hcpos) _
  refine ⟨b.den, b.den_pos, p • H₁, ?_, hHamp, 
    (b : ℝ) • Divisor.toRDivisor H₁ + B +
      ∑ i, ((r i - q i) • Divisor.toRDivisor (principalDivisor (φ i))), ?_, ?_⟩
  · exact nsmul_nonneg hH₁0 p
  · intro P
    have hH₁P : (0 : ℝ) ≤ (H₁.coeff P : ℝ) := by exact_mod_cast hH₁0 P
    have hFP : ∑ i, |((principalDivisor (φ i)).coeff P : ℝ)| ≤ (H₁.coeff P : ℝ) := by
      have := hH₁F P
      rw [hFc] at this
      have h' : ((∑ i, |(principalDivisor (φ i)).coeff P| : ℤ) : ℝ) ≤ (H₁.coeff P : ℝ) := by
        exact_mod_cast this
      simpa using h'
    have hBP : (0 : ℝ) ≤ B.coeff P := hB P
    have hterm : ∀ i, -((b : ℝ) * |((principalDivisor (φ i)).coeff P : ℝ)|) ≤
        (r i - q i) * ((principalDivisor (φ i)).coeff P : ℝ) := by
      intro i
      set d : ℝ := ((principalDivisor (φ i)).coeff P : ℝ)
      have h1 : 0 ≤ r i - q i := by linarith [hq2 i]
      have h2 : r i - q i ≤ b := by linarith [hq1 i]
      have h3 := neg_abs_le d
      have h4 : (r i - q i) * (-|d|) ≤ (r i - q i) * d :=
        mul_le_mul_of_nonneg_left h3 h1
      have h5 : (r i - q i) * |d| ≤ b * |d| := mul_le_mul_of_nonneg_right h2 (abs_nonneg d)
      nlinarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hsum' : -((b : ℝ) * ∑ i, |((principalDivisor (φ i)).coeff P : ℝ)|) ≤
        ∑ i, (r i - q i) * ((principalDivisor (φ i)).coeff P : ℝ) := by
      simpa [Finset.sum_neg_distrib, Finset.mul_sum] using hsum
    have hbF : (b : ℝ) * ∑ i, |((principalDivisor (φ i)).coeff P : ℝ)| ≤
        (b : ℝ) * (H₁.coeff P : ℝ) := mul_le_mul_of_nonneg_left hFP hbR0.le
    change (0 : ℝ) ≤ ((b : ℝ) • Divisor.toRDivisor H₁ + B +
      ∑ i, ((r i - q i) • Divisor.toRDivisor (principalDivisor (φ i)))).coeff P
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul, coeff_finsetSum]
    linarith
  · refine ⟨k + 1, Fin.cons (-(2 * b)) q, Fin.cons g φ, ?_⟩
    refine DivisorWithCoeffs.ext' fun P => ?_
    have hDBP := congrArg (fun T => T.coeff P) hDB
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul,
      coeff_finsetSum] at hDBP
    simp only [coeff_finsetSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have h2 : (H₁.coeff P : ℝ) = (principalDivisor g).coeff P + (c : ℝ) * H₀.coeff P := by
      exact_mod_cast hH₁c P
    have hsub : ∑ i, (r i - q i) * ((principalDivisor (φ i)).coeff P : ℝ) =
        ∑ i, r i * ((principalDivisor (φ i)).coeff P : ℝ) -
          ∑ i, (q i : ℝ) * ((principalDivisor (φ i)).coeff P : ℝ) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    have hfrac : ((b.den : ℝ))⁻¹ * (p : ℝ) = b := by
      rw [hbfrac]; field_simp
    push_cast
    linear_combination hDBP - (H₀.coeff P : ℝ) * hbR - 2 * (b : ℝ) * h2 - hsub -
      (H₁.coeff P : ℝ) * hfrac

end MMP.Mori.RDivisor

end
