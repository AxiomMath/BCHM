module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PseffLinearGrowth
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma

/-!
# Linear growth of sections twisted by a big divisor

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` with
negative part `N = N_σ(D)`, and `B` a big `ℝ`-divisor on `X`. If `D` is not numerically
equivalent to `N`, then there are an integer `k ≥ 1`, a rational number `β > 0` and an integer
`m₀ ≥ 1` with `h⁰(X, 𝒪_X(⌊mD⌋ + ⌊kB⌋)) > β m` for every `m ≥ m₀`.

## Main results

* `Mori.RDivisor.IsSigmaNegativePart.exists_mul_lt_h0_roundDown_add_roundDown`: the linear
  growth of `h⁰(X, 𝒪_X(⌊mD⌋ + ⌊kB⌋))`.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, with structure morphism
`sX : X ⟶ Spec ℂ`; smoothness is `AlgebraicGeometry.IsSmoothVariety ℂ sX`. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` follow from smoothness and are assumed
because the divisor predicates are stated under them. The hypothesis `N = N_σ(D)` is
`Mori.RDivisor.IsSigmaNegativePart`, which contains the pseudo-effectivity of `D` and hence the
projectivity of `X`. Bigness of `B` is `Mori.RDivisor.IsBigOver` along `sX`, and numerical
equivalence `D ≡ N` is `Flips.IsWeilNumericallyEquivalentOver` over `Spec ℂ` along `sX`. The
number `h⁰` is `Mori.Divisor.h0` and the round-down is `Mori.DivisorWithCoeffs.roundDown`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], V.1.12
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

section Aux

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X] [CompactSpace X]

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
private theorem isAmple_divisorialSheaf_aux {S : Scheme.{0}} [IsAffine S] {f : X ⟶ S}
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

/-- A unit `χ` of `K(X)` with `D + div χ ≥ 0` gives a nonzero global section of `𝒪_X(D)`. -/
private theorem exists_ne_zero_section {D : Divisor X} (χ : (RationalFunctions X)ˣ)
    (h : ∀ P : PrimeDivisor X, 0 ≤ D.coeff P + P.ord χ) :
    ∃ σ : D.divisorialSubmodule ⊤, σ ≠ 0 := by
  refine ⟨⟨fun Z => (χ : RationalFunctions X) Z.1,
    MMP.Fourfold.isDivisorialSection_of_unit χ fun P _ => h P⟩, fun h0 => ?_⟩
  have h1 := congrArg Divisor.sectionToRationalFunctions h0
  obtain ⟨Z⟩ : Nonempty (irreducibleComponents X) :=
    ⟨⟨_, irreducibleComponent_mem_irreducibleComponents (genericPoint X)⟩⟩
  have h2 := congrFun h1 Z
  exact ((χ.isUnit.map (Pi.evalRingHom _ Z)).ne_zero) (h2.trans (by
    change Divisor.sectionToRationalFunctions (0 : D.divisorialSubmodule ⊤) Z = 0
    rfl))

/-- The order along a prime divisor of a product of integral powers. -/
private theorem ord_prod_zpow_aux {ι : Type*} (P : PrimeDivisor X) (s : Finset ι)
    (φ : ι → (RationalFunctions X)ˣ) (n : ι → ℤ) :
    P.ord (∏ i ∈ s, φ i ^ n i) = ∑ i ∈ s, n i * P.ord (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PrimeDivisor.ord_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PrimeDivisor.ord_mul, ih,
      PrimeDivisor.ord_zpow, smul_eq_mul]

/-- The coefficient of a finite sum of divisors is the sum of the coefficients. -/
private theorem coeff_finsetSum_aux {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → DivisorWithCoeffs R X) (P : PrimeDivisor X) :
    (∑ i ∈ s, f i).coeff P = ∑ i ∈ s, (f i).coeff P := by
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]

end Aux

/-- **Twisting a big divisor above any divisor.** For a big `ℝ`-divisor `B` on a smooth projective
variety over `ℂ` and a divisor `A₀`, there are `k ≥ 1` and a rational function `τ` with
`div τ + ⌊kB⌋ - A₀ ≥ 0`. -/
private theorem exists_unit_nonneg_roundDown_sub {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {B : RDivisor X} (hB : B.IsBigOver sX) (A₀ : Divisor X) :
    ∃ k : ℕ, 0 < k ∧ ∃ τ : (RationalFunctions X)ˣ, ∀ P : PrimeDivisor X,
      0 ≤ (DivisorWithCoeffs.roundDown ((k : ℝ) • B)).coeff P - A₀.coeff P + P.ord τ := by
  classical
  haveI : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  obtain ⟨m, hm, H, hH0, hHamp, E, hE0, j, q, φ, hq⟩ :=
    hB.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hamp := isAmple_divisorialSheaf_aux hHamp
  have hHc : H.IsCartier := hHamp.1
  set a : ℕ := ∏ i, (q i).den with ha
  have ha0 : 0 < a := Finset.prod_pos fun i _ => (q i).den_pos
  have hz : ∀ i, ∃ z : ℤ, (a : ℚ) * q i = z := by
    intro i
    obtain ⟨c, hc⟩ : (q i).den ∣ a := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨c * (q i).num, ?_⟩
    have e := Rat.mul_den_eq_num (q i)
    rw [hc]
    push_cast
    calc ((q i).den : ℚ) * c * q i = c * (q i * (q i).den) := by ring
      _ = _ := by rw [e]
  choose z hz using hz
  have hqz : ∀ i, (a : ℝ) * (q i : ℝ) = (z i : ℝ) := fun i => by exact_mod_cast hz i
  set ψ : (RationalFunctions X)ˣ := ∏ i, φ i ^ ((m : ℤ) * z i) with hψ
  have hordψ : ∀ P : PrimeDivisor X, (P.ord ψ : ℝ) =
      ∑ i, (m : ℝ) * (z i : ℝ) * (P.ord (φ i) : ℝ) := by
    intro P
    rw [hψ, ord_prod_zpow_aux]
    push_cast
    rfl
  have hfloor : ∀ (t : ℕ) (P : PrimeDivisor X),
      (a : ℤ) * (t : ℤ) * H.coeff P + (t : ℤ) * P.ord ψ ≤
        (DivisorWithCoeffs.roundDown (((m * a * t : ℕ) : ℝ) • B)).coeff P := by
    intro t P
    rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    refine Int.le_floor.2 ?_
    have h := congrArg (fun T => T.coeff P) hq
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul,
      coeff_finsetSum_aux, coeff_principalDivisor] at h
    have hEP : (0 : ℝ) ≤ E.coeff P := hE0 P
    have hmm : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm0.ne'
    set S : ℝ := ∑ i, (q i : ℝ) * (P.ord (φ i) : ℝ) with hS
    have hBP : B.coeff P = (m : ℝ)⁻¹ * (H.coeff P : ℝ) + E.coeff P + S := by linarith
    have hS' : (m : ℝ) * a * t * S = t * ∑ i, (m : ℝ) * (z i : ℝ) * (P.ord (φ i) : ℝ) := by
      rw [hS, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hqz i]
      ring
    have hE' : 0 ≤ (m : ℝ) * a * t * E.coeff P := by positivity
    have key : (m : ℝ) * a * t * ((m : ℝ)⁻¹ * (H.coeff P : ℝ) + E.coeff P + S) =
        a * t * H.coeff P + (m : ℝ) * a * t * E.coeff P + (m : ℝ) * a * t * S := by
      linear_combination ((a : ℝ) * t * (H.coeff P : ℝ)) * hmm
    push_cast
    rw [hBP, key, hS', ← hordψ P]
    linarith
  let F : Divisor X := A₀.mapCoeffs (fun x : ℤ => max x 0) (by simp)
  have hFc : ∀ P, F.coeff P = max (A₀.coeff P) 0 := fun P => by
    simp only [F, DivisorWithCoeffs.coeff_mapCoeffs]
  have hF0 : 0 ≤ F := fun P => by
    change (0 : ℤ) ≤ F.coeff P
    rw [hFc]
    exact le_max_right _ _
  obtain ⟨n, ψ', hψ'⟩ := exists_principalDivisor_add_nsmul_coeff_ge hHc hamp F hF0
  refine ⟨m * a * (n + 1), by positivity, ψ' * ψ ^ (-((n + 1 : ℕ) : ℤ)), fun P => ?_⟩
  have h1 := hfloor (n + 1) P
  have h2 := hψ' P
  have hHP : (0 : ℤ) ≤ H.coeff P := hH0 P
  have h3 : A₀.coeff P ≤ F.coeff P := by rw [hFc]; exact le_max_left _ _
  have h4 : (principalDivisor ψ' + n • H).coeff P = P.ord ψ' + (n : ℤ) * H.coeff P := by
    simp [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor]
  rw [h4] at h2
  have hord : P.ord (ψ' * ψ ^ (-((n + 1 : ℕ) : ℤ))) = P.ord ψ' - ((n + 1 : ℕ) : ℤ) * P.ord ψ := by
    rw [PrimeDivisor.ord_mul, PrimeDivisor.ord_zpow, smul_eq_mul]
    ring
  rw [hord]
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha0
  have h5 : (0 : ℤ) ≤ ((a : ℤ) * ((n : ℤ) + 1) - n) * H.coeff P :=
    mul_nonneg (by nlinarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n)]) hHP
  push_cast at h1 ⊢
  nlinarith

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX`, `D` a
pseudo-effective `ℝ`-divisor on `X` with negative part `N = N_σ(D)`, and `B` a big `ℝ`-divisor on
`X`. If `D` is not numerically equivalent to `N`, then there are an integer `k ≥ 1`, a rational
number `β > 0` and an integer `m₀ ≥ 1` with `h⁰(X, 𝒪_X(⌊mD⌋ + ⌊kB⌋)) > β m` for every
`m ≥ m₀`. -/
@[mmp "lem_nud_p_linear"]
public theorem IsSigmaNegativePart.exists_mul_lt_h0_roundDown_add_roundDown {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {D N B : RDivisor X} (hN : D.IsSigmaNegativePart sX N)
    (hB : B.IsBigOver sX) (hDN : ¬ Flips.IsWeilNumericallyEquivalentOver ℂ sX sX D N) :
    ∃ k : ℕ, 0 < k ∧ ∃ β : ℚ, 0 < β ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      (β : ℝ) * m < (Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown ((m : ℝ) • D) +
        DivisorWithCoeffs.roundDown ((k : ℝ) • B)) : ℝ) := by
  classical
  haveI hXi : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  haveI : IsProper sX := AlgebraicGeometry.IsProjective.isProper hB.1
  haveI : LocallyOfFiniteType sX := inferInstance
  have hcart : ∀ E : Divisor X, E.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  obtain ⟨A₀, β, hβ, m₀, hm₀, hA⟩ := hN.exists_lt_h0_roundDown_smul_add hDN
  obtain ⟨k, hk, τ, hτ⟩ := exists_unit_nonneg_roundDown_sub hB A₀
  refine ⟨k, hk, β, hβ, m₀, hm₀, fun m hm => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_ne_zero_section
    (D := DivisorWithCoeffs.roundDown ((k : ℝ) • B) - A₀) τ fun P => by
      rw [DivisorWithCoeffs.coeff_sub]
      exact hτ P
  have hle : (DivisorWithCoeffs.roundDown ((m : ℝ) • D) + A₀) +
      (DivisorWithCoeffs.roundDown ((k : ℝ) • B) - A₀) ≤
      DivisorWithCoeffs.roundDown ((m : ℝ) • D) + DivisorWithCoeffs.roundDown ((k : ℝ) • B) :=
    le_of_eq (by abel)
  have h := Divisor.h0_le_of_add_le sX (hcart _) hle σ hσ
  have h' : (Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown ((m : ℝ) • D) + A₀) : ℝ) ≤
      (Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown ((m : ℝ) • D) +
        DivisorWithCoeffs.roundDown ((k : ℝ) • B)) : ℝ) := by exact_mod_cast h
  exact lt_of_lt_of_le (hA m hm) h'

end MMP.Mori.RDivisor
