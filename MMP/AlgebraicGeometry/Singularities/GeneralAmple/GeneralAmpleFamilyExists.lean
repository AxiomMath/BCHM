module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Positivity.RationalAmpleCombination
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafCartierComparison
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierRelativelyAmple
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierAvoidingPoint
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Positivity.RelativeAmplePullbackTwist
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback

/-!
# General families of ample `ℚ`-divisors exist

Let `π : X ⟶ U` be a morphism of normal projective varieties over an algebraically closed field `k`
of characteristic zero, let `(f_j : Y_j ⟶ X, Σ_j, G_j)` for `j = 1, …, r` be triples on `X`, each a
log resolution `f_j` of a reduced divisor `G_j` on `X` with a reduced snc divisor `Σ_j` on `Y_j`
(`BCHM.LogResolutionTriple`), and let `A⁰_1, …, A⁰_l` be finitely many `π`-ample `ℚ`-Cartier
`ℚ`-divisors on `X`. Then there is a family `A_1, …, A_l` of ample `ℚ`-divisors over `U` that is
general with respect to these triples (`BCHM.IsGeneralAmpleFamily`) and satisfies
`A_i ∼_{ℚ,U} A⁰_i` for every `i`.

Each `A_i` is of the form `(1 / k_i) H_i` for a positive integer `k_i` and a general member `H_i`
of a free complete linear system `|N L|`, where `L = c A⁰_i + ν π^* M` is ample for an ample
Cartier divisor `M` on `U` and positive integers `c`, `ν`, `N`; the `H_i` are chosen one after the
other, and Bertini's theorem on each `Y_j` gives the simple normal crossings conditions of
`BCHM.IsGeneralAmpleFamily`.

## Main results

* `BCHM.exists_isGeneralAmpleFamily_qLinearlyEquivalentOver`: the existence of a general family of
  ample `ℚ`-divisors over `U` `ℚ`-linearly equivalent over `U` to given `π`-ample `ℚ`-Cartier
  `ℚ`-divisors.

## Implementation notes

[BCHM] works over `ℂ`; the statement is given over an algebraically closed field of
characteristic zero, the setting of Bertini's theorem for simple normal crossings. Both varieties
are varieties over `k` through their structure morphisms `s_X`, `s_U`, and `π` is a morphism over
`k`: `π ≫ s_U = s_X`.

The triples and the divisors `A⁰_i` are indexed by finite types; the families of [BCHM] are the
case of `Fin r` and `Fin l`. That `A⁰_i` is `π`-ample is `Flips.IsRelativelyAmple` applied to its
image as an `ℝ`-divisor, and `∼_{ℚ,U}` is `Mori.RDivisor.QLinearlyEquivalentOver` applied to the
images as `ℝ`-divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1, after Definition 1.1.4
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

attribute [local instance] MMP.Mori.isInvertible_of_isInvertibleModule

section Ample

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

open Stacks.Ample Stacks.RelativeVeryAmple

private theorem isAmple_add {A B : Divisor X} (hA : A.IsCartier) (hB : B.IsCartier)
    (hAa : A.IsAmple hA) (hBa : B.IsAmple hB) : (A + B).IsAmple (hA.add hB) := by
  haveI := hA.isInvertibleModule_divisorialSheaf
  haveI := hB.isInvertibleModule_divisorialSheaf
  haveI := (hA.add hB).isInvertibleModule_divisorialSheaf
  haveI := Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules X A.divisorialSheaf
    B.divisorialSheaf
  exact (isAmple_congr _ _ (hA.divisorialSheafTensorIso hB)).mp
    (Stacks.Ample.IsAmple.tensorModules hAa hBa)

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

private theorem isAmple_nsmul' {L : Divisor X} (hL : L.IsCartier) (hLa : L.IsAmple hL)
    (n : ℕ) (hn : 0 < n) : (n • L).IsAmple (hL.nsmul n) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using hLa
    · convert isAmple_add (hL.nsmul n) hL (ih hn') hLa using 2
      rw [succ_nsmul]

end Ample

section Twist

/-- Twisting a `π`-ample Cartier divisor `L` by large multiples of a Cartier divisor `B` with
`𝒪_X(B) ≅ π^* 𝒪_U(M)`, `M` ample, gives an ample Cartier divisor. -/
private theorem eventually_isAmple_add_nsmul
    {k : Type u} [Field k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian U] [CompactSpace U] [IsNormal U]
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {M : Divisor U} (hM : Flips.IsRelativelyAmpleCartier sU M)
    {B : Divisor X} (hB : B.IsCartier)
    (eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj M.divisorialSheaf)
    {L : Divisor X} (hL : Flips.IsRelativelyAmpleCartier π L) :
    ∀ᶠ ν : ℕ in Filter.atTop, ∃ h : (L + ν • B).IsCartier, (L + ν • B).IsAmple h := by
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsIntegral U := hU.toIsIntegral
  obtain ⟨hMc, hMa⟩ := hM
  obtain ⟨hLc, hLa⟩ := hL
  haveI := hMc.isInvertibleModule_divisorialSheaf
  haveI := hLc.isInvertibleModule_divisorialSheaf
  haveI := hB.isInvertibleModule_divisorialSheaf
  obtain ⟨Mc, ⟨eM⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf M.divisorialSheaf
  obtain ⟨Lc, ⟨eL⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf L.divisorialSheaf
  obtain ⟨Bc, ⟨eBc⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf B.divisorialSheaf
  have hMamp : Stacks.Ample.IsAmple U M.divisorialSheaf :=
    Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hMa ⊤ (isAffineOpen_top _))
  have hMamp' : Stacks.Ample.IsAmple U (MMP.CartierDivisor.sheaf Mc) :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ eM).1 hMamp
  have hLrel : MMP.Mori.IsRelativelyAmple π (MMP.CartierDivisor.sheaf Lc) := by
    intro s
    obtain ⟨V, hV, hsV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ s)
    exact ⟨V, hV, hsV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
      ((RingedSpaceModuleAdjunction.modulePullback
        (π ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso eL)).1 (hLa V hV)⟩
  have eB' : MMP.CartierDivisor.sheaf Bc ≅
      (Scheme.Modules.pullback π).obj (MMP.CartierDivisor.sheaf Mc) :=
    eBc.symm ≪≫ eB ≪≫ (Scheme.Modules.pullback π).mapIso eM
  have ev := MMP.Foundations.isAmple_add_zsmul_pullback k hX hU hπ hMamp' hLrel ⟨eB'⟩
  have ev' : ∀ᶠ ν : ℕ in Filter.atTop,
      Stacks.Ample.IsAmple X (MMP.CartierDivisor.sheaf (Lc + (ν : ℤ) • Bc)) :=
    tendsto_natCast_atTop_atTop.eventually ev
  filter_upwards [ev', Filter.eventually_ge_atTop 1] with ν hν hν1
  have hνc : (ν • B).IsCartier := hB.nsmul ν
  have hWc : (L + ν • B).IsCartier := hLc.add hνc
  refine ⟨hWc, ?_⟩
  haveI := hWc.isInvertibleModule_divisorialSheaf
  obtain ⟨e1⟩ := hB.nonempty_divisorialSheaf_nsmul_iso eBc ν hν1
  obtain ⟨e⟩ := hLc.nonempty_divisorialSheaf_add_iso hνc eL e1
  rw [natCast_zsmul] at hν
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mpr hν

/-- A `π`-ample `ℚ`-divisor `A` has a positive multiple `cA` which is a Cartier divisor `Ac`
such that `Ac + ν B` is ample for some `ν`. -/
private theorem exists_nsmul_eq_isAmple_add_nsmul
    {k : Type u} [Field k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian U] [CompactSpace U] [IsNormal U]
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {M : Divisor U} (hM : Flips.IsRelativelyAmpleCartier sU M)
    {B : Divisor X} (hB : B.IsCartier)
    (eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj M.divisorialSheaf)
    {A : QDivisor X} (hA : IsRelativelyAmple π A.toRDivisor) :
    ∃ (c : ℕ) (Ac : Divisor X) (ν : ℕ), 0 < c ∧ Divisor.toQDivisor Ac = (c : ℚ) • A ∧
      ∃ h : (Ac + ν • B).IsCartier, (Ac + ν • B).IsAmple h := by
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
  have hev : ∀ᶠ ν : ℕ in Filter.atTop, ∀ j, ∃ h : (L j + ν • B).IsCartier,
      (L j + ν • B).IsAmple h :=
    Filter.eventually_all.2 fun j => eventually_isAmple_add_nsmul hX hU hπ hM hB eB (hL j)
  obtain ⟨ν₀, hν₀⟩ := hev.exists
  refine ⟨N, ∑ j, k j • L j, ν₀ * ∑ j, k j, hN, ?_, ?_⟩
  · ext P
    change (((∑ j, k j • L j).coeff P : ℤ) : ℚ) = (N : ℚ) * A.coeff P
    rw [hqD P, DivisorWithCoeffs.coeff_apply, Finset.sum_apply', Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hkq j]
    simp [DivisorWithCoeffs.coeff_apply]
  · have heq : (∑ j, k j • L j) + (ν₀ * ∑ j, k j) • B = ∑ j, k j • (L j + ν₀ • B) := by
      simp only [smul_add, Finset.sum_add_distrib, add_right_inj, Finset.mul_sum,
        Finset.sum_smul, mul_smul]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [heq]
    exact exists_isAmple_sum (s := Finset.univ) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j => k j • (L j + ν₀ • B)) fun j _ => by
        obtain ⟨hc, ha⟩ := hν₀ j
        exact ⟨hc.nsmul _, isAmple_nsmul' hc ha _ (hk0 j)⟩

end Twist

section Serre

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

open Stacks.Ample Stacks.RelativeVeryAmple

private theorem mem_nonvanishingOpen_iff_notMem_supportSet {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (D : Divisor Y)
    [Stacks.Ample.IsInvertibleModule Y D.divisorialSheaf]
    {t : D.divisorialSubmodule ⊤} (ht : t ≠ 0) (y : Y) :
    y ∈ Stacks.NonvanishingOpen.nonvanishingOpen Y D.divisorialSheaf t ↔
      y ∉ (zeroScheme Y D.divisorialSheaf t).supportSet := by
  set s' := (Stacks.NonvanishingSpelling.sectionsEquiv Y D.divisorialSheaf).symm t
  have hev : PresheafOfModules.sections.eval s' (Opposite.op ⊤) = t :=
    (Stacks.NonvanishingSpelling.sectionsEquiv Y D.divisorialSheaf).apply_symm_apply t
  have h := AlgebraicGeometry.nonvanishingLocus_eq_compl_supportSet_zeroScheme
    D.divisorialSheaf s' (fun h0 => ht (hev.symm.trans h0))
  have h2 := Stacks.NonvanishingSpelling.stalkNonvanishingLocus_eq Y D.divisorialSheaf s'
  have e := (Stacks.NonvanishingSpelling.sectionsEquiv Y D.divisorialSheaf).apply_symm_apply t
  refine ⟨fun hy => ?_, fun hyZ => ?_⟩
  · have h3 : y ∈ Stacks.SheafOfModules.nonvanishingLocus D.divisorialSheaf s' := by
      rwa [h2, e]
    rw [← hev]
    rwa [h] at h3
  · have h3 : y ∈ Stacks.SheafOfModules.nonvanishingLocus D.divisorialSheaf s' := by
      rw [h]
      exact fun hm => hyZ (hev ▸ hm)
    rw [h2] at h3
    change y ∈ Stacks.Ample.nonvanishingLocus D.divisorialSheaf t
    exact e ▸ h3

private theorem notMem_supp_of_mem_nonvanishingOpen {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (D : Divisor Y) (hD : D.IsCartier)
    [Stacks.Ample.IsInvertibleModule Y D.divisorialSheaf]
    (t : D.divisorialSubmodule ⊤) (ht : t ≠ 0) (y : Y)
    (hy : y ∈ Stacks.NonvanishingOpen.nonvanishingOpen Y D.divisorialSheaf t) :
    y ∉ (D.zeroDivisor t ht).supp := by
  have hyZ := (mem_nonvanishingOpen_iff_notMem_supportSet D ht y).1 hy
  intro hmem
  obtain ⟨E, hE, hyE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  have hEZ : E.genericPoint ∉ (zeroScheme Y D.divisorialSheaf t).supportSet := by
    intro hη
    apply hyZ
    have hcl : IsClosed (zeroScheme Y D.divisorialSheaf t).supportSet :=
      (zeroScheme Y D.divisorialSheaf t).support.isClosed
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hyE
    exact hcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη) hyE
  exact hE (coeff_zeroDivisor_eq_zero_of_notMem D hD t ht E hEZ)

private theorem nonempty_divisorialSheaf_nsmul_add_iso {H F : Divisor X} (hH : H.IsCartier)
    (hF : F.IsCartier) (n : ℕ) :
    haveI := hH.isInvertibleModule_divisorialSheaf
    Nonempty ((n • H + F).divisorialSheaf ≅
      tensorModules X F.divisorialSheaf (tensorPowModule X H.divisorialSheaf (n : ℤ))) := by
  have := hH.isInvertibleModule_divisorialSheaf
  induction n with
  | zero =>
    exact ⟨eqToIso (by rw [zero_smul, zero_add]) ≪≫
      (Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor X _).symm ≪≫
      tensorModulesMapIso X (Iso.refl _) (tensorPowModuleZeroIso X _).symm⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    exact ⟨eqToIso (by rw [succ_nsmul, add_right_comm]) ≪≫
      (((hH.nsmul n).add hF).divisorialSheafTensorIso hH).symm ≪≫
      tensorModulesMapIso X e (tensorPowModuleOneIso X _).symm ≪≫
      Stacks.TensorSheafSpellingIso.tensorModulesAssociator X _ _ _ ≪≫
      tensorModulesMapIso X (Iso.refl _)
        (tensorPowModuleAddIso X _ (n : ℤ) 1 ≪≫ tensorPowModuleCongr X _ (by push_cast; ring))⟩

private theorem exists_forall_ge_forall_mem_nonvanishingOpen [IsIntegral X] {H F : Divisor X}
    (hH : H.IsCartier) (hF : F.IsCartier)
    (hamp : haveI := hH.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X H.divisorialSheaf) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (N : ℕ) (s : Fin (N + 1) → Γ((n • H + F).divisorialSheaf, ⊤)),
      haveI := ((hH.nsmul n).add hF).isInvertibleModule_divisorialSheaf
      ∀ x : X, ∃ i, x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X (n • H + F).divisorialSheaf
        (s i) := by
  have := hH.isInvertibleModule_divisorialSheaf
  have := hF.isInvertibleModule_divisorialSheaf
  have : SheafOfModules.IsFiniteType.{u, u, u} F.divisorialSheaf :=
    Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule _
  obtain ⟨n₀, hn₀⟩ :=
    (Stacks.AmpleLocalGeneration.quasiSeparatedSpace_and_isEventuallyGloballyGenerated_of_isAmple
      _ hamp).2 F.divisorialSheaf inferInstance inferInstance
  refine ⟨n₀.toNat, fun n hn => ?_⟩
  obtain ⟨σ, hσ⟩ := hn₀ (n : ℤ) (by omega)
  have := ((hH.nsmul n).add hF).isInvertibleModule_divisorialSheaf
  let := Stacks.SheafInternalHom.schemeMonoidalCategory X
  let i := Stacks.TensorSheafSpellingIso.monoidalTensorIso X F.divisorialSheaf
    (tensorPowModule X H.divisorialSheaf (n : ℤ))
  obtain ⟨e⟩ := nonempty_divisorialSheaf_nsmul_add_iso hH hF n
  let p := i.hom ≫ e.inv
  have : @Epi (SheafOfModules.{u} X.ringCatSheaf) _ _ _ p :=
    @IsIso.epi_of_iso _ _ _ _ p inferInstance
  let σ' := σ.ofEpi p
  have : Finite σ'.I := hσ
  have : Fintype σ'.I := Fintype.ofFinite _
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨i₀, -⟩ := Stacks.SheafOfModules.exists_generatingSection_nonvanishing _ σ' x₀
  have hcard : 0 < Fintype.card σ'.I := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let eI : σ'.I ≃ Fin (Fintype.card σ'.I - 1 + 1) :=
    Fintype.equivFinOfCardEq (by omega)
  refine ⟨Fintype.card σ'.I - 1, fun j => (σ'.s (eI.symm j)).eval (Opposite.op ⊤),
    fun x => ?_⟩
  obtain ⟨j, hj⟩ := Stacks.SheafOfModules.exists_generatingSection_nonvanishing _ σ' x
  refine ⟨eI j, ?_⟩
  have hx : x ∈ (Stacks.SheafOfModules.nonvanishingOpen _ (σ'.s j) : Set X) := hj
  rw [Stacks.AmplePredicateBridge.coe_nonvanishingOpen_eval X _ (σ'.s j)] at hx
  simp only [Equiv.symm_apply_apply]
  exact hx

/-- A sufficiently high multiple of an ample Cartier divisor `L` is a divisor `D` carrying
finitely many sections without common zero. -/
private theorem exists_free_system [IsIntegral X] {L : Divisor X} (hL : L.IsCartier)
    (hLa : L.IsAmple hL) (N₀ : ℕ) :
    ∃ (N : ℕ) (D : Divisor X), N₀ ≤ N ∧ D = N • L ∧ ∃ (hD : D.IsCartier) (M : ℕ)
      (s : Fin (M + 1) → D.divisorialSubmodule ⊤),
      ∀ x : X, ∃ (i : Fin (M + 1)) (hi : s i ≠ 0), x ∉ (D.zeroDivisor (s i) hi).supp := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_ge_forall_mem_nonvanishingOpen (F := 0) hL
    (Divisor.isCartier_zero) hLa
  obtain ⟨M, s, hs⟩ := hn₀ (max n₀ N₀) (le_max_left _ _)
  have hD : ((max n₀ N₀) • L + 0).IsCartier := (hL.nsmul _).add Divisor.isCartier_zero
  haveI := hD.isInvertibleModule_divisorialSheaf
  refine ⟨max n₀ N₀, (max n₀ N₀) • L + 0, le_max_right _ _, add_zero _, hD, M, s, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hs x
  have hne : (s i : ((max n₀ N₀) • L + 0).divisorialSubmodule ⊤) ≠ 0 := by
    intro h0
    have h0' : s i = 0 := h0
    rw [h0'] at hi
    change x ∈ Stacks.Ample.nonvanishingLocus ((max n₀ N₀) • L + 0).divisorialSheaf 0 at hi
    rw [Stacks.Ample.nonvanishingLocus_zero] at hi
    exact hi
  exact ⟨i, hne, notMem_supp_of_mem_nonvanishingOpen _ hD _ hne x hi⟩

end Serre

section Bertini

private instance tripleLN {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (t : LogResolutionTriple sX) : IsLocallyNoetherian t.Y :=
  (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
    t.isLogResolution.2.2.1).1

private instance tripleN {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (t : LogResolutionTriple sX) : IsNormal t.Y :=
  (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
    t.isLogResolution.2.2.1).2

private theorem isSmoothVariety_of_isSmoothScheme' {k : Type u} [Field k] {Y : Scheme.{u}}
    {g : Y ⟶ Spec (.of k)} (hv : AlgebraicGeometry.IsVariety k g) (hsm : IsSmoothScheme g) :
    IsSmoothVariety k g := by
  haveI := hv
  haveI : LocallyOfFiniteType g := hv.toLocallyOfFiniteType
  exact { toIsVariety := hv
          toSmooth := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
            rw [← smoothLocus_eq_smoothLocus]
            exact hsm) }

private theorem isSmoothVariety_triple {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (t : LogResolutionTriple sX) : IsSmoothVariety k (t.f ≫ sX) :=
  isSmoothVariety_of_isSmoothScheme' t.isLogResolution.2.1 t.isLogResolution.2.2.1

private theorem isBirationalMorphism_triple {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (t : LogResolutionTriple sX) : IsBirationalMorphism t.f := by
  obtain ⟨-, -, -, -, hf, -⟩ := t.isLogResolution
  exact hf

private theorem isProper_triple {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (t : LogResolutionTriple sX) : IsProper t.f :=
  t.isLogResolution.2.2.2.1

private theorem isNormalVariety_triple {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (t : LogResolutionTriple sX) : IsNormalVariety k (t.f ≫ sX) :=
  ⟨t.isLogResolution.2.1, inferInstance⟩

/-- A general linear combination of finitely many sections, one of them nonzero, is nonzero. -/
private theorem exists_polynomial_sum_smul_ne_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X]
    {H : Divisor X} {ι : Type*} [Fintype ι] (s : ι → H.divisorialSubmodule ⊤) (j : ι)
    (hj : s j ≠ 0) :
    ∃ Q : MvPolynomial ι k, Q ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c Q ≠ 0 →
      (∑ i, scalarsToGlobalSections k sX (c i) • s i) ≠ 0 := by
  classical
  let p : Submodule k (ι → k) :=
    { carrier := {c | ∑ i, scalarsToGlobalSections k sX (c i) • s i = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_smul,
          Finset.sum_add_distrib] at *
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro a c hc
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul] at *
        rw [← Finset.smul_sum, hc, smul_zero] }
  have hjp : (Pi.single j 1 : ι → k) ∉ p := by
    intro h
    apply hj
    have : ∑ i, scalarsToGlobalSections k sX ((Pi.single j 1 : ι → k) i) • s i = 0 := h
    rwa [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp),
      Pi.single_eq_same, map_one, one_smul] at this
  obtain ⟨ℓ, hℓ, hp⟩ := Submodule.exists_le_ker_of_notMem hjp
  let Q : MvPolynomial ι k :=
    ∑ i, MvPolynomial.C (ℓ (fun j => if i = j then 1 else 0)) * MvPolynomial.X i
  have heval : ∀ c, MvPolynomial.eval c Q = ℓ c := by
    intro c
    rw [LinearMap.pi_apply_eq_sum_univ ℓ c]
    simp [Q, mul_comm]
  exact ⟨Q, fun h => hℓ (by rw [← heval, h, map_zero]),
    fun c hc h0 => hc ((heval c).trans (LinearMap.mem_ker.mp (hp h0)))⟩

open Classical in
/-- The coefficient of the reduced divisor `∑_{E ∈ S} E` at `F` is `1` or `0`. -/
private theorem coeff_sum_single {Y : Scheme.{u}} (S : Finset (Mori.PrimeDivisor Y))
    (F : Mori.PrimeDivisor Y) :
    DivisorWithCoeffs.coeff (∑ E ∈ S, Finsupp.single E (1 : ℤ) : Divisor Y) F =
      if F ∈ S then 1 else 0 := by
  change (∑ E ∈ S, Finsupp.single E (1 : ℤ)) F = _
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_birationalInverseTransform_of_map_eq {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety k sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D).coeff E = D.coeff P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q' = some E →
        Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

open Classical in
/-- **Bertini on one log resolution.** -/
private theorem bertini_triple
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : Mori.IsProjectiveVariety k sX) (t : LogResolutionTriple sX)
    {D : Divisor X} (hD : D.IsCartier) {M : ℕ} (s : Fin (M + 1) → D.divisorialSubmodule ⊤)
    (hs : ∀ x : X, ∃ (i : Fin (M + 1)) (hi : s i ≠ 0), x ∉ (D.zeroDivisor (s i) hi).supp)
    (S : Finset (Mori.PrimeDivisor t.Y))
    (hS : DivisorWithCoeffs.IsSNC (t.f ≫ sX) (∑ E ∈ S, Finsupp.single E (1 : ℤ)))
    (hSig : ∀ E, t.sigma.coeff E ≠ 0 → E ∈ S) :
    ∃ Q : MvPolynomial (Fin (M + 1)) k, Q ≠ 0 ∧ ∀ c : Fin (M + 1) → k,
      MvPolynomial.eval c Q ≠ 0 →
      ∃ hσ : (∑ i, scalarsToGlobalSections k sX (c i) • s i) ≠ 0,
        (∀ P, (D.zeroDivisor _ hσ).coeff P ≠ 0 → t.G.coeff P = 0) ∧
        ∃ (hB : ∀ Z : irreducibleComponents t.Y,
            t.f (componentGenericPoint t.Y Z) ∉ (D.zeroDivisor _ hσ).supp)
          (T' : Finset (Mori.PrimeDivisor t.Y)),
          (D.zeroDivisor _ hσ).IsPullback t.f hB (∑ E ∈ T', Finsupp.single E (1 : ℤ)) ∧
          Disjoint T' S ∧
          DivisorWithCoeffs.IsSNC (t.f ≫ sX) (∑ E ∈ T' ∪ S, Finsupp.single E (1 : ℤ)) := by
  classical
  haveI : IsIntegral X := hX.toIsIntegral
  haveI := isSmoothVariety_triple t
  haveI : IsDominant t.f := (isBirationalMorphism_triple t).isDominant
  haveI := isProper_triple t
  haveI : CompactSpace t.Y := QuasiCompact.compactSpace_of_compactSpace t.f
  have hXn : IsNormalVariety k sX := ⟨inferInstance, inferInstance⟩
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := exists_polynomial_pullback_zeroDivisor_eq_sum_isSNC_of_isDominant
    (sX := sX) (f := t.f) hD s (fun y => hs (t.f y)) S hS
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨j₀, hj₀, -⟩ := hs x₀
  obtain ⟨Q₂, hQ₂, hσ⟩ := exists_polynomial_sum_smul_ne_zero sX s j₀ hj₀
  refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, fun c hc => ?_⟩
  rw [map_mul] at hc
  have hσc := hσ c (right_ne_zero_of_mul hc)
  refine ⟨hσc, ?_⟩
  have hB : ∀ Z : irreducibleComponents t.Y, t.f (componentGenericPoint t.Y Z) ∉
      (D.zeroDivisor (∑ i, scalarsToGlobalSections k sX (c i) • s i) hσc).supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant t.f _ Z
  have hZc : (D.zeroDivisor (∑ i, scalarsToGlobalSections k sX (c i) • s i) hσc).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hD
  obtain ⟨H', hH'⟩ := hZc.exists_isPullback hB
  obtain ⟨T', hT', hTS, hsnc, -⟩ := hQ₁' c (left_ne_zero_of_mul hc) hσc hB H' hH'
  subst hT'
  refine ⟨?_, hB, T', hH', hTS, hsnc⟩
  intro P hP
  by_contra hG
  obtain ⟨E, hEP, hiso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hXn
      (isNormalVariety_triple t) (isBirationalMorphism_triple t) P
  haveI := hiso
  have hcoeff := MMP.Positivity.coeff_eq_of_isPullback E P hEP hZc hH'
  rw [coeff_sum_single] at hcoeff
  have hET : E ∈ T' := by
    by_contra hE
    rw [if_neg hE] at hcoeff
    exact hP hcoeff.symm
  have hσE : t.sigma.coeff E = 1 := by
    refine t.coeff_sigma_eq_one_of_birationalInverseTransform (isBirationalMorphism_triple t) E ?_
    rw [coeff_birationalInverseTransform_of_map_eq hXn t.G (isNormalVariety_triple t)
      (isBirationalMorphism_triple t) E P hEP]
    exact hG
  exact Finset.disjoint_left.1 hTS hET (hSig E (by rw [hσE]; exact one_ne_zero))

open Classical in
/-- **A general member of a free system meets finitely many log resolutions transversally.** -/
private theorem exists_general_member
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : Mori.IsProjectiveVariety k sX) {J : Type*} [Finite J] (T : J → LogResolutionTriple sX)
    {D : Divisor X} (hD : D.IsCartier) {M : ℕ} (s : Fin (M + 1) → D.divisorialSubmodule ⊤)
    (hs : ∀ x : X, ∃ (i : Fin (M + 1)) (hi : s i ≠ 0), x ∉ (D.zeroDivisor (s i) hi).supp)
    (S : ∀ j, Finset (Mori.PrimeDivisor (T j).Y))
    (hS : ∀ j, DivisorWithCoeffs.IsSNC ((T j).f ≫ sX) (∑ E ∈ S j, Finsupp.single E (1 : ℤ)))
    (hSig : ∀ j E, (T j).sigma.coeff E ≠ 0 → E ∈ S j) :
    ∃ (σ : D.divisorialSubmodule ⊤) (hσ : σ ≠ 0), ∀ j,
      (∀ P, (D.zeroDivisor σ hσ).coeff P ≠ 0 → (T j).G.coeff P = 0) ∧
      ∃ (hB : ∀ Z : irreducibleComponents (T j).Y,
          (T j).f (componentGenericPoint (T j).Y Z) ∉ (D.zeroDivisor σ hσ).supp)
        (T' : Finset (Mori.PrimeDivisor (T j).Y)),
        (D.zeroDivisor σ hσ).IsPullback (T j).f hB (∑ E ∈ T', Finsupp.single E (1 : ℤ)) ∧
        Disjoint T' (S j) ∧
        DivisorWithCoeffs.IsSNC ((T j).f ≫ sX) (∑ E ∈ T' ∪ S j, Finsupp.single E (1 : ℤ)) := by
  haveI : IsIntegral X := hX.toIsIntegral
  haveI := Fintype.ofFinite J
  choose Q hQ0 hQ using fun j => bertini_triple hX (T j) hD s hs (S j) (hS j) (hSig j)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨j₀, hj₀, -⟩ := hs x₀
  obtain ⟨Q₂, hQ₂, hσ⟩ := exists_polynomial_sum_smul_ne_zero sX s j₀ hj₀
  have h0 : Q₂ * ∏ j, Q j ≠ 0 :=
    mul_ne_zero hQ₂ (Finset.prod_ne_zero_iff.2 fun j _ => hQ0 j)
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c (Q₂ * ∏ j, Q j) ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (MvPolynomial.funext fun c => by rw [h c, map_zero])
  rw [map_mul, map_prod] at hc
  have hcj : ∀ j, MvPolynomial.eval c (Q j) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hc) j (Finset.mem_univ j)
  have hσc := hσ c (left_ne_zero_of_mul hc)
  refine ⟨∑ i, scalarsToGlobalSections k sX (c i) • s i, hσc, fun j => ?_⟩
  obtain ⟨_, hG, hB, T', hpb, hdisj, hsnc⟩ := hQ j c (hcj j)
  exact ⟨hG, hB, T', hpb, hdisj, hsnc⟩

end Bertini

section Member

/-- A Cartier divisor with ample divisorial sheaf is ample over an affine base. -/
private theorem isRelativelyAmpleCartier_of_isAmple {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsAffine S] (f : X ⟶ S) {D : Divisor X} (hD : D.IsCartier)
    (hamp : haveI := hD.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X D.divisorialSheaf) :
    Flips.IsRelativelyAmpleCartier f D := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  refine ⟨hD, fun V hV => ?_⟩
  haveI : QuasiCompact f := quasiCompact_of_compactSpace f
  have hc : IsCompact (f ⁻¹' (V : Set S)) :=
    QuasiCompact.isCompact_preimage (f := f) V V.isOpen hV.isCompact
  haveI : IsIso (⊤ : X.Opens).ι := by
    rw [← Scheme.topIso_hom]; infer_instance
  exact Stacks.RelativeAmpleComposition.isAmple_restrict_of_le (le_top) _
    (Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso _ _ hamp)
    (isCompact_iff_compactSpace.1 hc)

open Classical in
/-- **One more general ample divisor.** Given the `π`-ample `ℚ`-divisor `A₀` and reduced snc
divisors `∑_{E ∈ S j}` on the resolutions `Y_j` containing `Σ_j`, there is an effective `π`-ample
Cartier divisor `H` and `n ≥ 2` with `(1/n) H ∼_{ℚ,U} A₀`, such that the pull-back of `H` to
`Y_j` is a reduced divisor with components outside `S j`, no component of `H` is a component of
`G_j`, and the sum of the pull-back and `∑_{E ∈ S j}` is snc. -/
private theorem exists_new_member
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian U] [CompactSpace U] [IsNormal U]
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) {J : Type*} [Finite J] (T : J → LogResolutionTriple sX)
    {M : Divisor U} (hM : Flips.IsRelativelyAmpleCartier sU M)
    {B : Divisor X} (hB : B.IsCartier)
    (eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj M.divisorialSheaf)
    {A₀ : QDivisor X} (hA₀π : IsRelativelyAmple π A₀.toRDivisor)
    (S : ∀ j, Finset (Mori.PrimeDivisor (T j).Y))
    (hS : ∀ j, DivisorWithCoeffs.IsSNC ((T j).f ≫ sX) (∑ E ∈ S j, Finsupp.single E (1 : ℤ)))
    (hSig : ∀ j E, (T j).sigma.coeff E ≠ 0 → E ∈ S j) :
    ∃ (n : ℕ) (H : Divisor X), 2 ≤ n ∧ H.IsEffective ∧ Flips.IsRelativelyAmpleCartier π H ∧
      RDivisor.QLinearlyEquivalentOver π ((((n : ℚ)⁻¹) • Divisor.toQDivisor H).toRDivisor)
        A₀.toRDivisor ∧
      ∀ j, (∀ P, H.coeff P ≠ 0 → (T j).G.coeff P = 0) ∧
        ∃ (hB : ∀ Z : irreducibleComponents (T j).Y,
            (T j).f (componentGenericPoint (T j).Y Z) ∉ H.supp)
          (T' : Finset (Mori.PrimeDivisor (T j).Y)),
          H.IsPullback (T j).f hB (∑ E ∈ T', Finsupp.single E (1 : ℤ)) ∧
          Disjoint T' (S j) ∧
          DivisorWithCoeffs.IsSNC ((T j).f ≫ sX) (∑ E ∈ T' ∪ S j, Finsupp.single E (1 : ℤ)) := by
  haveI : IsIntegral X := hX.toIsIntegral
  obtain ⟨c, Ac, ν, hc, hAc, hLc, hLa⟩ :=
    exists_nsmul_eq_isAmple_add_nsmul hX hU hπ hM hB eB hA₀π
  obtain ⟨N, D, hN, rfl, hDc, Mm, s, hs⟩ := exists_free_system hLc hLa 2
  obtain ⟨σ, hσ, hmain⟩ := exists_general_member hX T hDc s hs S hS hSig
  have hHc : ((N • (Ac + ν • B)).zeroDivisor σ hσ).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hDc
  set u := (Divisor.isUnit_sectionToRationalFunctions hσ).unit with hu
  have hH : (N • (Ac + ν • B)).zeroDivisor σ hσ = principalDivisor u + N • (Ac + ν • B) :=
    Divisor.zeroDivisor_eq _ σ hσ
  refine ⟨N * c, (N • (Ac + ν • B)).zeroDivisor σ hσ, by nlinarith, ?_, ?_, ?_,
    hmain⟩
  · exact DivisorWithCoeffs.isEffective_iff_nonneg.2 (Divisor.zeroDivisor_nonneg _ σ hσ)
  · haveI := hHc.isInvertibleModule_divisorialSheaf
    haveI := hDc.isInvertibleModule_divisorialSheaf
    have hDamp : Stacks.Ample.IsAmple X (N • (Ac + ν • B)).divisorialSheaf :=
      isAmple_nsmul' hLc hLa N (by omega)
    have hHamp : Stacks.Ample.IsAmple X ((N • (Ac + ν • B)).zeroDivisor σ hσ).divisorialSheaf :=
      (Stacks.RelativeVeryAmple.isAmple_congr _ _
        (Divisor.divisorialSheafMulIso (D := N • (Ac + ν • B))
          (D' := (N • (Ac + ν • B)).zeroDivisor σ hσ) u⁻¹ (fun E => by
            rw [hH, DivisorWithCoeffs.coeff_add, coeff_principalDivisor, PrimeDivisor.ord_inv]
            ring))).mp hDamp
    exact (isRelativelyAmpleCartier_of_isAmple sX hHc hHamp).of_spec π
  · refine ⟨1, 1, fun _ => (((N * c : ℕ) : ℚ))⁻¹, fun _ => u, fun _ => (ν : ℚ) / c, fun _ => B,
      fun _ => ⟨hB, M.divisorialSheaf, hM.1.isInvertibleModule_divisorialSheaf, ⟨eB⟩⟩, ?_⟩
    ext P
    have hcP := congrArg (fun D : Divisor X => DivisorWithCoeffs.coeff D P) hH
    have hAcP := congrArg (fun q : QDivisor X => DivisorWithCoeffs.coeff q P) hAc
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor,
      smul_eq_mul, nsmul_eq_mul, Divisor.coeff_toQDivisor] at hcP hAcP
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change DivisorWithCoeffs.coeff _ P = DivisorWithCoeffs.coeff _ P
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_smul, QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor,
      Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul]
    have hcP' : (((N • (Ac + ν • B)).zeroDivisor σ hσ).coeff P : ℝ) =
        (P.ord u : ℝ) + N * ((Ac.coeff P : ℝ) + ν * (B.coeff P : ℝ)) := by exact_mod_cast hcP
    have hAcP' : (Ac.coeff P : ℝ) = (c : ℝ) * ((A₀.coeff P : ℚ) : ℝ) := by exact_mod_cast hAcP
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    have hN0 : (N : ℝ) ≠ 0 := by
      have : 0 < N := by omega
      positivity
    push_cast
    rw [hcP', hAcP']
    field_simp
    ring

open Classical in
/-- A divisor all of whose coefficients are `0` or `1` is the sum of the prime divisors of its
support. -/
private theorem eq_sum_single_support {Y : Scheme.{u}} {D : Divisor Y}
    (h : ∀ P, D.coeff P = 0 ∨ D.coeff P = 1) :
    D = ∑ E ∈ D.support, Finsupp.single E (1 : ℤ) := by
  ext P
  change D.coeff P = DivisorWithCoeffs.coeff (∑ E ∈ D.support, Finsupp.single E (1 : ℤ) :
    Divisor Y) P
  rw [coeff_sum_single]
  by_cases hP : P ∈ D.support
  · rw [if_pos hP]
    rcases h P with h0 | h1
    · exact absurd h0 (Finsupp.mem_support_iff.1 hP)
    · exact h1
  · rw [if_neg hP]
    exact Finsupp.notMem_support_iff.1 hP

private instance tripleCompact {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [CompactSpace X] (t : LogResolutionTriple sX) : CompactSpace t.Y :=
  haveI := isProper_triple t
  QuasiCompact.compactSpace_of_compactSpace t.f

end Member

/-- **General ample `ℚ`-divisors exist.** Let `π : X ⟶ U` be a morphism of normal projective
varieties over an algebraically closed field `k` of characteristic zero, `T j = (f_j, Σ_j, G_j)`
finitely many triples on `X` and `A⁰_i` finitely many `π`-ample `ℚ`-Cartier `ℚ`-divisors on `X`.
Then there is a general family `A_i` of ample `ℚ`-divisors over `U` with respect to the triples
with `A_i ∼_{ℚ,U} A⁰_i` for every `i`. -/
@[mmp "lem_bcv_general_ample_exists"]
public theorem exists_isGeneralAmpleFamily_qLinearlyEquivalentOver
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsNormal U]
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {J : Type*} [Finite J] (T : J → LogResolutionTriple sX)
    {ι : Type*} [Fintype ι] (A₀ : ι → QDivisor X) (hA₀ : ∀ i, (A₀ i).IsQCartier)
    (hA₀π : ∀ i, IsRelativelyAmple π (A₀ i).toRDivisor) :
    ∃ A : ι → QDivisor X, IsGeneralAmpleFamily sX π T A ∧
      ∀ i, RDivisor.QLinearlyEquivalentOver π (A i).toRDivisor (A₀ i).toRDivisor := by
  classical
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsIntegral U := hU.toIsIntegral
  haveI : LocallyOfFiniteType sU := hU.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  obtain ⟨M, hM, hξ⟩ :=
    MMP.Mori.IsQuasiProjectiveVariety.exists_isRelativelyAmpleCartier_notMem_supp
      (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sU)
      (π (genericPoint X))
  have hBcond : ∀ Zc : irreducibleComponents X,
      π (componentGenericPoint X Zc) ∉ M.supp := fun Zc => by
    rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint]
    exact hξ
  have hMc : M.IsCartier := hM.1
  have hBc : (M.pullback hMc hBcond).IsCartier := hMc.isCartier_pullback π hBcond
  obtain ⟨eB⟩ := Divisor.nonempty_divisorialSheaf_pullback_iso hMc π hBcond
  have key : ∀ s : Finset ι, ∃ (n : ι → ℕ) (H : ι → Divisor X)
      (H' : ∀ j, ι → Divisor (T j).Y),
      (∀ i ∈ s, 2 ≤ n i) ∧ (∀ i ∈ s, (H i).IsEffective) ∧
      (∀ i ∈ s, Flips.IsRelativelyAmpleCartier π (H i)) ∧
      (∀ i ∈ s, RDivisor.QLinearlyEquivalentOver π
        ((((n i : ℚ)⁻¹) • Divisor.toQDivisor (H i)).toRDivisor) (A₀ i).toRDivisor) ∧
      ∀ j, (∀ i ∈ s, ∀ P, (H i).coeff P ≠ 0 → (T j).G.coeff P = 0) ∧
        (∀ i ∈ s, ∃ hB : ∀ Z : irreducibleComponents (T j).Y,
            (T j).f (componentGenericPoint (T j).Y Z) ∉ (H i).supp,
          (H i).IsPullback (T j).f hB (H' j i)) ∧
        (∀ i ∈ s, ∃ Tt : Finset (Mori.PrimeDivisor (T j).Y),
          H' j i = ∑ E ∈ Tt, Finsupp.single E (1 : ℤ)) ∧
        (∀ i ∈ s, ∀ E, (H' j i).coeff E ≠ 0 → (T j).sigma.coeff E = 0) ∧
        IsSNCDivisor ((T j).f ≫ sX) ((∑ i ∈ s, H' j i) + (T j).sigma) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 2, fun _ => 0, fun _ _ => 0, by simp, by simp, by simp, by simp,
        fun j => ⟨by simp, by simp, by simp, by simp, ?_⟩⟩
      simpa using (T j).isSNCDivisor_sigma
    | insert a s ha ih =>
      obtain ⟨n, H, H', h2, heff, hamp, hqlin, hj⟩ := ih
      have hne : ∀ i ∈ s, i ≠ a := fun i hi h => ha (h ▸ hi)
      set S : ∀ j, Finset (Mori.PrimeDivisor (T j).Y) :=
        fun j => ((∑ i ∈ s, H' j i) + (T j).sigma).support with hSdef
      have htot : ∀ j, ((∑ i ∈ s, H' j i) + (T j).sigma) =
          ∑ E ∈ S j, Finsupp.single E (1 : ℤ) := fun j =>
        eq_sum_single_support (hj j).2.2.2.2.1
      have hS : ∀ j, DivisorWithCoeffs.IsSNC ((T j).f ≫ sX)
          (∑ E ∈ S j, Finsupp.single E (1 : ℤ)) := fun j => by
        have h := MMP.Flips.IsSNCDivisor.isSNC (k := k) (T j).isLogResolution.2.1
          (T j).isLogResolution.2.2.1 (hj j).2.2.2.2
        rwa [htot j] at h
      have hSig : ∀ j E, (T j).sigma.coeff E ≠ 0 → E ∈ S j := fun j E hE => by
        have hnn : ∀ i ∈ s, 0 ≤ (H' j i).coeff E := fun i hi => by
          obtain ⟨Tt, hTt⟩ := (hj j).2.2.1 i hi
          rw [hTt, coeff_sum_single]
          split_ifs <;> norm_num
        have hsig : 0 ≤ (T j).sigma.coeff E := by
          rcases (T j).isSNCDivisor_sigma.1 E with h | h <;> omega
        have hsum : ((∑ i ∈ s, H' j i) + (T j).sigma).coeff E =
            ∑ i ∈ s, (H' j i).coeff E + (T j).sigma.coeff E := by
          rw [DivisorWithCoeffs.coeff_add]
          congr 1
          change (∑ i ∈ s, H' j i) E = _
          rw [Finsupp.finset_sum_apply]
          rfl
        rw [hSdef]
        refine Finsupp.mem_support_iff.2 ?_
        change ((∑ i ∈ s, H' j i) + (T j).sigma).coeff E ≠ 0
        rw [hsum]
        have := Finset.sum_nonneg hnn
        omega
      obtain ⟨n₀, H₀, hn₀, heff₀, hamp₀, hq₀, hnew⟩ :=
        exists_new_member hX hU hπ T hM hBc eB (hA₀π a) S hS hSig
      choose hG hB T' hpb hdisj hsnc using hnew
      refine ⟨Function.update n a n₀, Function.update H a H₀,
        fun j => Function.update (H' j) a (∑ E ∈ T' j, Finsupp.single E (1 : ℤ)),
        ?_, ?_, ?_, ?_, fun j => ?_⟩
      · intro i hi
        obtain rfl | hi := Finset.mem_insert.1 hi
        · rw [Function.update_self]; exact hn₀
        · rw [Function.update_of_ne (hne i hi)]; exact h2 i hi
      · intro i hi
        obtain rfl | hi := Finset.mem_insert.1 hi
        · rw [Function.update_self]; exact heff₀
        · rw [Function.update_of_ne (hne i hi)]; exact heff i hi
      · intro i hi
        obtain rfl | hi := Finset.mem_insert.1 hi
        · rw [Function.update_self]; exact hamp₀
        · rw [Function.update_of_ne (hne i hi)]; exact hamp i hi
      · intro i hi
        obtain rfl | hi := Finset.mem_insert.1 hi
        · rw [Function.update_self, Function.update_self]; exact hq₀
        · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne i hi)]
          exact hqlin i hi
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          obtain rfl | hi := Finset.mem_insert.1 hi
          · rw [Function.update_self]; exact hG j
          · rw [Function.update_of_ne (hne i hi)]; exact (hj j).1 i hi
        · intro i hi
          obtain rfl | hi := Finset.mem_insert.1 hi
          · beta_reduce
            rw [Function.update_self, Function.update_self]; exact ⟨hB j, hpb j⟩
          · beta_reduce
            rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne i hi)]
            exact (hj j).2.1 i hi
        · intro i hi
          obtain rfl | hi := Finset.mem_insert.1 hi
          · beta_reduce
            rw [Function.update_self]; exact ⟨T' j, rfl⟩
          · beta_reduce
            rw [Function.update_of_ne (hne i hi)]; exact (hj j).2.2.1 i hi
        · intro i hi E hE
          obtain rfl | hi := Finset.mem_insert.1 hi
          · beta_reduce at hE
            rw [Function.update_self, coeff_sum_single] at hE
            by_contra hσ
            have hET : E ∈ T' j := by
              by_contra h
              exact hE (if_neg h)
            exact Finset.disjoint_left.1 (hdisj j) hET (hSig j E hσ)
          · beta_reduce at hE
            rw [Function.update_of_ne (hne i hi)] at hE
            exact (hj j).2.2.2.1 i hi E hE
        · have hsum_s : ∑ i ∈ s, Function.update (H' j) a
              (∑ E ∈ T' j, Finsupp.single E (1 : ℤ)) i = ∑ i ∈ s, H' j i :=
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (hne i hi) _ _
          have hsum : (∑ i ∈ insert a s, Function.update (H' j) a
              (∑ E ∈ T' j, Finsupp.single E (1 : ℤ)) i) + (T j).sigma =
              ∑ E ∈ T' j ∪ S j, Finsupp.single E (1 : ℤ) := by
            rw [Finset.sum_insert ha, Function.update_self, hsum_s, add_assoc, htot j,
              Finset.sum_union (hdisj j)]
          rw [hsum]
          exact ⟨fun P => by rw [coeff_sum_single]; split_ifs <;> simp, (hsnc j).1,
            fun p _ => (hsnc j).2 p⟩
  obtain ⟨n, H, H', h2, heff, hamp, hqlin, hj⟩ := key Finset.univ
  refine ⟨fun i => ((n i : ℚ)⁻¹) • Divisor.toQDivisor (H i), ⟨n, H, fun i => h2 i (Finset.mem_univ i),
    fun i => heff i (Finset.mem_univ i), fun i => hamp i (Finset.mem_univ i), fun i => rfl,
    fun j => ⟨fun i P hP => (hj j).1 i (Finset.mem_univ i) P hP, ?_⟩⟩,
    fun i => hqlin i (Finset.mem_univ i)⟩
  refine ⟨H' j, fun i => (hj j).2.1 i (Finset.mem_univ i), fun i P hP hex => ?_, (hj j).2.2.2.2⟩
  have h0 := (hj j).2.2.2.1 i (Finset.mem_univ i) P hP
  have h1 := (T j).coeff_sigma_eq_one_of_isExceptional P hex
  rw [h0] at h1
  exact zero_ne_one h1

end MMP.BCHM
