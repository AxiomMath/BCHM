module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleDivisor
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.ContainsGeneralAmple
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.Topology.VeryGeneral
public import MMP.AlgebraicGeometry.Variety.NotCountableUnionClosed
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierRelativelyAmple
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierAvoidingPoint
public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Positivity.RationalAmpleCombination
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafCartierComparison
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Positivity.RelativeAmplePullbackTwist
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Positivity.VeryAmpleMultiple
public import MMP.AlgebraicGeometry.Positivity.NefBigOfAmpleApproximation
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback

/-!
# A set containing every general ample divisor contains a general one for given triples

Let `U` be a normal projective variety over an uncountable algebraically closed field `k` of
characteristic zero, `π : T ⟶ U` a projective morphism from a normal variety `T`, `(f_j, Σ_j, G_j)`
finitely many triples on `T` (`BCHM.LogResolutionTriple`), `C` a `π`-ample `ℚ`-Cartier `ℚ`-divisor
on `T`, and `𝒜` a set of `ℚ`-divisors on `T` containing every general ample `ℚ`-divisor
(`BCHM.ContainsGeneralAmple`). Then some `C_* ∈ 𝒜` is a general ample `ℚ`-divisor over `U` with
respect to the triples (`BCHM.IsGeneralAmpleDivisor`) with `C_* ∼_{ℚ,U} C`.

The divisor `C_*` is `(1 / m) A'` for a very general member `A'` of a free very ample complete
linear system `|H|`, `H = N (c C + ν π^* M)` with `M` ample on `U`, and `m = N c`: membership in
`𝒜` holds off countably many proper closed subsets of `|H|`, Bertini's theorem gives the snc
conditions on a dense open subset, and over an uncountable field these two sets meet in a closed
point.

## Main results

* `BCHM.ContainsGeneralAmple.exists_mem_isGeneralAmpleDivisor`: a set of `ℚ`-divisors
  containing every general ample `ℚ`-divisor contains a general ample `ℚ`-divisor over `U` with
  respect to the triples that is `ℚ`-linearly equivalent over `U` to `C`.

## Implementation notes

[BCHM] works over `ℂ` with a single triple. Here the field is any uncountable algebraically
closed field of characteristic zero: characteristic zero and algebraic closedness are the setting
of Bertini's theorem for simple normal crossings, and uncountability is what makes a very general
subset of `|H|` nonempty. Without it the statement fails: over a countable field and for `T` of
positive dimension, the empty set contains every general ample `ℚ`-divisor, since every closed
point of `|H|` is then a proper closed subset and there are countably many. The triples are
indexed by any finite type; a single triple is the case of `Unit`.

The varieties are varieties over `k` through structure morphisms `s_T`, `s_U`, and `π` is a
morphism over `k`, `π ≫ s_U = s_T`. Of the conditions making `T` a normal variety, integrality
and normality are assumed; finite type and separatedness over `k` follow from the projectivity of
`π` and of `U`. That `C` is `π`-ample is `Flips.IsRelativelyAmple` applied to its image as an
`ℝ`-divisor, and `∼_{ℚ,U}` is `Mori.RDivisor.QLinearlyEquivalentOver` applied to the images as
`ℝ`-divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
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
    (fun P j => ((L j).coeff P : ℚ)) (fun P => A.coeff P) r hr (by exact_mod_cast hcoeff)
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
  constructor
  · intro hy
    have h3 : y ∈ Stacks.SheafOfModules.nonvanishingLocus D.divisorialSheaf s' := by
      rwa [h2, e]
    rw [← hev]
    rwa [h] at h3
  · intro hyZ
    have h3 : y ∈ Stacks.SheafOfModules.nonvanishingLocus D.divisorialSheaf s' := by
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

/-- `𝒪_X(nH) ≅ 𝒪_X(H)^{⊗ n}` for a Cartier divisor `H` and `n ≥ 1`. -/
private theorem nonempty_divisorialSheaf_nsmul_iso {H : Divisor X} (hH : H.IsCartier) {n : ℕ}
    (hn : 1 ≤ n) :
    haveI := hH.isInvertibleModule_divisorialSheaf
    Nonempty ((n • H).divisorialSheaf ≅ tensorPowModule X H.divisorialSheaf (n : ℤ)) := by
  have := hH.isInvertibleModule_divisorialSheaf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e⟩ := nonempty_divisorialSheaf_nsmul_add_iso hH hH m
  exact ⟨eqToIso (by rw [succ_nsmul]) ≪≫ e ≪≫
    tensorModulesMapIso X (tensorPowModuleOneIso X _).symm (Iso.refl _) ≪≫
    tensorPowModuleAddIso X _ 1 (m : ℤ) ≪≫ tensorPowModuleCongr X _ (by push_cast; ring)⟩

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

/-- **Very ample multiples.** On a proper scheme over a field `k`, the multiples `νH` of an ample
Cartier divisor `H` have very ample sheaf `𝒪_X(νH)` for `ν ≫ 0`. -/
private theorem eventually_isVeryAmple_nsmul {k : Type u} [Field k] {sX : X ⟶ Spec (.of k)}
    [IsProper sX] [LocallyOfFiniteType sX] {H : Divisor X} {hH : H.IsCartier}
    (h : H.IsAmple hH) :
    ∀ᶠ ν : ℕ in Filter.atTop,
      letI : X.Over (Spec (.of k)) := ⟨sX⟩
      MMP.Intersection.IsVeryAmple k (ν • H).divisorialSheaf := by
  letI : X.Over (Spec (.of k)) := ⟨sX⟩
  haveI : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper sX)
  haveI : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType sX)
  have := hH.isInvertibleModule_divisorialSheaf
  have htfae := Stacks.AmpleRelativeFiniteType.tfae_six (X ↘ Spec (.of k)) H.divisorialSheaf
  obtain ⟨d₀, hd₀1, hd₀⟩ := (htfae.out 1 6).1 h
  rw [Filter.eventually_atTop]
  refine ⟨d₀, fun ν hν => ?_⟩
  obtain ⟨e⟩ := nonempty_divisorialSheaf_nsmul_iso hH (n := ν) (by omega)
  exact MMP.Resolution.Bridges.isVeryAmple_of_hasImmersionTwistOver k _ _ e (hd₀ ν hν)

end Serre

section Bertini

private theorem triple_isLocallyNoetherian_and_isNormal {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (t : LogResolutionTriple sX) : IsLocallyNoetherian t.Y ∧ IsNormal t.Y :=
  MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
    t.isLogResolution.2.2.1

private instance tripleLN {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (t : LogResolutionTriple sX) : IsLocallyNoetherian t.Y :=
  (triple_isLocallyNoetherian_and_isNormal t).1

private instance tripleN {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (t : LogResolutionTriple sX) : IsNormal t.Y :=
  (triple_isLocallyNoetherian_and_isNormal t).2

private theorem isSmoothVariety_of_isSmoothScheme' {k : Type u} [Field k] {Y : Scheme.{u}}
    {g : Y ⟶ Spec (.of k)} (hv : AlgebraicGeometry.IsVariety k g) (hsm : IsSmoothScheme g) :
    IsSmoothVariety k g := by
  haveI := hv
  haveI : LocallyOfFiniteType g := hv.toLocallyOfFiniteType
  exact { toIsVariety := hv
          toSmooth := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
            rw [← smoothLocus_eq_smoothLocus]
            exact hsm) }

private theorem triple_isSmoothVariety {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (t : LogResolutionTriple sX) : IsSmoothVariety k (t.f ≫ sX) :=
  isSmoothVariety_of_isSmoothScheme' t.isLogResolution.2.1 t.isLogResolution.2.2.1

private theorem triple_isBirationalMorphism {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (t : LogResolutionTriple sX) : IsBirationalMorphism t.f :=
  t.isLogResolution.2.2.2.2.1

private theorem triple_isProper {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (t : LogResolutionTriple sX) : IsProper t.f :=
  t.isLogResolution.2.2.2.1

private theorem triple_isNormalVariety {k : Type u} [Field k] {X : Scheme.{u}}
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
  haveI := triple_isSmoothVariety t
  haveI : IsDominant t.f := (triple_isBirationalMorphism t).isDominant
  haveI := triple_isProper t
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
      (triple_isNormalVariety t) (triple_isBirationalMorphism t) P
  haveI := hiso
  have hcoeff := MMP.Positivity.coeff_eq_of_isPullback E P hEP hZc hH'
  rw [coeff_sum_single] at hcoeff
  have hET : E ∈ T' := by
    by_contra hE
    rw [if_neg hE] at hcoeff
    exact hP hcoeff.symm
  have hσE : t.sigma.coeff E = 1 := by
    refine t.coeff_sigma_eq_one_of_birationalInverseTransform
      (triple_isBirationalMorphism t) E ?_
    rw [coeff_birationalInverseTransform_of_map_eq hXn t.G (triple_isNormalVariety t)
      (triple_isBirationalMorphism t) E P hEP]
    exact hG
  exact Finset.disjoint_left.1 hTS hET (hSig E (by rw [hσE]; exact one_ne_zero))

open Classical in
/-- **A general member of a system meets finitely many log resolutions transversally** (in the
form of a nonzero polynomial in the coefficients). -/
private theorem exists_polynomial_general_member
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : Mori.IsProjectiveVariety k sX) {J : Type*} [Finite J] (T : J → LogResolutionTriple sX)
    {D : Divisor X} (hD : D.IsCartier) {M : ℕ} (s : Fin (M + 1) → D.divisorialSubmodule ⊤)
    (hs : ∀ x : X, ∃ (i : Fin (M + 1)) (hi : s i ≠ 0), x ∉ (D.zeroDivisor (s i) hi).supp)
    (S : ∀ j, Finset (Mori.PrimeDivisor (T j).Y))
    (hS : ∀ j, DivisorWithCoeffs.IsSNC ((T j).f ≫ sX) (∑ E ∈ S j, Finsupp.single E (1 : ℤ)))
    (hSig : ∀ j E, (T j).sigma.coeff E ≠ 0 → E ∈ S j) :
    ∃ Q : MvPolynomial (Fin (M + 1)) k, Q ≠ 0 ∧ ∀ c : Fin (M + 1) → k,
      MvPolynomial.eval c Q ≠ 0 → ∀ (σ : D.divisorialSubmodule ⊤) (hσ : σ ≠ 0),
      (∑ i, scalarsToGlobalSections k sX (c i) • s i = σ) → ∀ j,
      (∀ P, (D.zeroDivisor σ hσ).coeff P ≠ 0 → (T j).G.coeff P = 0) ∧
      ∃ (hB : ∀ Z : irreducibleComponents (T j).Y,
          (T j).f (componentGenericPoint (T j).Y Z) ∉ (D.zeroDivisor σ hσ).supp)
        (T' : Finset (Mori.PrimeDivisor (T j).Y)),
        (D.zeroDivisor σ hσ).IsPullback (T j).f hB (∑ E ∈ T', Finsupp.single E (1 : ℤ)) ∧
        Disjoint T' (S j) ∧
        DivisorWithCoeffs.IsSNC ((T j).f ≫ sX) (∑ E ∈ T' ∪ S j, Finsupp.single E (1 : ℤ)) := by
  haveI := Fintype.ofFinite J
  choose Q hQ0 hQ using fun j => bertini_triple hX (T j) hD s hs (S j) (hS j) (hSig j)
  refine ⟨∏ j, Q j, Finset.prod_ne_zero_iff.2 fun j _ => hQ0 j, fun c hc σ hσ hσc j => ?_⟩
  rw [map_prod] at hc
  have hcj := Finset.prod_ne_zero_iff.1 hc j (Finset.mem_univ j)
  obtain ⟨_, hG, hB, T', hpb, hdisj, hsnc⟩ := hQ j c hcj
  subst hσc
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
  haveI := triple_isProper t
  QuasiCompact.compactSpace_of_compactSpace t.f

end Member

section Sections

private theorem scalarsToGlobalSections_eq_appLE' {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) :
    scalarsToGlobalSections k sX =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom := by
  have : sX.appLE ⊤ ⊤ (by simp) = sX.appTop := by
    simp [Scheme.Hom.appLE]
    exact Category.comp_id _
  rw [this]
  rfl

/-- The global sections of `𝒪_X(D)`, `D` Cartier on a proper `k`-scheme, are finite over `k`. -/
private theorem finite_divisorialSubmodule_top' {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (sX : X ⟶ Spec (.of k)) [IsProper sX] [CompactSpace X]
    {D : Divisor X} (hD : D.IsCartier) :
    letI := Module.compHom (D.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX);
    Module.Finite k (D.divisorialSubmodule ⊤) := by
  have := hD.isInvertibleModule_divisorialSheaf
  have := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k sX
    D.divisorialSheaf 1
  have := finiteDimensional_cohomologyOverField_of_isProper k sX D.divisorialSheaf 0
  have e := (cohomologyOverFieldZeroLinearIso k sX D.divisorialSheaf).toLinearEquiv
  have key : ∀ ψ : k →+* Γ(X, ⊤),
      ψ = ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom →
        (letI := Module.compHom (D.divisorialSubmodule ⊤) ψ;
          Module.Finite k (D.divisorialSubmodule ⊤)) := by
    rintro ψ rfl
    have := Module.Finite.equiv e
    exact this
  exact key _ (scalarsToGlobalSections_eq_appLE' sX)

/-- If a sum of sections does not vanish at `x`, one of the summands does not vanish at `x`. -/
private theorem exists_mem_nonvanishingLocus_of_sum {X : Scheme.{u}} (M : X.Modules) {ι : Type*}
    (S : Finset ι) (t : ι → Γ(M, ⊤)) {x : X}
    (hx : x ∈ Stacks.Ample.nonvanishingLocus M (∑ j ∈ S, t j)) :
    ∃ j ∈ S, x ∈ Stacks.Ample.nonvanishingLocus M (t j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Stacks.Ample.nonvanishingLocus_zero] at hx
    exact absurd hx (Set.notMem_empty x)
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at hx
    rcases Stacks.Ample.nonvanishingLocus_add_subset M _ _ hx with h | h
    · exact ⟨a, Finset.mem_insert_self a S, h⟩
    · obtain ⟨j, hj, hxj⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, hxj⟩

/-- If the sections `s i` of `𝒪_X(D)` have no common zero and `b` is a basis of `H⁰(X, 𝒪_X(D))`,
then so does `b`. -/
private theorem exists_basis_forall_notMem_supp {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {D : Divisor X} (hD : D.IsCartier) {n : ℕ} (s : Fin n → D.divisorialSubmodule ⊤)
    (hs : haveI := hD.isInvertibleModule_divisorialSheaf
      ∀ x : X, ∃ i, x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X D.divisorialSheaf (s i))
    {ι : Type} [Fintype ι]
    (b : letI := Module.compHom (D.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX)
      Module.Basis ι k (D.divisorialSubmodule ⊤)) (x : X) :
    letI := Module.compHom (D.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX)
    ∃ (i : ι) (hi : b i ≠ 0), x ∉ (D.zeroDivisor (b i) hi).supp := by
  letI := Module.compHom (D.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX)
  haveI := hD.isInvertibleModule_divisorialSheaf
  obtain ⟨i, hi⟩ := hs x
  let t : ι → Γ(D.divisorialSheaf, ⊤) := fun j =>
    scalarsToGlobalSections k sX (b.repr (s i) j) • b j
  have ht : (∑ j ∈ Finset.univ, t j) = s i := b.sum_repr (s i)
  have hx : x ∈ Stacks.Ample.nonvanishingLocus D.divisorialSheaf (∑ j ∈ Finset.univ, t j) := by
    rw [ht]
    exact hi
  obtain ⟨j, -, hj⟩ := exists_mem_nonvanishingLocus_of_sum D.divisorialSheaf Finset.univ t hx
  have hj' := Stacks.Ample.nonvanishingLocus_smul_subset D.divisorialSheaf
    (scalarsToGlobalSections k sX (b.repr (s i) j)) (b j) hj
  exact ⟨j, b.ne_zero j, notMem_supp_of_mem_nonvanishingOpen D hD (b j) (b.ne_zero j) x hj'⟩

end Sections

section VeryGeneral

open MvPolynomial

private theorem eval_mul_of_isHomogeneous {k : Type*} [CommSemiring k] {ι : Type*} [Fintype ι]
    {φ : MvPolynomial ι k} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (a : k) (x : ι → k) :
    eval (fun i => a * x i) φ = a ^ n * eval x φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : (∑ i ∈ d.support, d i) = n := by
    have := hφ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem exists_ne_zero_eval_mul_ne_zero {k : Type*} [Field k] [Infinite k] {ι : Type*}
    [Fintype ι] (Q : MvPolynomial ι k) (d : ℕ) (x : ι → k)
    (hx : eval x (homogeneousComponent d Q) ≠ 0) :
    ∃ a : k, a ≠ 0 ∧ eval (fun i => a * x i) Q ≠ 0 := by
  classical
  set f : Polynomial k := ∑ j ∈ Finset.range (Q.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j Q)) * Polynomial.X ^ j with hf
  have hev : ∀ a : k, f.eval a = eval (fun i => a * x i) Q := by
    intro a
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
    simp only [hf, Polynomial.eval_finset_sum, map_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous j Q) a x]
    ring
  have hdle : d ≤ Q.totalDegree := by
    by_contra h
    push Not at h
    apply hx
    rw [homogeneousComponent_eq_zero d Q h, map_zero]
  have hcoeff : f.coeff d = eval x (homogeneousComponent d Q) := by
    simp only [hf, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hf0 : f ≠ 0 := fun h => hx (by rw [← hcoeff, h]; simp)
  obtain ⟨a, ha⟩ : ∃ a, (f * Polynomial.X).eval a ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hf0 Polynomial.X_ne_zero (Polynomial.funext fun a => by simpa using h a)
  rw [Polynomial.eval_mul, Polynomial.eval_X] at ha
  exact ⟨a, right_ne_zero_of_mul ha, by rw [← hev]; exact left_ne_zero_of_mul ha⟩

private theorem mapEquiv_mk {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (e : A ≃ₗ[K] B) (v : A) (hv : v ≠ 0) :
    Projectivization.mapEquiv e (Projectivization.mk K v hv) =
      Projectivization.mk K (e v) (by simpa using hv) :=
  Projectivization.map_mk (e : A →ₗ[K] B) e.injective v hv

/-- Evaluating the polynomial function `z` of a homogeneous polynomial at a vector. -/
private theorem lift_eval_equivMvPolynomial_symm {k : Type u} [Field k] {W : Type u}
    [AddCommGroup W] [Module k W] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k W) (w : W) (Q : MvPolynomial ι k) :
    SymmetricAlgebra.lift (Module.Dual.eval k W w)
      ((SymmetricAlgebra.equivMvPolynomial b.dualBasis).symm Q) =
      MvPolynomial.eval (fun i => b.repr w i) Q := by
  have h : (SymmetricAlgebra.lift (Module.Dual.eval k W w)).comp
      (SymmetricAlgebra.equivMvPolynomial b.dualBasis).symm.toAlgHom =
      MvPolynomial.aeval (fun i => b.repr w i) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [SymmetricAlgebra.equivMvPolynomial_symm_X]
  have := DFunLike.congr_fun h Q
  simpa using this

open ProjectiveSpaceOfModule in
/-- **A very general closed point of `|H|` avoids the zero set of a nonzero polynomial.** Let `W`
be a finite-dimensional vector space over an uncountable algebraically closed field `k` with basis
`b`, and `Q` a nonzero polynomial in the coordinates. Outside countably many proper closed subsets
of `ℙ(W) = Proj Sym W^∨` there is a closed point `p` such that, for every representative `σ` of the
line `p`, some multiple `aσ` has `Q(aσ) ≠ 0`. -/
private theorem exists_closedPoint_forall_exists_eval_ne_zero
    {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k] {W : Type u} [AddCommGroup W]
    [Module k W] [Module.Finite k W] {ι : Type} [Fintype ι] [Nonempty ι]
    (b : Module.Basis ι k W) (Q : MvPolynomial ι k) (hQ : Q ≠ 0)
    (Z : ℕ → Set (projectiveSpaceOfModule k (Module.Dual k W))) (hZ : ∀ i, IsClosed (Z i))
    (hZ' : ∀ i, Z i ≠ Set.univ) :
    ∃ (p : projectiveSpaceOfModule k (Module.Dual k W)) (hp : IsClosed {p}), (∀ i, p ∉ Z i) ∧
      ∃ (σ : W) (hσ : σ ≠ 0),
        Projectivization.mapEquiv (Module.evalEquiv k W).symm
          ((closedPointsEquivDual k _).symm ⟨p, hp⟩) = Projectivization.mk k σ hσ ∧
        ∃ a : k, a ≠ 0 ∧ MvPolynomial.eval (fun i => a * b.repr σ i) Q ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d Q ≠ 0 := by
    contrapose! hQ
    rw [← MvPolynomial.sum_homogeneousComponent Q]
    exact Finset.sum_eq_zero fun i _ => hQ i
  set V := Module.Dual k W with hV
  set Qd := homogeneousComponent d Q with hQd
  set z : SymmetricAlgebra k V := (SymmetricAlgebra.equivMvPolynomial b.dualBasis).symm Qd
    with hzdef
  have hz : z ∈ SymPow.symmetricPower d k V := by
    let x := (SymPow.symmetricPowerEquivHomogeneousSubmodule b.dualBasis d).symm
      ⟨Qd, homogeneousComponent_mem d Q⟩
    have h1 := SymPow.coe_symmetricPowerEquivHomogeneousSubmodule_apply b.dualBasis d x
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 : (x : SymmetricAlgebra k V) = z := by
      rw [hzdef, AlgEquiv.eq_symm_apply]
      exact h1.symm
    rw [← h2]
    exact x.2
  have hevne : ∀ w : W, w ≠ 0 → Module.Dual.eval k W w ≠ 0 := fun w hw h0 =>
    hw ((Module.evalEquiv k W).injective (by simpa using h0))
  have hbasic : ∀ (w : W) (hw : w ≠ 0),
      linearFunctionalPoint k V (Module.Dual.eval k W w) (hevne w hw) ∈
        Proj.basicOpen (fun n => SymPow.symmetricPower n k V) z ↔
      eval (fun i => b.repr w i) Qd ≠ 0 := by
    intro w hw
    rw [Proj.mem_basicOpen, linearFunctionalPoint_mem,
      SymPow.symAlgMap_eq_zero_iff_lift_eq_zero _ hz, hzdef, lift_eval_equivMvPolynomial_symm]
  let Z' : Set (projectiveSpaceOfModule k V) :=
    (Proj.basicOpen (fun n => SymPow.symmetricPower n k V) z : Set _)ᶜ
  have hZ'c : IsClosed Z' := (Proj.basicOpen _ z).isOpen.isClosed_compl
  have hZ'u : Z' ≠ Set.univ := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    obtain ⟨x, hx⟩ : ∃ x : ι → k, eval x (Qd * X i0) ≠ 0 := by
      by_contra h
      push Not at h
      exact mul_ne_zero hd (X_ne_zero i0) (MvPolynomial.funext fun x => by simpa using h x)
    rw [_root_.map_mul, MvPolynomial.eval_X] at hx
    set w : W := ∑ i, x i • b i with hw
    have hrepr : ∀ i, b.repr w i = x i := fun i => by
      rw [hw]; exact congrFun (b.repr_sum_self x) i
    have hw0 : w ≠ 0 := fun h0 => by
      have := hrepr i0
      rw [h0] at this
      simp at this
      exact right_ne_zero_of_mul hx this.symm
    have hq : eval (fun i => b.repr w i) Qd ≠ 0 := by
      simp only [hrepr]
      exact left_ne_zero_of_mul hx
    intro h
    have := (hbasic w hw0).2 hq
    have h' : linearFunctionalPoint k V (Module.Dual.eval k W w) (hevne w hw0) ∈ Z' := by
      rw [h]; trivial
    exact h' this
  haveI : FiniteDimensional k V := inferInstance
  have hfr0 : 0 < Module.finrank k W := by
    rw [Module.finrank_eq_card_basis b]
    exact Fintype.card_pos
  have hfr : Module.finrank k V = (Module.finrank k W - 1) + 1 := by
    rw [Subspace.dual_finrank_eq]
    omega
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k)
    (by rw [Subspace.dual_finrank_eq]; exact hfr0)
  haveI : IrreducibleSpace (projectiveSpaceOfModule k V) :=
    irreducibleSpace_projectiveSpaceOfModule_of_finrank_eq k V hfr
  let Zf : ℕ → Set (projectiveSpaceOfModule k V) := fun n => Nat.casesOn n Z' Z
  obtain ⟨p, hpc, hp⟩ := Scheme.exists_mem_closedPoints_forall_notMem
    (projectiveSpaceOfModuleToSpec k V) Zf
    (fun n => by cases n with
      | zero => exact hZ'c
      | succ i => exact hZ i)
    (fun n => by cases n with
      | zero => exact hZ'u
      | succ i => exact hZ' i)
  refine ⟨p, hpc, fun i => hp (i + 1), ?_⟩
  have hp0 : p ∈ Proj.basicOpen (fun n => SymPow.symmetricPower n k V) z := by
    by_contra h
    exact hp 0 h
  set q := (closedPointsEquivDual k V).symm ⟨p, hpc⟩ with hq
  obtain ⟨σ, hσ, hσq⟩ : ∃ (σ : W) (hσ : σ ≠ 0),
      Projectivization.mapEquiv (Module.evalEquiv k W).symm q = Projectivization.mk k σ hσ :=
    ⟨_, Projectivization.rep_nonzero _, (Projectivization.mk_rep _).symm⟩
  refine ⟨σ, hσ, hσq, ?_⟩
  have hσe : Module.evalEquiv k W σ ≠ 0 := fun h =>
    hσ ((Module.evalEquiv k W).map_eq_zero_iff.mp h)
  have hq' : q = Projectivization.mk k (Module.evalEquiv k W σ) hσe := by
    apply (Projectivization.mapEquiv (Module.evalEquiv k W).symm).injective
    rw [hσq, mapEquiv_mk]
    exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by
      simp only [one_smul]
      exact (Module.evalEquiv k W).symm_apply_apply σ⟩
  have hpq : p = linearFunctionalPoint k V (Module.Dual.eval k W σ) (hevne σ hσ) := by
    have h1 : (closedPointsEquivDual k V q : projectiveSpaceOfModule k V) = p := by
      rw [hq]; simp
    rw [← h1, hq']
    exact closedPointOfDual_mk k V _ hσe
  rw [hpq] at hp0
  exact exists_ne_zero_eval_mul_ne_zero Q d (fun i => b.repr σ i) ((hbasic σ hσ).1 hp0)

end VeryGeneral

section Core

open Classical in
/-- **A very general member of a free very ample system.** For an ample Cartier divisor `L`, some
multiple `N L` (`N ≥ 2`) has a section `σ` whose divisor of zeros satisfies `(1 / (N c)) (σ)₀ ∈ 𝒜`
and the conditions of Bertini's theorem on the log resolutions `T j`. -/
private theorem exists_very_general_member
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Uncountable k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral X]
    (hX : Mori.IsProjectiveVariety k sX) {J : Type*} [Finite J] (T : J → LogResolutionTriple sX)
    {𝒜 : Set (QDivisor X)} (h𝒜 : ContainsGeneralAmple sX 𝒜)
    {L : Divisor X} (hLc : L.IsCartier) (hLa : L.IsAmple hLc) (c : ℕ) (hc : 1 ≤ c) :
    ∃ (N : ℕ) (hDc : (N • L).IsCartier) (σ : (N • L).divisorialSubmodule ⊤) (hσ : σ ≠ 0),
      2 ≤ N ∧
      ((((N * c : ℕ) : ℚ))⁻¹) • Divisor.toQDivisor ((N • L).zeroDivisor σ hσ) ∈ 𝒜 ∧
      ∀ j, (∀ P, ((N • L).zeroDivisor σ hσ).coeff P ≠ 0 → (T j).G.coeff P = 0) ∧
        ∃ (hB : ∀ Z : irreducibleComponents (T j).Y,
            (T j).f (componentGenericPoint (T j).Y Z) ∉ ((N • L).zeroDivisor σ hσ).supp)
          (T' : Finset (Mori.PrimeDivisor (T j).Y)),
          ((N • L).zeroDivisor σ hσ).IsPullback (T j).f hB
            (∑ E ∈ T', Finsupp.single E (1 : ℤ)) ∧
          Disjoint T' ((T j).sigma.support) ∧
          DivisorWithCoeffs.IsSNC ((T j).f ≫ sX)
            (∑ E ∈ T' ∪ (T j).sigma.support, Finsupp.single E (1 : ℤ)) := by
  classical
  haveI : LocallyOfFiniteType sX := hX.toLocallyOfFiniteType
  haveI : IsProper sX := inferInstance
  obtain ⟨n₀, hn₀⟩ := exists_forall_ge_forall_mem_nonvanishingOpen (H := L) (F := 0) hLc
    Divisor.isCartier_zero hLa
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.1 (eventually_isVeryAmple_nsmul (sX := sX) hLa)
  set N : ℕ := max (max n₀ d₀) 2 with hN
  have hN2 : 2 ≤ N := le_max_right _ _
  obtain ⟨M, s, hs⟩ := hn₀ N (le_trans (le_max_left _ _) (le_max_left _ _))
  have hva := hd₀ N (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨D, hDe, hDc, M, s, hs⟩ : ∃ (D : Divisor X), D = N • L ∧
      ∃ (hDc : D.IsCartier) (M : ℕ) (s : Fin (M + 1) → D.divisorialSubmodule ⊤),
        haveI := hDc.isInvertibleModule_divisorialSheaf
        ∀ x : X, ∃ i, x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X D.divisorialSheaf (s i) :=
    ⟨N • L + 0, add_zero _, (hLc.nsmul N).add Divisor.isCartier_zero, M, s, hs⟩
  subst hDe
  haveI := hDc.isInvertibleModule_divisorialSheaf
  letI : Module k ((N • L).divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections k sX)
  haveI hfin : Module.Finite k ((N • L).divisorialSubmodule ⊤) :=
    finite_divisorialSubmodule_top' sX hDc
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨i₀, hi₀⟩ := hs x₀
  have hs0 : s i₀ ≠ 0 := by
    intro h0
    rw [h0] at hi₀
    change x₀ ∈ Stacks.Ample.nonvanishingLocus (N • L).divisorialSheaf 0 at hi₀
    rw [Stacks.Ample.nonvanishingLocus_zero] at hi₀
    exact hi₀
  haveI : Nontrivial ((N • L).divisorialSubmodule ⊤) := ⟨⟨s i₀, 0, hs0⟩⟩
  obtain ⟨M', hM'⟩ : ∃ M', Module.finrank k ((N • L).divisorialSubmodule ⊤) = M' + 1 :=
    ⟨Module.finrank k ((N • L).divisorialSubmodule ⊤) - 1, by
      have := Module.finrank_pos (R := k) (M := (N • L).divisorialSubmodule ⊤)
      omega⟩
  let b : Module.Basis (Fin (M' + 1)) k ((N • L).divisorialSubmodule ⊤) :=
    Module.finBasisOfFinrankEq k _ hM'
  have hbfree : ∀ x : X, ∃ (i : Fin (M' + 1)) (hi : b i ≠ 0),
      x ∉ ((N • L).zeroDivisor (b i) hi).supp :=
    exists_basis_forall_notMem_supp (sX := sX) hDc s hs b
  have hS : ∀ j, DivisorWithCoeffs.IsSNC ((T j).f ≫ sX)
      (∑ E ∈ (T j).sigma.support, Finsupp.single E (1 : ℤ)) := fun j => by
    have h := MMP.Flips.IsSNCDivisor.isSNC (k := k) (T j).isLogResolution.2.1
      (T j).isLogResolution.2.2.1 (T j).isSNCDivisor_sigma
    rwa [eq_sum_single_support (T j).isSNCDivisor_sigma.1] at h
  obtain ⟨Q, hQ0, hQ⟩ := exists_polynomial_general_member hX T hDc (fun i => b i) hbfree
    (fun j => (T j).sigma.support) hS (fun j E hE => Finsupp.mem_support_iff.2 hE)
  have hm : 1 ≤ N * c := Nat.mul_pos (by omega) hc
  obtain ⟨Z, hZ, hsub⟩ := h𝒜 (N * c) hm (N • L) hDc hva hfin
  haveI : Nonempty (Fin (M' + 1)) := ⟨0⟩
  obtain ⟨p, hp, hpZ, σ0, hσ0, hq0, a, ha0, haQ⟩ :=
    exists_closedPoint_forall_exists_eval_ne_zero b Q hQ0 Z (fun i => (hZ i).1)
      (fun i => (hZ i).2)
  have hpS := hsub ⟨hp, fun h => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    exact hpZ i hi⟩
  have hσ : a • σ0 ≠ 0 := smul_ne_zero ha0 hσ0
  have hq1 := hq0.trans ((Projectivization.mk_eq_mk_iff _ _ _ _ _).2
    ⟨(Units.mk0 a ha0)⁻¹, by
      rw [Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0,
        inv_mul_cancel₀ ha0, one_smul]⟩ : Projectivization.mk k σ0 hσ0 =
      Projectivization.mk k (a • σ0) hσ)
  have hmem := hpS hp (a • σ0) hσ hq1
  have hsum : ∑ i, scalarsToGlobalSections k sX (a * b.repr σ0 i) • b i = a • σ0 := by
    conv_rhs => rw [← b.sum_repr σ0, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_smul]
    rfl
  exact ⟨N, hDc, a • σ0, hσ, hN2, hmem, hQ (fun i => a * b.repr σ0 i) haQ (a • σ0) hσ hsum⟩

end Core

/-- **A set containing every general ample `ℚ`-divisor contains a general one.** Let `U` be a
normal projective variety over an uncountable algebraically closed field `k` of characteristic
zero, `π : T ⟶ U` a projective morphism over `k` from a normal variety `T`, `t j` finitely many
triples on `T`, `C` a `π`-ample `ℚ`-Cartier `ℚ`-divisor on `T` and `𝒜` a set of `ℚ`-divisors
containing every general ample `ℚ`-divisor. Then some `C_* ∈ 𝒜` is a general ample `ℚ`-divisor
over `U` with respect to the triples and `C_* ∼_{ℚ,U} C`. -/
@[mmp "lem_bsl_general_member"]
public theorem ContainsGeneralAmple.exists_mem_isGeneralAmpleDivisor
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Uncountable k] {T U : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] [IsNormal U]
    {𝒜 : Set (QDivisor T)} (h𝒜 : ContainsGeneralAmple sT 𝒜)
    (hU : Mori.IsProjectiveVariety k sU) {π : T ⟶ U} (hπ : IsGrothendieckProjective π)
    (hπU : π ≫ sU = sT) {J : Type*} [Finite J] (t : J → LogResolutionTriple sT)
    {C : QDivisor T} (hC : C.IsQCartier) (hCπ : IsRelativelyAmple π C.toRDivisor) :
    ∃ C' ∈ 𝒜, IsGeneralAmpleDivisor sT π t C' ∧
      RDivisor.QLinearlyEquivalentOver π C'.toRDivisor C.toRDivisor := by
  classical
  haveI hT : Mori.IsProjectiveVariety k sT := Mori.IsProjectiveVariety.of_isProjective hU hπ hπU
  haveI : IsIntegral U := hU.toIsIntegral
  haveI : LocallyOfFiniteType sU := hU.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  obtain ⟨M, hM, hξ⟩ :=
    MMP.Mori.IsQuasiProjectiveVariety.exists_isRelativelyAmpleCartier_notMem_supp
      (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sU)
      (π (genericPoint T))
  have hBcond : ∀ Zc : irreducibleComponents T,
      π (componentGenericPoint T Zc) ∉ M.supp := fun Zc => by
    rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint]
    exact hξ
  have hMc : M.IsCartier := hM.1
  have hBc : (M.pullback hMc hBcond).IsCartier := hMc.isCartier_pullback π hBcond
  obtain ⟨eB⟩ := Divisor.nonempty_divisorialSheaf_pullback_iso hMc π hBcond
  set B := M.pullback hMc hBcond with hBdef
  obtain ⟨c, Ac, ν, hc, hAc, hLc, hLa⟩ :=
    exists_nsmul_eq_isAmple_add_nsmul hT hU hπU hM hBc eB hCπ
  obtain ⟨N, hDc, σ, hσ, hN2, hmem, hbert⟩ :=
    exists_very_general_member hT t h𝒜 hLc hLa c hc
  set H := ((N • (Ac + ν • B)).zeroDivisor σ hσ) with hHdef
  have hHc : H.IsCartier := by
    rw [hHdef, Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hDc
  set u := (Divisor.isUnit_sectionToRationalFunctions hσ).unit with hu
  have hH : H = principalDivisor u + N • (Ac + ν • B) := Divisor.zeroDivisor_eq _ σ hσ
  have hNc : 2 ≤ N * c := by nlinarith
  refine ⟨_, hmem, ?_, ?_⟩
  · refine ⟨fun _ => N * c, fun _ => H, fun _ => hNc,
      fun _ => DivisorWithCoeffs.isEffective_iff_nonneg.2 (Divisor.zeroDivisor_nonneg _ σ hσ),
      fun _ => ?_, fun _ => rfl, fun j => ?_⟩
    · haveI := hHc.isInvertibleModule_divisorialSheaf
      haveI := hDc.isInvertibleModule_divisorialSheaf
      have hDamp : Stacks.Ample.IsAmple T (N • (Ac + ν • B)).divisorialSheaf :=
        isAmple_nsmul' hLc hLa N (by omega)
      have hHamp : Stacks.Ample.IsAmple T H.divisorialSheaf :=
        (Stacks.RelativeVeryAmple.isAmple_congr _ _
          (Divisor.divisorialSheafMulIso (D := N • (Ac + ν • B)) (D' := H) u⁻¹ (fun E => by
            rw [hH, DivisorWithCoeffs.coeff_add, coeff_principalDivisor, PrimeDivisor.ord_inv]
            ring))).mp hDamp
      exact (isRelativelyAmpleCartier_of_isAmple sT hHc hHamp).of_spec π
    · obtain ⟨hG, hBpull, T', hpb, hdisj, hsnc⟩ := hbert j
      refine ⟨fun _ P hP => hG P hP, fun _ => ∑ E ∈ T', Finsupp.single E (1 : ℤ),
        fun _ => ⟨hBpull, hpb⟩, fun _ P hP hex => ?_, ?_⟩
      · have hPT : P ∈ T' := by
          by_contra hn
          apply hP
          rw [coeff_sum_single, if_neg hn]
        have h1 := (t j).coeff_sigma_eq_one_of_isExceptional P hex
        have h2 : P ∈ (t j).sigma.support :=
          Finsupp.mem_support_iff.2 (fun h0 => one_ne_zero (h1.symm.trans h0))
        exact Finset.disjoint_left.1 hdisj hPT h2
      · have hsum : (∑ _i : Unit, ∑ E ∈ T', Finsupp.single E (1 : ℤ)) + (t j).sigma =
            ∑ E ∈ T' ∪ (t j).sigma.support, Finsupp.single E (1 : ℤ) := by
          rw [Finset.univ_unique, Finset.sum_singleton]
          conv_lhs => rw [eq_sum_single_support (t j).isSNCDivisor_sigma.1]
          rw [Finset.sum_union hdisj]
        rw [hsum]
        exact ⟨fun P => by rw [coeff_sum_single]; split_ifs <;> simp, hsnc.1,
          fun p _ => hsnc.2 p⟩
  · refine ⟨1, 1, fun _ => (((N * c : ℕ) : ℚ))⁻¹, fun _ => u, fun _ => (ν : ℚ) / c, fun _ => B,
      fun _ => ⟨hBc, M.divisorialSheaf, hM.1.isInvertibleModule_divisorialSheaf, ⟨eB⟩⟩, ?_⟩
    ext P
    have hcP := congrArg (fun D : Divisor T => DivisorWithCoeffs.coeff D P) hH
    have hAcP := congrArg (fun q : QDivisor T => DivisorWithCoeffs.coeff q P) hAc
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor,
      smul_eq_mul, nsmul_eq_mul, Divisor.coeff_toQDivisor] at hcP hAcP
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change DivisorWithCoeffs.coeff _ P = DivisorWithCoeffs.coeff _ P
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_smul, QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor,
      Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul]
    have hcP' : ((H.coeff P : ℤ) : ℝ) =
        (P.ord u : ℝ) + N * ((Ac.coeff P : ℝ) + ν * (B.coeff P : ℝ)) := by exact_mod_cast hcP
    have hAcP' : (Ac.coeff P : ℝ) = (c : ℝ) * ((C.coeff P : ℚ) : ℝ) := by exact_mod_cast hAcP
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    rw [hcP', hAcP']
    field_simp
    ring

end MMP.BCHM
