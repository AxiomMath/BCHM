module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierAvoidingPoint
public import MMP.AlgebraicGeometry.Positivity.EffectiveAmpleAvoidingPoints
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Positivity.RelativeAmplePullbackTwist
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafCartierComparison

/-!
# A general member of a relatively ample Cartier divisor

Let `π : X ⟶ U` be a morphism of normal projective varieties over an infinite field `k`, `A` a
`π`-ample Cartier divisor on `X`, and `Z₁, …, Z_s ⊆ X` nonempty subsets. Then there is an
effective `ℚ`-divisor `C` on `X` with `C ∼_{ℚ,U} A` whose support contains none of the `Z_j`.

Choose an ample Cartier divisor `M` on `U` whose support misses the image of the generic point of
`X`, so that `π^* M` is defined and `𝒪_X(π^* M) ≅ π^* 𝒪_U(M)`. For `ν ≫ 0` the divisor
`L = A + ν π^* M` is ample, and for some `m ≥ 1` the sheaf `𝒪_X(m L)` has a section `σ` which
does not vanish at a chosen point of each `Z_j`. The divisor of zeros `(σ)₀ = m L + div σ` is
effective, and `C = (1/m) (σ)₀` is the required divisor, since
`C - A = (1/m) div σ + ν π^* M`.

## Main results

* `exists_qLinearlyEquivalentOver_nonneg_not_subset_supp`: the effective `ℚ`-divisor
  `C ∼_{ℚ,U} A` avoiding `Z₁, …, Z_s`.

## Implementation notes

[BCHM] works over `ℂ` and takes `C` to be a general member of a free linear system, which uses that
the base field is infinite. The proof of `exists_qLinearlyEquivalentOver_nonneg_not_subset_supp`
instead takes `C = (1/m) (σ)₀` for one section `σ` of `𝒪_X(m L)` not vanishing at a chosen point
of each `Z_j`, so it does not use that `k` is infinite.

[BCHM] takes the `Z_j` irreducible and closed. Since `Supp C` is closed, `Z_j ⊄ Supp C` holds as
soon as one point of `Z_j` lies outside `Supp C`, so
`exists_qLinearlyEquivalentOver_nonneg_not_subset_supp` is stated for arbitrary nonempty subsets
`Z_j`, indexed by a finite type; an irreducible set is nonempty.

`π`-ampleness of `A` is `Flips.IsRelativelyAmpleCartier`, which contains the Cartier condition,
and `∼_{ℚ,U}` is `Mori.RDivisor.QLinearlyEquivalentOver` applied to the images of `C` and `A` as
`ℝ`-divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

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

/-- Twisting a `π`-ample Cartier divisor `L` by large multiples of a Cartier divisor `B` with
`𝒪_X(B) ≅ π^* 𝒪_U(M)`, `M` ample, gives an ample Cartier divisor. -/
private theorem exists_isRelativelyAmpleCartier_add_nsmul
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
    ∃ ν : ℕ, Flips.IsRelativelyAmpleCartier sX (L + ν • B) := by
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
  obtain ⟨ν, hν, hν1⟩ := (ev'.and (Filter.eventually_ge_atTop 1)).exists
  have hνc : (ν • B).IsCartier := hB.nsmul ν
  have hWc : (L + ν • B).IsCartier := hLc.add hνc
  haveI := hWc.isInvertibleModule_divisorialSheaf
  obtain ⟨e1⟩ := hB.nonempty_divisorialSheaf_nsmul_iso eBc ν hν1
  obtain ⟨e⟩ := hLc.nonempty_divisorialSheaf_add_iso hνc eL e1
  rw [natCast_zsmul] at hν
  exact ⟨ν, isRelativelyAmpleCartier_of_isAmple sX hWc
    ((Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mpr hν)⟩

/-- **A general member of a relatively ample Cartier divisor.** Let `π : X ⟶ U` be a morphism of
normal projective varieties over an infinite field `k`, `A` a `π`-ample Cartier divisor on `X`
and `Z_j ⊆ X` finitely many nonempty subsets (for instance irreducible closed subsets). Then
there is a `ℚ`-divisor `C ≥ 0` on `X` with `C ∼_{ℚ,U} A` and `Z_j ⊄ Supp C` for every `j`. -/
@[mmp "lem_bcv_model_cartier_ample_member"]
public theorem exists_qLinearlyEquivalentOver_nonneg_not_subset_supp
    {k : Type u} [Field k] [Infinite k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsNormal U]
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {A : Divisor X} (hA : Flips.IsRelativelyAmpleCartier π A)
    {ι : Type*} [Finite ι] (Z : ι → Set X) (hZ : ∀ j, (Z j).Nonempty) :
    ∃ C : QDivisor X, 0 ≤ C ∧
      RDivisor.QLinearlyEquivalentOver π C.toRDivisor A.toRDivisor ∧
      ∀ j, ¬ Z j ⊆ (C.supp : Set X) := by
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
    rw [Fourfold.componentGenericPoint_eq_genericPoint]; exact hξ
  have hMc : M.IsCartier := hM.1
  have hBc : (M.pullback hMc hBcond).IsCartier := hMc.isCartier_pullback π hBcond
  obtain ⟨eB⟩ := Divisor.nonempty_divisorialSheaf_pullback_iso hMc π hBcond
  obtain ⟨ν, hν⟩ := exists_isRelativelyAmpleCartier_add_nsmul hX hU hπ hM hBc eB hA
  obtain ⟨m, hm, M', hM'amp, hM'eff, hlin, hdisj⟩ :=
    Flips.IsRelativelyAmpleCartier.exists_isEffective_linearlyEquivalent_nsmul_disjoint_supp hν
      (T := Set.range fun j => (hZ j).some) (Set.finite_range _)
  obtain ⟨φ, hφ⟩ := hlin
  refine ⟨((m : ℚ)⁻¹) • Divisor.toQDivisor M', ?_, ?_, ?_⟩
  · intro P
    have h0 := (DivisorWithCoeffs.isEffective_iff_nonneg.1 hM'eff) P
    change (0 : ℚ) ≤ (m : ℚ)⁻¹ * (M' P : ℚ)
    have : (0 : ℚ) ≤ (M' P : ℚ) := by exact_mod_cast h0
    positivity
  · refine ⟨1, 1, fun _ => (m : ℚ)⁻¹, fun _ => φ, fun _ => (ν : ℚ),
      fun _ => M.pullback hMc hBcond,
      fun _ => ⟨hBc, M.divisorialSheaf, hMc.isInvertibleModule_divisorialSheaf, ⟨eB⟩⟩, ?_⟩
    have hM'eq : M' = m • (A + ν • M.pullback hMc hBcond) + principalDivisor φ := by
      rw [← hφ]; abel
    ext P
    have hc := congrArg (fun D => DivisorWithCoeffs.coeff D P) hM'eq
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor,
      smul_eq_mul, nsmul_eq_mul] at hc
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change DivisorWithCoeffs.coeff _ P = DivisorWithCoeffs.coeff _ P
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_smul, QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor,
      Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul]
    simp only [DivisorWithCoeffs.coeff_apply] at *
    have hc' : (M' P : ℝ) = (m : ℝ) * ((A P : ℝ) + (ν : ℝ) * ((M.pullback hMc hBcond) P : ℝ)) +
        (P.ord φ : ℝ) := by exact_mod_cast hc
    push_cast
    rw [hc']
    field_simp
    ring
  · intro j hsub
    have hz := hsub (hZ j).some_mem
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hz
    have hE' : M'.coeff E ≠ 0 := by
      intro h0
      apply hE
      rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, h0]
      simp
    exact Set.disjoint_left.1 hdisj ⟨j, rfl⟩ (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, hE', hxE⟩)

end MMP.BCHM
