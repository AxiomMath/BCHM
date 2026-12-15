module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Ample.IntermediateBase
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierAvoidingPoint
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# Pseudo-effectivity over an intermediate base

Let `f : X ⟶ Z` and `g : Z ⟶ U` be morphisms of complex varieties, with `X` normal, `Z` normal
projective, `U` quasi-projective and `f` dominant, and let `D` be an `ℝ`-divisor on `X` which is
pseudo-effective over `U` along `f ≫ g`. Then `D` is pseudo-effective over `Z` along `f`.

For an `f`-ample `ℝ`-Cartier divisor `H` and `ε > 0`, adding a large multiple of the pull-back
of an ample divisor on `Z` makes `H` ample over `U`; the resulting big divisor over `U` is
`ℝ`-linearly equivalent over `U`, hence over `Z`, to an ample plus an effective divisor, and the
pulled-back summand is `ℝ`-linearly trivial over `Z`. So `D + ε H` is big over `Z`.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.of_comp`: pseudo-effectivity over `U` along `f ≫ g` implies
  pseudo-effectivity over `Z` along `f`.

## Implementation notes

Varieties are over `ℂ`, so the schemes live in `Scheme.{0}`. The variety `X` carries the instances
under which `ℝ`-divisors and `Mori.RDivisor.IsPseudoEffectiveOver` are defined. [BCHM] assumes `f`
surjective; only dominance of `f` is used, and since `f` is proper the two agree. [BCHM] takes `U`
to be a normal projective variety; a quasi-projective variety suffices, and normality of `U` is not
used. Normality of `Z` is kept: it is the setting in which an ample Cartier divisor on `Z` is
produced. Projectivity of `f`, part of the conclusion, follows from projectivity of `f ≫ g` (part
of the hypothesis) and separatedness of `g`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry Filter

namespace MMP.Mori.RDivisor

section Helpers

section RLinearlyEquivalent

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_congr_sub {π : X ⟶ U} {D E D' E' : RDivisor X} (h : D - E = D' - E')
    (h1 : D.RLinearlyEquivalentOver π E) : D'.RLinearlyEquivalentOver π E' := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h1
  exact ⟨k, l, r, φ, s, L, hL, by rw [← h, he]⟩

private theorem rLE_add {π : X ⟶ U} {D E D' E' : RDivisor X}
    (h1 : D.RLinearlyEquivalentOver π E) (h2 : D'.RLinearlyEquivalentOver π E') :
    (D + D').RLinearlyEquivalentOver π (E + E') := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', he'⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s',
    Fin.append L L', ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hL i
    · simpa using hL' i
  · have : D + D' - (E + E') = (D - E) + (D' - E') := by abel
    rw [this, he, he']
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

/-- `∼_{ℝ,U}` along `f ≫ g` implies `∼_{ℝ,Z}` along `f`: `π^* 𝒩 ≅ f^* (g^* 𝒩)`. -/
private theorem rLE_of_comp {Z : Scheme.{0}} (f : X ⟶ Z) (g : Z ⟶ U) {D E : RDivisor X}
    (h : D.RLinearlyEquivalentOver (f ≫ g) E) : D.RLinearlyEquivalentOver f E := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h
  refine ⟨k, l, r, φ, s, L, fun j => ?_, he⟩
  obtain ⟨hc, 𝒩, h𝒩, ⟨e⟩⟩ := hL j
  haveI : Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback g).obj 𝒩) :=
    inferInstance
  exact ⟨hc, _, this, ⟨e ≪≫ ((Scheme.Modules.pullbackComp f g).app 𝒩).symm⟩⟩

/-- A real multiple of a Cartier divisor `B` with `𝒪_X(B) ≅ f^* 𝒪_Z(M)` is `ℝ`-linearly
trivial over `Z`. -/
private theorem rLE_smul_zero {Z : Scheme.{0}} (f : X ⟶ Z) [IsLocallyNoetherian Z] [IsNormal Z]
    [CompactSpace Z] {M : Divisor Z} (hM : M.IsCartier) {B : Divisor X} (hB : B.IsCartier)
    (eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj M.divisorialSheaf) (t : ℝ) :
    (t • Divisor.toRDivisor B).RLinearlyEquivalentOver f 0 :=
  ⟨0, 1, fun i => i.elim0, fun i => i.elim0, fun _ => t, fun _ => B,
    fun _ => ⟨hB, M.divisorialSheaf, hM.isInvertibleModule_divisorialSheaf, ⟨eB⟩⟩, by simp⟩

end RLinearlyEquivalent

/-- A morphism from a projective variety to a variety over `ℂ` is projective. -/
private theorem isProjective_of_comp_eq_of_isVariety {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (hX : IsProjectiveVariety ℂ sX) (hY : IsVariety ℂ sY)
    {f : X ⟶ Y} (hf : f ≫ sY = sX) : IsProjective f := by
  have : IsSeparated sY := hY.toIsSeparated
  let γ : X ⟶ Limits.pullback sX sY := Limits.pullback.lift (𝟙 X) f (by simp [hf])
  have : IsClosedImmersion γ :=
    MorphismProperty.of_postcomp (W := @IsClosedImmersion) (W' := @IsSeparated) γ
      (Limits.pullback.fst sX sY) inferInstance
      (by simp only [γ, Limits.pullback.lift_fst]; infer_instance)
  have hγ : γ ≫ Limits.pullback.snd sX sY = f := Limits.pullback.lift_snd _ _ _
  rw [← hγ]
  exact ((MMP.isProjectiveMorphism_of_isClosedImmersion γ).comp
    (hX.isProjective.baseChange sY)).isProjective

/-- On an integral scheme the generic point of every irreducible component is the generic
point. -/
private theorem componentGenericPoint_eq_genericPoint {Y : Scheme.{0}} [IsIntegral Y]
    (Z : irreducibleComponents Y) : componentGenericPoint Y Z = genericPoint Y := by
  have h1 := isGenericPoint_componentGenericPoint Y Z
  have hZ : Z.1 = Set.univ :=
    Set.eq_univ_of_univ_subset (Z.2.2 (IrreducibleSpace.isIrreducible_univ Y) (Set.subset_univ _))
  rw [hZ] at h1
  exact h1.eq (genericPoint_spec Y)

/-- The Cartier case: `𝒪_Z(H + cB)` is `(f ≫ g)`-ample for all large integers `c`
(Stacks, Tag 0C4K). -/
private theorem isRelativelyAmple_add_zsmul_of_cartier {Z Y S : Scheme.{0}} [IsNoetherian S]
    {f : Z ⟶ Y} {g : Y ⟶ S} (hf : IsProjective f) (hg : IsProjective g)
    {H : Z.CartierDivisor} (hH : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H))
    {A : Y.CartierDivisor} (hA : MMP.Mori.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A))
    {B : Z.CartierDivisor}
    (hB : Nonempty (MMP.CartierDivisor.sheaf B ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A))) :
    ∀ᶠ c : ℤ in atTop,
      MMP.Mori.IsRelativelyAmple (f ≫ g) (MMP.CartierDivisor.sheaf (H + c • B)) := by
  have hfqc : QuasiCompact f := by haveI := hf.isProper; infer_instance
  have hgqc : QuasiCompact g := by haveI := hg.isProper; infer_instance
  have hL : Stacks.RelativeAmple.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H) :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover f _
      hfqc).mpr hH
  have hM : Stacks.RelativeAmple.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A) :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover g _
      hgqc).mpr hA
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp f g _ _ hL hM
  refine eventually_atTop.mpr ⟨n, fun c hc => ?_⟩
  lift c to ℕ using (Int.natCast_nonneg n).trans hc
  have hc' : n ≤ c := by exact_mod_cast hc
  obtain ⟨eB⟩ := hB
  obtain ⟨eC⟩ := MMP.Fourfold.nonempty_lineBundle_int_smul_iso B (c : ℤ)
  have e : Stacks.AmplePullbackPart1.tensorPullbackPowModule f (MMP.CartierDivisor.sheaf H)
      (MMP.CartierDivisor.sheaf A) c ≅ MMP.CartierDivisor.sheaf (H + (c : ℤ) • B) :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso Z (Iso.refl _)
        (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso f _ c ≪≫
          Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Z _ _ eB.symm c ≪≫ eC.symm) ≪≫
      MMP.CartierDivisorSheaf.sheafMulIso H ((c : ℤ) • B)
  exact MMP.Mori.IsRelativelyAmple.of_stacks _ _
    ((Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e).mp (hn c hc'))

/-- If `H` is `f`-ample, `M` is `g`-ample and `𝒪_X(B) ≅ f^* 𝒪_Z(M)`, then `H + c B` is
`(f ≫ g)`-ample for all large `c`. -/
private theorem eventually_isRelativelyAmpleCartier_add_nsmul_pullback
    {X Z U : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [IsIntegral Z] [IsNoetherian U]
    {f : X ⟶ Z} {g : Z ⟶ U} (hf : IsProjective f) (hg : IsProjective g)
    {M : Divisor Z} (hM : Flips.IsRelativelyAmpleCartier g M)
    {B : Divisor X} (hB : B.IsCartier)
    (eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj M.divisorialSheaf)
    {H : Divisor X} (hH : Flips.IsRelativelyAmpleCartier f H) :
    ∀ᶠ c : ℕ in atTop, Flips.IsRelativelyAmpleCartier (f ≫ g) (H + c • B) := by
  haveI := hM.1.isInvertibleModule_divisorialSheaf
  haveI := hH.1.isInvertibleModule_divisorialSheaf
  haveI := hB.isInvertibleModule_divisorialSheaf
  obtain ⟨Mc, ⟨eM⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf M.divisorialSheaf
  obtain ⟨Hc, ⟨eH⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf H.divisorialSheaf
  obtain ⟨Bc, ⟨eBc⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf B.divisorialSheaf
  have hMa : MMP.Mori.IsRelativelyAmple g (MMP.CartierDivisor.sheaf Mc) :=
    MMP.Fourfold.isRelativelyAmple_of_iso g eM hM.isRelativelyAmple
  have hHa : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf Hc) :=
    MMP.Fourfold.isRelativelyAmple_of_iso f eH hH.isRelativelyAmple
  have eB' : MMP.CartierDivisor.sheaf Bc ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf Mc) :=
    eBc.symm ≪≫ eB ≪≫ (Scheme.Modules.pullback f).mapIso eM
  have ev := isRelativelyAmple_add_zsmul_of_cartier hf hg hHa hMa ⟨eB'⟩
  have ev' : ∀ᶠ ν : ℕ in atTop,
      MMP.Mori.IsRelativelyAmple (f ≫ g) (MMP.CartierDivisor.sheaf (Hc + (ν : ℤ) • Bc)) :=
    tendsto_natCast_atTop_atTop.eventually ev
  filter_upwards [ev', eventually_ge_atTop 1] with c hc hc1
  have hcB : (c • B).IsCartier := hB.nsmul c
  have hWc : (H + c • B).IsCartier := hH.1.add hcB
  haveI := hWc.isInvertibleModule_divisorialSheaf
  obtain ⟨e1⟩ := nonempty_divisorialSheaf_nsmul_iso hB eBc c hc1
  obtain ⟨e⟩ := nonempty_divisorialSheaf_add_iso hH.1 hcB eH e1
  rw [natCast_zsmul] at hc
  haveI : QuasiCompact (f ≫ g) := by
    haveI := hf.isProper; haveI := hg.isProper; infer_instance
  exact Flips.isRelativelyAmpleCartier_of_isRelativelyAmple hWc
    (MMP.Fourfold.isRelativelyAmple_of_iso _ e.symm hc)

end Helpers

/-- **Pseudo-effectivity over an intermediate base.** Let `f : X ⟶ Z` and `g : Z ⟶ U` be
morphisms of complex varieties over `ℂ`, with `X` normal, `Z` normal projective, `U`
quasi-projective and `f` dominant. If an `ℝ`-divisor `D` on `X` is pseudo-effective over `U`
along `f ≫ g`, then `D` is pseudo-effective over `Z` along `f`. -/
@[mmp "lem_bfm_pseff_intermediate"]
public theorem IsPseudoEffectiveOver.of_comp {X Z U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IrreducibleSpace X] [IsNormal Z]
    (hX : IsVariety ℂ sX) (hZ : IsProjectiveVariety ℂ sZ) (hU : IsQuasiProjectiveVariety ℂ sU)
    {f : X ⟶ Z} {g : Z ⟶ U} (hf : f ≫ sZ = sX) (hg : g ≫ sU = sZ) [IsDominant f]
    {D : RDivisor X} (hD : D.IsPseudoEffectiveOver (f ≫ g)) :
    D.IsPseudoEffectiveOver f := by
  classical
  haveI : IsIntegral X := hX.toIsIntegral
  have hZv : IsVariety ℂ sZ := hZ.toIsVariety
  have hUv : IsVariety ℂ sU := hU.toIsVariety
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sU := hUv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsNoetherian U := ⟨⟩
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : IsSeparated (g ≫ sU) := by rw [hg]; infer_instance
  haveI : IsSeparated g := IsSeparated.of_comp g sU
  have hπ : (f ≫ g) ≫ sU = sX := by rw [Category.assoc, hg, hf]
  have hfp : IsProjective f := IsProjective.of_comp f g hD.1
  have hgp : IsProjective g := isProjective_of_comp_eq_of_isVariety hZ hUv hg
  refine ⟨hfp, fun A hA ε hε => ?_⟩
  obtain ⟨M, hM, hξ⟩ := IsQuasiProjectiveVariety.exists_isRelativelyAmpleCartier_notMem_supp
    (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sZ) (f (genericPoint X))
  have hMg : Flips.IsRelativelyAmpleCartier g M :=
    Flips.isRelativelyAmpleCartier_of_isRelativelyAmpleCartier_comp g sU (by rw [hg]; exact hM)
  have hMc : M.IsCartier := hM.1
  have hcomp : ∀ Zc : irreducibleComponents X, f (componentGenericPoint X Zc) ∉ M.supp := by
    intro Zc
    rw [componentGenericPoint_eq_genericPoint Zc]
    exact hξ
  have hBc := hMc.isCartier_pullback f hcomp
  obtain ⟨eB⟩ := Divisor.nonempty_divisorialSheaf_pullback_iso hMc f hcomp
  obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hA
  have hev : ∀ j, ∀ᶠ c : ℕ in atTop,
      Flips.IsRelativelyAmpleCartier (f ≫ g) (L j + c • M.pullback hMc hcomp) :=
    fun j => eventually_isRelativelyAmpleCartier_add_nsmul_pullback hfp hgp hMg hBc eB (hL j)
  obtain ⟨c, hc⟩ := (eventually_all.2 hev).exists
  have hH' : Flips.IsRelativelyAmple (f ≫ g)
      (A + ((∑ j, r j) * (c : ℝ)) • Divisor.toRDivisor (M.pullback hMc hcomp)) := by
    refine ⟨m, r, fun j => L j + c • M.pullback hMc hcomp, hm, hr, hc, ?_⟩
    rw [hAeq]
    simp only [map_add, map_nsmul, smul_add, Finset.sum_add_distrib, Finset.sum_smul, mul_smul,
      Nat.cast_smul_eq_nsmul]
  obtain ⟨A₁, -, hA₁, B₁, hB₁, hlin⟩ :=
    IsBigOver.exists_isRelativelyAmple_add_nonneg hX hU hπ (hD.2 _ hH' ε hε)
  have hsum := rLE_add (rLE_of_comp f g hlin)
    (rLE_smul_zero f hMc hBc eB (-(ε * ((∑ j, r j) * (c : ℝ)))))
  refine isBigOver_of_rLinearlyEquivalentOver_add (k := ℂ) hZv f hfp
    (Flips.IsRelativelyAmple.of_comp f g hA₁) hB₁ (rLE_congr_sub ?_ hsum)
  simp only [smul_add, smul_smul, neg_smul]
  abel

end MMP.Mori.RDivisor
