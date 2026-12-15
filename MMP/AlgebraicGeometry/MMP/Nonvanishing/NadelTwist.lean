module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Vanishing.NadelAsymptotic
public import MMP.AlgebraicGeometry.CompleteIntersection.SectionsBound
public import MMP.AlgebraicGeometry.Positivity.SemiampleSections
public import MMP.AlgebraicGeometry.Divisor.SmallAffineMovingDivisors
import all MMP.AlgebraicGeometry.Divisor.DivisorialSheafCoherent
import all MMP.AlgebraicGeometry.Vanishing.NadelRealDivisor
import all MMP.AlgebraicGeometry.Vanishing.NadelAsymptotic

/-!
# Nadel vanishing for twists of `𝒥(‖L‖) ⊗ 𝒪_X(K_X + M)`

Let `X` be a smooth projective variety over `ℂ` with canonical divisor `K_X`, `L` an `ℝ`-divisor,
`M` and `H` divisors on `X`, `𝓛 ≅ 𝒪_X(H)` an invertible sheaf and `t ≥ 0` an integer with
`M - tH - L` ample. Then `Hⁱ(X, (𝒥(‖L‖) ⊗ 𝒪_X(K_X + M)) ⊗ 𝓛^{⊗ -t}) = 0` for every `i > 0`.

Since `𝓛^{⊗ -t} ≅ 𝒪_X(-tH)`, the sheaf is `𝒥(‖L‖) ⊗ 𝒪_X(K_X + M')` with `M' = M - tH`, and
`M' - L` is ample, so the vanishing is Nadel vanishing for the asymptotic multiplier ideal,
`isZero_rightDerived_pushforward_of_asymptoticMultiplierIdeal_eq`, applied to `M'`.

## Main results

* `subsingleton_cohomologyOverField_tensorPowModule_of_asymptoticMultiplierIdeal_eq`:
  `Hⁱ(X, (𝒥(‖L‖) ⊗ 𝒪_X(K_X + M)) ⊗ 𝓛^{⊗ -t}) = 0` for `i > 0`.

## Implementation notes

* The sheaf `𝒥(‖L‖) ⊗ 𝒪_X(K_X + M)` is realised as the push-forward `μ_*𝒪_Y(G + (K_X + M)_Y)` along
  a birational morphism `μ : Y ⟶ X` from a normal integral scheme, where `G` is a divisor on `Y`
  with `𝒥(‖L‖) = μ_*𝒪_Y(G)` as subsets of `K(X) = K(Y)` and `(K_X + M)_Y` is the pull-back of
  `K_X + M`. A log resolution of a divisor computing `𝒥(‖L‖)` provides such `μ` and `G`.
* The scheme `Y` need not be compact. The twist is computed on a projective log resolution
  `μ' : Y' ⟶ X` of a divisor computing `𝒥(‖L‖)`, where `Y'` is compact, by the projection formula
  `μ'_*(𝒪_{Y'}(G') ⊗ μ'^*𝒪_X(-tH)) ≅ μ'_*𝒪_{Y'}(G') ⊗ 𝒪_X(-tH)`; the push-forwards along `μ` and
  `μ'` are isomorphic because they have the same sections in `K(X)`.
* The negative tensor power `𝓛^{⊗ -t}` is `Stacks.Ample.tensorPowModule X 𝓛 (-t)`, and the
  isomorphism `𝓛 ≅ 𝒪_X(H)` is with `Mori.Divisor.divisorialSheaf H`.
* Cohomology is `AlgebraicGeometry.cohomologyOverField ℂ sX`, and vanishing is `Subsingleton`.
* The ampleness hypothesis `M - tH - L` is `Flips.IsRelativelyAmple` along `sX`.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry II*, Theorem 11.2.12][Laz04]
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Mori.RDivisor

open MMP.Intersection (multiplierIdealSections)

section TwistAux

open MMP.Mori

/-- For a Cartier divisor `C` the multiplication map `𝒪_Y(D) ⊗ 𝒪_Y(C) ⟶ 𝒪_Y(D + C)` is an
isomorphism, for an arbitrary divisor `D`, on any locally Noetherian normal scheme. -/
private theorem isIso_divisorialSheafTensorMul_of_isCartier {Y : Scheme.{0}}
    [IsLocallyNoetherian Y] [IsNormal Y] {D C : Divisor Y} (hC : C.IsCartier) :
    IsIso (Divisor.divisorialSheafTensorMul D C) := by
  unfold Divisor.divisorialSheafTensorMul
  rw [PresheafOfModules.sheafificationAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact MMP.Threefold.isIso_sheafificationHomEquiv_symm_of_isLocallyBijective _
    (MMP.Threefold.isLocallyInjective_divisorialTensorMul hC)
    (MMP.Threefold.isLocallySurjective_divisorialTensorMul hC)

/-- **The projection formula**, in degree zero: `h_*(F ⊗ h^* L) ≅ h_* F ⊗ L` for invertible `L`. -/
private theorem nonempty_pushforward_tensor_pullback_iso {Z W : Scheme.{0}} (h : Z ⟶ W)
    (F : Z.Modules) (L : W.Modules) [Stacks.Ample.IsInvertibleModule W L] :
    Nonempty ((Scheme.Modules.pushforward h).obj (F ⊗ (Scheme.Modules.pullback h).obj L) ≅
      (Scheme.Modules.pushforward h).obj F ⊗ L) := by
  haveI := MMP.SemiampleSections.isIso_projectionFormulaNatTrans h L
  exact ⟨(asIso ((MMP.SemiampleSections.projectionFormulaNatTrans h L).app F)).symm⟩

/-- `𝒪_X(H)^{⊗ -t} ≅ 𝒪_X(-tH)` for a Cartier divisor `H`. -/
private theorem nonempty_tensorPowModule_neg_iso {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {H : Divisor X} (hH : H.IsCartier) (t : ℕ) :
    haveI := hH.isInvertibleModule_divisorialSheaf
    Nonempty (Stacks.Ample.tensorPowModule X H.divisorialSheaf (-(t : ℤ)) ≅
      (-(t • H)).divisorialSheaf) := by
  haveI := hH.isInvertibleModule_divisorialSheaf
  have hF : (-(t • H)).IsCartier := (hH.nsmul t).neg
  obtain ⟨eP⟩ := hH.nonempty_tensorPowModule_iso_divisorialSheaf_zsmul t
  have h0 : (0 : Divisor X) = -(t • H) + (t : ℤ) • H := by
    simp [natCast_zsmul]
  exact ⟨(λ_ _).symm ≪≫ whiskerRightIso Divisor.divisorialSheafZeroIso.symm _ ≪≫
    whiskerRightIso (eqToIso (congrArg Divisor.divisorialSheaf h0) ≪≫
      (hF.divisorialSheafTensorIso (hH.zsmul (t : ℤ))).symm ≪≫ whiskerLeftIso _ eP.symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (Stacks.Ample.tensorPowModuleAddIso X _ (t : ℤ) (-(t : ℤ)) ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X _ (add_neg_cancel (t : ℤ)) ≪≫
      Stacks.Ample.tensorPowModuleZeroIso X _) ≪≫ ρ_ _⟩

/-- For compact `Y`, the right derived functors of global sections vanish in every degree `i > 0`
on `μ_*𝒪_Y(G + (K + M)_Y) ⊗ 𝓛^{⊗ -t}`. -/
private theorem isZero_rightDerived_tensorPowModule_of_compactSpace
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [MMP.Mori.IsVariety ℂ sX] (hXs : MMP.Mori.IsSmoothScheme sX)
    (hXp : IsProjectiveMorphism sX) {L : RDivisor X} {M H : Divisor X}
    (𝓛 : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property 𝓛]
    (h𝓛 : Nonempty (𝓛 ≅ H.divisorialSheaf)) (t : ℕ)
    (hML : MMP.Flips.IsRelativelyAmple sX
      (Divisor.toRDivisor M - (t : ℝ) • Divisor.toRDivisor H - L))
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{0}} {μ : Y ⟶ X} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [IsDominant μ] (hμ : MMP.Mori.IsBirationalMorphism μ) {G : Divisor Y}
    (hG : L.asymptoticMultiplierIdeal sX = multiplierIdealSections μ G)
    {KMμ : Divisor Y}
    {hKMμ : ∀ C : irreducibleComponents Y, μ (MMP.Mori.componentGenericPoint Y C) ∉ (K + M).supp}
    (hKM : (K + M).IsPullback μ hKMμ KMμ) {i : ℕ} (hi : 0 < i) :
    IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj
      ((Scheme.Modules.pushforward μ).obj (G + KMμ).divisorialSheaf ⊗
        @Stacks.Ample.tensorPowModule X 𝓛 ‹_› (-(t : ℤ)))) := by
  classical
  have hcart := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  have hHc : H.IsCartier := hcart H
  haveI := hHc.isInvertibleModule_divisorialSheaf
  have hBc : (-(t • H)).IsCartier := hcart _
  have hBμ := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ (-(t • H))
  obtain ⟨Bμ, hpB⟩ := hBc.exists_isPullback hBμ
  have hMc : (K + M).IsCartier := hcart _
  have hsum := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ
    (K + (M + -(t • H)))
  have hpS : (K + (M + -(t • H))).IsPullback μ hsum (KMμ + Bμ) :=
    Divisor.IsPullback.of_eq (add_assoc K M _)
      (Divisor.IsPullback.add hMc hBc (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant
        μ (K + M + -(t • H))) hKM hpB)
  have hML' : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor (M + -(t • H)) - L) := by
    have : Divisor.toRDivisor (M + -(t • H)) =
        Divisor.toRDivisor M - (t : ℝ) • Divisor.toRDivisor H := by
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]
    rw [this]
    exact hML
  have hvan := isZero_rightDerived_pushforward_of_asymptoticMultiplierIdeal_eq hXs hXp hML' hK hμ
    hG hsum hpS hi
  obtain ⟨eN⟩ := nonempty_tensorPowModule_neg_iso hHc t
  obtain ⟨e𝓛⟩ := h𝓛
  haveI h𝓛inv : Stacks.Ample.IsInvertibleModule X 𝓛 := ‹_›
  let eN' : Stacks.Ample.tensorPowModule X 𝓛 (-(t : ℤ)) ≅ (-(t • H)).divisorialSheaf :=
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X 𝓛
      H.divisorialSheaf e𝓛 (-(t : ℤ)) ≪≫ eN
  haveI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X 𝓛 (-(t : ℤ))) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X 𝓛 _
  have hBμc : Bμ.IsCartier := hpB.isCartier hBc
  obtain ⟨ePF⟩ := nonempty_pushforward_tensor_pullback_iso μ (G + KMμ).divisorialSheaf
    (Stacks.Ample.tensorPowModule X 𝓛 (-(t : ℤ)))
  haveI hiso : IsIso (Divisor.divisorialSheafTensorMul (G + KMμ) Bμ) :=
    isIso_divisorialSheafTensorMul_of_isCartier hBμc
  let e3 : (G + KMμ).divisorialSheaf ⊗
      (Scheme.Modules.pullback μ).obj (Stacks.Ample.tensorPowModule X 𝓛 (-(t : ℤ))) ≅
      (G + (KMμ + Bμ)).divisorialSheaf :=
    whiskerLeftIso _ ((Scheme.Modules.pullback μ).mapIso eN' ≪≫
      (hpB.divisorialSheafIso (hBc := hBc)).symm) ≪≫
    @asIso _ _ _ _ (Divisor.divisorialSheafTensorMul (G + KMμ) Bμ) hiso ≪≫
    eqToIso (by rw [add_assoc])
  exact IsZero.of_iso hvan (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived
    i).mapIso (ePF.symm ≪≫ (Scheme.Modules.pushforward μ).mapIso e3))

end TwistAux

/-- **Nadel vanishing for the twisted sheaves.** Let `X` be a smooth projective variety over `ℂ`
(structure morphism `sX`) with canonical divisor `K`, `L` an `ℝ`-divisor, `M`, `H` divisors and
`𝓛 ≅ 𝒪_X(H)` an invertible sheaf on `X`, and `t` a natural number with `M - tH - L` ample. Let
`μ : Y ⟶ X` be a birational morphism from a normal integral scheme and `G` a divisor on `Y` with
`𝒥(‖L‖) = μ_*𝒪_Y(G)`, and `(K + M)_Y` the pull-back of `K + M`, so that
`μ_*𝒪_Y(G + (K + M)_Y) = 𝒥(‖L‖) ⊗ 𝒪_X(K + M)`. Then
`Hⁱ(X, μ_*𝒪_Y(G + (K + M)_Y) ⊗ 𝓛^{⊗ -t}) = 0` for every `i > 0`. -/
@[mmp "lem_nud_growth_movable_nadel_twist"]
public theorem subsingleton_cohomologyOverField_tensorPowModule_of_asymptoticMultiplierIdeal_eq
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [MMP.Mori.IsVariety ℂ sX] (hXs : MMP.Mori.IsSmoothScheme sX)
    (hXp : IsProjectiveMorphism sX) {L : RDivisor X} {M H : Divisor X}
    (𝓛 : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property 𝓛]
    (h𝓛 : Nonempty (𝓛 ≅ H.divisorialSheaf)) (t : ℕ)
    (hML : MMP.Flips.IsRelativelyAmple sX
      (Divisor.toRDivisor M - (t : ℝ) • Divisor.toRDivisor H - L))
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{0}} {μ : Y ⟶ X} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsDominant μ] (hμ : MMP.Mori.IsBirationalMorphism μ) {G : Divisor Y}
    (hG : L.asymptoticMultiplierIdeal sX = multiplierIdealSections μ G)
    (hKMμ : ∀ C : irreducibleComponents Y, μ (MMP.Mori.componentGenericPoint Y C) ∉ (K + M).supp)
    {KMμ : Divisor Y} (hKM : (K + M).IsPullback μ hKMμ KMμ) {i : ℕ} (hi : 0 < i) :
    Subsingleton (cohomologyOverField ℂ sX
      ((Scheme.Modules.pushforward μ).obj (G + KMμ).divisorialSheaf ⊗
        @Stacks.Ample.tensorPowModule X 𝓛 ‹_› (-(t : ℤ))) i) := by
  classical
  haveI hXv : MMP.Mori.IsVariety ℂ sX := inferInstance
  by_cases hne : (rationalLinearSystemOver sX L).Nonempty
  swap
  · exfalso
    obtain ⟨U, hU, h1⟩ := nv_exists_one_mem_multiplierIdealSections μ
      hμ.functionFieldMap_bijective G
    rw [← hG] at h1
    obtain ⟨-, hloc⟩ := h1
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).1 hU
    obtain ⟨V, -, -, hmem⟩ := hloc x hx
    have h10 : (1 : X.functionField) = 0 :=
      AddSubmonoid.closure_induction (motive := fun x _ => x = 0)
        (fun h hh => absurd (let ⟨D, hD, _⟩ := hh; ⟨D, hD⟩) hne) rfl
        (fun x y _ _ hx hy => by rw [hx, hy, add_zero]) hmem
    exact one_ne_zero h10
  obtain ⟨D, hD, Dc, hw, hMI⟩ := exists_isMultiplierIdeal_asymptoticMultiplierIdeal
    hXv hXs L hne
  obtain ⟨Y', μ', hMI''⟩ := hMI
  obtain ⟨hlog, i1, i2, i3, i4, Kc, wK, F, -, -, -, hJ⟩ := hMI''
  haveI := i1
  haveI := i2
  haveI := i3
  haveI := i4
  haveI : IsProper μ' := isProper_of_isProjectiveMorphism μ' hlog.1
  haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace μ'
  have hcart : ∀ E : Divisor X, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  have hMc : (K + M).IsCartier := hcart _
  have hMμ' := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ' (K + M)
  obtain ⟨Mμ', hpb'⟩ := hMc.exists_isPullback hMμ'
  have hsec := MMP.Intersection.NadelTransfer.multiplierIdealSections_add_pullback_congr hMc hKM
    hpb' (hG.symm.trans hJ)
  obtain ⟨e⟩ := MMP.Intersection.NadelTransfer.nonempty_iso_pushforward_of_multiplierIdealSections_eq
    μ μ' hμ.functionFieldMap_bijective hlog.2.1.functionFieldMap_bijective _ _ hsec
  have hvan := isZero_rightDerived_tensorPowModule_of_compactSpace hXs hXp 𝓛 h𝓛 t hML hK
    hlog.2.1 hJ hpb' hi
  have hz := hvan.of_iso (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived
    i).mapIso (whiskerRightIso e _))
  have h2 := (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
    X.ringCatSheaf ⊤ i _).1 hz
  rw [(cohomologyOverFieldAddEquivHgroup ℂ sX _ i).toEquiv.subsingleton_congr]
  exact AddCommGrpCat.subsingleton_of_isZero h2

end MMP.Mori.RDivisor

end
