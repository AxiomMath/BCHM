module
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.ComputedByDivisor
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleNumericalInvariance
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
import all MMP.AlgebraicGeometry.Vanishing.NadelRealDivisor

/-!
# Nadel vanishing for asymptotic multiplier ideals

Let `X` be a smooth projective variety over `ℂ`, `L` an `ℝ`-divisor and `M` an integral divisor on
`X` such that `M - L` is ample. Then `Hⁱ(X, 𝒥(‖L‖) ⊗ 𝒪_X(K_X + M)) = 0` for every `i > 0`.

## Main results

* `Mori.RDivisor.isZero_rightDerived_pushforward_of_asymptoticMultiplierIdeal_eq`: Nadel vanishing
  for the asymptotic multiplier ideal `𝒥(‖L‖)`.

## Implementation notes

* `X` is a variety over `ℂ` with structure morphism `sX : X ⟶ Spec ℂ`, smooth
  (`Mori.IsSmoothScheme sX`) and projective (`AlgebraicGeometry.IsProjectiveMorphism sX`). The
  instances `IsLocallyNoetherian X`, `IsNormal X` and `CompactSpace X` follow from this; they are
  assumed because the divisor predicates are stated under them. Ampleness of `M - L` is
  `Flips.IsRelativelyAmple` along `sX`.
* The asymptotic multiplier ideal `Mori.RDivisor.asymptoticMultiplierIdeal` is an `𝒪_X`-submodule
  of `K(X)`, given by its sections. Its twist by `𝒪_X(K + M)`, for a canonical divisor `K`, is
  realised as a push-forward: whenever `μ : Y ⟶ X` is a birational morphism from a normal integral
  scheme and `G` a Weil divisor on `Y` with `𝒥(‖L‖) = μ_*𝒪_Y(G)` as subsets of `K(X) = K(Y)`
  (`Intersection.multiplierIdealSections`), the projection formula identifies
  `𝒥(‖L‖) ⊗ 𝒪_X(K + M)` with `μ_*𝒪_Y(G + μ^*(K + M))`. Its cohomology is the right derived functors
  of the global sections functor applied to that push-forward, as in
  `Intersection.IsMultiplierIdealOn.isZero_rightDerived_pushforward_divisorialSheaf`. A log
  resolution of a divisor computing `𝒥(‖L‖)` provides such `μ` and `G`.
* If `L` has no effective `ℚ`-linearly equivalent representative, `𝒥(‖L‖) = 0`; then
  `μ_*𝒪_Y(G) = 0`, so the push-forward `μ_*𝒪_Y(G + (K + M)_Y)` is the zero sheaf.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry II*, Theorem 11.2.12][Laz04]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Mori.RDivisor

open MMP.Intersection (multiplierIdealSections)

section NadelVanishingAux

/-- A dominant morphism of irreducible schemes maps the generic point to the generic point. -/
private theorem nv_map_genericPoint_eq {X Y : Scheme.{0}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  refine ((genericPoint_spec Y).eq ?_).symm
  change closure {f (genericPoint X)} = Set.univ
  refine Set.eq_univ_of_univ_subset ?_
  rw [← f.denseRange.closure_range]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, rfl⟩
  exact ((genericPoint_specializes x).map f.continuous).mem_closure

/-- A birational morphism does not map the generic point of a prime divisor to the generic
point. -/
private theorem nv_map_primeDivisor_genericPoint_ne {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (μ : Y ⟶ X) [IsDominant μ]
    (hbij : Function.Bijective (functionFieldMap μ)) (P : MMP.Mori.PrimeDivisor Y) :
    μ P.genericPoint ≠ genericPoint X := by
  intro h
  have := P.isDiscreteValuationRing_localRing
  have hsurj : Function.Surjective (algebraMap P.localRing Y.functionField) := by
    intro f
    obtain ⟨g, rfl⟩ := hbij.2 f
    have key : ∃ a : X.presheaf.stalk (μ P.genericPoint),
        algebraMap (X.presheaf.stalk (μ P.genericPoint)) X.functionField a = g := by
      rw [h]
      have hcl : closure {genericPoint X} ∈ irreducibleComponents X := by
        rw [(genericPoint_spec X).def, irreducibleComponents_eq_singleton]
        rfl
      letI : Algebra (X.presheaf.stalk (genericPoint X)) X.functionField :=
        stalkFunctionFieldAlgebra X (genericPoint X)
      haveI : IsFractionRing (X.presheaf.stalk (genericPoint X)) X.functionField :=
        inferInstance
      exact (IsFractionRing.surjective_iff_isField (R := X.presheaf.stalk (genericPoint X))
        (K := X.functionField)).2
        (isField_stalk_of_closure_mem_irreducibleComponents X _ hcl) g
    obtain ⟨a, rfl⟩ := key
    exact ⟨_, (MMP.Mori.functionFieldMap_algebraMap_stalk μ P.genericPoint a).symm⟩
  have hf : IsField P.localRing := (IsFractionRing.surjective_iff_isField (R := P.localRing)
    (K := Y.functionField)).1 hsurj
  exact IsDiscreteValuationRing.not_isField _ hf

/-- Over a suitable nonempty open, the constant `1` is a section of `μ_*𝒪_Y(G)`. -/
private theorem nv_exists_one_mem_multiplierIdealSections {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (μ : Y ⟶ X) [IsDominant μ]
    (hbij : Function.Bijective (functionFieldMap μ)) (G : Divisor Y) :
    ∃ U : X.Opens, U ≠ ⊥ ∧ (1 : X.functionField) ∈ multiplierIdealSections μ G U := by
  classical
  let Z : Set X := ⋃ P ∈ G.support, closure {μ P.genericPoint}
  have hZ : IsClosed Z :=
    Set.Finite.isClosed_biUnion G.support.finite_toSet fun P _ => isClosed_closure
  have hη : genericPoint X ∉ Z := by
    simp only [Z, Set.mem_iUnion, not_exists]
    intro P _ h
    have h1 : μ P.genericPoint ⤳ genericPoint X := specializes_iff_mem_closure.2 h
    exact nv_map_primeDivisor_genericPoint_ne μ hbij P
      ((genericPoint_specializes _).antisymm h1).eq.symm
  refine ⟨⟨Zᶜ, hZ.isOpen_compl⟩, ?_, ?_, ?_⟩
  · intro h
    have : genericPoint X ∈ (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens) := hη
    rw [h] at this
    exact this
  · intro h
    exfalso
    have : genericPoint Y ∈ μ ⁻¹ᵁ (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens) := by
      change μ (genericPoint Y) ∈ Zᶜ
      rw [nv_map_genericPoint_eq μ]
      exact hη
    rw [h] at this
    exact this
  · intro P hP
    rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
    by_contra hlt
    have hmem : P ∈ G.support := Finsupp.mem_support_iff.2 fun h0 => hlt (by
      change 0 ≤ G P
      rw [h0])
    have hη' := MMP.Intersection.genericPoint_mem_of_support_inter_nonempty P hP
    have h2 : μ P.genericPoint ∈ Zᶜ := hη'
    exact h2 (Set.mem_iUnion₂.2 ⟨P, hmem, subset_closure rfl⟩)

/-- `M - D` is ample once `M - L` is and `D ∼_{ℚ} L`. -/
private theorem nv_isRelativelyAmple_sub_of_qLinearlyEquivalentOver
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [MMP.Mori.IsVariety ℂ sX] (hXp : IsProjectiveMorphism sX)
    {L D : RDivisor X} {M : Divisor X}
    (hML : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor M - L))
    (hD : QLinearlyEquivalentOver sX D L) :
    MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor M - D) := by
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI hXpv : AlgebraicGeometry.IsProjectiveVariety ℂ sX := ⟨hXp⟩
  haveI hpt : AlgebraicGeometry.IsProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    (AlgebraicGeometry.isProjectiveVariety_iff ℂ _).mpr
      ⟨(MMP.Mori.isVariety_iff ℂ _).mpr ⟨inferInstance, inferInstance, inferInstance,
        inferInstance⟩, MMP.isProjectiveMorphism_of_isClosedImmersion _⟩
  obtain ⟨k, l, r, φ, s, Lj, hLj, hDL⟩ := hD
  have hR : RLinearlyEquivalentOver sX (Divisor.toRDivisor M - D)
      (Divisor.toRDivisor M - L) := by
    refine ⟨k, l, fun i => -(r i : ℝ), φ, fun j => -(s j : ℝ), Lj, hLj, ?_⟩
    have : (Divisor.toRDivisor M - D) - (Divisor.toRDivisor M - L) = -(D - L) := by abel
    rw [this, hDL]
    simp only [neg_smul, Finset.sum_neg_distrib]
    abel
  exact MMP.Flips.IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hXpv hpt
    (Category.comp_id sX) hML (hR.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sX))

end NadelVanishingAux

/-- **Nadel vanishing for asymptotic multiplier ideals.** Let `X` be a smooth projective variety
over `ℂ` (structure morphism `sX`), `L` an `ℝ`-divisor and `M` an integral divisor on `X` with
`M - L` ample. Let `μ : Y ⟶ X` be a birational morphism from a normal integral scheme and `G` a
divisor on `Y` with `𝒥(‖L‖) = μ_*𝒪_Y(G)`, let `K` be a canonical divisor of `X` and `(K + M)_Y`
the pull-back of `K + M` to `Y`. Then `Hⁱ(X, μ_*𝒪_Y(G + (K + M)_Y)) = 0` for every `i > 0`; this
sheaf is `𝒥(‖L‖) ⊗ 𝒪_X(K + M)`. -/
@[mmp "lem_ami_nadel_vanishing"]
public theorem isZero_rightDerived_pushforward_of_asymptoticMultiplierIdeal_eq
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [MMP.Mori.IsVariety ℂ sX] (hXs : MMP.Mori.IsSmoothScheme sX)
    (hXp : IsProjectiveMorphism sX) {L : RDivisor X} {M : Divisor X}
    (hML : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor M - L))
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{0}} {μ : Y ⟶ X} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsDominant μ] (hμ : MMP.Mori.IsBirationalMorphism μ) {G : Divisor Y}
    (hG : L.asymptoticMultiplierIdeal sX = multiplierIdealSections μ G)
    (hKMμ : ∀ C : irreducibleComponents Y, μ (MMP.Mori.componentGenericPoint Y C) ∉ (K + M).supp)
    {KMμ : Divisor Y} (hKM : (K + M).IsPullback μ hKMμ KMμ) {i : ℕ} (hi : 0 < i) :
    IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj
      ((Scheme.Modules.pushforward μ).obj (G + KMμ).divisorialSheaf)) := by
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
  have hMD := nv_isRelativelyAmple_sub_of_qLinearlyEquivalentOver hXp hML hD.2
  obtain ⟨Y', μ', hMI''⟩ := hMI
  have hMI0 := hMI''
  obtain ⟨hlog, i1, i2, i3, i4, Kc, wK, F, -, -, -, hJ⟩ := hMI''
  haveI := i1
  haveI := i2
  haveI := i3
  haveI := i4
  haveI : IsProper μ' := isProper_of_isProjectiveMorphism μ' hlog.1
  haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace μ'
  have hMc : (K + M).IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hXs _
  have hMμ' := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ' (K + M)
  obtain ⟨Mμ', hpb'⟩ := hMc.exists_isPullback hMμ'
  have hvan := MMP.Intersection.IsMultiplierIdealOn.isZero_rightDerived_pushforward_divisorialSheaf
    hXs hXp hw hD.1 hMD hK hMI0 hJ hMμ' hpb' hi
  have hsec := MMP.Intersection.NadelTransfer.multiplierIdealSections_add_pullback_congr hMc hKM
    hpb' (hG.symm.trans hJ)
  obtain ⟨e⟩ := MMP.Intersection.NadelTransfer.nonempty_iso_pushforward_of_multiplierIdealSections_eq
    μ μ' hμ.functionFieldMap_bijective hlog.2.1.functionFieldMap_bijective _ _ hsec
  exact IsZero.of_iso hvan
    (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).mapIso e)

end MMP.Mori.RDivisor

end
