module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentWithForms
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormChangeRCartier
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.FormIndependence
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentPullbackForm
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentSmooth
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePullback
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformLocalRing
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.MMP.Fourfold.Conductor.ExceptionalFamilyTriviality
public import MMP.AlgebraicGeometry.Resolution.Principalization.ResolutionPrincipalization
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# Independence of the different from the choice of top forms

Let `X` be a normal variety over a field `k` of characteristic zero, `S` a normal prime divisor
of `X` with inclusion `j : S ⟶ X`, and `B` an `ℝ`-divisor on `X`. Let `(σ, ρ)` and `(σ', ρ')` be
two pairs of nonzero rational top forms on `X` and on `S` with `ρ = Res_S σ` and `ρ' = Res_S σ'`
(`IsTopFormResidue`). If `Θ = Diff^{σ,ρ}_S(B)` (`RDivisor.IsDifferent`), then also
`Θ = Diff^{σ',ρ'}_S(B)`.

## Main results

* `RDivisor.IsDifferent.of_isTopFormResidue`: `Diff^{σ,ρ}_S(B) = Diff^{σ',ρ'}_S(B)` for any two
  pairs `(σ, ρ)` and `(σ', ρ')` of nonzero rational top forms with `ρ = Res_S σ` and
  `ρ' = Res_S σ'`.

## Implementation notes

`RDivisor.IsDifferent.of_isTopFormResidue` is stated over every field of characteristic zero, where
log resolutions exist, rather than over `ℂ`. `RDivisor.IsDifferent` is a predicate on `Θ`, so the
equality `Diff^{σ,ρ}_S(B) = Diff^{σ',ρ'}_S(B)` is stated as the implication from
`Θ = Diff^{σ,ρ}_S(B)` to `Θ = Diff^{σ',ρ'}_S(B)`, which is symmetric in `(σ, ρ)` and `(σ', ρ')`.
The hypotheses that `div_X(σ) + S + B` be `ℝ`-Cartier and that `coeff_S B = 0` are not assumed:
both follow from `Θ = Diff^{σ,ρ}_S(B)`, since a divisor with a restriction is a real combination of
Cartier divisors with coefficient zero along `S`, and `coeff_S div_X(σ) = -1`. The divisor `S` is
given by a closed immersion `j : S ⟶ X` together with the prime divisor `P` of `X` whose generic
point is the image of the generic point of `S`, and the dimension of `X` is written `n + 1`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition–Lemma on adjunction
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X S : Scheme.{u}}
  [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
  [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]

section Aux

/-- **Smooth strict transform on a log resolution.** A prime divisor `P` of a normal variety `X`
over a field of characteristic zero has, on a smooth projective birational model `f : Y ⟶ X`
adapted to `P`, a strict transform `Q` which is a prime divisor with `f η_Q = η_P` and whose
reduced subscheme is smooth over `k`. -/
private theorem exists_smooth_strictTransform {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) (P : PrimeDivisor X) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (Q : PrimeDivisor Y), IsProper f ∧
      IsNormalVariety k (f ≫ sX) ∧ IsBirationalMorphism f ∧ IsSmoothScheme (f ≫ sX) ∧
      topologicalKrullDim Y = topologicalKrullDim X ∧ f Q.genericPoint = P.genericPoint ∧
      Smooth (Q.idealSheaf.subschemeι ≫ f ≫ sX) := by
  classical
  obtain ⟨Y, f, hres, -, hsnc, -⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX {P}
  haveI : MMP.Mori.IsVariety k (f ≫ sX) := hres.isVariety_source
  haveI : LocallyOfFiniteType (f ≫ sX) := hres.isVariety_source.toLocallyOfFiniteType
  haveI : IsProper f := hres.isProjective.isProper
  have hsr : IsSmoothResolution sX f :=
    ⟨inferInstance, hres.isBirationalMorphism, hres.isSmoothScheme⟩
  haveI : IsIntegral Y := hsr.isIntegral
  haveI : IsNormal Y := hsr.isNormal
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  have hWn : IsNormalVariety k (f ≫ sX) := (hsr.isNormalVariety hX).1
  have hb : IsBirationalMorphism f := hres.isBirationalMorphism
  have hsm : IsSmoothScheme (f ≫ sX) := hres.isSmoothScheme
  haveI : CompactSpace Y := haveI := hres.isVariety_source.toQuasiCompact
    QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  obtain ⟨E, hE, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hWn hb P
  refine ⟨Y, f, E, inferInstance, hWn, hb, hsm, (hsr.isNormalVariety hX).2.1, hE, ?_⟩
  set Z : TopologicalSpace.Closeds Y := ⟨_, hsnc.1⟩
  have hEZ : E.genericPoint ∈ (Z : Set Y) := by
    right
    change f E.genericPoint ∈
      (({P} : Finset (PrimeDivisor X)).sup fun E => (E.idealSheaf.support : Set X))
    rw [Finset.sup_singleton, hE]
    change P.genericPoint ∈ (P.support : Set X)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs, hsncs⟩ : ∃ s : Finset (PrimeDivisor Y),
      (⋃ E ∈ s, (E.support : Set Y)) = (Z : Set Y) ∧
        DivisorWithCoeffs.IsSNC (f ≫ sX) (∑ E ∈ s, Finsupp.single E (1 : ℤ)) := by
    rcases MMP.ProgramBaseChange.isSNCSubset_of_isSNCClosedSubset hsm (S := Z) hsnc with
      hbot | h'
    · exfalso
      have h' := hEZ
      rw [hbot] at h'
      exact h'
    · exact h'
  have hmem : E ∈ (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Divisor Y).support := by
    have hP := hEZ
    rw [← hs] at hP
    obtain ⟨F, hFs, hF⟩ := Set.mem_iUnion₂.1 hP
    obtain rfl := MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hF
    rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply, hFs]
  have h := MMP.Fourfold.smooth_iSup_idealSheaf_of_isSNC (f ≫ sX) hsncs {E}
    (Finset.singleton_subset_iff.2 hmem)
  rwa [show (⨆ F ∈ ({E} : Finset (PrimeDivisor Y)), F.idealSheaf) = E.idealSheaf by simp] at h

/-- A morphism from an integral scheme into `X` whose image lies in the image of a closed
immersion from an integral scheme factors through it. -/
private theorem exists_lift_of_range_subset {S T X : Scheme.{u}} [IsIntegral S] [IsIntegral T]
    (j : S ⟶ X) [IsClosedImmersion j] (h : T ⟶ X) (hh : Set.range h ⊆ Set.range j) :
    ∃ g : T ⟶ S, g ≫ j = h := by
  refine ⟨IsClosedImmersion.lift j h ?_, IsClosedImmersion.lift_fac j h _⟩
  rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
    Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
  refine Scheme.IdealSheafData.vanishingIdeal_antimono ?_
  rw [← SetLike.coe_subset_coe, TopologicalSpace.Closeds.coe_closure,
    TopologicalSpace.Closeds.coe_closure]
  exact closure_mono hh

/-- On a smooth scheme every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothScheme' {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [IsNormal Y] (hsm : IsSmoothScheme sY)
    (D : RDivisor Y) : Flips.IsCartierCombination D := by
  classical
  have hc := MMP.Fourfold.isCartier_of_isSmoothScheme hsm
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : PrimeDivisor Y) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : PrimeDivisor Y) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction' {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- A crepant boundary exists as soon as `div_X(σ) + Δ` is `ℝ`-Cartier. -/
private theorem exists_isCrepantBoundaryWith {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {n : ℕ}
    {σ : RationalTopForms sX n} (hn : topologicalKrullDim X = n) (hσ : σ ≠ 0) {Δ : RDivisor X}
    (hΔ : Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ)) :
    ∃ ΔY : RDivisor Y, Flips.IsCrepantBoundaryWith sX f σ Δ ΔY := by
  classical
  obtain ⟨m, r, L, hL, hD⟩ := hΔ
  have hgen : ∀ i (Z : irreducibleComponents Y), f (componentGenericPoint Y Z) ∉ (L i).supp :=
    fun i Z => Flips.map_componentGenericPoint_notMem_supp_of_isDominant f (L i) Z
  choose L' hL' using fun i => (hL i).exists_isPullback (f := f) (hgen i)
  refine ⟨∑ i, r i • Divisor.toRDivisor (L' i) -
    Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))),
    hn, hσ, ?_⟩
  rw [add_sub_cancel]
  exact ⟨m, r, L, L', hL, hD, fun i => ⟨hgen i, hL' i⟩, rfl⟩

end Aux

/-- A closed immersion from an integral scheme sending the generic point to the generic point of a
prime divisor `P` has image the support of `P`. -/
theorem range_base_eq_support_of_genericPoint_eq {j : S ⟶ X} [IsClosedImmersion j]
    {P : PrimeDivisor X} (hP : j (genericPoint S) = P.genericPoint) :
    Set.range j.base = (P.support : Set X) := by
  have h1 := (genericPoint_spec S).image j.base.hom.continuous
  rw [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq, hP] at h1
  have h2 : IsGenericPoint P.genericPoint (P.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isGenericPoint_closure
  exact h1.def.symm.trans h2.def

/-- If a prime divisor `Q` of `Y` maps to the generic point of a prime divisor `P` of `X`, then
the image in `X` of any scheme `T` mapping into `Q` lies in the support of `P`, hence in the image
of any closed immersion `j` with image `P.support`. -/
theorem range_comp_subset_range_of_map_genericPoint_eq {j : S ⟶ X} {P : PrimeDivisor X}
    (hjS : Set.range j.base = (P.support : Set X)) {Y T : Scheme.{u}} {f : Y ⟶ X}
    {Q : PrimeDivisor Y} {ι : T ⟶ Y} (hι : Set.range ι.base = (Q.support : Set Y))
    (hfQ : f Q.genericPoint = P.genericPoint) : Set.range (ι ≫ f) ⊆ Set.range j := by
  rintro _ ⟨t, rfl⟩
  have h1 : ι t ∈ (Q.support : Set Y) := by
    rw [← hι]
    exact ⟨t, rfl⟩
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at h1
  have h2 := h1.map f.base.hom.continuous
  rw [hfQ] at h2
  have h3 : f (ι t) ∈ (P.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact specializes_iff_mem_closure.1 h2
  rwa [← hjS] at h3

/-- A lift `g` through a closed immersion `j` of a morphism sending the generic point of an
integral scheme `T` to the generic point of `Q` sends it to the generic point of `S`. -/
theorem map_genericPoint_eq_of_comp_eq {j : S ⟶ X} [IsClosedImmersion j] {P : PrimeDivisor X}
    (hP : j (genericPoint S) = P.genericPoint) {Y T : Scheme.{u}} [IsIntegral T] {f : Y ⟶ X}
    {Q : PrimeDivisor Y} {ι : T ⟶ Y} (hι : ι (genericPoint T) = Q.genericPoint)
    (hfQ : f Q.genericPoint = P.genericPoint) {g : T ⟶ S} (hg : g ≫ j = ι ≫ f) :
    g (genericPoint T) = genericPoint S := by
  apply j.isClosedEmbedding.injective
  change (g ≫ j) _ = j _
  rw [hg, hP]
  exact (congrArg f hι).trans hfQ

/-- A morphism of integral schemes sending the generic point to the generic point is dominant. -/
theorem isDominant_of_map_genericPoint_eq {T : Scheme.{u}} [IsIntegral T] {g : T ⟶ S}
    (hg : g (genericPoint T) = genericPoint S) : IsDominant g := by
  refine ⟨?_⟩
  refine Dense.mono (Set.singleton_subset_iff.2 ⟨_, hg⟩) ?_
  exact dense_iff_closure_eq.2 (genericPoint_spec S)

/-- **Independence of the different from the choice of top forms.** Let `X` be a normal variety of
dimension `n + 1` over a field of characteristic zero, `j : S ⟶ X` the inclusion of a normal prime
divisor `P`, and `B` an `ℝ`-divisor on `X`. If `(σ, ρ)` and `(σ', ρ')` are pairs of nonzero
rational top forms with `ρ = Res_S σ` and `ρ' = Res_S σ'`, and `Θ = Diff^{σ,ρ}_S(B)`, then
`Θ = Diff^{σ',ρ'}_S(B)`. -/
@[mmp "lem_bpr_different_independent"]
public theorem RDivisor.IsDifferent.of_isTopFormResidue [CharZero k]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {j : S ⟶ X} [IsClosedImmersion j] {P : PrimeDivisor X}
    (hP : j (genericPoint S) = P.genericPoint) {n : ℕ} (hn : topologicalKrullDim X = n + 1)
    {σ σ' : RationalTopForms sX (n + 1)} {ρ ρ' : RationalTopForms (j ≫ sX) n}
    (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hσρ : IsTopFormResidue sX j σ ρ)
    (hσ' : σ' ≠ 0) (hρ' : ρ' ≠ 0) (hσρ' : IsTopFormResidue sX j σ' ρ')
    {B : RDivisor X} {Θ : RDivisor S} (hΘ : RDivisor.IsDifferent sX j P σ ρ B Θ) :
    RDivisor.IsDifferent sX j P σ' ρ' B Θ := by
  classical
  haveI : PerfectField k := inferInstance
  have hjS := range_base_eq_support_of_genericPoint_eq hP
  obtain ⟨Y, f, Q, hfp, hY, hb, hsm, hdimYX, hfQ, hsmT⟩ := exists_smooth_strictTransform hX P
  haveI : IsProper f := hfp
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := haveI := hY.1.toQuasiCompact
    QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  haveI : IsDominant f := hb.isDominant
  haveI := Q.integral
  haveI : Smooth (Q.idealSheaf.subschemeι ≫ f ≫ sX) := hsmT
  haveI : LocallyOfFiniteType (Q.idealSheaf.subschemeι ≫ f ≫ sX) := inferInstance
  haveI : IsLocallyNoetherian Q.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Q.idealSheaf.subschemeι ≫ f ≫ sX)
  haveI : IsNormal Q.idealSheaf.subscheme := isNormal_of_isRegular _
    (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme ((MMP.Mori.isSmoothScheme_iff _).2 hsmT))
  haveI : CompactSpace Q.idealSheaf.subscheme :=
    Q.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  have hjT : Set.range Q.idealSheaf.subschemeι.base = (Q.support : Set Y) :=
    Q.idealSheaf.range_subschemeι
  have hjTη : Q.idealSheaf.subschemeι (genericPoint Q.idealSheaf.subscheme) = Q.genericPoint :=
    rfl
  obtain ⟨g, hg⟩ := exists_lift_of_range_subset j (Q.idealSheaf.subschemeι ≫ f)
    (range_comp_subset_range_of_map_genericPoint_eq hjS hjT hfQ)
  have hgη : g (genericPoint Q.idealSheaf.subscheme) = genericPoint S :=
    map_genericPoint_eq_of_comp_eq hP hjTη hfQ hg
  haveI : IsDominant g := isDominant_of_map_genericPoint_eq hgη
  have hQ : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hb) P = some Q :=
    Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hb hfQ
  have hP' : Flips.birationalInverseTransform f hb (Finsupp.single P (1 : ℤ)) =
      Finsupp.single Q 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hQ 1
  have hdimY : topologicalKrullDim Y = n + 1 := hdimYX.trans hn
  have hdimXn : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hn
  have hDP : (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + B).coeff P = 0 :=
    coeff_eq_zero_of_isRestriction' hΘ
  have hσP : (formDivisor sX σ).coeff P = -1 := hσρ.coeff_formDivisor_eq_neg_one hP
  have hBP : B.coeff P = 0 := by
    have h := hDP
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, hσP,
      DivisorWithCoeffs.coeff_single_self] at h
    push_cast at h
    linarith
  have hcc : Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sX σ) + (Finsupp.single P 1 + B)) := by
    obtain ⟨m, r, L, L', hLc, -, hD, -, -⟩ := hΘ
    exact ⟨m, r, L, hLc, by rwa [← add_assoc]⟩
  obtain ⟨Γ, hΓ⟩ := exists_isCrepantBoundaryWith f hdimXn hσ hcc
  have hΓQ : Γ.coeff Q = 1 := by
    rw [Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hb hΓ hQ]
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_single_self, hBP, add_zero]
  haveI : Smooth (f ≫ sX) := (isSmoothScheme_iff _).mp hsm
  obtain ⟨Ψ, hΨ, -⟩ := RDivisor.existsUnique_isRestriction Q.idealSheaf.subschemeι Q hjT
    (Γ - Finsupp.single Q 1) (isCartierCombination_of_isSmoothScheme' hsm _) (by
      rw [DivisorWithCoeffs.coeff_sub, hΓQ, DivisorWithCoeffs.coeff_single_self]; norm_num)
  have key : ∀ (τ : RationalTopForms sX (n + 1)) (ϱ : RationalTopForms (j ≫ sX) n), τ ≠ 0 →
      IsTopFormResidue sX j τ ϱ →
      RDivisor.IsDifferent sX j P τ ϱ B (RationalMap.transformDivisor g.toRationalMap Ψ) := by
    intro τ ϱ hτ hres
    have hΓτ := (Flips.isCrepantBoundaryWith_iff_of_ne_zero hX hY hb hσ hτ).1 hΓ
    have hresY := IsTopFormResidue.pullback_strictTransform hX hY hb hP' hP hjTη hg hres
    have hΨτ := (RDivisor.isDifferent_iff_isRestriction (f ≫ sX) hdimY
      Q.idealSheaf.subschemeι Q hjT hresY (Γ - Finsupp.single Q 1) Ψ).2 hΨ
    exact RDivisor.IsDifferent.transformDivisor_of_isCrepantBoundaryWith hX hjS hY hb hjT hQ hg
      hΓτ hΨτ
  have hres1 := key σ ρ hσ hσρ
  have hres2 := key σ' ρ' hσ' hσρ'
  have hcc' : Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + B) := by
    rwa [add_assoc]
  have huniq := (RDivisor.existsUnique_isRestriction j P hjS _ hcc' hDP).unique hΘ hres1
  have hΘeq : Θ = RationalMap.transformDivisor g.toRationalMap Ψ := add_right_cancel huniq
  rw [hΘeq]
  exact hres2

end MMP.Mori

end
