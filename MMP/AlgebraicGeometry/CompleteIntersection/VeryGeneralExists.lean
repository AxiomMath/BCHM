module
public import MMP.AlgebraicGeometry.CompleteIntersection.Dimension
public import MMP.AlgebraicGeometry.Variety.NotCountableUnionClosed
public import MMP.AlgebraicGeometry.Modules.AssociatedPointsFinite
public import MMP.AlgebraicGeometry.Bertini.GeneralHyperplane
public import MMP.AlgebraicGeometry.ProjectiveSpace.ProjComparison
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.CanonicalTensorProperSupport
public import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiSliceComponentModule

/-!
# Very general complete intersections exist

Let `X` be a smooth projective variety of dimension `n` over `ℂ`, `ι : X ⟶ ℙᴺ_ℂ` a closed
immersion over `ℂ` and `L ≅ ι^* 𝒪(1)`, for instance `L = 𝒪_X(H)` for a hyperplane class `H`.
Let `0 ≤ r < n`, `(𝒢_m)` a countable family of coherent `𝒪_X`-modules and `(Z_m)` a countable
family of closed subsets of `X` all of whose irreducible components have dimension at most
`n - 2`. Then there is a smooth complete-intersection sequence `s = (s₁, …, s_r)` of sections of
`L` such that, writing `W_j(s)` for the common zero scheme of `s₁, …, s_j`, for every `m`
multiplication by `s_{j+1}` is injective on `𝒢_m ⊗ 𝒪_{W_j(s)}` for `0 ≤ j < r`, and every
irreducible component of `Z_m ∩ W_r(s)` has dimension at most `n - 2 - r`.

The sections are chosen one at a time among the restrictions of linear forms on `ℙᴺ`: Bertini's
theorems on the smooth variety `W_j(s)` of dimension `n - j ≥ 2` give a dense open set of
members with smooth integral zero scheme, and the injectivity and dimension conditions exclude
countably many proper linear subspaces (the members vanishing at an associated point of some
`𝒢_m ⊗ 𝒪_{W_j(s)}`, or at a chosen point of some irreducible component of some `Z_m ∩ W_j(s)`),
which a complex vector space is not the union of.

## Main results

* `Intersection.exists_isSmoothCISequence_and_mono_and_le_closedsCodimension`: there is a smooth
  complete-intersection sequence `s` of `r` sections of `L` such that multiplication by `s_{j+1}`
  is injective on every `𝒢_m ⊗ 𝒪_{W_j(s)}` and every `Z_m ∩ W_r(s)` has all irreducible
  components of dimension at most `n - 2 - r`.

## Implementation notes

* [BCHM] fixes a divisor `H` with `𝒪_X(H) ≅ ι^* 𝒪(1)` and uses only the invertible sheaf
  `𝒪_X(H)`; the Lean theorem takes an invertible module `L` with `L ≅ ι^* 𝒪(1)`, and
  `L = H.divisorialSheaf` recovers the form in [BCHM]. Projective space and `𝒪(1)` are
  `Intersection.ProjSpace ℂ (ULift (Fin (N + 1)))` and `Intersection.ProjSpace.twistOne`.
* The families are indexed by an arbitrary countable type rather than by the positive integers.
* For a global section `σ` of `L` and an `𝒪_X`-module `F`, multiplication by `σ` is the map
  `F ≅ F ⊗ 𝒪_X ⟶ F ⊗ L` given by `σ : 𝒪_X ⟶ L`. The map of [BCHM] `F ⊗ L^{-1} ⟶ F` is its twist by
  `L^{-1}`; since tensoring with an invertible module is an equivalence, one is injective exactly
  when the other is. Here `F = 𝒢_m ⊗ 𝒪_{W_j(s)}`, where `𝒪_{W_j(s)}` is the pushforward of the
  structure sheaf along the closed immersion `W_j(s) ⟶ X`, and injectivity is `Mono` in
  `X.Modules`.
* On a variety of dimension `n`, an irreducible closed subset of dimension `d` has codimension
  `n - d`. So "every irreducible component of `Z` has dimension at most `n - 2 - k`" is stated as
  `k + 2 ≤ Mori.closedsCodimension Z`; for `k = n - 1` it says `Z = ∅`.
* The bound `r ≤ n - 1` is `r < n`, which contains `n ≥ 1`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

namespace MMP.Intersection

section Aux

attribute [local instance] MvPolynomial.gradedAlgebra

open Stacks.ModuleStalkSpecialization
open CategoryTheory.Limits

/-! ### Multiplication by a section is injective off the associated points -/

/-- Left whiskering for the monoidal structure on `X.Modules` is
`AlgebraicGeometry.Scheme.Modules.tensorLeftMap`. -/
private theorem whiskerLeft_eq_tensorLeftMap' {X : Scheme.{0}} (F G H : X.Modules) (φ : G ⟶ H) :
    F ◁ φ = (Scheme.Modules.tensorLeftMap F φ : F ⊗ G ⟶ F ⊗ H) := by
  rw [← id_tensorHom]
  have := Stacks.SheafOfModules.OnSpace.monoidal_tensorHom X.toRingedSpace (𝟙 F) φ
  erw [Category.id_comp, Category.comp_id] at this
  refine this.trans ?_
  erw [Functor.uncurry_obj_map]
  exact (congrArg (· ≫ _) (congrArg (fun t => NatTrans.app t G)
    (CategoryTheory.Functor.map_id _ F))).trans (Category.id_comp _)

private theorem injective_stalkLinearMap_comp_whiskerLeft' {X : Scheme.{0}} (F A B : X.Modules)
    (u : F ⟶ F ⊗ A) (g : A ⟶ B) (ξ : X)
    (hu : Function.Bijective (stalkLinearMap _ _ u ξ))
    (hg : Function.Bijective (stalkLinearMap A B g ξ)) :
    Function.Injective (stalkLinearMap F (F ⊗ B) (u ≫ F ◁ g) ξ) := by
  rw [whiskerLeft_eq_tensorLeftMap']
  exact (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_comp _ _ ξ hu
    (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_tensorLeftMap F g ξ hg)).injective

/-- Multiplication by a section `s` of an invertible module `L` is injective on a coherent sheaf
`F` as soon as `s` vanishes at no associated point of `F`. -/
private theorem mono_mul_of_forall_isAssociatedPoint_mem_nonvanishingLocus' {X : Scheme.{0}}
    [IsNoetherian X] (F : X.Modules)
    [SheafOfModules.IsCoherent F] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (s : Γ(L, ⊤))
    (h : ∀ ξ, Stacks.Divisors.IsAssociatedPoint F ξ →
      ξ ∈ Stacks.Ample.nonvanishingLocus L s) :
    Mono ((ρ_ F).inv ≫ F ◁ (SheafOfModules.unitHomEquiv L).symm
      ((Stacks.NonvanishingSpelling.sectionsEquiv X L).symm s)) := by
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent (M := F)
  have : L.IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule _
  have : (F ⊗ L).IsQuasicoherent :=
    @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace F _ ‹_› ‹_›
  have hφ : (SheafOfModules.unitHomEquiv L).symm
      ((Stacks.NonvanishingSpelling.sectionsEquiv X L).symm s) =
      Stacks.EnriquesSeveriZariski.sectionHom L s := by
    rfl
  refine Stacks.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints
    _ fun ξ => ?_
  by_cases hξ : Stacks.Divisors.IsAssociatedPoint F ξ
  · left
    rw [hφ]
    exact injective_stalkLinearMap_comp_whiskerLeft' F _ _ _ _ ξ
      (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_of_inverse _ _
        (ρ_ F).inv_hom_id (ρ_ F).hom_inv_id ξ)
      (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_sectionHom L s
        (h ξ hξ))
  · exact Or.inr hξ

/-- Multiplication by `σ` is injective on `𝒢 ⊗ 𝒪_W`. -/
private def MulMono {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (G : X.Modules)
    (I : X.IdealSheafData) (σ : Γ(L, ⊤)) : Prop :=
  Mono ((ρ_ (G ⊗ (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ _))).inv ≫
    _ ◁ (SheafOfModules.unitHomEquiv L).symm
      ((Stacks.NonvanishingSpelling.sectionsEquiv X L).symm σ))

/-! ### Avoiding countably many proper closed subsets of the space of linear forms -/

private theorem uncountable_complex : Uncountable ℂ := by
  have h : ¬ Countable ℝ := fun hc => Cardinal.not_countable_real (Set.countable_univ_iff.mpr hc)
  haveI : Uncountable ℝ := not_countable_iff.mp h
  exact Function.Injective.uncountable Complex.ofReal_injective

/-- A countable family of nonzero polynomials over `ℂ` has a common non-root. -/
private theorem exists_eval_ne_zero_of_countable {N : ℕ} {ι : Type*} [Countable ι]
    (P : ι → MvPolynomial (Fin (N + 1)) ℂ) (hP : ∀ i, P i ≠ 0) :
    ∃ a : Fin (N + 1) → ℂ, ∀ i, MvPolynomial.eval a (P i) ≠ 0 := by
  classical
  haveI := uncountable_complex
  let R := MvPolynomial (Fin (N + 1)) ℂ
  let sR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  haveI : LocallyOfFiniteType sR := by
    refine HasRingHomProperty.Spec_iff.mpr ?_
    rw [CommRingCat.hom_ofHom]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : IrreducibleSpace (Spec (CommRingCat.of R)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum R))
  obtain ⟨x, hx, hxZ⟩ := Scheme.exists_mem_closedPoints_forall_notMem sR
    (fun i => (PrimeSpectrum.zeroLocus {P i} : Set (PrimeSpectrum R)))
    (fun i => PrimeSpectrum.isClosed_zeroLocus _)
    (fun i h => by
      have h0 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.zeroLocus {P i} := by
        rw [h]; trivial
      exact hP i (by simpa [PrimeSpectrum.mem_zeroLocus] using h0))
  obtain ⟨a, ha⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx)
  refine ⟨a, fun i h0 => hxZ i ?_⟩
  have hsub : ({P i} : Set R) ⊆ x.asIdeal := by
    rw [Set.singleton_subset_iff, SetLike.mem_coe, ha,
      MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simpa [MvPolynomial.aeval_eq_eval] using h0
  exact (PrimeSpectrum.mem_zeroLocus (R := R) x {P i}).mpr hsub

open MMP.Threefold.Bridges in
/-- A dense open of the dual projective space contains the points `[a]` for `a` off a nonzero
polynomial. -/
private theorem exists_poly_of_dense_open {N : ℕ}
    (U : (AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N)).Opens)
    (hU : Dense (U : Set (AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N)))) :
    ∃ P : MvPolynomial (Fin (N + 1)) ℂ, P ≠ 0 ∧
      ∀ (a : Fin (N + 1) → ℂ) (ha : a ≠ 0), MvPolynomial.eval a P ≠ 0 → dualPoint a ha ∈ U := by
  classical
  haveI : Nonempty (AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N)) :=
    ⟨dualPoint (Pi.single 0 1) (fun h => by simpa using congrFun h 0)⟩
  obtain ⟨p, hp⟩ := hU.nonempty
  obtain ⟨_, ⟨g, rfl⟩, hpg, hgU⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).exists_subset_of_mem_open hp U.2
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hpg (Submodule.zero_mem _)
  refine ⟨g, hg0, fun a ha hga => hgU ?_⟩
  change g ∉ (RingHom.ker (MvPolynomial.eval a)).homogeneousCore
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
  intro h
  exact hga (RingHom.mem_ker.mp (Ideal.toIdeal_homogeneousCore_le _ _ h))

open MMP.Threefold.Bridges in
/-- For a point `y` of `ℙᴺ`, the linear forms `∑ aᵢ Tᵢ` lying in `y` form a proper subspace of the
coefficient space, hence lie off the zero set of a nonzero (linear) polynomial. -/
private theorem exists_poly_linearForm_notMem {N : ℕ}
    (y : AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N)) :
    ∃ ℓ : MvPolynomial (Fin (N + 1)) ℂ, ℓ ≠ 0 ∧ ∀ a : Fin (N + 1) → ℂ,
      MvPolynomial.eval a ℓ ≠ 0 →
        (linearForm a : MvPolynomial (Fin (N + 1)) ℂ) ∉ y.asHomogeneousIdeal := by
  classical
  let lf : (Fin (N + 1) → ℂ) →ₗ[ℂ] MvPolynomial (Fin (N + 1)) ℂ :=
    Fintype.linearCombination ℂ (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)
  have hlf : ∀ a, (linearForm a : MvPolynomial (Fin (N + 1)) ℂ) = lf a := fun a => by
    rw [coe_linearForm]
    simp [lf, Fintype.linearCombination_apply]
  set S : Submodule ℂ (Fin (N + 1) → ℂ) :=
    Submodule.comap lf (Submodule.restrictScalars ℂ y.asHomogeneousIdeal.toIdeal) with hS
  obtain ⟨i, hi⟩ := exists_X_notMem y
  have hei : (Pi.single i (1 : ℂ) : Fin (N + 1) → ℂ) ∉ S := by
    intro h
    apply hi
    have h' : lf (Pi.single i 1) ∈ y.asHomogeneousIdeal.toIdeal := h
    simpa [lf, Fintype.linearCombination_apply_single] using h'
  obtain ⟨ψ, hψc, hψK⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hei inferInstance
  set ℓ : MvPolynomial (Fin (N + 1)) ℂ :=
    ∑ j, MvPolynomial.C (ψ (Pi.single j 1)) * MvPolynomial.X j
  have hev : ∀ c, MvPolynomial.eval c ℓ = ψ c := by
    intro c
    conv_rhs => rw [pi_eq_sum_univ c]
    simp only [ℓ, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
      smul_eq_mul, mul_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  refine ⟨ℓ, fun h => hψc (by rw [← hev, h, map_zero]), fun a ha hmem => ?_⟩
  rw [hev] at ha
  have haS : a ∈ S := by
    rw [hlf] at hmem
    exact hmem
  have : ψ a ∈ S.map ψ := ⟨a, haS, rfl⟩
  rw [hψK] at this
  exact ha this

/-! ### The sections of `L` given by linear forms -/

private theorem isoPolyGrading_hom_comp_projModelToSpec (N : ℕ) :
    (ProjSpace.isoPolyGrading ℂ N).hom ≫ Stacks.ProjectiveCohomology.projModelToSpec ℂ N =
      ProjSpace.toSpec ℂ (ULift.{0} (Fin (N + 1))) := by
  rw [ProjSpace.isoPolyGrading_hom, Stacks.ProjectiveCohomology.projModelToSpec,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp, ProjSpace.toSpec]
  congr 3
  refine CommRingCat.hom_ext (RingHom.ext fun a => Subtype.ext ?_)
  simp [Stacks.ProjectiveCohomology.polyDegreeZeroHom]
  exact MvPolynomial.rename_C _ _

/-- The zero scheme of a section is unchanged by an isomorphism of invertible modules. -/
private theorem zeroScheme_iso_hom_app {X : Scheme.{0}} {M N : X.Modules}
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    (e : M ≅ N) (s : Γ(M, ⊤)) :
    zeroScheme X N (e.hom.app ⊤ s) = zeroScheme X M s := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [Stacks.Divisors.zeroScheme_ideal, Stacks.Divisors.zeroScheme_ideal]
  have hnat : ∀ {Y Z : X.Opens} (k : Y ⟶ Z) (m : Γ(M, Z)),
      e.hom.app Y (M.presheaf.map k.op m) = N.presheaf.map k.op (e.hom.app Z m) := fun k m =>
    ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality k.op) m
  let eU : Γ(M, U.1) ≃ₗ[Γ(X, U.1)] Γ(N, U.1) :=
    { toFun := e.hom.app U.1
      invFun := e.inv.app U.1
      map_add' := map_add _
      map_smul' := fun r s => Scheme.Modules.Hom.app_smul e.hom r s
      left_inv := fun s => by
        change ((e.hom ≫ e.inv).app U.1) s = s
        rw [Iso.hom_inv_id]
        rfl
      right_inv := fun s => by
        change ((e.inv ≫ e.hom).app U.1) s = s
        rw [Iso.inv_hom_id]
        rfl }
  have key : N.presheaf.map (homOfLE le_top).op (e.hom.app ⊤ s) =
      eU (M.presheaf.map (homOfLE le_top).op s) := (hnat _ s).symm
  congr 1
  ext a
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp eU.toLinearMap, ?_⟩
    rw [key]
    rfl
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp eU.symm.toLinearMap, ?_⟩
    rw [key]
    simp

open MMP.Threefold.Bridges in
/-- The sections of `L ≅ ι^* 𝒪(1)` given by linear forms: the zero scheme of the section of the
linear form `∑ aᵢ Tᵢ` is the hyperplane section, and its nonvanishing locus is read off from the
prime of the image point. -/
private theorem exists_section_zeroScheme_eq {X : Scheme.{0}} {N : ℕ}
    {ι : X ⟶ ProjSpace ℂ (ULift.{0} (Fin (N + 1)))} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Nonempty (L ≅ (Scheme.Modules.pullback ι).obj (ProjSpace.twistOne ℂ _)))
    (a : Fin (N + 1) → ℂ) :
    ∃ σ : Γ(L, ⊤),
      zeroScheme X L σ = hyperplaneSection (ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom) a ∧
      ∀ x : X, x ∈ Stacks.Ample.nonvanishingLocus L σ ↔
        (linearForm a : MvPolynomial (Fin (N + 1)) ℂ) ∉
          ((ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom) x).asHomogeneousIdeal := by
  obtain ⟨e⟩ := hL
  set ι' : X ⟶ AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N) :=
    ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom with hι'
  let eL : L ≅ (Scheme.Modules.pullback ι').obj (twistOne ℂ N) :=
    e ≪≫ ((Scheme.Modules.pullback ι).mapIso (ProjSpace.twistingSheafIsoPullback ℂ N 1)).symm ≪≫
      (Scheme.Modules.pullbackComp ι (ProjSpace.isoPolyGrading ℂ N).hom).app (twistOne ℂ N)
  haveI hT : Stacks.Ample.IsInvertibleModule
      (AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N))
      (twistOne ℂ N) := inferInstance
  haveI hP : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback ι').obj (twistOne ℂ N)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι' _
  haveI hP' : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      ((Scheme.Modules.pullback ι').obj (twistOne ℂ N)) := hP
  haveI hT' : SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N)).sheaf.obj
      (AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N)).ringCatSheaf.property
      (twistOne ℂ N) := hT
  set s' := pullbackGlobalSections ι' (twistOne ℂ N) (formSection (linearForm a)) with hs'
  refine ⟨eL.inv.app ⊤ s', ?_, fun x => ?_⟩
  · exact (zeroScheme_iso_hom_app eL.symm s').trans
      (Stacks.Divisors.zeroScheme_pullback ι' (twistOne ℂ N) _)
  · have h2 := Stacks.Ample.nonvanishingLocus_congr eL.symm s'
    change x ∈ Stacks.Ample.nonvanishingLocus L (eL.symm.hom.app ⊤ s') ↔ _
    rw [h2, ← Stacks.NonvanishingOpen.mem_nonvanishingOpen, hs',
      Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact mem_nonvanishingOpen_formSection_iff _ (ι' x)

/-! ### Intersections of closed subschemes -/

/-- The intersection `W ∩ Z` of closed subschemes is the closed subscheme of `W` cut out by the
pullback of the ideal of `Z`. -/
private theorem exists_iso_sup_subscheme {X : Scheme.{0}} (W Z : X.IdealSheafData) :
    ∃ e : (Z.comap W.subschemeι).subscheme ≅ (W ⊔ Z).subscheme,
      e.hom ≫ (W ⊔ Z).subschemeι = (Z.comap W.subschemeι).subschemeι ≫ W.subschemeι := by
  set J := Z.comap W.subschemeι with hJ
  set c := Z.comapIso W.subschemeι with hc
  have hfst : c.hom ≫ pullback.fst _ _ = J.subschemeι := Scheme.IdealSheafData.comapIso_hom_fst Z _
  have hinv : c.inv ≫ J.subschemeι = pullback.fst _ _ :=
    Scheme.IdealSheafData.comapIso_inv_subschemeι Z _
  have hcond : (pullback.fst W.subschemeι Z.subschemeι) ≫ W.subschemeι =
      pullback.snd W.subschemeι Z.subschemeι ≫ Z.subschemeι := pullback.condition
  set ιP := J.subschemeι ≫ W.subschemeι with hιP
  have h1 : W ≤ ιP.ker := by
    have := Scheme.Hom.le_ker_comp J.subschemeι W.subschemeι
    rwa [Scheme.IdealSheafData.ker_subschemeι] at this
  have h2 : Z ≤ ιP.ker := by
    have e1 : ιP = c.hom ≫ pullback.snd _ _ ≫ Z.subschemeι := by
      rw [hιP, ← hfst, Category.assoc, hcond]
    have := (Scheme.Hom.le_ker_comp (pullback.snd W.subschemeι Z.subschemeι) Z.subschemeι)
    have := this.trans (Scheme.Hom.le_ker_comp c.hom _)
    rwa [Scheme.IdealSheafData.ker_subschemeι, ← e1] at this
  have H : (W ⊔ Z).subschemeι.ker ≤ ιP.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact sup_le h1 h2
  set Q := (W ⊔ Z).subscheme
  let f : J.subscheme ⟶ Q := IsClosedImmersion.lift (W ⊔ Z).subschemeι ιP H
  have hf : f ≫ (W ⊔ Z).subschemeι = ιP := IsClosedImmersion.lift_fac _ _ H
  let iW : Q ⟶ W.subscheme := Scheme.IdealSheafData.inclusion (le_sup_left : W ≤ W ⊔ Z)
  let iZ : Q ⟶ Z.subscheme := Scheme.IdealSheafData.inclusion (le_sup_right : Z ≤ W ⊔ Z)
  have hiW : iW ≫ W.subschemeι = (W ⊔ Z).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  have hiZ : iZ ≫ Z.subschemeι = (W ⊔ Z).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  let g : Q ⟶ J.subscheme :=
    pullback.lift iW iZ (hiW.trans hiZ.symm) ≫ c.inv
  have hg : g ≫ ιP = (W ⊔ Z).subschemeι := by
    rw [hιP, ← Category.assoc, show g ≫ J.subschemeι = iW from ?_]
    · exact hiW
    · rw [show g = pullback.lift iW iZ (hiW.trans hiZ.symm) ≫ c.inv from rfl, Category.assoc, hinv]
      exact pullback.lift_fst _ _ _
  haveI : Mono ιP := inferInstance
  haveI : Mono (W ⊔ Z).subschemeι := inferInstance
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_mono ιP, Category.assoc, hg, hf, Category.id_comp]
  · rw [← cancel_mono (W ⊔ Z).subschemeι, Category.assoc, hf, hg, Category.id_comp]

/-- Integrality and smoothness of `W ∩ Z` from those of its description as a closed subscheme of
`W`. -/
private theorem sup_isIntegral_and_smooth {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (W Z : X.IdealSheafData)
    (hsm : Smooth ((Z.comap W.subschemeι).subschemeι ≫ W.subschemeι ≫ sX))
    (hirr : IsIrreducible ((Z.comap W.subschemeι).support : Set W.subscheme)) :
    IsIntegral (W ⊔ Z).subscheme ∧ Smooth ((W ⊔ Z).subschemeι ≫ sX) := by
  obtain ⟨e, he⟩ := exists_iso_sup_subscheme W Z
  have hQ : (W ⊔ Z).subschemeι ≫ sX = inv e.hom ≫ ((Z.comap W.subschemeι).subschemeι ≫
      W.subschemeι ≫ sX) := by
    rw [← Category.assoc (Z.comap W.subschemeι).subschemeι, ← he]
    simp
  have hsmQ : Smooth ((W ⊔ Z).subschemeι ≫ sX) := by
    rw [hQ]
    haveI := hsm
    infer_instance
  refine ⟨?_, hsmQ⟩
  haveI : IsReduced (W ⊔ Z).subscheme := isReduced_of_smooth ((W ⊔ Z).subschemeι ≫ sX)
  haveI : IrreducibleSpace (W ⊔ Z).subscheme := by
    set J := Z.comap W.subschemeι
    have hemb := (IsClosedImmersion.isClosedEmbedding J.subschemeι)
    have hrange : Set.range J.subschemeι = (J.support : Set W.subscheme) :=
      Scheme.IdealSheafData.range_subschemeι J
    haveI : IrreducibleSpace (Set.range J.subschemeι) :=
      Subtype.irreducibleSpace (hrange ▸ hirr)
    haveI : IrreducibleSpace J.subscheme :=
      (hemb.isEmbedding.toHomeomorph.irreducibleSpace_iff).mpr inferInstance
    exact ((Scheme.homeoOfIso e).irreducibleSpace_iff).mp inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-! ### Dimension count for a hyperplane section -/

/-- In a Noetherian space every point `y` of a closed set `F` lies on a maximal irreducible
subset `Z` of `F`, which is closed. -/
private lemma exists_maximal_isIrreducible_subset' {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] {F : Set T} (hF : IsClosed F) {y : T} (hy : y ∈ F) :
    ∃ Z : Set T, Maximal (fun W : Set T => IsIrreducible W ∧ W ⊆ F) Z ∧ IsClosed Z ∧ y ∈ Z := by
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hF
  obtain ⟨T₀, hT₀, hyT₀⟩ : y ∈ ⋃₀ S := hSeq ▸ hy
  obtain ⟨Z, hT₀Z, hZ⟩ := hSfin.exists_le_maximal hT₀
  have hZS : Z ∈ S := hZ.prop
  have hZF : Z ⊆ F := hSeq ▸ Set.subset_sUnion_of_mem hZS
  have hsub : ∀ {W : Set T}, IsIrreducible W → W ⊆ ⋃₀ S → ∃ t ∈ S, W ⊆ t := by
    intro W hW hWS
    obtain ⟨t, ht, hWt⟩ := (isIrreducible_iff_sUnion_isClosed.mp hW) hSfin.toFinset
      (fun t ht => hScl t (hSfin.mem_toFinset.mp ht)) (by simpa using hWS)
    exact ⟨t, hSfin.mem_toFinset.mp ht, hWt⟩
  have hmax : Maximal (fun W : Set T => IsIrreducible W ∧ W ⊆ F) Z := by
    refine ⟨⟨hSirr Z hZS, hZF⟩, fun W hW hZW => ?_⟩
    obtain ⟨t, htS, hWt⟩ := hsub hW.1 (hSeq ▸ hW.2)
    exact (hZ.2 htS (hZW.trans hWt)).trans' hWt
  exact ⟨Z, hmax, hScl Z hZS, hT₀Z hyT₀⟩

/-- In a Noetherian space the maximal irreducible subsets of a closed set are finite in
number. -/
private theorem finite_maximal_irreducible_subset {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.NoetherianSpace Y] (C : Set Y) (hC : IsClosed C) :
    {S : Set Y | Maximal (fun T : Set Y => IsIrreducible T ∧ T ⊆ C) S}.Finite := by
  classical
  obtain ⟨F, hF, hCF⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible (⟨C, hC⟩ : TopologicalSpace.Closeds Y)
  refine ((F.image (fun k : TopologicalSpace.Closeds Y => (k : Set Y))).finite_toSet).subset ?_
  intro S hS
  have hCeq : C = ⋃₀ ((F.image (fun k : TopologicalSpace.Closeds Y => (k : Set Y)) :
      Finset (Set Y)) : Set (Set Y)) := by
    have := congrArg (fun s : TopologicalSpace.Closeds Y => (s : Set Y)) hCF
    rw [show C = ((⟨C, hC⟩ : TopologicalSpace.Closeds Y) : Set Y) from rfl, this]
    ext y
    simp [TopologicalSpace.Closeds.coe_finset_sup]
  obtain ⟨z, hz, hSz⟩ := (isIrreducible_iff_sUnion_isClosed.1 hS.1.1)
    (F.image (fun k : TopologicalSpace.Closeds Y => (k : Set Y)))
    (by intro z hz; simp only [Finset.mem_image] at hz; obtain ⟨k, -, rfl⟩ := hz; exact k.2)
    (hCeq ▸ hS.1.2)
  simp only [Finset.mem_image] at hz
  obtain ⟨k, hk, rfl⟩ := hz
  have hkC : (k : Set Y) ⊆ C := by
    rw [hCeq]
    exact Set.subset_sUnion_of_mem (by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨k, hk, rfl⟩)
  have : S = k := le_antisymm hSz (hS.2 ⟨hF ⟨k, hk⟩, hkC⟩ hSz)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨k, hk, this.symm⟩

/-- A maximal irreducible subset of a closed set is closed. -/
private theorem isClosed_of_maximal_irreducible_subset' {Y : Type*} [TopologicalSpace Y]
    {C S : Set Y} (hC : IsClosed C)
    (hS : Maximal (fun T : Set Y => IsIrreducible T ∧ T ⊆ C) S) : IsClosed S := by
  have : closure S = S :=
    le_antisymm (hS.2 ⟨hS.1.1.closure, closure_minimal hS.1.2 hC⟩ subset_closure) subset_closure
  exact this ▸ isClosed_closure

private theorem arith_codim {a b : WithBot ℕ∞} {c d : ℕ∞} {n : ℕ}
    (h1 : a + (c : WithBot ℕ∞) = n) (h2 : b + (d : WithBot ℕ∞) = n) (hab : a + 1 ≤ b) :
    d + 1 ≤ c := by
  have ha : a ≠ ⊥ := by
    intro h; rw [h, WithBot.bot_add] at h1; exact absurd h1 (by simp)
  have hb : b ≠ ⊥ := by
    intro h; rw [h, WithBot.bot_add] at h2; exact absurd h2 (by simp)
  lift a to ℕ∞ using ha
  lift b to ℕ∞ using hb
  have h1' : a + c = n := by exact_mod_cast h1
  have h2' : b + d = n := by exact_mod_cast h2
  have hab' : a + 1 ≤ b := by exact_mod_cast hab
  have hane : a ≠ ⊤ := by
    intro h; rw [h] at h1'; simp at h1'
  have hbne : b ≠ ⊤ := by
    intro h; rw [h] at h2'; simp at h2'
  have hcne : c ≠ ⊤ := by
    intro h; rw [h] at h1'; simp at h1'
  have hdne : d ≠ ⊤ := by
    intro h; rw [h] at h2'; simp at h2'
  lift a to ℕ using hane
  lift b to ℕ using hbne
  lift c to ℕ using hcne
  lift d to ℕ using hdne
  norm_cast at h1' h2' hab' ⊢
  omega

/-- **The dimension count for a hyperplane section.** If the hyperplane `D` cuts every maximal
irreducible subset of `A` properly, in the sense that the preimages in an embedded `V` of the
components have dimension drop one, then the points of `A ∩ D` have coheight at least `j + 3`
whenever those of `A` have coheight at least `j + 2`. -/
private theorem coheight_cut {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    [NoetherianSpace X] [QuasiSober X] [NoetherianSpace V] (n : ℕ) (c : X → ℕ∞)
    (hform : ∀ x : X, topologicalKrullDim (closure {x} : Set X) + (c x : WithBot ℕ∞) = n)
    (f : V → X) (hf : Topology.IsClosedEmbedding f) (A D : Set X) (hA : IsClosed A)
    (hD : IsClosed D) (j : ℕ) (hAj : ∀ y ∈ A, ((j : ℕ∞) + 2) ≤ c y) (hAf : A ⊆ Set.range f)
    (hBert : ∀ C : Set X, Maximal (fun W : Set X => IsIrreducible W ∧ W ⊆ A) C →
      (f ⁻¹' C ∩ f ⁻¹' D = ∅ ∨ ∀ T : Set V,
        Maximal (fun T => IsIrreducible T ∧ T ⊆ f ⁻¹' C ∩ f ⁻¹' D) T →
          topologicalKrullDim T + 1 = topologicalKrullDim (f ⁻¹' C))) :
    ∀ x ∈ A ∩ D, ((j : ℕ∞) + 3) ≤ c x := by
  rintro x ⟨hxA, hxD⟩
  obtain ⟨C, hCmax, hCcl, hxC⟩ := exists_maximal_isIrreducible_subset' hA hxA
  obtain ⟨v0, rfl⟩ := hAf hxA
  have hCirr : IsIrreducible C := hCmax.prop.1
  have hCA : C ⊆ A := hCmax.prop.2
  have hFcl : IsClosed (f ⁻¹' C ∩ f ⁻¹' D) :=
    (hCcl.preimage hf.continuous).inter (hD.preimage hf.continuous)
  have hv0F : v0 ∈ f ⁻¹' C ∩ f ⁻¹' D := ⟨hxC, hxD⟩
  rcases hBert C hCmax with h | h
  · exact absurd hv0F (by rw [h]; exact Set.notMem_empty _)
  obtain ⟨Z, hZmax, hZcl, hv0Z⟩ := exists_maximal_isIrreducible_subset' hFcl hv0F
  have hdimZ := h Z hZmax
  have e1 : (closure {f v0} : Set X) = f '' closure {v0} := by
    rw [← Set.image_singleton, hf.isClosedMap.closure_image_eq_of_continuous hf.continuous]
  have h1 : topologicalKrullDim (closure {f v0} : Set X) =
      topologicalKrullDim (closure {v0} : Set V) := by
    rw [e1]; exact MMP.Threefold.Bridges.topologicalKrullDim_image_of_isEmbedding hf.isEmbedding _
  have h2 : topologicalKrullDim (closure {v0} : Set V) ≤ topologicalKrullDim Z :=
    topologicalKrullDim_le_of_subset (closure_minimal (Set.singleton_subset_iff.mpr hv0Z) hZcl)
  have e2 : f '' (f ⁻¹' C) = C := Set.image_preimage_eq_of_subset (hCA.trans hAf)
  have h3 : topologicalKrullDim (f ⁻¹' C) = topologicalKrullDim C := by
    rw [← MMP.Threefold.Bridges.topologicalKrullDim_image_of_isEmbedding hf.isEmbedding, e2]
  set y := hCirr.genericPoint with hydef
  have hyC : closure {y} = C := by rw [hCirr.genericPoint_closure_eq, hCcl.closure_eq]
  have hyA : y ∈ A := hCA (hyC ▸ subset_closure rfl)
  have hy := hform y
  rw [hyC] at hy
  have hx := hform (f v0)
  refine le_trans ?_ (arith_codim (a := topologicalKrullDim (closure {f v0} : Set X))
    (b := topologicalKrullDim C) hx hy ?_)
  · calc ((j : ℕ∞) + 3) = ((j : ℕ∞) + 2) + 1 := by ring
      _ ≤ c y + 1 := by gcongr; exact hAj y hyA
  · rw [h1, ← h3, ← hdimZ]
    gcongr

private theorem isIrreducible_preimage_of_subset_range {X V : Type*} [TopologicalSpace X]
    [TopologicalSpace V] {f : V → X} (hf : Topology.IsInducing f) {C : Set X}
    (hC : IsIrreducible C) (hCf : C ⊆ Set.range f) : IsIrreducible (f ⁻¹' C) := by
  obtain ⟨c, hc⟩ := hC.nonempty
  obtain ⟨t, rfl⟩ := hCf hc
  refine ⟨⟨t, hc⟩, ?_⟩
  intro u v hu hv ⟨a, haC, hau⟩ ⟨b, hbC, hbv⟩
  obtain ⟨u', hu', rfl⟩ := hf.isOpen_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := hf.isOpen_iff.mp hv
  obtain ⟨w, hwC, hwu, hwv⟩ := hC.2 u' v' hu' hv' ⟨f a, haC, hau⟩ ⟨f b, hbC, hbv⟩
  obtain ⟨s, rfl⟩ := hCf hwC
  exact ⟨s, hwC, hwu, hwv⟩

/-- The preimage in a closed subscheme `W` of a maximal irreducible subset of a closed set
`A ⊆ W.support` is closed and irreducible. -/
private theorem preimage_isClosed_and_isIrreducible_of_maximal {X : Scheme.{0}}
    (W : X.IdealSheafData) {A : Set X} (hA : IsClosed A) (hAW : A ⊆ W.support) {C : Set X}
    (hC : Maximal (fun T => IsIrreducible T ∧ T ⊆ A) C) :
    IsClosed (W.subschemeι ⁻¹' C) ∧ IsIrreducible (W.subschemeι ⁻¹' C) := by
  have hWemb : Topology.IsClosedEmbedding W.subschemeι := IsClosedImmersion.isClosedEmbedding _
  have hrange : Set.range W.subschemeι = (W.support : Set X) :=
    Scheme.IdealSheafData.range_subschemeι W
  exact ⟨(isClosed_of_maximal_irreducible_subset' hA hC).preimage hWemb.continuous,
    isIrreducible_preimage_of_subset_range hWemb.isInducing hC.1.1
      (fun x hx => hrange ▸ hAW (hC.1.2 hx))⟩

open MMP.Threefold.Bridges in
/-- Tensoring a coherent module with the pushforward of the structure sheaf of a closed
subscheme gives a coherent module. -/
private theorem isCoherent_tensor_pushforward_unit {X : Scheme.{0}} [IsLocallyNoetherian X]
    (W : X.IdealSheafData) [IsLocallyNoetherian W.subscheme]
    (G : X.Modules) [SheafOfModules.IsCoherent G] :
    SheafOfModules.IsCoherent
      (G ⊗ (Scheme.Modules.pushforward W.subschemeι).obj (𝟙_ _) : X.Modules) := by
  haveI : SheafOfModules.IsCoherent (𝟙_ W.subscheme.Modules) :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit _
  have hG : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward W.subschemeι).obj
      (𝟙_ W.subscheme.Modules)) := isCoherent_pushforward_of_isClosedImmersion _ _
  exact isCoherent_tensorBifunctorObj G
    ((Scheme.Modules.pushforward W.subschemeι).obj (𝟙_ W.subscheme.Modules)) inferInstance hG

open MMP.Threefold.Bridges in
/-- **Bertini for the closed subscheme `W`**: for the hyperplanes `[a]` of a dense open of the dual
projective space, the section `W ∩ H_a` is smooth and integral, the hyperplane does not contain
`W`, and it cuts the irreducible components of `A ⊆ W` in codimension one. -/
private theorem bertini_digest {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    {N : ℕ} {ι : X ⟶ ProjSpace ℂ (ULift.{0} (Fin (N + 1)))} [IsClosedImmersion ι]
    (hιs : ι ≫ ProjSpace.toSpec ℂ _ = sX)
    (W : X.IdealSheafData) [IsIntegral W.subscheme] (hW : Smooth (W.subschemeι ≫ sX))
    (hWdim : 2 ≤ topologicalKrullDim W.subscheme)
    (A : Set X) (hA : IsClosed A) (hAW : A ⊆ W.support) :
    ∃ U : (AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N)).Opens,
      Dense (U : Set (AlgebraicGeometry.Proj
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N))) ∧
      ∀ (a : Fin (N + 1) → ℂ) (ha : a ≠ 0), dualPoint a ha ∈ U →
        (IsIntegral (W ⊔ hyperplaneSection (ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom) a).subscheme ∧
          Smooth ((W ⊔ hyperplaneSection (ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom) a).subschemeι ≫
            sX)) ∧
        ¬ hyperplaneSection (ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom) a ≤ W ∧
        ∀ C : Set X, Maximal (fun T => IsIrreducible T ∧ T ⊆ A) C →
          (W.subschemeι ⁻¹' C ∩ W.subschemeι ⁻¹'
              (hyperplaneSection (ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom) a).support = ∅ ∨
            ∀ T : Set W.subscheme, Maximal (fun T => IsIrreducible T ∧ T ⊆ W.subschemeι ⁻¹' C ∩
                W.subschemeι ⁻¹'
                  (hyperplaneSection (ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom) a).support) T →
              topologicalKrullDim T + 1 = topologicalKrullDim (W.subschemeι ⁻¹' C)) := by
  classical
  set ι' : X ⟶ AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N) :=
    ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom with hι'
  haveI : IsVariety ℂ sX := inferInstance
  haveI : LocallyOfFiniteType sX := inferInstance
  haveI : IsIntegral X := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := {}
  haveI : NoetherianSpace X := inferInstance
  letI : W.subscheme.Over (Spec (.of ℂ)) := ⟨W.subschemeι ≫ sX⟩
  haveI hVar : IsVariety ℂ (W.subscheme ↘ Spec (.of ℂ)) := by
    change IsVariety ℂ (W.subschemeι ≫ sX)
    exact IsVariety.mk
  haveI : Smooth (W.subscheme ↘ Spec (.of ℂ)) := hW
  set φ := W.subschemeι ≫ ι' with hφdef
  have hφ : φ ≫ Stacks.ProjectiveCohomology.projModelToSpec ℂ N =
      W.subscheme ↘ Spec (.of ℂ) := by
    change (W.subschemeι ≫ ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom) ≫
      Stacks.ProjectiveCohomology.projModelToSpec ℂ N = W.subschemeι ≫ sX
    rw [Category.assoc, Category.assoc, isoPolyGrading_hom_comp_projModelToSpec, hιs]
  have hrange : Set.range W.subschemeι = (W.support : Set X) :=
    Scheme.IdealSheafData.range_subschemeι W
  haveI : Finite {C : Set X // Maximal (fun T => IsIrreducible T ∧ T ⊆ A) C} :=
    (finite_maximal_irreducible_subset A hA).to_subtype
  let Zs : Option {C : Set X // Maximal (fun T => IsIrreducible T ∧ T ⊆ A) C} → Set W.subscheme :=
    fun o => o.elim Set.univ (fun C => W.subschemeι ⁻¹' C.1)
  have hZc : ∀ l, IsClosed (Zs l) := fun
    | none => isClosed_univ
    | some C => (preimage_isClosed_and_isIrreducible_of_maximal W hA hAW C.2).1
  have hZi : ∀ l, IsIrreducible (Zs l) := fun
    | none => IrreducibleSpace.isIrreducible_univ _
    | some C => (preimage_isClosed_and_isIrreducible_of_maximal W hA hAW C.2).2
  obtain ⟨⟨U, hU, hUc⟩, -⟩ := exists_dense_open_hyperplaneSection ℂ φ hφ Zs hZc hZi
    (υ := PEmpty.{1}) (fun u => u.elim) (fun u => u.elim) 0
  refine ⟨U, hU, fun a ha haU => ?_⟩
  obtain ⟨hsm, hirr, hl⟩ := hUc a ha haU
  set H := hyperplaneSection ι' a with hH
  have hJ : hyperplaneSection φ a = H.comap W.subschemeι :=
    Scheme.IdealSheafData.comap_comp _ _ _
  have hsupp : ((hyperplaneSection φ a).support : Set W.subscheme) =
      W.subschemeι ⁻¹' (H.support : Set X) := by
    rw [hJ, Scheme.IdealSheafData.support_comap]
    rfl
  have hsm' := hsm hW
  have hφemb : Topology.IsClosedEmbedding φ := IsClosedImmersion.isClosedEmbedding φ
  have hdimφ : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (closure (Set.range φ)) := by
    rw [hφemb.isClosed_range.closure_eq,
      ← IsHomeomorph.topologicalKrullDim_eq _ hφemb.isEmbedding.toHomeomorph.isHomeomorph]
    exact hWdim
  have hirr' := hirr hdimφ
  rw [hJ] at hsm' hirr'
  refine ⟨sup_isIntegral_and_smooth W H hsm' hirr', ?_, ?_⟩
  · intro hHW
    apply (hl none).1
    intro v _
    have hv : W.subschemeι v ∈ (W.support : Set X) := by rw [← hrange]; exact ⟨v, rfl⟩
    have hs : (W.support : Set X) ⊆ H.support := Scheme.IdealSheafData.support_antitone hHW
    show v ∈ ((hyperplaneSection φ a).support : Set W.subscheme)
    rw [hsupp]
    exact hs hv
  · intro C hC
    obtain ⟨-, hsub, hmax, -⟩ := hl (some ⟨C, hC⟩)
    by_cases hs : (φ '' (W.subschemeι ⁻¹' C)).Subsingleton
    · left
      have := hsub hs
      rw [hsupp] at this
      exact this
    · right
      intro T hT
      have := hmax hs T
      rw [hsupp] at this
      exact this hT

open MMP.Threefold.Bridges in
/-- **The inductive step.** Given a smooth integral closed subscheme `W` of dimension at least two
whose intersection with `Z m` has codimension at least `j + 2`, there is a section `σ` of `L`
whose zero scheme cuts `W` in a smooth integral closed subscheme, is injective on `𝒢 m ⊗ 𝒪_W`,
and cuts `Z m ∩ W` in codimension at least `j + 3`. -/
private theorem step {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] {n : ℕ}
    (hdim : topologicalKrullDim X = n)
    {N : ℕ} {ι : X ⟶ ProjSpace ℂ (ULift.{0} (Fin (N + 1)))} [IsClosedImmersion ι]
    (hιs : ι ≫ ProjSpace.toSpec ℂ _ = sX) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Nonempty (L ≅ (Scheme.Modules.pullback ι).obj (ProjSpace.twistOne ℂ _)))
    {κ : Type*} [Countable κ] (𝒢 : κ → X.Modules)
    [∀ m, SheafOfModules.IsCoherent (𝒢 m)] (Z : κ → Closeds X)
    (W : X.IdealSheafData) [IsIntegral W.subscheme] (hW : Smooth (W.subschemeι ≫ sX))
    (hWdim : 2 ≤ topologicalKrullDim W.subscheme) (j : ℕ)
    (hcod : ∀ m, (j : ℕ∞) + 2 ≤ Mori.closedsCodimension (Z m ⊓ W.support)) :
    ∃ σ : Γ(L, ⊤),
      (IsIntegral (W ⊔ zeroScheme X L σ).subscheme ∧
        Smooth ((W ⊔ zeroScheme X L σ).subschemeι ≫ sX)) ∧
      ¬ zeroScheme X L σ ≤ W ∧ (∀ m, MulMono L (𝒢 m) W σ) ∧
      ∀ m, (j : ℕ∞) + 3 ≤ Mori.closedsCodimension (Z m ⊓ (W ⊔ zeroScheme X L σ).support) := by
  classical
  set ι' : X ⟶ AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ N) :=
    ι ≫ (ProjSpace.isoPolyGrading ℂ N).hom with hι'
  haveI : IsVariety ℂ sX := inferInstance
  haveI : LocallyOfFiniteType sX := inferInstance
  haveI : IsIntegral X := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := {}
  haveI : NoetherianSpace X := inferInstance
  haveI hLinv : Stacks.Ample.IsInvertibleModule X L :=
    (inferInstance : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
  haveI hVvar : IsVariety ℂ (W.subschemeι ≫ sX) := IsVariety.mk
  haveI : IsLocallyNoetherian W.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (W.subschemeι ≫ sX)
  haveI : CompactSpace W.subscheme := QuasiCompact.compactSpace_of_compactSpace (W.subschemeι ≫ sX)
  haveI : IsNoetherian W.subscheme := {}
  haveI : NoetherianSpace W.subscheme := inferInstance
  have hWemb : Topology.IsClosedEmbedding W.subschemeι := IsClosedImmersion.isClosedEmbedding _
  have hrange : Set.range W.subschemeι = (W.support : Set X) :=
    Scheme.IdealSheafData.range_subschemeι W
  let A : Option κ → Set X := fun o => o.elim ∅ (fun m => ((Z m ⊓ W.support : Closeds X) : Set X))
  have hAc : ∀ o, IsClosed (A o) := fun
    | none => isClosed_empty
    | some m => (Z m ⊓ W.support).isClosed
  have hAW : ∀ o, A o ⊆ W.support := fun
    | none => Set.empty_subset _
    | some _ => fun _ hx => hx.2
  choose U hUd hUc using fun o => bertini_digest hιs W hW hWdim (A o) (hAc o) (hAW o)
  choose P hP0 hPU using fun o => exists_poly_of_dense_open (U o) (hUd o)
  let F : κ → X.Modules := fun m => 𝒢 m ⊗ (Scheme.Modules.pushforward W.subschemeι).obj (𝟙_ _)
  have hFcoh : ∀ m, SheafOfModules.IsCoherent (F m) := fun m =>
    isCoherent_tensor_pushforward_unit W (𝒢 m)
  have hfin : ∀ m, (Stacks.Divisors.associatedPoints (F m)).Finite := fun m => by
    haveI := hFcoh m
    exact MMP.Foundations.associatedPoints_finite (F m)
  haveI hfinT : ∀ m, Finite ↥(Stacks.Divisors.associatedPoints (F m)) :=
    fun m => (hfin m).to_subtype
  choose Q hQ0 hQ using fun p : (Σ m : κ, ↥(Stacks.Divisors.associatedPoints (F m))) =>
    exists_poly_linearForm_notMem (ι' p.2.1)
  let Pfam : (Option κ ⊕ (Σ m : κ, ↥(Stacks.Divisors.associatedPoints (F m))) ⊕ Unit) →
      MvPolynomial (Fin (N + 1)) ℂ :=
    Sum.elim P (Sum.elim Q (fun _ => MvPolynomial.X 0))
  have hPfam : ∀ i, Pfam i ≠ 0 := by
    rintro (o | p | u)
    · exact hP0 o
    · exact hQ0 p
    · exact MvPolynomial.X_ne_zero 0
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_countable Pfam hPfam
  have ha0 : a ≠ 0 := by
    intro h
    have := ha (Sum.inr (Sum.inr ()))
    simp [Pfam, h] at this
  obtain ⟨σ, hσ, hσnv⟩ := exists_section_zeroScheme_eq L hL a
  have hdig := fun o => hUc o a ha0 (hPU o a ha0 (ha (Sum.inl o)))
  refine ⟨σ, ?_⟩
  rw [hσ]
  refine ⟨(hdig none).1, (hdig none).2.1, fun m => ?_, fun m => ?_⟩
  · haveI := hFcoh m
    exact mono_mul_of_forall_isAssociatedPoint_mem_nonvanishingLocus' (F m) L σ
      (fun ξ hξ => (hσnv ξ).mpr (hQ ⟨m, ⟨ξ, hξ⟩⟩ a (ha (Sum.inr (Sum.inl ⟨m, ⟨ξ, hξ⟩⟩)))))
  · have hform : ∀ x : X, topologicalKrullDim (closure {x} : Set X) +
        ((Order.coheight x : ℕ∞) : WithBot ℕ∞) = n := fun x => by
      have := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX x
      rwa [hdim] at this
    rw [MMP.Flips.le_closedsCodimension_iff_le_coheight]
    have hAj : ∀ y ∈ A (some m), (j : ℕ∞) + 2 ≤ Order.coheight y :=
      MMP.Flips.le_closedsCodimension_iff_le_coheight.mp (hcod m)
    have key := coheight_cut n Order.coheight hform W.subschemeι hWemb
      (A (some m)) ((hyperplaneSection ι' a).support : Set X) (hAc _)
      (hyperplaneSection ι' a).support.isClosed j hAj
      (fun x hx => hrange ▸ hAW _ hx) (hdig (some m)).2.2
    intro x hx
    have hx2 := hx.2
    rw [Scheme.IdealSheafData.support_sup] at hx2
    exact key x ⟨⟨hx.1, hx2.1⟩, hx2.2⟩

/-! ### Zero schemes of sequences -/

private theorem sectionZeroScheme_snoc {X : Scheme.{0}} {L : X.Modules}
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {k : ℕ}
    (s : Fin k → Γ(L, ⊤)) (σ : Γ(L, ⊤)) :
    (∀ j ≤ k, sectionZeroScheme L (Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ) j =
      sectionZeroScheme L s j) ∧
    sectionZeroScheme L (Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ) (k + 1) =
      sectionZeroScheme L s k ⊔ zeroScheme X L σ := by
  have h1 : ∀ j ≤ k, sectionZeroScheme L (Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ) j =
      sectionZeroScheme L s j := by
    intro j hj
    apply le_antisymm
    · refine iSup₂_le fun i hi => ?_
      have hik : i ≠ Fin.last k := by
        intro h; rw [h] at hi; simp at hi; omega
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hik
      rw [Fin.snoc_castSucc]
      exact le_iSup₂ (f := fun (i : Fin k) (_ : (i : ℕ) < j) => zeroScheme X L (s i)) i'
        (by simpa using hi)
    · refine iSup₂_le fun i hi => ?_
      have := le_iSup₂ (f := fun (i : Fin (k + 1)) (_ : (i : ℕ) < j) =>
        zeroScheme X L ((Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ) i)) i.castSucc (by simpa using hi)
      simpa [Fin.snoc_castSucc] using this
  refine ⟨h1, ?_⟩
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    by_cases hik : i = Fin.last k
    · subst hik
      rw [Fin.snoc_last]
      exact le_sup_right
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hik
      rw [Fin.snoc_castSucc]
      exact le_sup_of_le_left
        (le_iSup₂ (f := fun (i : Fin k) (_ : (i : ℕ) < k) => zeroScheme X L (s i)) i'
          (by simp))
  · refine sup_le (iSup₂_le fun i hi => ?_) ?_
    · have key : zeroScheme X L (s i) =
          zeroScheme X L ((Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ) i.castSucc) := by
        rw [Fin.snoc_castSucc]
      rw [key]
      exact le_iSup₂ (f := fun (i : Fin (k + 1)) (_ : (i : ℕ) < k + 1) =>
        zeroScheme X L ((Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ) i)) i.castSucc
        (by rw [Fin.coe_castSucc]; omega)
    · have key : zeroScheme X L σ =
          zeroScheme X L ((Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ) (Fin.last k)) := by
        rw [Fin.snoc_last]
      rw [key]
      exact le_iSup₂ (f := fun (i : Fin (k + 1)) (_ : (i : ℕ) < k + 1) =>
        zeroScheme X L ((Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ) i)) (Fin.last k)
        (by rw [Fin.val_last]; omega)

private theorem two_le_of_add_eq {a : WithBot ℕ∞} {k n : ℕ}
    (h : a + (k : WithBot ℕ∞) = n) (hk : k + 2 ≤ n) : 2 ≤ a := by
  have ha : a ≠ ⊥ := by
    intro h'; rw [h', WithBot.bot_add] at h; exact absurd h (by simp)
  lift a to ℕ∞ using ha
  have h' : a + (k : ℕ∞) = n := by exact_mod_cast h
  have hane : a ≠ ⊤ := by
    intro h2; rw [h2] at h'; simp at h'
  lift a to ℕ using hane
  have h'' : a + k = n := by exact_mod_cast h'
  have : 2 ≤ a := by omega
  have h2 : (2 : ℕ∞) ≤ (a : ℕ∞) := by exact_mod_cast this
  have h3 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ((a : ℕ∞) : WithBot ℕ∞) := WithBot.coe_le_coe.mpr h2
  simpa using h3

/-- The zero closed subscheme of a smooth variety is integral and smooth. -/
private theorem bot_isIntegral_and_smooth {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    [IsSmoothVariety ℂ sX] :
    IsIntegral (⊥ : X.IdealSheafData).subscheme ∧
      Smooth ((⊥ : X.IdealSheafData).subschemeι ≫ sX) := by
  haveI : IsIso (⊥ : X.IdealSheafData).subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
  haveI : Smooth sX := inferInstance
  haveI hsm : Smooth ((⊥ : X.IdealSheafData).subschemeι ≫ sX) := inferInstance
  refine ⟨?_, hsm⟩
  haveI : IsReduced (⊥ : X.IdealSheafData).subscheme :=
    isReduced_of_smooth ((⊥ : X.IdealSheafData).subschemeι ≫ sX)
  haveI : IrreducibleSpace (⊥ : X.IdealSheafData).subscheme :=
    ((Scheme.homeoOfIso (asIso (⊥ : X.IdealSheafData).subschemeι)).irreducibleSpace_iff).mpr
      inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The empty sequence is a smooth complete-intersection sequence with the required properties. -/
private theorem exists_ciSequence_zero {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    {κ : Type*} (𝒢 : κ → X.Modules) (Z : κ → Closeds X)
    (hZ : ∀ m, 2 ≤ Mori.closedsCodimension (Z m)) :
    ∃ s : Fin 0 → Γ(L, ⊤), IsSmoothCISequence sX L s ∧
      (∀ m, ∀ j : Fin 0, MulMono L (𝒢 m) (sectionZeroScheme L s j) (s j)) ∧
      ∀ m, (((0 : ℕ) : ℕ∞) + 2 ≤ Mori.closedsCodimension (Z m ⊓ (sectionZeroScheme L s 0).support)) := by
  obtain ⟨hint, hsm⟩ := bot_isIntegral_and_smooth sX
  have h0 : ∀ s : Fin 0 → Γ(L, ⊤), sectionZeroScheme L s 0 = ⊥ := fun s => by simp
  refine ⟨fun i => i.elim0, ⟨?_, ?_, fun j => j.elim0⟩, fun m j => j.elim0, fun m => ?_⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [h0]
    exact hint
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [h0]
    exact hsm
  · rw [h0, Scheme.IdealSheafData.support_bot]
    simpa using hZ m

/-- Extending a smooth complete-intersection sequence by one general section of `L`. -/
private theorem exists_ciSequence_succ {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] {n : ℕ} (hdim : topologicalKrullDim X = n)
    {N : ℕ} {ι : X ⟶ ProjSpace ℂ (ULift.{0} (Fin (N + 1)))} [IsClosedImmersion ι]
    (hιs : ι ≫ ProjSpace.toSpec ℂ _ = sX) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Nonempty (L ≅ (Scheme.Modules.pullback ι).obj (ProjSpace.twistOne ℂ _)))
    {κ : Type*} [Countable κ] (𝒢 : κ → X.Modules)
    [∀ m, SheafOfModules.IsCoherent (𝒢 m)] (Z : κ → Closeds X) {k : ℕ} (hk : k + 2 ≤ n)
    (s : Fin k → Γ(L, ⊤)) (hs : IsSmoothCISequence sX L s)
    (hmono : ∀ m, ∀ j : Fin k, MulMono L (𝒢 m) (sectionZeroScheme L s j) (s j))
    (hcod : ∀ m, (k : ℕ∞) + 2 ≤ Mori.closedsCodimension (Z m ⊓ (sectionZeroScheme L s k).support)) :
    ∃ s : Fin (k + 1) → Γ(L, ⊤), IsSmoothCISequence sX L s ∧
      (∀ m, ∀ j : Fin (k + 1), MulMono L (𝒢 m) (sectionZeroScheme L s j) (s j)) ∧
      ∀ m, (((k + 1 : ℕ) : ℕ∞) + 2 ≤
        Mori.closedsCodimension (Z m ⊓ (sectionZeroScheme L s (k + 1)).support)) := by
  set W := sectionZeroScheme L s k with hWdef
  haveI : IsIntegral W.subscheme := hs.isIntegral k le_rfl
  have hW : Smooth (W.subschemeι ≫ sX) := hs.smooth k le_rfl
  have hdimW : topologicalKrullDim W.subscheme + (k : WithBot ℕ∞) = n :=
    hs.topologicalKrullDim_add hdim le_rfl
  obtain ⟨σ, ⟨hint, hsm⟩, hnle, hmul, hcod'⟩ :=
    step hdim hιs L hL 𝒢 Z W hW (two_le_of_add_eq hdimW hk) k hcod
  obtain ⟨hsn1, hsn2⟩ := sectionZeroScheme_snoc s σ
  refine ⟨Fin.snoc (α := fun _ => Γ(L, ⊤)) s σ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j ≤ k
    · rw [hsn1 j hjk]
      exact hs.isIntegral j hjk
    · obtain rfl : j = k + 1 := by omega
      rw [hsn2]
      exact hint
  · intro j hj
    by_cases hjk : j ≤ k
    · rw [hsn1 j hjk]
      exact hs.smooth j hjk
    · obtain rfl : j = k + 1 := by omega
      rw [hsn2]
      exact hsm
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.val_last, hsn1 k le_rfl, Fin.snoc_last]
      exact hnle
    · rw [Fin.coe_castSucc, hsn1 i (by omega), Fin.snoc_castSucc]
      exact hs.not_zeroScheme_le i
  · intro m j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.val_last, hsn1 k le_rfl, Fin.snoc_last]
      exact hmul m
    · rw [Fin.coe_castSucc, hsn1 i (by omega), Fin.snoc_castSucc]
      exact hmono m i
  · intro m
    rw [hsn2, show ((k + 1 : ℕ) : ℕ∞) + 2 = (k : ℕ∞) + 3 by push_cast; ring]
    exact hcod' m

end Aux

/-- **Very general complete intersections exist.** Let `X` be a smooth variety of dimension `n`
over `ℂ`, `ι : X ⟶ ℙᴺ_ℂ` a closed immersion over `ℂ`, `L ≅ ι^* 𝒪(1)` an invertible module and
`r < n`. Let `(𝒢 m)` be a countable family of coherent `𝒪_X`-modules and `(Z m)` a countable
family of closed subsets of `X` of codimension at least two. Then there is a smooth
complete-intersection sequence `s = (s₀, …, s_{r-1})` of global sections of `L` such that for
every `m`: multiplication by `s j`, `𝒢 m ⊗ 𝒪_{W_j(s)} ⟶ 𝒢 m ⊗ 𝒪_{W_j(s)} ⊗ L`, is a
monomorphism for every `j < r`; and `Z m ∩ W_r(s)` has codimension at least `r + 2` in `X`. -/
@[mmp "lem_nud_ci_sequence_exists"]
public theorem exists_isSmoothCISequence_and_mono_and_le_closedsCodimension
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    {n : ℕ} (hdim : topologicalKrullDim X = n)
    {N : ℕ} {ι : X ⟶ ProjSpace ℂ (ULift.{0} (Fin (N + 1)))} [IsClosedImmersion ι]
    (hιs : ι ≫ ProjSpace.toSpec ℂ _ = sX) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Nonempty (L ≅ (Scheme.Modules.pullback ι).obj (ProjSpace.twistOne ℂ _)))
    {r : ℕ} (hr : r < n) {κ : Type*} [Countable κ] (𝒢 : κ → X.Modules)
    [∀ m, SheafOfModules.IsCoherent (𝒢 m)] (Z : κ → Closeds X)
    (hZ : ∀ m, 2 ≤ Mori.closedsCodimension (Z m)) :
    ∃ s : Fin r → Γ(L, ⊤), IsSmoothCISequence sX L s ∧ ∀ m,
      (∀ j : Fin r,
        Mono ((ρ_ (𝒢 m ⊗ (Scheme.Modules.pushforward
              (sectionZeroScheme L s j).subschemeι).obj (𝟙_ _))).inv ≫
          _ ◁ (SheafOfModules.unitHomEquiv L).symm
            ((Stacks.NonvanishingSpelling.sectionsEquiv X L).symm (s j)))) ∧
      ((r : ℕ∞) + 2 ≤ Mori.closedsCodimension (Z m ⊓ (sectionZeroScheme L s r).support)) := by
  classical
  have key : ∀ k ≤ r, ∃ s : Fin k → Γ(L, ⊤), IsSmoothCISequence sX L s ∧
      (∀ m, ∀ j : Fin k, MulMono L (𝒢 m) (sectionZeroScheme L s j) (s j)) ∧
      ∀ m, ((k : ℕ∞) + 2 ≤ Mori.closedsCodimension (Z m ⊓ (sectionZeroScheme L s k).support)) := by
    intro k
    induction k with
    | zero => exact fun _ => exists_ciSequence_zero L 𝒢 Z hZ
    | succ k ih =>
      intro hk
      obtain ⟨s, hs, hmono, hcod⟩ := ih (by omega)
      exact exists_ciSequence_succ hdim hιs L hL 𝒢 Z (by omega) s hs hmono hcod
  obtain ⟨s, hs, hmono, hcod⟩ := key r le_rfl
  exact ⟨s, hs, fun m => ⟨hmono m, hcod m⟩⟩

end MMP.Intersection

end
