module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Divisor.RationalFunctionGerm
public import MMP.AlgebraicGeometry.Positivity.AmpleSystemImageDimension

/-!
# The morphism to projective space defined by generating sections

Let `Y` be a normal integral scheme over a field `k`, `M` a divisor on `Y` whose divisorial
sheaf `𝒪_Y(M)` is invertible (for instance a Cartier divisor), and `(s_i)_{i ∈ ι}` global
sections of `𝒪_Y(M)`, that is elements of `H⁰(Y, 𝒪_Y(M)) ⊆ k(Y)`, generating `𝒪_Y(M)` at every
point. Then there is a `k`-morphism `Φ : Y ⟶ ℙ(k^{(ι)})` with `Φ^*𝒪(1) ≅ 𝒪_Y(M)` carrying the
pull-back of each coordinate `x_i` to `s_i` (Stacks Tag 01NE). If moreover `s_{i₀} ≠ 0`, then
`Φ` maps the generic point of `Y` into the chart `D₊(x_{i₀})`, and the pull-back of the chart
function `x_j / x_{i₀}` is the rational function `s_j / s_{i₀}` of `k(Y)`.

Over `D₊(x_{i₀})` the morphism is given by the ratios: on the open where `s_{i₀}` generates,
`s_j = Φ^*(x_j / x_{i₀}) · s_{i₀}`, and a nonzero section of an invertible subsheaf of the sheaf
of rational functions generates it at the generic point.

## Main results

* `Mori.Divisor.exists_morphism_projectiveSpace_of_generating_sections`: the morphism `Φ`, with
  `Φ^*𝒪(1) ≅ 𝒪_Y(M)`, `Φ^* x_i ↦ s_i`, `Φ(η_Y) ∈ D₊(x_{i₀})` and
  `Φ^*(x_j / x_{i₀}) = s_j / s_{i₀}` in `k(Y)`.

## Implementation notes

The result is classically stated for a normal complex variety, a Cartier divisor `M` and sections
`s_0, …, s_N` with `s_0 ≠ 0`. Here the base is any field `k`, the variety is a locally Noetherian
normal integral scheme over `k`, the sections are indexed by any type `ι` with a distinguished
index `i₀`, and the Cartier hypothesis is replaced by its consequence that `𝒪_Y(M)` is invertible
(`Mori.Divisor.IsCartier.isInvertibleModule_divisorialSheaf`). Projective space is
`ℙ(k^{(ι)}) = Proj Sym_k(k^{(ι)})`, with coordinates the degree-one elements of the basis vectors;
for `ι = Fin (N + 1)` it is `ℙᴺ_k`. That the sections generate `𝒪_Y(M)` means that the opens on
which some `s_i` generates the stalks cover `Y`. The pull-back of `x_j / x_{i₀}` is read in `k(Y)`
as the image, under the stalk map of `Φ` at the generic point, of the germ of the chart function,
and `s_j ∈ H⁰(Y, 𝒪_Y(M))` is read in `k(Y)` through `Mori.Divisor.sectionToRationalFunctions` and
`Mori.rationalFunctionsEquivFunctionField`.

## References

* [The Stacks Project, Tag 01NE][stacks-project]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections
open Stacks.AlgebraicGeometry.ProjDegreeOneRepresents (pullbackTwistOne pullbackSectionOne)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare
  (morphismOfGeneratingSections_comp_projectiveSpaceOfModuleToSpec)

/-- **The morphism to projective space defined by generating sections** (Stacks Tag 01NE).
Let `Y` be a normal integral scheme over `k`, `M` a divisor with `𝒪_Y(M)` invertible and
`(s_i)_{i ∈ ι}` global sections of `𝒪_Y(M)` generating it at every point, with `s_{i₀} ≠ 0`.
Then there is a `k`-morphism `Φ : Y ⟶ ℙ(k^{(ι)})` and an isomorphism `Φ^*𝒪(1) ≅ 𝒪_Y(M)` carrying
`Φ^* x_i` to `s_i`; `Φ` maps the generic point of `Y` into `D₊(x_{i₀})`, and
`Φ^*(x_j / x_{i₀}) = s_j / s_{i₀}` in `k(Y)` for every `j`. -/
@[mmp "lem_iit_stacks_projective_morphism"]
public theorem exists_morphism_projectiveSpace_of_generating_sections (k : Type u) [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (M : Divisor Y) [Stacks.Ample.IsInvertibleModule Y M.divisorialSheaf]
    {ι : Type u} (s : ι → M.divisorialSubmodule ⊤)
    (hs : ⨆ i, nonvanishingOpen Y M.divisorialSheaf (s i) = ⊤) (i₀ : ι) (hi₀ : s i₀ ≠ 0) :
    ∃ Φ : Y ⟶ projectiveSpaceOfModule k (ι →₀ k), Φ.IsOver (Spec (.of k)) ∧
      (∃ e : pullbackTwistOne (grading k (ι →₀ k)) Φ ≅ M.divisorialSheaf,
        ∀ i, e.hom.app ⊤ (pullbackSectionOne (grading k (ι →₀ k)) Φ
          (degreeOneElement k (ι →₀ k) (Finsupp.single i 1))) = s i) ∧
      ∃ h : Φ (genericPoint Y) ∈ Proj.basicOpen (grading k (ι →₀ k))
          (degreeOneElement k (ι →₀ k) (Finsupp.single i₀ 1) : SymmetricAlgebra k (ι →₀ k)),
        ∀ j : ι, (Φ.stalkMap (genericPoint Y)
          ((projectiveSpaceOfModule k (ι →₀ k)).presheaf.germ _ _ h
            ((Proj.awayToSection (grading k (ι →₀ k)) _).hom
              (HomogeneousLocalization.Away.mk (grading k (ι →₀ k))
                (degreeOneElement k (ι →₀ k) (Finsupp.single i₀ 1)).2 1
                (degreeOneElement k (ι →₀ k) (Finsupp.single j 1))
                (by simpa using (degreeOneElement k (ι →₀ k) (Finsupp.single j 1)).2)))) :
            Y.functionField) =
          rationalFunctionsEquivFunctionField Y (sectionToRationalFunctions (s j)) /
            rationalFunctionsEquivFunctionField Y (sectionToRationalFunctions (s i₀)) := by
  classical
  letI := globalSectionsModule k Y M.divisorialSheaf
  -- the linear system `v ↦ ∑ vᵢ sᵢ`
  let s' : ι → Γ(M.divisorialSheaf, ⊤) := s
  let ψ : (ι →₀ k) →ₗ[k] Γ(M.divisorialSheaf, ⊤) := Finsupp.linearCombination k s'
  have hψs : ∀ i, ψ (Finsupp.single i 1) = s i := fun i =>
    (Finsupp.linearCombination_single k (v := s') 1 i).trans (one_smul k _)
  have hψ : ⨆ v : ι →₀ k, nonvanishingOpen Y M.divisorialSheaf (ψ v) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      (hs.symm ▸ trivial : y ∈ ⨆ i, nonvanishingOpen Y M.divisorialSheaf (s i))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨Finsupp.single i 1, by rw [hψs]; exact hi⟩
  set Φ := morphismOfGeneratingSections k (ι →₀ k) M.divisorialSheaf ψ hψ
  have hcl := classifies_classifyingPair k (ι →₀ k) M.divisorialSheaf ψ hψ
  -- on the nonvanishing open of `ψ v₀`, `ψ v = Φ^*(v / v₀) · ψ v₀`
  have hres : ∀ (v₀ v : ι →₀ k) (W : Y.Opens)
      (_ : W = Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nvOpen (grading k (ι →₀ k))
        (veroneseOfLinearMap k (ι →₀ k) M.divisorialSheaf ψ) (degreeOneElement k (ι →₀ k) v₀))
      (hle : W ≤ Φ ⁻¹ᵁ Proj.basicOpen (grading k (ι →₀ k)) (SymmetricAlgebra.ι k (ι →₀ k) v₀))
      (hv : SymmetricAlgebra.ι k (ι →₀ k) v ∈ grading k (ι →₀ k) (1 • 1)),
      M.divisorialSheaf.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ψ v) =
        Φ.appLE _ W hle
          ((Proj.awayToSection (grading k (ι →₀ k)) (SymmetricAlgebra.ι k (ι →₀ k) v₀)).hom
            (HomogeneousLocalization.Away.mk (grading k (ι →₀ k)) (degreeOneElement k (ι →₀ k) v₀).2 1
              (SymmetricAlgebra.ι k (ι →₀ k) v) hv)) •
        M.divisorialSheaf.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ψ v₀) := by
    intro v₀ v W hW hle hv
    subst hW
    have hc := hcl.2.2 (degreeOneElement k (ι →₀ k) v₀) hle
    erw [hc]
    set ψ' := veroneseOfLinearMap k (ι →₀ k) M.divisorialSheaf ψ
    have hv1 : SymmetricAlgebra.ι k (ι →₀ k) v ∈ grading k (ι →₀ k) (1 * 1) := by simpa using hv
    have key := ψ'.resTop_eq_lift_smul (degreeOneElement k (ι →₀ k) v₀).2 le_rfl Nat.one_pos 1
      (SymmetricAlgebra.ι k (ι →₀ k) v) hv ⟨_, hv1⟩ rfl
    have ht := ψ'.toFun_eq_pow (degreeOneElement k (ι →₀ k) v).2 1 ⟨_, hv1⟩ (pow_one _).symm
    rw [ht] at key
    set e := Stacks.AlgebraicGeometry.MorphismToProjUniversal.unitorPow M.divisorialSheaf
    have hu := congrArg (e.hom.app _) key
    rw [Scheme.Modules.Hom.app_smul] at hu
    have h1 : ∀ (W : Y.Opens) x,
        e.hom.app W (Stacks.TensorPowerTrivialize.resTop _ x W) =
          M.divisorialSheaf.presheaf.map (homOfLE le_top).op (e.hom.app ⊤ x) :=
      fun W x => (Stacks.AlgebraicGeometry.ProjSectionsUnique.map_app _ le_top x).symm
    have h2 : ∀ w : ι →₀ k,
        e.hom.app ⊤ (ψ'.pow (degreeOneElement k (ι →₀ k) w).2 1) = ψ w := fun w => by
      rw [pow_degreeOneElement, unitorPow_app_twistOneSection]
    rw [h1, h1, h2, h2] at hu
    exact hu
  -- on an integral scheme the generic point of every component lies in every nonempty open
  have hcomp : ∀ (Z : irreducibleComponents Y) {U : Y.Opens} {x : Y}, x ∈ U →
      componentGenericPoint Y Z ∈ U := fun Z U x hx => by
    have hZ : (Z : Set Y) ∈ ({Set.univ} : Set (Set Y)) :=
      irreducibleComponents_eq_singleton (X := Y) ▸ Z.2
    exact (genericPoint_mem_iff Z U).2 ⟨x, hx, by simp_all⟩
  -- the nonzero section `s i₀` generates `𝒪_Y(M)` at the generic point
  have hη₀ : genericPoint Y ∈ nonvanishingOpen Y M.divisorialSheaf (s i₀) := by
    obtain ⟨T, hT, htriv⟩ := Stacks.SheafRankOne.exists_cover_trivialization_of_isInvertible
      (X := Y.toRingedSpace) Y.ringCatSheaf.2 M.divisorialSheaf
    obtain ⟨z, hz⟩ : ∃ z : Y, genericPoint Y ∈ T z :=
      TopologicalSpace.Opens.mem_iSup.mp (hT ▸ TopologicalSpace.Opens.mem_top _)
    obtain ⟨t⟩ := htriv z
    change genericPoint Y ∈ Stacks.Ample.nonvanishingLocus _ _
    rw [Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit t (s i₀) hz]
    refine IsUnit.mk0 (G₀ := Y.functionField) _ ?_
    intro h0
    have h1 : Stacks.NonvanishingOpen.trivTop t (s i₀) = 0 :=
      germ_injective_of_isIntegral Y _ hz (h0.trans (map_zero _).symm)
    have h2 : M.divisorialSheaf.presheaf.map (homOfLE le_top : T z ⟶ ⊤).op (s i₀) = 0 :=
      (t.θ _ _).injective (h1.trans (map_zero _).symm)
    apply hi₀
    refine Subtype.ext (funext fun Z => ?_)
    exact congrFun (congrArg Subtype.val h2) ⟨Z.1, hcomp Z.1 hz⟩
  -- the chart `D₊(x_{i₀})` pulls back to the nonvanishing open of `s i₀`
  set W := Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nvOpen (grading k (ι →₀ k))
    (veroneseOfLinearMap k (ι →₀ k) M.divisorialSheaf ψ) (degreeOneElement k (ι →₀ k) (Finsupp.single i₀ 1)) with hWdef
  have hle : W ≤ Φ ⁻¹ᵁ
      Proj.basicOpen (grading k (ι →₀ k)) (SymmetricAlgebra.ι k _ (Finsupp.single i₀ 1)) :=
    ((hcl.1 (degreeOneElement k (ι →₀ k) (Finsupp.single i₀ 1))).symm).le
  have hWeq : W = nonvanishingOpen Y M.divisorialSheaf (s i₀) := by
    rw [hWdef, Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nvOpen, pow_degreeOneElement,
      nonvanishingOpen_twistOneSection, hψs]
  have hηW : genericPoint Y ∈ W := hWeq ▸ hη₀
  haveI : Nonempty W := ⟨⟨_, hηW⟩⟩
  -- a relation `σ|_W = ρ · τ|_W`, read in `k(Y)`
  have hgerm : ∀ (ρ : Γ(Y, W)) (σ τ : M.divisorialSubmodule ⊤),
      M.divisorialSheaf.presheaf.map (homOfLE le_top : W ⟶ ⊤).op σ =
        ρ • M.divisorialSheaf.presheaf.map (homOfLE le_top : W ⟶ ⊤).op τ →
      rationalFunctionsEquivFunctionField Y (sectionToRationalFunctions σ) =
        Y.presheaf.germ W (genericPoint Y) hηW ρ *
          rationalFunctionsEquivFunctionField Y (sectionToRationalFunctions τ) := by
    intro ρ σ τ h
    let r : RationalFunctions Y := fun Z => Y.presheaf.germ W _ (hcomp Z hηW) ρ
    have hr : rationalFunctionsEquivFunctionField Y r = Y.germToFunctionField W ρ :=
      FourfoldProofs.FractionalLogComplexProof.rationalFunctionsEquivFunctionField_eq_germ r ρ
        (funext fun Z => rfl)
    have hστ : sectionToRationalFunctions σ = r * sectionToRationalFunctions τ := by
      funext Z
      exact congrFun (congrArg Subtype.val h) ⟨Z, hcomp Z hηW⟩
    rw [hστ, map_mul, hr]
  have h0 : rationalFunctionsEquivFunctionField Y (sectionToRationalFunctions (s i₀)) ≠ 0 := by
    intro h
    apply hi₀
    refine Subtype.ext ((rationalFunctionsPresheafTopEquiv Y).injective ?_)
    rw [ZeroMemClass.coe_zero, map_zero]
    exact (map_eq_zero_iff _ (rationalFunctionsEquivFunctionField Y).injective).1 h
  refine ⟨Φ, ⟨morphismOfGeneratingSections_comp_projectiveSpaceOfModuleToSpec ψ hψ⟩,
    ⟨twistIsoOfGeneratingSections k (ι →₀ k) M.divisorialSheaf ψ hψ, fun i => ?_⟩, hle hηW,
    fun j => ?_⟩
  · rw [twistIso_pullbackSectionOne, hψs]
  · have key := hres (Finsupp.single i₀ 1) (Finsupp.single j 1) W hWdef hle
      (by simpa using (degreeOneElement k (ι →₀ k) (Finsupp.single j 1)).2)
    rw [hψs, hψs] at key
    rw [hgerm _ (s j) (s i₀) key, mul_div_cancel_right₀ _ h0]
    -- the stalk map of the germ is the germ of `Φ.appLE`
    have hΦη : Φ (genericPoint Y) ∈
        Proj.basicOpen (grading k (ι →₀ k)) (SymmetricAlgebra.ι k _ (Finsupp.single i₀ 1)) :=
      hle hηW
    have hst : (projectiveSpaceOfModule k (ι →₀ k)).presheaf.germ _ (Φ (genericPoint Y)) hΦη ≫
        Φ.stalkMap (genericPoint Y) = Φ.appLE _ W hle ≫ Y.presheaf.germ W _ hηW := by
      rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc,
        TopCat.Presheaf.germ_res]
    exact ConcreteCategory.congr_hom hst _

end MMP.Mori.Divisor
