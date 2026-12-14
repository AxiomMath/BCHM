module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints

/-!
Helpers of card `lem_bcv_add_divisor_avoiding_centres_same`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_add_divisor_avoiding_centres_same` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_add_divisor_avoiding_centres_same

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





/-- A real function on a compact family which is affine in a finite-dimensional direction and
`< 1` at every point is bounded above by some `m < 1`. -/
theorem exists_lt_one_forall_le_of_isCompact {ι : Type*} {𝒦 : Set (ι →₀ ℝ)}
    (h𝒦 : IsCompact ((fun D : ι →₀ ℝ => (⇑D : ι → ℝ)) '' 𝒦))
    (W : Submodule ℝ (ι →₀ ℝ)) [FiniteDimensional ℝ W] (ψ : W →ₗ[ℝ] ℝ)
    {Θ₀ : ι →₀ ℝ} (hΘ₀ : Θ₀ ∈ 𝒦) (hW : ∀ Θ ∈ 𝒦, Θ - Θ₀ ∈ W) (g : (ι →₀ ℝ) → ℝ)
    (hg : ∀ (Θ : ι →₀ ℝ) (h : Θ ∈ 𝒦), g Θ = g Θ₀ + ψ ⟨Θ - Θ₀, hW Θ h⟩)
    (hlt : ∀ Θ ∈ 𝒦, g Θ < 1) : ∃ m : ℝ, m < 1 ∧ ∀ Θ ∈ 𝒦, g Θ ≤ m := by
  classical
  let e : W →ₗ[ℝ] (ι → ℝ) := (Finsupp.lcoeFun (M := ℝ) (α := ι)).comp W.subtype
  have he : Function.Injective e := fun a b h => Subtype.ext (DFunLike.coe_injective h)
  let e' : W ≃ₗ[ℝ] LinearMap.range e := LinearEquiv.ofInjective e he
  haveI : FiniteDimensional ℝ (LinearMap.range e) := LinearEquiv.finiteDimensional e'
  let ψ' : LinearMap.range e →ₗ[ℝ] ℝ := ψ.comp e'.symm.toLinearMap
  have hψ' : Continuous ψ' := LinearMap.continuous_of_finiteDimensional ψ'
  set C := (fun D : ι →₀ ℝ => (⇑D : ι → ℝ)) '' 𝒦 with hC
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp h𝒦
  have hmem : ∀ x : C, x.1 - ⇑Θ₀ ∈ LinearMap.range e := by
    rintro ⟨x, Θ, hΘ, rfl⟩
    exact ⟨⟨Θ - Θ₀, hW Θ hΘ⟩, by ext i; simp [e]⟩
  let F : C → ℝ := fun x => g Θ₀ + ψ' ⟨x.1 - ⇑Θ₀, hmem x⟩
  have hF : Continuous F := by
    refine continuous_const.add (hψ'.comp ?_)
    exact Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
  have hFg : ∀ (Θ : ι →₀ ℝ) (h : Θ ∈ 𝒦), F ⟨⇑Θ, Θ, h, rfl⟩ = g Θ := by
    intro Θ h
    rw [hg Θ h]
    simp only [F, ψ']
    congr 1
    have : (⟨⇑Θ - ⇑Θ₀, hmem ⟨⇑Θ, Θ, h, rfl⟩⟩ : LinearMap.range e) = e' ⟨Θ - Θ₀, hW Θ h⟩ := by
      ext i; simp [e', e]
    rw [this]
    simp
  haveI : Nonempty C := ⟨⟨⇑Θ₀, Θ₀, hΘ₀, rfl⟩⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hF.continuousOn
  obtain ⟨xv, Θs, hΘs, hxΘ⟩ := x
  refine ⟨g Θs, hlt Θs hΘs, fun Θ hΘ => ?_⟩
  have h1 := hx (Set.mem_univ ⟨⇑Θ, Θ, hΘ, rfl⟩)
  have h2 : F ⟨xv, Θs, hΘs, hxΘ⟩ = g Θs := by
    subst hxΘ
    exact hFg Θs hΘs
  rw [← hFg Θ hΘ, ← h2]
  exact h1


section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]


/-- The pull-back `div_Y(f^*ω)` of a rational top form is a canonical divisor of `Y` with
`f_* div_Y(f^*ω) = div_X(ω)`. -/
theorem isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq [PerfectField k]
    [CompactSpace X] (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := Y) f.toRationalMap
        (divisorOfForm (pullbackRationalPluriForms sX f ω)) = divisorOfForm ω := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hX.1
    haveI := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf).symm.trans
      hn
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective hd hω
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  refine ⟨hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hσ0), ?_⟩
  refine Finsupp.ext fun P => ?_
  obtain ⟨E', hE', hiso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
  rw [htr]
  change E'.ordForm (pullbackRationalPluriForms sX f ω) = P.ordForm ω
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f hf.functionFieldMap_bijective
    hd E' P hE' ω





/-- A nonnegative multiple of a Cartier divisor is an `ℝ`-Cartier divisor. -/
theorem isCartierCombination_smul_toRDivisor {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {H : Divisor X} (hHc : H.IsCartier) (η : ℝ) :
    IsCartierCombination (η • Divisor.toRDivisor H) :=
  ⟨1, fun _ => η, fun _ => H, fun _ => hHc, by simp [← toRDivisor_eq_mapCoeffs]⟩


end Geometry

/-- Finitely many positive reals have a positive common lower bound. -/
theorem exists_pos_le_of_forall_pos {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (h : ∀ i ∈ T, 0 < ε i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ T, δ ≤ ε i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T ha ih =>
    obtain ⟨δ, hδ, hδT⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ (ε a), lt_min hδ (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδT i hi)

/-- The support of the `ℝ`-divisor of a divisor is its support. -/
theorem supp_toRDivisor {X : Scheme.{u}} (H : Divisor X) :
    (Divisor.toRDivisor H).supp = H.supp := by
  rw [toRDivisor_eq_mapCoeffs]
  exact DivisorWithCoeffs.supp_mapCoeffs _ Int.cast_injective H

/-- The `ℝ`-Cartier divisors form a subspace of the space of `ℝ`-divisors. -/
def cartierSubmodule (X : Scheme.{u}) [IsLocallyNoetherian X] [IsNormal X] :
    Submodule ℝ (RDivisor X) where
  carrier := {D | IsCartierCombination D}
  add_mem' := fun ha hb => isCartierCombination_add ha hb
  zero_mem' := ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩
  smul_mem' := by
    rintro a D ⟨m, r, L, hL, rfl⟩
    refine ⟨m, fun j => a * r j, L, hL, ?_⟩
    simp [Finset.smul_sum, smul_smul]

end Helpers_lem_bcv_add_divisor_avoiding_centres_same
