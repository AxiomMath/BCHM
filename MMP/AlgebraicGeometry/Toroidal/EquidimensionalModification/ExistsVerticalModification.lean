module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.MainComponent
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheaf
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toroidal.Vertical
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.VerticalChartsAfterModification
public import MMP.Analysis.Convex.Fan.SmoothProjectiveRefinement
public import MMP.Analysis.Convex.RationalCone.DualRationalPolyhedral
public import MMP.Analysis.Convex.RationalCone.Duality
public import MMP.Analysis.Convex.RationalCone.ExposedFaceRationalPolyhedral
public import MMP.Analysis.Convex.RationalCone.FaceTrans
public import MMP.AlgebraicGeometry.Toroidal.ChartRecenter
public import MMP.Analysis.Convex.Fan.RestrictSubdivisionFace
public import MMP.LinearAlgebra.SaturatedSublattice
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSmooth
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSnc
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.LiftDominant
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.ProjectiveOfVariety
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.BirationalOfVariety
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.PulledBackIdealMainComponent
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.MainComponentIndependent
public import MMP.AlgebraicGeometry.IdealSheafComapNeBot
public import MMP.AlgebraicGeometry.IdealSheafCosupportNonempty
import all MMP.Analysis.Convex.Fan.LinearitySubdivisionIsFan
import all MMP.Analysis.Convex.RationalCone.Duality
import all MMP.Analysis.Convex.Fan.RestrictSmoothSubdivisionFace
import all MMP.Analysis.Convex.Fan.RestrictSubdivisionFace
import all MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSnc

/-!
# Making a toroidal morphism equidimensional

Let `f : X → B` be a projective surjective morphism from a normal variety `X` to a smooth variety
`B` with a reduced snc divisor `D_B = ∑_{i ∈ I} D_i`, and assume every closed point of `X` has a
toroidal chart of `f` with respect to `(f⁻¹(D_B)_red, D_B)` whose homomorphism `φ` does not kill
the primitive generator `v_ρ` of any ray `ρ` of its cone. Then there is a finite nonempty
`A ⊆ ℕ^I` such that, with `π_B : B_A → B` the normalized blow-up of the monomial ideal `𝓘_A` and
`π_X : X_A → X` the normalized blow-up of `f⁻¹𝓘_A · 𝒪_X`, the lift `f_A : X_A → B_A` of `f` is
vertical toroidal over `(B_A, D_{B_A})`, `D_{B_A} = π_B⁻¹(D_B)_red`. Moreover `B_A` is smooth,
`D_{B_A}` is snc, `π_B` and `π_X` are projective birational morphisms which are isomorphisms over
`B ∖ D_B` and `f⁻¹(B ∖ D_B)`, and `X_A` is the normalization of the main component of
`X ×_B B_A` with respect to `D_B`, through `(π_X, f_A)`.

## Main results

* `exists_isVerticalToroidal_normalizedBlowUp_monomialIdealSheaf`: a projective surjective
  morphism `f : X → B` of a normal variety to a smooth variety with a reduced snc divisor `D_B`,
  with toroidal charts at all closed points of `X`, becomes vertical toroidal after the normalized
  blow-up of a monomial ideal `𝓘_A` on `B` and of its inverse image on `X` (Abramovich–Karu,
  Proposition 4.4).

## Implementation notes

* The components `D_i` are indexed by `I = D_B.support`, and `𝓘_A` is
  `monomialIdealSheaf Subtype.val A`, as in
  `IsSNCChart.exists_etale_pullback_normalizedBlowUp_monomialIdeal`. The inverse image ideal
  `f⁻¹𝓘_A · 𝒪_X` is `Scheme.IdealSheafData.comap`.
* The normalized blow-ups `normalizedBlowUp` are formed under finiteness conditions on the
  irreducible components of the blow-ups, and the normalization of the main component under the
  same condition on the main component; these hold for varieties and are asserted in the
  conclusion of `exists_isVerticalToroidal_normalizedBlowUp_monomialIdealSheaf` together with
  the objects they allow to form.
* "`B_A` is smooth and `D_{B_A}` is a reduced snc divisor" is `IsSNCPair` for `B_A` with
  structure morphism `π_B ≫ s_B` and the divisor `Mori.preimageDivisor π_B D_B.supp`.
* "An isomorphism over an open `U`" is `IsIso` of the restriction `π ∣_ U`.
* A ray of the cone `σ` of a chart is `PointedCone.IsRayOf` for the evaluation pairing, and its
  primitive generator `v` is characterised, as in `PointedCone.IsRayOf`, by `ρ ∩ N = ℕ v` and
  `ρ = ℝ_{≥0} v`.
* The base field is an algebraically closed field of characteristic zero in place of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], Proposition 4.4
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section ConeAux

private lemma pbc_flip_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : ℝ ⊗[ℤ] N)
    (m : ℝ ⊗[ℤ] M) :
    pairingBaseChange ℝ p.flip u m = pairingBaseChange ℝ p m u := by
  have : pairingBaseChange ℝ p.flip = (pairingBaseChange ℝ p).flip := by
    apply TensorProduct.AlgebraTensorModule.curry_injective
    ext l l'
    simp
  rw [this]
  rfl

variable {L : Type*} [AddCommGroup L]

private lemma exists_isExposedFaceOf_inf_of_sides
    (τ C : _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)) (Λ : Finset (Module.Dual ℤ L))
    (hC : ∀ v, v ∈ C ↔ ∀ l ∈ Λ, 0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) ((1 : ℝ) ⊗ₜ[ℤ] l) v)
    (hside : ∀ l ∈ Λ, (∀ u ∈ τ, 0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) ((1 : ℝ) ⊗ₜ[ℤ] l) u) ∨
      (∀ u ∈ τ, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) ((1 : ℝ) ⊗ₜ[ℤ] l) u ≤ 0)) :
    PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) (τ ⊓ C) τ := by
  classical
  set P : Module.Dual ℤ L → ℝ ⊗[ℤ] L → ℝ := fun l u => pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) ((1 : ℝ) ⊗ₜ[ℤ] l) u with hP
  let Lm := Λ.filter (fun l => ∀ u ∈ τ, P l u ≤ 0)
  have hPneg : ∀ u, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L)
      (∑ l ∈ Lm, (1 : ℝ) ⊗ₜ[ℤ] (-l)) u = ∑ l ∈ Lm, - P l u := by
    intro u
    simp [map_sum, hP, TensorProduct.tmul_neg]
  refine ⟨∑ l ∈ Lm, (1 : ℝ) ⊗ₜ[ℤ] (-l), ?_, ?_⟩
  · rw [dualConeBaseChange, PointedCone.mem_dual]
    intro u hu
    rw [pbc_flip_apply, hPneg]
    refine Finset.sum_nonneg fun l hl => ?_
    have := (Finset.mem_filter.1 hl).2 u hu
    linarith
  · ext u
    simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq]
    rw [pbc_flip_apply, hPneg]
    constructor
    · rintro ⟨hu, huC⟩
      refine ⟨hu, Finset.sum_eq_zero fun l hl => ?_⟩
      obtain ⟨hlΛ, hl2⟩ := Finset.mem_filter.1 hl
      have h1 := (hC u).1 huC l hlΛ
      have h2 := hl2 u hu
      have : P l u = 0 := le_antisymm h2 h1
      simp [this]
    · rintro ⟨hu, hsum⟩
      refine ⟨hu, (hC u).2 fun l hl => ?_⟩
      by_cases hlm : l ∈ Lm
      · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l' hl' => by
          have := (Finset.mem_filter.1 hl').2 u hu
          show 0 ≤ - P l' u
          linarith)).1 hsum l hlm
        show 0 ≤ P l u
        linarith
      · rcases hside l hl with h | h
        · exact h u hu
        · exact absurd (Finset.mem_filter.2 ⟨hl, h⟩) hlm

private lemma exists_finset_forall_mem_iff [Module.Free ℤ L] [Module.Finite ℤ L]
    {C : _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)} (hC : PointedCone.IsRationalPolyhedral C) :
    ∃ Λ : Finset (Module.Dual ℤ L), ∀ v, v ∈ C ↔ ∀ l ∈ Λ, 0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) ((1 : ℝ) ⊗ₜ[ℤ] l) v := by
  classical
  set p : Module.Dual ℤ L →ₗ[ℤ] L →ₗ[ℤ] ℤ := LinearMap.id with hp
  have hdd := PointedCone.IsRationalPolyhedral.dualConeBaseChange_dualConeBaseChange_flip
    (𝕜 := ℝ) p hC
  have hD := PointedCone.IsRationalPolyhedral.dualConeBaseChange (𝕜 := ℝ) hC p.flip
  obtain ⟨S, hS⟩ := hD
  refine ⟨S, fun v => ?_⟩
  rw [← SetLike.mem_coe, ← hdd]
  rw [SetLike.mem_coe, dualConeBaseChange, PointedCone.mem_dual]
  constructor
  · intro h l hl
    refine h ?_
    rw [hS]
    exact Submodule.subset_span ⟨l, hl, rfl⟩
  · intro h m hm
    rw [hS] at hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      exact h l hl
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_nonneg hx hy
    | smul c x _ hx =>
      have : c • x = (c : ℝ) • x := rfl
      rw [this, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg c.2 hx

private lemma isRationalPolyhedral_map' {N : Type*} [AddCommGroup N]
    (κ : N →ₗ[ℤ] L)
    {C : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hC : PointedCone.IsRationalPolyhedral C) :
    PointedCone.IsRationalPolyhedral (C.map (κ.baseChange ℝ)) := by
  classical
  obtain ⟨S, rfl⟩ := hC
  refine ⟨S.image κ, ?_⟩
  unfold PointedCone.hull PointedCone.map
  rw [Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe]
  constructor
  · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨κ n, ⟨n, hn, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨_, ⟨n, hn, rfl⟩, by simp⟩

/-- A finite set of linear forms such that every cone cut out by them from a cone `τ` whose sides
they respect is a face of `τ`, for the image of every face of a face of `σ`. -/
private lemma exists_finset_isExposedFaceOf_inf_map [Module.Free ℤ L] [Module.Finite ℤ L]
    {N : Type*} [AddCommGroup N] (κ : N →ₗ[ℤ] L)
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) :
    ∃ Λ : Finset (Module.Dual ℤ L), ∀ (F F'' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)),
      PointedCone.IsExposedFaceOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) F σ →
      PointedCone.IsExposedFaceOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) F'' F →
      ∀ τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] L),
        (∀ l ∈ Λ, (∀ u ∈ τ, 0 ≤ pairingBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) ((1 : ℝ) ⊗ₜ[ℤ] l) u) ∨
          (∀ u ∈ τ, pairingBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) ((1 : ℝ) ⊗ₜ[ℤ] l) u ≤ 0)) →
        PointedCone.IsExposedFaceOf (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L)
          (τ ⊓ F''.map (κ.baseChange ℝ)) τ := by
  classical
  let S : Set (_root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) := ⋃ F ∈ {F | PointedCone.IsExposedFaceOf
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) F σ},
      {F'' | PointedCone.IsExposedFaceOf
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) F'' F}
  have hSfin : S.Finite := by
    refine (finite_setOf_isExposedFaceOf _ hσ).biUnion fun F hF => ?_
    exact finite_setOf_isExposedFaceOf _ (hF.isRationalPolyhedral_and_salient hσ hσs).1
  have h1 : ∀ F'' ∈ S, ∃ Λ : Finset (Module.Dual ℤ L), ∀ v, v ∈ F''.map (κ.baseChange ℝ) ↔
      ∀ l ∈ Λ, 0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) ((1 : ℝ) ⊗ₜ[ℤ] l) v := by
    intro F'' hF''
    simp only [S, Set.mem_iUnion, Set.mem_setOf_eq] at hF''
    obtain ⟨F, hF, hF''F⟩ := hF''
    obtain ⟨hFrp, hFs⟩ := hF.isRationalPolyhedral_and_salient hσ hσs
    obtain ⟨hF''rp, -⟩ := hF''F.isRationalPolyhedral_and_salient hFrp hFs
    exact exists_finset_forall_mem_iff (isRationalPolyhedral_map' κ hF''rp)
  choose! Λf hΛf using h1
  refine ⟨hSfin.toFinset.biUnion Λf, fun F F'' hF hF'' τ hside => ?_⟩
  have hmem : F'' ∈ S := by
    simp only [S, Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨F, hF, hF''⟩
  refine exists_isExposedFaceOf_inf_of_sides τ _ (Λf F'') (hΛf F'' hmem) fun l hl => hside l ?_
  exact Finset.mem_biUnion.2 ⟨F'', hSfin.mem_toFinset.2 hmem, hl⟩

/-- The image of a face under an injective lattice map is a face of the image. -/
private lemma isExposedFaceOf_map_of_injective [Module.Free ℤ L] [Module.Finite ℤ L]
    {N' : Type*} [AddCommGroup N'] (ι : N' →ₗ[ℤ] L)
    (hι : Function.Injective (ι.baseChange ℝ))
    {σ' F' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N')}
    (h : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N') F' σ') :
    PointedCone.IsExposedFaceOf (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L)
      (F'.map (ι.baseChange ℝ)) (σ'.map (ι.baseChange ℝ)) := by
  classical
  obtain ⟨m, hm, hF'⟩ := h
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective (ι.baseChange ℝ)
    (LinearMap.ker_eq_bot.2 hι)
  have hex := exists_pairingBaseChange_eq (𝕜 := ℝ)
    (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L)
    ((pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N') m).comp R)
  obtain ⟨m', hm'⟩ := hex
  have key : ∀ u : ℝ ⊗[ℤ] N', pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L).flip (ι.baseChange ℝ u) m' =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N').flip u m := by
    intro u
    rw [pbc_flip_apply, pbc_flip_apply, hm']
    have := congrArg (fun T => T u) hR
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this ⊢
    rw [this]
  refine ⟨m', ?_, ?_⟩
  · rw [dualConeBaseChange, PointedCone.mem_dual]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := PointedCone.mem_map.1 hv
    rw [key]
    exact (PointedCone.mem_dual.1 hm) hu
  · ext v
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq]
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := PointedCone.mem_map.1 hv
      have hu' : u ∈ (F' : Set (ℝ ⊗[ℤ] N')) := hu
      rw [hF'] at hu'
      exact ⟨PointedCone.mem_map.2 ⟨u, hu'.1, rfl⟩, by rw [key]; exact hu'.2⟩
    · rintro ⟨hv, hv0⟩
      obtain ⟨u, hu, rfl⟩ := PointedCone.mem_map.1 hv
      rw [key] at hv0
      have : u ∈ (F' : Set (ℝ ⊗[ℤ] N')) := by rw [hF']; exact ⟨hu, hv0⟩
      exact PointedCone.mem_map.2 ⟨u, this, rfl⟩

/-- A lattice point whose image in `N_ℝ` lies in `ι_ℝ(N'_ℝ)` lies in `ι(N')`, when `ι(N')` is
cut out by the vanishing of some coordinates. -/
private lemma mem_range_of_tmul_mem_range {N' N : Type*} [AddCommGroup N'] [AddCommGroup N]
    {n : ℕ} (ι : N' →ₗ[ℤ] N) (φ : N →ₗ[ℤ] (Fin n → ℤ)) (J : Finset (Fin n))
    (hrange : Set.range ι = {x | ∀ j ∉ J, φ x j = 0}) (x : N)
    (hx : (1 : ℝ) ⊗ₜ[ℤ] x ∈ Set.range (ι.baseChange ℝ)) : x ∈ Set.range ι := by
  rw [hrange]
  intro j hj
  obtain ⟨y, hy⟩ := hx
  set ψ : N →ₗ[ℤ] ℤ := (LinearMap.proj j).comp φ with hψ
  have h0 : ψ.comp ι = 0 := by
    ext m
    have : ι m ∈ Set.range ι := ⟨m, rfl⟩
    rw [hrange] at this
    exact this j hj
  have h1 : (ψ.baseChange ℝ) ((1 : ℝ) ⊗ₜ[ℤ] x) = 0 := by
    rw [← hy, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h0, LinearMap.baseChange_zero]
    rfl
  rw [LinearMap.baseChange_tmul] at h1
  have h2 : ((ψ x : ℤ) : ℝ) = 0 := by
    have := congrArg (TensorProduct.rid ℤ ℝ) h1
    simpa using this
  have h3 : ψ x = 0 := by exact_mod_cast h2
  simpa [hψ] using h3

/-- The image of a ray under an injective lattice map, with its primitive generator. -/
private lemma ray_map_of_injective [Module.Free ℤ L] [Module.Finite ℤ L]
    {N' : Type*} [AddCommGroup N'] (ι : N' →ₗ[ℤ] L)
    (hι : Function.Injective (ι.baseChange ℝ))
    (hsat : ∀ x : L, (1 : ℝ) ⊗ₜ[ℤ] x ∈ Set.range (ι.baseChange ℝ) → x ∈ Set.range ι)
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)} (hσ : PointedCone.IsRationalPolyhedral σ)
    {F : _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)}
    (hFσ : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L) F σ)
    {σ' ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N')}
    (hF : (ι.baseChange ℝ) '' (σ' : Set (ℝ ⊗[ℤ] N')) = (F : Set (ℝ ⊗[ℤ] L)))
    (hρ : PointedCone.IsRayOf
      (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N') ρ σ')
    (v : N') (hv1 : TensorProduct.mk ℤ ℝ N' 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N')) =
      Set.range (fun m : ℕ => m • v))
    (hv2 : ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v}) :
    PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L)
      (ρ.map (ι.baseChange ℝ)) σ ∧
    TensorProduct.mk ℤ ℝ L 1 ⁻¹' ((ρ.map (ι.baseChange ℝ) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)) :
        Set (ℝ ⊗[ℤ] L)) = Set.range (fun m : ℕ => m • ι v) ∧
    ρ.map (ι.baseChange ℝ) = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] ι v} := by
  have hFeq : σ'.map (ι.baseChange ℝ) = F := by
    apply SetLike.coe_injective
    rw [← hF]
    exact Submodule.map_coe _ _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have := isExposedFaceOf_map_of_injective ι hι hρ.1
    rw [hFeq] at this
    exact this.trans hFσ hσ
  · have hspan : Submodule.span ℝ ((ρ.map (ι.baseChange ℝ) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)) :
        Set (ℝ ⊗[ℤ] L)) = (Submodule.span ℝ (ρ : Set (ℝ ⊗[ℤ] N'))).map (ι.baseChange ℝ) := by
      rw [← Submodule.span_image]
      congr 1
    rw [hspan, ← hρ.2]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hι _)).symm
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := PointedCone.mem_map.1 hx
      have hx1 : (1 : ℝ) ⊗ₜ[ℤ] x ∈ Set.range (ι.baseChange ℝ) := ⟨y, hyx⟩
      obtain ⟨z, rfl⟩ := hsat x hx1
      have hyz : y = (1 : ℝ) ⊗ₜ[ℤ] z := by
        apply hι
        rw [hyx]; simp
      have hzρ : z ∈ TensorProduct.mk ℤ ℝ N' 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N')) := by
        show (1 : ℝ) ⊗ₜ[ℤ] z ∈ ρ
        rw [← hyz]; exact hy
      rw [hv1] at hzρ
      obtain ⟨m, rfl⟩ := hzρ
      exact ⟨m, by simp⟩
    · rintro ⟨m, rfl⟩
      have : (m • v) ∈ TensorProduct.mk ℤ ℝ N' 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N')) := by
        rw [hv1]; exact ⟨m, rfl⟩
      exact PointedCone.mem_map.2 ⟨_, this, by simp⟩
  · rw [hv2]
    unfold PointedCone.hull PointedCone.map
    rw [Submodule.map_span]
    congr 1
    simp

private lemma pbc_baseChange_apply {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup M'] [AddCommGroup N']
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ} {φ : N →ₗ[ℤ] N'} {ψ : M' →ₗ[ℤ] M}
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) (y : ℝ ⊗[ℤ] M') (u : ℝ ⊗[ℤ] N) :
    pairingBaseChange ℝ p (ψ.baseChange ℝ y) u =
      pairingBaseChange ℝ p' y (φ.baseChange ℝ u) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul c m' =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul d n => simp [hφψ]

/-- Pulling back an exposed face along a coordinate inclusion `ι_J : ℤ^{n'} → L`. -/
private lemma isExposedFaceOf_preimage_of_comm {n' : ℕ} {N' N : Type*} [AddCommGroup N']
    [AddCommGroup N]
    (ιJ : (Fin n' → ℤ) →ₗ[ℤ] L) (ri : L →ₗ[ℤ] (Fin n' → ℤ)) (hri : ri.comp ιJ = LinearMap.id)
    (φ' : N' →ₗ[ℤ] (Fin n' → ℤ)) (κβ : N →ₗ[ℤ] L) (ι : N' →ₗ[ℤ] N)
    (hcomm : ιJ.comp φ' = κβ.comp ι)
    (F' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N'))
    (τ0 : _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)) (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n' → ℤ)))
    (hτ : (τ : Set (ℝ ⊗[ℤ] (Fin n' → ℤ))) = (ιJ.baseChange ℝ) ⁻¹' (τ0 : Set (ℝ ⊗[ℤ] L)))
    (hE : PointedCone.IsExposedFaceOf (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L)
      (τ0 ⊓ (F'.map (ι.baseChange ℝ)).map (κβ.baseChange ℝ)) τ0) :
    PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ (Fin n' → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n' → ℤ))
      (τ ⊓ F'.map (φ'.baseChange ℝ)) τ := by
  classical
  obtain ⟨m0, hm0, hE'⟩ := hE
  have hinj : Function.Injective (ιJ.baseChange ℝ) := by
    intro a b hab
    have h1 : (ri.comp ιJ).baseChange ℝ = LinearMap.id := by
      rw [hri]; exact LinearMap.baseChange_id
    have h2 := congrArg (ri.baseChange ℝ) hab
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h1] at h2
    simpa using h2
  have hc : ∀ y : ℝ ⊗[ℤ] N', ιJ.baseChange ℝ (φ'.baseChange ℝ y) =
      κβ.baseChange ℝ (ι.baseChange ℝ y) := by
    intro y
    have := congrArg (fun T => T.baseChange ℝ) hcomm
    simp only [LinearMap.baseChange_comp] at this
    exact congrArg (fun T => T y) this
  have key : ∀ u, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n' → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n' → ℤ)).flip u
      (ιJ.dualMap.baseChange ℝ m0) =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ L →ₗ[ℤ] Module.Dual ℤ L).flip
        (ιJ.baseChange ℝ u) m0 := by
    intro u
    rw [pbc_flip_apply, pbc_flip_apply]
    exact pbc_baseChange_apply (fun m' u => rfl) m0 u
  refine ⟨ιJ.dualMap.baseChange ℝ m0, ?_, ?_⟩
  · rw [dualConeBaseChange, PointedCone.mem_dual]
    intro u hu
    rw [key]
    have hu' : ιJ.baseChange ℝ u ∈ (τ0 : Set (ℝ ⊗[ℤ] L)) := by
      have : u ∈ (τ : Set (ℝ ⊗[ℤ] (Fin n' → ℤ))) := hu
      rw [hτ] at this; exact this
    exact (PointedCone.mem_dual.1 hm0) hu'
  · ext u
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq]
    constructor
    · rintro ⟨huτ, hu⟩
      obtain ⟨y, hy, rfl⟩ := PointedCone.mem_map.1 hu
      refine ⟨huτ, ?_⟩
      rw [key]
      have hmem : ιJ.baseChange ℝ (φ'.baseChange ℝ y) ∈
          ((τ0 ⊓ (F'.map (ι.baseChange ℝ)).map (κβ.baseChange ℝ) :
            _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)) : Set (ℝ ⊗[ℤ] L)) := by
        refine ⟨?_, PointedCone.mem_map.2 ⟨_, PointedCone.mem_map.2 ⟨y, hy, rfl⟩, (hc y).symm⟩⟩
        have : φ'.baseChange ℝ y ∈ (τ : Set (ℝ ⊗[ℤ] (Fin n' → ℤ))) := huτ
        rw [hτ] at this; exact this
      rw [hE'] at hmem
      exact hmem.2
    · rintro ⟨huτ, hu0⟩
      refine ⟨huτ, ?_⟩
      rw [key] at hu0
      have hmem : ιJ.baseChange ℝ u ∈
          ((τ0 ⊓ (F'.map (ι.baseChange ℝ)).map (κβ.baseChange ℝ) :
            _root_.PointedCone ℝ (ℝ ⊗[ℤ] L)) : Set (ℝ ⊗[ℤ] L)) := by
        rw [hE']
        refine ⟨?_, hu0⟩
        have : u ∈ (τ : Set (ℝ ⊗[ℤ] (Fin n' → ℤ))) := huτ
        rw [hτ] at this; exact this
      obtain ⟨z, hz, hzu⟩ := PointedCone.mem_map.1 hmem.2
      obtain ⟨y, hy, rfl⟩ := PointedCone.mem_map.1 hz
      have : u = φ'.baseChange ℝ y := hinj (by rw [hc y, hzu])
      rw [this]
      exact PointedCone.mem_map.2 ⟨y, hy, rfl⟩

/-- The lattice map `ℤ^J → ℤ^I`, `e_j ↦ e_{i j}`, of a labelling `i : J → I`, with the properties
used here. -/
private lemma exists_labelMap {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    [DecidableEq I] (i : J → I) (hi : Function.Injective i) :
    ∃ (ι : (J → ℤ) →ₗ[ℤ] (I → ℤ)) (r : (I → ℤ) →ₗ[ℤ] (J → ℤ)),
      (∀ j, ι (Pi.single j 1) = Pi.single (i j) 1) ∧ r.comp ι = LinearMap.id ∧
      ∀ a : I → ℕ, ι.dualMap (∑ l, (a l : ℤ) • (LinearMap.proj l : (I → ℤ) →ₗ[ℤ] ℤ)) =
        ∑ j, (a (i j) : ℤ) • (LinearMap.proj j : (J → ℤ) →ₗ[ℤ] ℤ) := by
  classical
  let ι : (J → ℤ) →ₗ[ℤ] (I → ℤ) :=
    ∑ j, (LinearMap.single ℤ (fun _ : I => ℤ) (i j)).comp (LinearMap.proj j)
  have hι : ∀ n l, ι n l = ∑ j, if i j = l then n j else 0 := by
    intro n l
    simp [ι, Finset.sum_apply, Pi.single_apply, eq_comm]
  refine ⟨ι, LinearMap.funLeft ℤ ℤ i, ?_, ?_, ?_⟩
  · intro j
    ext l
    rw [hι]
    by_cases h : i j = l
    · subst h
      simp [Pi.single_apply, hi.eq_iff]
    · rw [Pi.single_apply, if_neg (fun e => h e.symm)]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x = j
      · subst hx; simp [h]
      · simp [Pi.single_apply, hx]
  · ext n j
    simp [hι, hi.eq_iff]
  · intro a
    ext n
    simp [hι, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp

open Classical in
/-- A smooth projective refinement of the orthant, adapted to a finite set of linear forms, given
by exponent vectors in `ℕ^I`. -/
private lemma exists_finset_nat_isSmooth_sides {I : Type*} [Fintype I] [DecidableEq I]
    (Λ : Finset (Module.Dual ℤ (I → ℤ))) :
    ∃ (A : Finset (I → ℕ)) (hA : A.Nonempty),
      (∀ τ ∈ linearitySubdivision ℝ
        (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ))
        (_root_.PointedCone.hull ℝ (Set.range fun l : I =>
          (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : I → ℤ)))
        (A.image fun a => ∑ l, (a l : ℤ) • (LinearMap.proj l : (I → ℤ) →ₗ[ℤ] ℤ))
        (hA.image _), PointedCone.IsSmooth τ) ∧
      (∀ τ ∈ linearitySubdivision ℝ
        (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ))
        (_root_.PointedCone.hull ℝ (Set.range fun l : I =>
          (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : I → ℤ)))
        (A.image fun a => ∑ l, (a l : ℤ) • (LinearMap.proj l : (I → ℤ) →ₗ[ℤ] ℤ))
        (hA.image _), ∀ l ∈ Λ,
        (∀ u ∈ τ, 0 ≤ pairingBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ))
          ((1 : ℝ) ⊗ₜ[ℤ] l) u) ∨
        (∀ u ∈ τ, pairingBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ))
          ((1 : ℝ) ⊗ₜ[ℤ] l) u ≤ 0)) := by
  classical
  have hrp : PointedCone.IsRationalPolyhedral (_root_.PointedCone.hull ℝ
      (Set.range fun l : I => (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : I → ℤ))) := by
    rw [hull_orthant_eq]
    exact isRationalPolyhedral_orthantCone
  have hs : ((_root_.PointedCone.hull ℝ
      (Set.range fun l : I => (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : I → ℤ)) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (I → ℤ))) : ConvexCone ℝ (ℝ ⊗[ℤ] (I → ℤ))).Salient := by
    rw [hull_orthant_eq]
    exact salient_orthantCone
  obtain ⟨AM, hAM, hsub, hsm, hsides⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_isSmooth
      (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ)) hrp hs
      (fun x : Λ => (x : Module.Dual ℤ (I → ℤ)))
  have hex : ∀ m ∈ AM, ∃ a : I → ℕ,
      (∑ l, (a l : ℤ) • (LinearMap.proj l : (I → ℤ) →ₗ[ℤ] ℤ)) = m := by
    intro m hm
    have hm' := hsub hm
    have hnn : ∀ l, 0 ≤ m (Pi.single l 1) := by
      intro l
      have h1 : (1 : ℝ) ⊗ₜ[ℤ] m ∈ dualConeBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ)).flip
          ((_root_.PointedCone.hull ℝ (Set.range fun l : I =>
            (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : I → ℤ)) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (I → ℤ))) :
            Set (ℝ ⊗[ℤ] (I → ℤ))) := hm'
      rw [dualConeBaseChange, PointedCone.mem_dual] at h1
      have h2 := h1 (x := (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : I → ℤ))
        (Submodule.subset_span ⟨l, rfl⟩)
      simpa using h2
    refine ⟨fun l => (m (Pi.single l 1)).toNat, ?_⟩
    refine LinearMap.pi_ext fun l x => ?_
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.coe_proj,
      Function.eval, smul_eq_mul]
    have hx : (Pi.single l x : I → ℤ) = x • Pi.single l 1 := by
      ext l'; simp [Pi.single_apply]
    rw [hx, map_zsmul, Finset.sum_eq_single l]
    · rw [Int.toNat_of_nonneg (hnn l)]
      simp [mul_comm]
    · intro l' _ hl'
      simp [Pi.single_apply, hl']
    · intro h; exact absurd (Finset.mem_univ l) h
  choose! a ha using hex
  refine ⟨AM.attach.image (fun m => a m.1), ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hAM
    exact ⟨a m, Finset.mem_image.2 ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩⟩
  · have himg : (AM.attach.image (fun m => a m.1)).image
        (fun a => ∑ l, (a l : ℤ) • (LinearMap.proj l : (I → ℤ) →ₗ[ℤ] ℤ)) = AM := by
      ext m
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨m0, hm0, rfl⟩, rfl⟩
        rw [ha m0 hm0]; exact hm0
      · intro hm
        exact ⟨a m, ⟨m, hm, rfl⟩, ha m hm⟩
    have transport : ∀ (S : Finset (Module.Dual ℤ (I → ℤ))) (hS : S.Nonempty), S = AM →
        ∀ τ ∈ linearitySubdivision ℝ
          (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ))
          (_root_.PointedCone.hull ℝ (Set.range fun l : I =>
            (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : I → ℤ))) S hS,
        τ ∈ linearitySubdivision ℝ
          (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ))
          (_root_.PointedCone.hull ℝ (Set.range fun l : I =>
            (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : I → ℤ))) AM hAM := by
      rintro S hS rfl τ hτ
      exact hτ
    refine ⟨fun τ hτ => hsm τ (transport _ _ himg τ hτ),
      fun τ hτ l hl => hsides τ (transport _ _ himg τ hτ) ⟨l, hl⟩⟩

end ConeAux

section ChartAux

private lemma mem_linearitySubdivision_congr {J : Type*} {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (J → ℤ))}
    {S S' : Finset (Module.Dual ℤ (J → ℤ))} (h : S = S') (hS : S.Nonempty) (hS' : S'.Nonempty)
    {τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (J → ℤ))}
    (hτ : τ ∈ linearitySubdivision ℝ
      (LinearMap.id : Module.Dual ℤ (J → ℤ) →ₗ[ℤ] Module.Dual ℤ (J → ℤ)) σ S hS) :
    τ ∈ linearitySubdivision ℝ
      (LinearMap.id : Module.Dual ℤ (J → ℤ) →ₗ[ℤ] Module.Dual ℤ (J → ℤ)) σ S' hS' := by
  subst h
  exact hτ

private lemma apply_labelMap {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    [DecidableEq I] (ι : (J → ℤ) →ₗ[ℤ] (I → ℤ)) (i : J → I)
    (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1) (n : J → ℤ) :
    ι n = ∑ j, n j • (Pi.single (i j) 1 : I → ℤ) := by
  conv_lhs => rw [← Finset.univ_sum_single n]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Pi.single j (n j) : J → ℤ) = n j • Pi.single j 1 := by
    ext; simp [Pi.single_apply]
  rw [h, map_zsmul, hι]

open Classical in
/-- The re-centred toroidal chart at a closed point of the étale neighbourhood satisfies the
hypotheses of `ToroidalChart.exists_toroidalChart_normalizedBlowUp_isVertical`. -/
private theorem exists_recentered_chart_good
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hB : IsSNCPair sB DB) (hX : IsNormalVariety k (f ≫ sB))
    {x : X} (c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x)
    (hray : letI := c.addCommGroup
      ∀ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N),
        PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
        ∀ v : c.N, TensorProduct.mk ℤ ℝ c.N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] c.N)) =
            Set.range (fun m : ℕ => m • v) →
          ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} → c.φ v ≠ 0)
    (A : Finset (DB.support → ℕ)) (hA : A.Nonempty)
    (hΛ : letI := c.addCommGroup
      ∀ ιc : (Fin c.n → ℤ) →ₗ[ℤ] (DB.support → ℤ),
        (∀ j, ιc (Pi.single j 1) = Pi.single (⟨(c.i j).1, (c.i j).2.1⟩ : DB.support) 1) →
        ∀ τ0 ∈ linearitySubdivision ℝ
          (LinearMap.id : Module.Dual ℤ (DB.support → ℤ) →ₗ[ℤ] Module.Dual ℤ (DB.support → ℤ))
          (_root_.PointedCone.hull ℝ (Set.range fun l : DB.support =>
            (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : DB.support → ℤ)))
          (A.image fun a => ∑ l, (a l : ℤ) • (LinearMap.proj l : (DB.support → ℤ) →ₗ[ℤ] ℤ))
          (hA.image _),
        ∀ F F'' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N),
          PointedCone.IsExposedFaceOf
            (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) F c.σ →
          PointedCone.IsExposedFaceOf
            (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) F'' F →
          PointedCone.IsExposedFaceOf
            (LinearMap.id : Module.Dual ℤ (DB.support → ℤ) →ₗ[ℤ] Module.Dual ℤ (DB.support → ℤ))
            (τ0 ⊓ F''.map ((ιc.comp c.φ).baseChange ℝ)) τ0)
    (w : c.W) (hw : w ∈ closedPoints c.W) :
    ∃ c' : ToroidalChart sB DB f (preimageDivisor f DB.supp)
        ((c.p ≫ pullback.fst f c.q).base w),
      (letI := c'.addCommGroup
      ∀ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c'.N),
        PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c'.N →ₗ[ℤ] Module.Dual ℤ c'.N) ρ c'.σ →
        ∀ v : c'.N, TensorProduct.mk ℤ ℝ c'.N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] c'.N)) =
            Set.range (fun m : ℕ => m • v) →
          ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} → c'.φ v ≠ 0) ∧
      (letI := c'.addCommGroup
      ∀ F : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c'.N),
        PointedCone.IsExposedFaceOf (LinearMap.id : Module.Dual ℤ c'.N →ₗ[ℤ] Module.Dual ℤ c'.N)
          F c'.σ →
        ∀ τ ∈ linearitySubdivision ℝ
          (LinearMap.id : Module.Dual ℤ (Fin c'.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c'.n → ℤ))
          (_root_.PointedCone.hull ℝ (Set.range fun j : Fin c'.n =>
            (1 : ℝ) ⊗ₜ[ℤ] (Pi.single j 1 : Fin c'.n → ℤ)))
          (A.image fun a => ∑ j : Fin c'.n, (a ⟨(c'.i j).1, (c'.i j).2.1⟩ : ℤ) •
            (LinearMap.proj j : (Fin c'.n → ℤ) →ₗ[ℤ] ℤ))
          (hA.image _),
          PointedCone.IsExposedFaceOf
            (LinearMap.id : Module.Dual ℤ (Fin c'.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c'.n → ℤ))
            (τ ⊓ F.map (c'.φ.baseChange ℝ)) τ) := by
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  obtain ⟨F, J, hFface, -, c', hc'⟩ := ToroidalChart.exists_recenter hB hX c w hw
  letI := c'.addCommGroup
  letI := c'.free
  letI := c'.finite
  obtain ⟨ι, κ, hιinj, hιrange, hιF, hφ, hi⟩ := hc'
  have hιinj' : Function.Injective (ι.baseChange ℝ) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap ι hιinj
  have hsat := mem_range_of_tmul_mem_range ι c.φ J hιrange
  refine ⟨c', ?_, ?_⟩
  · intro ρ hρ v hv1 hv2 hφv
    obtain ⟨hR, hv1', hv2'⟩ := ray_map_of_injective ι hιinj' hsat c.isRationalPolyhedral hFface
      hιF hρ v hv1 hv2
    refine hray _ hR (ι v) hv1' hv2' ?_
    ext j
    by_cases hj : j ∈ J
    · obtain ⟨l, hl⟩ : ∃ l, (κ l : Fin c.n) = j := ⟨κ.symm ⟨j, hj⟩, by simp⟩
      rw [← hl, ← hφ]
      exact congrFun hφv l
    · have : ι v ∈ Set.range ι := ⟨v, rfl⟩
      rw [hιrange] at this
      exact this j hj
  · intro F' hF' τ hτ
    set i' : Fin c'.n → DB.support := fun j => ⟨(c'.i j).1, (c'.i j).2.1⟩ with hi'def
    set i0 : Fin c.n → DB.support := fun j => ⟨(c.i j).1, (c.i j).2.1⟩ with hi0def
    have hi'inj : Function.Injective i' := fun a b h =>
      c'.isSNCChart.injective (Subtype.ext
        (show (c'.i a).1 = (c'.i b).1 from congrArg (fun z : DB.support => z.1) h))
    have hi0inj : Function.Injective i0 := fun a b h =>
      c.isSNCChart.injective (Subtype.ext
        (show (c.i a).1 = (c.i b).1 from congrArg (fun z : DB.support => z.1) h))
    obtain ⟨ιJ, ri, hιJ, hri, hdual⟩ := exists_labelMap i' hi'inj
    obtain ⟨ιc, -, hιc, -, -⟩ := exists_labelMap i0 hi0inj
    have hSeq : (A.image fun a => ∑ j : Fin c'.n, (a (i' j) : ℤ) •
        (LinearMap.proj j : (Fin c'.n → ℤ) →ₗ[ℤ] ℤ)) =
        (A.image fun a => ∑ l, (a l : ℤ) •
          (LinearMap.proj l : (DB.support → ℤ) →ₗ[ℤ] ℤ)).image ιJ.dualMap := by
      rw [Finset.image_image]
      refine Finset.image_congr fun a _ => ?_
      exact (hdual a).symm
    have hτ' := mem_linearitySubdivision_congr hSeq (hA.image _) ((hA.image _).image _) hτ
    rw [hull_orthant_eq] at hτ'
    have hτ'' : τ ∈ linearitySubdivision ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c'.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c'.n → ℤ))
        (dualConeBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ (Fin c'.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c'.n → ℤ))
          (Set.range fun j : Fin c'.n => (1 : ℝ) ⊗ₜ[ℤ]
            (LinearMap.proj j : (Fin c'.n → ℤ) →ₗ[ℤ] ℤ)))
        ((A.image fun a => ∑ l, (a l : ℤ) •
          (LinearMap.proj l : (DB.support → ℤ) →ₗ[ℤ] ℤ)).image ιJ.dualMap)
        ((hA.image _).image _) := hτ'
    obtain ⟨τ0, hτ0, -, hGeq⟩ :=
      @exists_eq_preimage_of_mem_linearitySubdivision_orthant_image_dualMap ℝ (Fin c'.n)
        DB.support _ _ _ _ _ _ _ _ i' hi'inj ιJ hιJ _ (hA.image _) τ hτ''
    rw [← hull_orthant_eq] at hτ0
    have hσF : c'.σ.map (ι.baseChange ℝ) = F := by
      apply SetLike.coe_injective
      rw [← hιF]
      exact Submodule.map_coe _ _
    have hF'' : PointedCone.IsExposedFaceOf
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (F'.map (ι.baseChange ℝ)) F := by
      have := isExposedFaceOf_map_of_injective ι hιinj' hF'
      rwa [hσF] at this
    have hE := hΛ ιc hιc τ0 hτ0 F _ hFface hF''
    refine isExposedFaceOf_preimage_of_comm ιJ ri hri c'.φ (ιc.comp c.φ) ι ?_ F' τ0 τ hGeq hE
    ext m : 1
    simp only [LinearMap.comp_apply]
    rw [apply_labelMap ιJ i' hιJ, apply_labelMap ιc i0 hιc]
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin c.n)), j ∉ J →
        c.φ (ι m) j • (Pi.single (i0 j) 1 : DB.support → ℤ) = 0 := by
      intro j _ hj
      have : ι m ∈ Set.range ι := ⟨m, rfl⟩
      rw [hιrange] at this
      rw [this j hj, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ J) hzero, ← Finset.sum_coe_sort J,
      ← Equiv.sum_comp κ]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hφ]
    congr 2
    exact Subtype.ext (hi l)

open Classical in
/-- The finite set of linear forms attached to a toroidal chart. -/
private lemma exists_finset_forms_chart
    {k : Type u} [Field k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    {x : X} (c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x) :
    ∃ Λ : Finset (Module.Dual ℤ (DB.support → ℤ)), letI := c.addCommGroup
      ∀ ιc : (Fin c.n → ℤ) →ₗ[ℤ] (DB.support → ℤ),
        (∀ j, ιc (Pi.single j 1) = Pi.single (⟨(c.i j).1, (c.i j).2.1⟩ : DB.support) 1) →
        ∀ τ0 : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (DB.support → ℤ)),
          (∀ l ∈ Λ, (∀ u ∈ τ0, 0 ≤ pairingBaseChange ℝ
            (LinearMap.id : Module.Dual ℤ (DB.support → ℤ) →ₗ[ℤ] Module.Dual ℤ (DB.support → ℤ))
            ((1 : ℝ) ⊗ₜ[ℤ] l) u) ∨
            (∀ u ∈ τ0, pairingBaseChange ℝ
            (LinearMap.id : Module.Dual ℤ (DB.support → ℤ) →ₗ[ℤ] Module.Dual ℤ (DB.support → ℤ))
            ((1 : ℝ) ⊗ₜ[ℤ] l) u ≤ 0)) →
          ∀ F F'' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N),
            PointedCone.IsExposedFaceOf
              (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) F c.σ →
            PointedCone.IsExposedFaceOf
              (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) F'' F →
            PointedCone.IsExposedFaceOf
              (LinearMap.id : Module.Dual ℤ (DB.support → ℤ) →ₗ[ℤ]
                Module.Dual ℤ (DB.support → ℤ))
              (τ0 ⊓ F''.map ((ιc.comp c.φ).baseChange ℝ)) τ0 := by
  classical
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  have hi0inj : Function.Injective
      (fun j : Fin c.n => (⟨(c.i j).1, (c.i j).2.1⟩ : DB.support)) := fun a b h =>
    c.isSNCChart.injective (Subtype.ext
      (show (c.i a).1 = (c.i b).1 from congrArg (fun z : DB.support => z.1) h))
  obtain ⟨ι0, -, hι0, -, -⟩ := exists_labelMap
    (fun j : Fin c.n => (⟨(c.i j).1, (c.i j).2.1⟩ : DB.support)) hi0inj
  obtain ⟨Λ, hΛ⟩ := exists_finset_isExposedFaceOf_inf_map (ι0.comp c.φ)
    c.isRationalPolyhedral c.salient
  refine ⟨Λ, fun ιc hιc τ0 hτ0 F F'' hF hF'' => ?_⟩
  have : ιc = ι0 := by
    refine LinearMap.pi_ext fun j y => ?_
    have h : (Pi.single j y : Fin c.n → ℤ) = y • Pi.single j 1 := by
      ext; simp [Pi.single_apply]
    rw [h, map_zsmul, map_zsmul, hιc, hι0]
  subst this
  exact hΛ F F'' hF hF'' τ0 hτ0

private lemma isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens}
    (h : V ≤ U) [IsIso (f ∣_ U)] : IsIso (f ∣_ V) := by
  have hle : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun x hx => h hx
  have h1 := (isPullback_morphismRestrict f U).flip
  have h2 := (isPullback_morphismRestrict f V).flip
  have h3 : IsPullback (X.homOfLE hle) (f ∣_ V) (f ∣_ U) (Y.homOfLE h) := by
    refine IsPullback.of_right (h₁₂ := (f ⁻¹ᵁ U).ι) (h₂₂ := U.ι) ?_ ?_ h1
    · rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]; exact h2
    · rw [← cancel_mono U.ι]
      simp [morphismRestrict_ι]
  exact h3.isIso_snd_of_isIso

private lemma exists_mem_support_of_mem_support_monomialIdealSheaf {B : Scheme.{u}} {ι : Type*}
    [Fintype ι] (C : ι → Mori.PrimeDivisor B) (A : Finset (ι → ℕ)) (hA : A.Nonempty) {x : B}
    (hx : x ∈ (monomialIdealSheaf C A).support) : ∃ i, x ∈ (C i).idealSheaf.support := by
  obtain ⟨a, ha⟩ := hA
  have hle : (∏ i, (C i).idealSheaf ^ a i) ≤ monomialIdealSheaf C A :=
    Finset.single_le_sum (f := fun a => ∏ i, (C i).idealSheaf ^ a i) (fun _ _ => bot_le) ha
  have hsup : (monomialIdealSheaf C A).support ≤ (∏ i, (C i).idealSheaf ^ a i).support :=
    Scheme.IdealSheafData.support_antitone hle
  have hx' : x ∈ (∏ i, (C i).idealSheaf ^ a i).support := hsup hx
  obtain ⟨i, -, hi⟩ := BaseSNCAux.exists_mem_support_of_mem_support_prod _ _ hx'
  exact ⟨i, BaseSNCAux.mem_support_pow _ _ hi⟩

private lemma support_monomialIdealSheaf_le {B : Scheme.{u}} (DB : Divisor B)
    (A : Finset (DB.support → ℕ)) (hA : A.Nonempty) :
    (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).support ≤
      DB.supp := by
  refine SetLike.coe_subset_coe.1 ?_
  intro x hx
  obtain ⟨i, hi⟩ := exists_mem_support_of_mem_support_monomialIdealSheaf _ A hA hx
  exact Mori.DivisorWithCoeffs.mem_supp_iff.2 ⟨i.1, Finsupp.mem_support_iff.1 i.2, hi⟩

private lemma isOpen_range_of_etale {X Y : Scheme.{u}} (g : X ⟶ Y) [Etale g] :
    IsOpen (Set.range g.base) := by
  haveI : Flat g := inferInstance
  haveI : LocallyOfFinitePresentation g := inferInstance
  haveI : UniversallyOpen g := UniversallyOpen.of_flat g
  exact (Scheme.Hom.isOpenMap g).isOpen_range

/-- Finitely many of the étale neighbourhoods of closed points cover the closed points. -/
private theorem exists_finset_closedPoints_cover
    {k : Type u} [Field k] [IsAlgClosed k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    [LocallyOfFiniteType (f ≫ sB)] [CompactSpace X]
    (c : ∀ x ∈ closedPoints X, ToroidalChart sB DB f (preimageDivisor f DB.supp) x) :
    ∃ t : Finset {x // x ∈ closedPoints X}, ∀ x ∈ closedPoints X,
      ∃ y ∈ t, ∃ w ∈ closedPoints (c y.1 y.2).W,
        ((c y.1 y.2).p ≫ pullback.fst f (c y.1 y.2).q).base w = x := by
  classical
  let U : {x // x ∈ closedPoints X} → Set X := fun y =>
    Set.range ((c y.1 y.2).p ≫ pullback.fst f (c y.1 y.2).q).base
  have hUopen : ∀ y, IsOpen (U y) := by
    intro y
    haveI := (c y.1 y.2).etale_p
    haveI := (c y.1 y.2).isSNCChart.etale
    haveI : Etale (pullback.fst f (c y.1 y.2).q) := inferInstance
    haveI : Etale ((c y.1 y.2).p ≫ pullback.fst f (c y.1 y.2).q) := inferInstance
    exact isOpen_range_of_etale _
  have hcov : ∀ x : X, x ∈ ⋃ y, U y := by
    by_contra hne
    push Not at hne
    obtain ⟨x0, hx0⟩ := hne
    have hZc : IsClosed (⋃ y, U y)ᶜ := (isOpen_iUnion hUopen).isClosed_compl
    obtain ⟨z, hz, hzc⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (f ≫ sB) _ hZc
      ⟨x0, hx0⟩
    exact hz (Set.mem_iUnion.2 ⟨⟨z, mem_closedPoints_iff.2 hzc⟩, (c z _).w, (c z _).fst_apply⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen fun x _ => hcov x
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  refine ⟨y, hyt, ?_⟩
  haveI := (c y.1 y.2).isVariety.toLocallyOfFiniteType
  have hZc : IsClosed (((c y.1 y.2).p ≫ pullback.fst f (c y.1 y.2).q).base ⁻¹' {x}) :=
    (mem_closedPoints_iff.1 hx).preimage (Scheme.Hom.continuous _)
  obtain ⟨w, hw, hwc⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1
    ((c y.1 y.2).p ≫ pullback.snd f (c y.1 y.2).q ≫ (c y.1 y.2).q ≫ sB) _ hZc
    (by obtain ⟨w, hw⟩ := hxy; exact ⟨w, hw⟩)
  exact ⟨w, mem_closedPoints_iff.2 hwc, hw⟩

/-- The generic point of an integral scheme lies on no prime divisor. -/
private theorem genericPoint_notMem_support_primeDivisor_aux {X : Scheme.{u}} [IsIntegral X]
    (E : AlgebraicGeometry.PrimeDivisor X) : genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- The support of a divisor on an integral scheme is not the whole scheme. -/
private theorem supp_ne_top_aux {X : Scheme.{u}} [IsIntegral X] (D : Divisor X) :
    D.supp ≠ ⊤ := by
  intro h
  have hmem : genericPoint X ∈ (D.supp : Set X) := by rw [h]; trivial
  obtain ⟨E, -, hE⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp hmem
  exact genericPoint_notMem_support_primeDivisor_aux E hE

private theorem finite_irreducibleComponents_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  haveI : TopologicalSpace.NoetherianSpace U := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

private theorem finite_irreducibleComponents_of_isLocallyNoetherian {X : Scheme.{u}}
    [IsLocallyNoetherian X] :
    ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite :=
  fun U hU => finite_irreducibleComponents_aux U hU

private theorem finite_irreducibleComponents_blowUp_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) :
    ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite := by
  haveI : IsLocallyNoetherian (blowUp I) :=
    LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  exact finite_irreducibleComponents_of_isLocallyNoetherian

end ChartAux

section SchemeAux

/-- The scheme-theoretic part of the statement, for an arbitrary nonzero centre `I ⊆ D_B`. -/
private theorem generic_part
    {k : Type u} [Field k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
    (f : X ⟶ B)
    [AlgebraicGeometry.IsVariety k (f ≫ sB)] [IsNormal X] [AlgebraicGeometry.IsVariety k sB]
    [IsNormal B] [IsDominant f]
    (I : B.IdealSheafData) (hI0 : I ≠ ⊥) (hIs : I.support ≤ DB.supp) (hDne : DB.supp ≠ ⊤)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    (hJ : ∀ U : (blowUp (I.comap f)).Opens, IsCompact (U : Set (blowUp (I.comap f))) →
      (irreducibleComponents U).Finite)
    (fA : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hJ ⟶
      Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)
    (hfA : normalizedBlowUp _ hJ ≫ f = fA ≫ normalizedBlowUp _ hI) :
    IsGrothendieckProjective (normalizedBlowUp _ hI) ∧
      IsGrothendieckProjective (normalizedBlowUp _ hJ) ∧
      IsBirationalMorphism (normalizedBlowUp _ hI) ∧
      IsBirationalMorphism (normalizedBlowUp _ hJ) ∧
      IsIso (normalizedBlowUp _ hI ∣_ DB.supp.compl) ∧
      IsIso (normalizedBlowUp _ hJ ∣_ (f ⁻¹ᵁ DB.supp.compl)) ∧
      ∃ (hY : ∀ U : (mainComponent f (normalizedBlowUp _ hI) DB.supp).subscheme.Opens,
          IsCompact (U : Set (mainComponent f (normalizedBlowUp _ hI) DB.supp).subscheme) →
          (irreducibleComponents U).Finite)
        (e : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hJ ≅
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme
            (mainComponent f (normalizedBlowUp _ hI) DB.supp).subscheme hY),
        e.hom ≫ Stacks.AlgebraicGeometry.Normalization.normalization
            (mainComponent f (normalizedBlowUp _ hI) DB.supp).subscheme hY ≫
          (mainComponent f (normalizedBlowUp _ hI) DB.supp).subschemeι =
        pullback.lift (normalizedBlowUp _ hJ) fA hfA := by
  haveI : LocallyOfFiniteType (f ≫ sB) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sB := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral (f := f ≫ sB)
  haveI : IsIntegral B := AlgebraicGeometry.IsVariety.toIsIntegral (f := sB)
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  have hJ0 : I.comap f ≠ ⊥ := Scheme.IdealSheafData.comap_ne_bot f I hI0
  obtain ⟨hvI, hnI⟩ := isVariety_normalizedBlowUp_and_isNormal sB I hI0 hI
  obtain ⟨hvJ, hnJ⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) (I.comap f) hJ0 hJ
  have hisoI : IsIso (normalizedBlowUp I hI ∣_ I.support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support I hI
  have hisoJ : IsIso (normalizedBlowUp (I.comap f) hJ ∣_ (I.comap f).support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support (I.comap f) hJ
  refine ⟨isGrothendieckProjective_normalizedBlowUp_of_isVariety sB I hI0 hI,
    isGrothendieckProjective_normalizedBlowUp_of_isVariety (f ≫ sB) (I.comap f) hJ0 hJ,
    isBirationalMorphism_normalizedBlowUp_of_isVariety sB I hI0 hI,
    isBirationalMorphism_normalizedBlowUp_of_isVariety (f ≫ sB) (I.comap f) hJ0 hJ, ?_, ?_, ?_⟩
  · exact isIso_morphismRestrict_of_le _ (U := I.support.compl) (V := DB.supp.compl)
      (fun x hx hxI => hx (hIs hxI))
  · refine isIso_morphismRestrict_of_le _ (U := (I.comap f).support.compl)
      (V := f ⁻¹ᵁ DB.supp.compl) ?_
    intro x hx hxI
    rw [Scheme.IdealSheafData.support_comap] at hxI
    exact hx (hIs hxI)
  · haveI : IrreducibleSpace X := inferInstance
    haveI := hisoI
    have hmc : mainComponent f (normalizedBlowUp I hI) I.support =
        mainComponent f (normalizedBlowUp I hI) DB.supp :=
      mainComponent_eq_of_le f (normalizedBlowUp I hI) hIs hDne
    haveI := hvI
    haveI : LocallyOfFiniteType (normalizedBlowUp I hI ≫ sB) :=
      AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
    haveI : IsLocallyNoetherian (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp I) hI) := LocallyOfFiniteType.isLocallyNoetherian (normalizedBlowUp I hI ≫ sB)
    haveI : LocallyOfFiniteType f := LocallyOfFiniteType.of_comp (f := f) (g := sB) inferInstance
    haveI : LocallyOfFiniteType (pullback.snd f (normalizedBlowUp I hI)) := inferInstance
    haveI : IsLocallyNoetherian (pullback f (normalizedBlowUp I hI)) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (normalizedBlowUp I hI))
    haveI : IsLocallyNoetherian (mainComponent f (normalizedBlowUp I hI) I.support).subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian
        (mainComponent f (normalizedBlowUp I hI) I.support).subschemeι
    have hY := finite_irreducibleComponents_of_isLocallyNoetherian
      (X := (mainComponent f (normalizedBlowUp I hI) I.support).subscheme)
    obtain ⟨e, he⟩ := exists_iso_normalization_mainComponent_normalizedBlowUp (f ≫ sB) sB f I hI0
      hI hJ fA hfA hY
    have key : ∀ M : (pullback f (normalizedBlowUp I hI)).IdealSheafData,
        M = mainComponent f (normalizedBlowUp I hI) I.support →
        ∃ (hY : ∀ U : M.subscheme.Opens, IsCompact (U : Set M.subscheme) →
            (irreducibleComponents U).Finite)
          (e : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hJ ≅
            Stacks.AlgebraicGeometry.Normalization.normalizationScheme M.subscheme hY),
          e.hom ≫ Stacks.AlgebraicGeometry.Normalization.normalization M.subscheme hY ≫
            M.subschemeι = pullback.lift (normalizedBlowUp _ hJ) fA hfA := by
      rintro M rfl
      exact ⟨hY, e, he⟩
    exact key _ hmc.symm

end SchemeAux

/-- **Making a toroidal morphism equidimensional** (Abramovich–Karu, Proposition 4.4). Let
`f : X ⟶ B` be a projective surjective morphism from a normal variety to an snc pair `(B, D_B)`,
such that every closed point of `X` has a toroidal chart of `f` with respect to
`(f⁻¹(D_B)_red, D_B)` in which `φ(v_ρ) ≠ 0` for the primitive generator `v_ρ` of every ray `ρ`.
Then there are a finite nonempty `A ⊆ ℕ^{D_B.support}` and a morphism `f_A : X_A ⟶ B_A` with
`π_B ∘ f_A = f ∘ π_X`, where `π_B`, `π_X` are the normalized blow-ups of `𝓘_A` and of
`f⁻¹𝓘_A · 𝒪_X`, such that `(B_A, π_B⁻¹(D_B)_red)` is an snc pair, `f_A` is vertical toroidal,
`π_B`, `π_X` are projective birational morphisms which are isomorphisms over `B ∖ D_B` and
`f⁻¹(B ∖ D_B)`, and `(π_X, f_A)` is an isomorphism of `X_A` onto the normalization of the main
component of `X ×_B B_A` with respect to `D_B`, followed by the normalization map and the
inclusion of the main component. -/
@[mmp "prop_tsr_equidimensional_modification"]
public theorem exists_isVerticalToroidal_normalizedBlowUp_monomialIdealSheaf
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (f : X ⟶ B)
    (hB : IsSNCPair sB DB) (hX : IsNormalVariety k (f ≫ sB))
    (hf : IsGrothendieckProjective f) [Surjective f]
    (hchart : ∀ x ∈ closedPoints X,
      ∃ c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x,
        letI := c.addCommGroup
        ∀ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N),
          PointedCone.IsRayOf
            (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
          ∀ v : c.N,
            TensorProduct.mk ℤ ℝ c.N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] c.N)) =
                Set.range (fun m : ℕ => m • v) →
            ρ = PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
            c.φ v ≠ 0) :
    ∃ A : Finset (DB.support → ℕ), A.Nonempty ∧
      ∃ (hI : ∀ U : (blowUp
            (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A)).Opens,
          IsCompact (U : Set (blowUp
            (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A))) →
          (irreducibleComponents U).Finite)
        (hJ : ∀ U : (blowUp ((monomialIdealSheaf
            (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)).Opens,
          IsCompact (U : Set (blowUp ((monomialIdealSheaf
            (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f))) →
          (irreducibleComponents U).Finite)
        (fA : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hJ ⟶
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)
        (hfA : normalizedBlowUp _ hJ ≫ f = fA ≫ normalizedBlowUp _ hI),
        IsSNCPair (normalizedBlowUp _ hI ≫ sB)
            (preimageDivisor (normalizedBlowUp _ hI) DB.supp) ∧
          IsVerticalToroidal (normalizedBlowUp _ hI ≫ sB)
            (preimageDivisor (normalizedBlowUp _ hI) DB.supp) fA ∧
          IsGrothendieckProjective (normalizedBlowUp _ hI) ∧
          IsGrothendieckProjective (normalizedBlowUp _ hJ) ∧
          IsBirationalMorphism (normalizedBlowUp _ hI) ∧
          IsBirationalMorphism (normalizedBlowUp _ hJ) ∧
          IsIso (normalizedBlowUp _ hI ∣_ DB.supp.compl) ∧
          IsIso (normalizedBlowUp _ hJ ∣_ (f ⁻¹ᵁ DB.supp.compl)) ∧
          ∃ (hY : ∀ U : (mainComponent f (normalizedBlowUp _ hI) DB.supp).subscheme.Opens,
              IsCompact (U : Set (mainComponent f (normalizedBlowUp _ hI) DB.supp).subscheme) →
              (irreducibleComponents U).Finite)
            (e : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hJ ≅
              Stacks.AlgebraicGeometry.Normalization.normalizationScheme
                (mainComponent f (normalizedBlowUp _ hI) DB.supp).subscheme hY),
            e.hom ≫ Stacks.AlgebraicGeometry.Normalization.normalization
                (mainComponent f (normalizedBlowUp _ hI) DB.supp).subscheme hY ≫
              (mainComponent f (normalizedBlowUp _ hI) DB.supp).subschemeι =
            pullback.lift (normalizedBlowUp _ hJ) fA hfA := by
  classical
  have hXall := hX
  obtain ⟨hXvar, hXnorm⟩ := hX
  have hBvar : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  haveI := hBvar
  haveI := hXvar
  haveI := hXnorm
  haveI : LocallyOfFiniteType (f ≫ sB) := hXvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sB := hBvar.toLocallyOfFiniteType
  haveI : IsIntegral B := hBvar.toIsIntegral
  haveI : IsIntegral X := hXvar.toIsIntegral
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  have hsmB : Smooth sB := (isSmoothScheme_iff sB).mp hB.isSmoothScheme
  haveI := hsmB
  haveI : IsNormal B := isNormal_of_smooth_over_field sB
  haveI : IsDominant f := inferInstance
  haveI : QuasiCompact (f ≫ sB) := inferInstance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  choose c hc using hchart
  obtain ⟨t, ht⟩ := exists_finset_closedPoints_cover c
  choose Λc hΛc using fun y : {x // x ∈ closedPoints X} => exists_finset_forms_chart (c y.1 y.2)
  obtain ⟨A, hA, hsmooth, hsides⟩ := exists_finset_nat_isSmooth_sides (t.biUnion Λc)
  refine ⟨A, hA, ?_⟩
  have hI0 : monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A ≠ ⊥ :=
    BaseSNCAux.monomialIdealSheaf_ne_bot _ A hA
  have hIs := support_monomialIdealSheaf_le DB A hA
  have hDne : DB.supp ≠ ⊤ := supp_ne_top_aux DB
  have hI := finite_irreducibleComponents_blowUp_aux
    (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A)
  have hJ := finite_irreducibleComponents_blowUp_aux
    ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)
  obtain ⟨fA, hfA⟩ := (existsUnique_lift_normalizedBlowUp_comap (f ≫ sB) sB f _ hI0 hI hJ).exists
  refine ⟨hI, hJ, fA, hfA.symm, ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := generic_part (k := k) (sB := sB) (DB := DB) f _ hI0 hIs hDne hI hJ fA hfA.symm
  refine ⟨hB.isSNCPair_normalizedBlowUp_preimageDivisor A hA hsmooth hI, ?_, p1, p2, p3, p4, p5,
    p6, p7⟩
  intro xA hxA
  have hJ0 : (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f
      ≠ ⊥ := Scheme.IdealSheafData.comap_ne_bot f _ hI0
  obtain ⟨hvJ, -⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) _ hJ0 hJ
  haveI := hvJ
  haveI : LocallyOfFiniteType (normalizedBlowUp
      ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f) hJ ≫
        f ≫ sB) := hvJ.toLocallyOfFiniteType
  have hxcl : (normalizedBlowUp
      ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f) hJ).base
        xA ∈ closedPoints X := by
    rw [mem_closedPoints_iff]
    exact (closedPoints_of_locallyOfFiniteType_field k).2.2 _ (f ≫ sB) _ rfl xA
      (mem_closedPoints_iff.1 hxA)
  obtain ⟨y, hyt, w, hw, hwx⟩ := ht _ hxcl
  obtain ⟨c', hray', hface'⟩ := exists_recentered_chart_good hB hXall (c y.1 y.2) (hc y.1 y.2) A
    hA (fun ιc hιc τ0 hτ0 F F'' hF hF'' => hΛc y ιc hιc τ0
      (fun l hl => hsides τ0 hτ0 l (Finset.mem_biUnion.2 ⟨y, hyt, hl⟩)) F F'' hF hF'') w hw
  exact ToroidalChart.exists_toroidalChart_normalizedBlowUp_isVertical hB hXvar A hA hsmooth hI hJ
    fA hfA (by rw [hwx]; exact hxcl) c' hray' hface' xA hxA hwx.symm

end MMP
