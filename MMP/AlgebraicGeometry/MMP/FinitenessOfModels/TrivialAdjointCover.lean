module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.CoveringProperty
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.TrivialAdjointCoverProperty
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.KltPolytopeDatum
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.Analysis.Convex.Polyhedron.Rays
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogTerminalModelExistence
public import MMP.AlgebraicGeometry.Positivity.Big.PseffLinearEquivalence
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelNumericalEquivalence
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver

/-!
# Polytopes through a trivial adjoint divisor are covered by log terminal models

Assume `BCHM.ExistenceOfLogTerminalModels n` and `BCHM.Nonvanishing n` (the existence of log
terminal models and nonvanishing in dimension `n`), and the covering property
`BCHM.CoveringProperty ℂ n d'` for every `d' < d`. Then `BCHM.TrivialAdjointCoverProperty n d`
holds: if `(π, A, V, 𝒞)` is a klt polytope datum of dimension `n` with `dim 𝒞 ≤ d` and
`K_X + Δ₀ ∼_{ℝ,U} 0` for some `Δ₀ ∈ 𝒞`, then finitely many birational maps over `U` cover `𝒞` by
log terminal models over `U`.

The proof decomposes `𝒞` as the union of the segments joining `Δ₀` to finitely many rational
polytopes `𝒞_k ⊆ 𝒞` of smaller dimension; the covering property in dimension `dim 𝒞 - 1` covers
each `𝒞_k`, a log terminal model of `K_X + Δ₀` is added when it exists, and since
`K_X + (1 - λ) Δ₀ + λ Δ ∼_{ℝ,U} λ (K_X + Δ)` a log terminal model of `K_X + Δ` is one of
`K_X + (1 - λ) Δ₀ + λ Δ`.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.trivialAdjointCoverProperty_of_forall_lt`: under
  `ExistenceOfLogTerminalModels n` and `Nonvanishing n`, `CoveringProperty ℂ n d'` for all
  `d' < d` implies `TrivialAdjointCoverProperty n d`.

## Implementation notes

As in `BCHM.ExistenceOfLogTerminalModels.coveringProperty_of_forall_lt`, the covering property is
`BCHM.CoveringProperty ℂ`, over `ℂ` in `Scheme.{0}`, the setting of
`BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing`.

The families given by `CoveringProperty ℂ n d'` do not record that the structure morphism of
`Y i` is `π_{Y i} ≫ s_U`. This holds for a member which is a log terminal model of some boundary,
since a log terminal model is a rational map over `U` with a common resolution over `ℂ`; the
members which are not log terminal models of any boundary of the polytope are discarded.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Coordinates

private lemma mapDomain_apply_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (x : α →₀ ℝ) (a : α) : Finsupp.mapDomain f x (f a) = x a :=
  Finsupp.mapDomain_apply' Set.univ x (by simp) hf.injOn (Set.mem_univ a)

/-- The coordinates of an `ℝ`-divisor along prime divisors `E 0, …, E (r - 1)`. -/
private noncomputable def coordMap {X : Scheme.{0}} {r : ℕ} (E : Fin r → Mori.PrimeDivisor X) :
    RDivisor X →ₗ[ℝ] (Fin r → ℝ) :=
  LinearMap.pi fun i => Finsupp.lapply (E i)

/-- The `ℝ`-divisor with prescribed coordinates along `E 0, …, E (r - 1)` and no other
component. -/
private noncomputable def embedMap {X : Scheme.{0}} {r : ℕ} (E : Fin r → Mori.PrimeDivisor X) :
    (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
  (Finsupp.lmapDomain ℝ ℝ E) ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin r)).symm.toLinearMap

private lemma coordMap_embedMap {X : Scheme.{0}} {r : ℕ} {E : Fin r → Mori.PrimeDivisor X}
    (hE : Function.Injective E) (v : Fin r → ℝ) : coordMap E (embedMap E v) = v := by
  ext i
  simp [coordMap, embedMap, mapDomain_apply_inj hE]

private lemma embedMap_coordMap {X : Scheme.{0}} {r : ℕ} {E : Fin r → Mori.PrimeDivisor X}
    (hE : Function.Injective E) {D : RDivisor X}
    (hD : ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E) : embedMap E (coordMap E D) = D := by
  ext Γ
  by_cases h : Γ ∈ Set.range E
  · obtain ⟨i, rfl⟩ := h
    simp [coordMap, embedMap, mapDomain_apply_inj hE, DivisorWithCoeffs.coeff_apply]
  · have h1 : D.coeff Γ = 0 := by
      by_contra h'
      exact h (hD Γ h')
    rw [h1]
    simp [DivisorWithCoeffs.coeff_apply, embedMap, Finsupp.mapDomain_notin_range _ _ h]

private lemma vectorSpan_image_linear {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (L : M →ₗ[ℝ] N) (s : Set M) :
    vectorSpan ℝ (L '' s) = (vectorSpan ℝ s).map L := by
  have := AffineMap.map_vectorSpan (k := ℝ) L.toAffineMap (s := s)
  simpa using this.symm

/-- The star decomposition of a rational polytope of divisors around one of its points. -/
private theorem exists_finset_star_divisors {X : Scheme.{0}} {C : Set (RDivisor X)}
    (hC : RDivisor.IsRationalPolytope C) {Δ₀ : RDivisor X} (hΔ₀ : Δ₀ ∈ C) :
    ∃ 𝒮 : Finset (Set (RDivisor X)),
      (∀ S ∈ 𝒮, S ⊆ C ∧ S.Nonempty ∧ RDivisor.IsRationalPolytope S ∧
        affineDim ℝ S < affineDim ℝ C) ∧
      ∀ Θ ∈ C, Θ ≠ Δ₀ → ∃ S ∈ 𝒮, ∃ Δ ∈ S, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        Θ = Δ₀ + t • (Δ - Δ₀) := by
  classical
  obtain ⟨r, E, hE, hsupp, hpoly⟩ := hC
  have hpoly' : MMP.IsRationalPolytope (coordMap E '' C) := hpoly
  have hcoord : ∀ Δ ∈ C, embedMap E (coordMap E Δ) = Δ := fun Δ hΔ =>
    embedMap_coordMap hE (hsupp Δ hΔ)
  obtain ⟨𝒮₀, h1, h2⟩ := MMP.IsRationalPolytope.exists_finset_star hpoly'
    (δ₀ := coordMap E Δ₀) ⟨Δ₀, hΔ₀, rfl⟩
  let S : Set (Fin r → ℝ) → Set (RDivisor X) := fun D => {Δ | Δ ∈ C ∧ coordMap E Δ ∈ D}
  have hCfin : Module.Finite ℝ (vectorSpan ℝ C) := by
    have : vectorSpan ℝ C = (vectorSpan ℝ (coordMap E '' C)).map (embedMap E) := by
      rw [← vectorSpan_image_linear]
      congr 1
      ext Δ
      constructor
      · intro hΔ
        exact ⟨coordMap E Δ, ⟨Δ, hΔ, rfl⟩, hcoord Δ hΔ⟩
      · rintro ⟨_, ⟨Δ, hΔ, rfl⟩, rfl⟩
        rw [hcoord Δ hΔ]; exact hΔ
    rw [this]
    infer_instance
  have hdimC : affineDim ℝ (coordMap E '' C) ≤ affineDim ℝ C := by
    rw [affineDim, affineDim, vectorSpan_image_linear]
    exact Submodule.finrank_map_le _ _
  refine ⟨𝒮₀.image S, ?_, ?_⟩
  · intro T hT
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨hDpoly, hDC, hDne, hDdim⟩ := h1 D hD
    refine ⟨fun Δ hΔ => hΔ.1, ?_, ?_, ?_⟩
    · obtain ⟨d, hd⟩ := hDne
      obtain ⟨Δ, hΔ, rfl⟩ := hDC hd
      exact ⟨Δ, hΔ, hd⟩
    · refine ⟨r, E, hE, fun Δ hΔ => hsupp Δ hΔ.1, ?_⟩
      have : coordMap E '' S D = D := by
        ext d
        constructor
        · rintro ⟨Δ, hΔ, rfl⟩
          exact hΔ.2
        · intro hd
          obtain ⟨Δ, hΔ, rfl⟩ := hDC hd
          exact ⟨Δ, ⟨hΔ, hd⟩, rfl⟩
      show MMP.IsRationalPolytope (coordMap E '' S D)
      rw [this]
      exact hDpoly
    · have hsub : S D ⊆ embedMap E '' D := by
        intro Δ hΔ
        exact ⟨coordMap E Δ, hΔ.2, hcoord Δ hΔ.1⟩
      have : affineDim ℝ (S D) ≤ affineDim ℝ D := by
        haveI : Module.Finite ℝ (vectorSpan ℝ (embedMap E '' D)) := by
          rw [vectorSpan_image_linear]; infer_instance
        calc affineDim ℝ (S D) ≤ affineDim ℝ (embedMap E '' D) :=
              Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
          _ ≤ affineDim ℝ D := by
              rw [affineDim, affineDim, vectorSpan_image_linear]
              exact Submodule.finrank_map_le _ _
      omega
  · intro Θ hΘ hne
    have hne' : coordMap E Θ ≠ coordMap E Δ₀ := by
      intro h
      apply hne
      rw [← hcoord Θ hΘ, ← hcoord Δ₀ hΔ₀, h]
    obtain ⟨D, hD, δ, hδ, t, ht0, ht1, hθ⟩ := h2 (coordMap E Θ) ⟨Θ, hΘ, rfl⟩ hne'
    obtain ⟨hDpoly, hDC, hDne, hDdim⟩ := h1 D hD
    obtain ⟨Δ, hΔ, rfl⟩ := hDC hδ
    refine ⟨S D, Finset.mem_image.2 ⟨D, hD, rfl⟩, Δ, ⟨hΔ, hδ⟩, t, ht0, ht1, ?_⟩
    have h3 : coordMap E Θ = coordMap E Δ₀ + t • (coordMap E Δ - coordMap E Δ₀) := by
      rw [← hθ]; abel
    rw [← hcoord Θ hΘ, h3, map_add, map_smul, map_sub, hcoord Δ₀ hΔ₀, hcoord Δ hΔ]

end Coordinates

section Aux

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A log terminal model over a separated base is a map over `ℂ`: its structure morphism is
`π_Y ≫ s_U`. -/
private theorem comp_eq_of_isLogTerminalModel {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated] {π : X ⟶ U} {πY : Y ⟶ U}
    (hπ : π ≫ sU = sX) {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ) : πY ≫ sU = sY := by
  have hYv : Mori.IsVariety ℂ sY := h.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  have hbc := h.isNegative.isBirationalContractionOver
  obtain ⟨W, p, q, hres, hWl, hWn, -⟩ := h.isNegative.exists_commonResolution
  haveI := hWl
  haveI := hWn
  have hWv := hres.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hbase : p ≫ π = q ≫ πY := hres.comp_eq_comp_of_isOver hbc.isOver
  refine ext_of_isDominant q ?_
  rw [← Category.assoc, ← hbase, Category.assoc, hπ, hres.comp_eq_comp]

private theorem rLE_of_sub_eq_smul {π : X ⟶ U} {D E E' : RDivisor X}
    (h0 : D.RLinearlyEquivalentOver π 0) (c : ℝ) (h : E - E' = c • D) :
    E.RLinearlyEquivalentOver π E' := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h0
  refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, hL, ?_⟩
  rw [h]
  rw [sub_zero] at he
  rw [he, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]

/-- The covering property with the families over `ℂ`: a finite family of birational maps
`φ i : X ⤏ Y i` over `U`, with `π_{Y i} ≫ s_U = s_{Y i}`, covering `S` by log terminal models. -/
private def OverCover (sX : X ⟶ Spec (.of ℂ)) (sU : U ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX]
    (π : X ⟶ U) (n : ℕ) (K : Divisor X) (S : Set (RDivisor X)) : Prop :=
  ∃ (ι : Type) (Y : ι → Scheme.{0}) (_ : ∀ i, IsLocallyNoetherian (Y i))
      (_ : ∀ i, IsNormal (Y i)) (sY : ∀ i, Y i ⟶ Spec (.of ℂ)) (πY : ∀ i, Y i ⟶ U)
      (φ : ∀ i, X.RationalMap (Y i)),
      (∀ i, πY i ≫ sU = sY i) ∧ CoversByLogTerminalModels sX π n K S sY πY φ

private theorem OverCover.iUnion {π : X ⟶ U} {n : ℕ} {K : Divisor X} {J : Type} [Finite J]
    {S : J → Set (RDivisor X)} (h : ∀ j, OverCover sX sU π n K (S j)) :
    OverCover sX sU π n K (⋃ j, S j) := by
  choose ι Y h1 h2 sY πY φ hover hcov using h
  refine ⟨Σ j, ι j, fun p => Y p.1 p.2, fun p => h1 p.1 p.2, fun p => h2 p.1 p.2,
    fun p => sY p.1 p.2, fun p => πY p.1 p.2, fun p => φ p.1 p.2,
    fun p => hover p.1 p.2, ?_⟩
  haveI := fun j => (hcov j).finite
  exact
    { finite := inferInstance
      isNormalVariety := fun p => (hcov p.1).isNormalVariety p.2
      isGrothendieckProjective := fun p => (hcov p.1).isGrothendieckProjective p.2
      isBirational := fun p => (hcov p.1).isBirational p.2
      isOver := fun p => (hcov p.1).isOver p.2
      exists_isLogTerminalModel := fun Δ hΔ hp => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hΔ
        obtain ⟨i, hi⟩ := (hcov j).exists_isLogTerminalModel Δ hj hp
        exact ⟨⟨j, i⟩, hi⟩ }

/-- Discard the members of a covering family that are not used: the others are maps over `ℂ`. -/
private theorem OverCover.of_cover [U.IsSeparated] {π : X ⟶ U} (hπ : π ≫ sU = sX) {n : ℕ}
    {K : Divisor X} {S : Set (RDivisor X)}
    (h : ∃ (ι : Type) (Y : ι → Scheme.{0}) (_ : ∀ i, IsLocallyNoetherian (Y i))
      (_ : ∀ i, IsNormal (Y i)) (sY : ∀ i, Y i ⟶ Spec (.of ℂ)) (πY : ∀ i, Y i ⟶ U)
      (φ : ∀ i, X.RationalMap (Y i)), CoversByLogTerminalModels sX π n K S sY πY φ) :
    OverCover sX sU π n K S := by
  obtain ⟨ι, Y, h1, h2, sY, πY, φ, hcov⟩ := h
  let used : ι → Prop := fun i => ∃ Δ ∈ S, (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π ∧
    RationalMap.IsLogTerminalModel sX (sY i) π (πY i) n K Δ (φ i)
  haveI := hcov.finite
  refine ⟨{i // used i}, fun i => Y i.1, fun i => h1 i.1, fun i => h2 i.1, fun i => sY i.1,
    fun i => πY i.1, fun i => φ i.1, ?_, ?_⟩
  · rintro ⟨i, Δ, -, -, hΔ⟩
    exact comp_eq_of_isLogTerminalModel hπ hΔ
  · exact
    { finite := Finite.of_injective Subtype.val Subtype.val_injective
      isNormalVariety := fun i => hcov.isNormalVariety i.1
      isGrothendieckProjective := fun i => hcov.isGrothendieckProjective i.1
      isBirational := fun i => hcov.isBirational i.1
      isOver := fun i => hcov.isOver i.1
      exists_isLogTerminalModel := fun Δ hΔ hp => by
        obtain ⟨i, hi⟩ := hcov.exists_isLogTerminalModel Δ hΔ hp
        exact ⟨⟨i, Δ, hΔ, hp, hi⟩, hi⟩ }

/-- Change the set covered: it suffices that each pseudo-effective member of the new set has the
log terminal models (over `ℂ`) of a pseudo-effective member of the old one. -/
private theorem OverCover.mono {π : X ⟶ U} {n : ℕ} {K : Divisor X} {S S' : Set (RDivisor X)}
    (h : OverCover sX sU π n K S)
    (hS : ∀ Θ ∈ S', (Divisor.toRDivisor K + Θ).IsPseudoEffectiveOver π →
      ∃ Δ ∈ S, (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π ∧
        ∀ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
          (sY : Y ⟶ Spec (.of ℂ)) (πY : Y ⟶ U) (φ : X.RationalMap Y), πY ≫ sU = sY →
          RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ →
          RationalMap.IsLogTerminalModel sX sY π πY n K Θ φ) :
    OverCover sX sU π n K S' := by
  obtain ⟨ι, Y, h1, h2, sY, πY, φ, hover, hcov⟩ := h
  refine ⟨ι, Y, h1, h2, sY, πY, φ, hover, ?_⟩
  exact
    { finite := hcov.finite
      isNormalVariety := hcov.isNormalVariety
      isGrothendieckProjective := hcov.isGrothendieckProjective
      isBirational := hcov.isBirational
      isOver := hcov.isOver
      exists_isLogTerminalModel := fun Θ hΘ hp => by
        obtain ⟨Δ, hΔ, hpΔ, hmod⟩ := hS Θ hΘ hp
        obtain ⟨i, hi⟩ := hcov.exists_isLogTerminalModel Δ hΔ hpΔ
        exact ⟨i, hmod _ (h1 i) (h2 i) (sY i) (πY i) (φ i) (hover i) hi⟩ }

/-- Transfer of pseudo-effectivity and of log terminal models along `Θ = Δ₀ + t (Δ - Δ₀)`, when
`K + Δ₀ ∼_{ℝ,U} 0`. -/
private theorem transfer {π : X ⟶ U} (hπ : π ≫ sU = sX) (hXq : Mori.IsQuasiProjectiveVariety ℂ sX)
    (hUq : Mori.IsQuasiProjectiveVariety ℂ sU) {n : ℕ} {K : Divisor X} {Δ₀ Δ Θ : RDivisor X}
    {t : ℝ} (ht0 : 0 < t)
    (h0 : (Divisor.toRDivisor K + Δ₀).RLinearlyEquivalentOver π 0)
    (hΘ : Θ = Δ₀ + t • (Δ - Δ₀)) (hΔk : IsKawamataLogTerminal sX n K Δ)
    (hΘk : IsKawamataLogTerminal sX n K Θ) :
    ((Divisor.toRDivisor K + Θ).IsPseudoEffectiveOver π →
        (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) ∧
      ∀ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
        (sY : Y ⟶ Spec (.of ℂ)) (πY : Y ⟶ U) (φ : X.RationalMap Y), πY ≫ sU = sY →
        RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ →
        RationalMap.IsLogTerminalModel sX sY π πY n K Θ φ := by
  have key : (Divisor.toRDivisor K + Θ) - t • (Divisor.toRDivisor K + Δ) =
      (1 - t) • (Divisor.toRDivisor K + Δ₀) := by
    rw [hΘ]; module
  have hlin : (Divisor.toRDivisor K + Δ).RLinearlyEquivalentOver π
      (t⁻¹ • (Divisor.toRDivisor K + Θ)) := by
    refine rLE_of_sub_eq_smul h0 (-(t⁻¹ * (1 - t))) ?_
    have e : (-t⁻¹) • ((Divisor.toRDivisor K + Θ) - t • (Divisor.toRDivisor K + Δ)) =
        (Divisor.toRDivisor K + Δ) - t⁻¹ • (Divisor.toRDivisor K + Θ) := by
      rw [smul_sub, smul_smul, show -t⁻¹ * t = -1 by field_simp]
      module
    rw [← e, key, smul_smul]
    congr 1
    ring
  have hN := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sX)
    hlin
  refine ⟨fun hp => ?_, fun Y _ _ sY πY φ hπY hmod => ?_⟩
  · haveI : IsIntegral X := inferInstance
    exact RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalentOver_smul hXq.toIsVariety hUq hπ hp
      (inv_pos.2 ht0) hlin
  · exact (RationalMap.isLogTerminalModel_iff_of_isWeilNumericallyEquivalentOver hXq hUq hπ hπY
      hΔk hΘk (inv_pos.2 ht0) hN φ).1 hmod

/-- A single boundary with an ample part is covered by log terminal models over `ℂ`. -/
private theorem OverCover.singleton {n : ℕ} (hC : ExistenceOfLogTerminalModels n)
    (hD : Nonvanishing n) [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U}
    (hπ : π ≫ sU = sX) {K : Divisor X} {Δ A B : RDivisor X} (hΔ : Δ = A + B)
    (hA : MMP.Flips.IsRelativelyAmple π A) (hB : 0 ≤ B) (hklt : IsKawamataLogTerminal sX n K Δ) :
    OverCover sX sU π n K {Δ} := by
  by_cases hp : (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π
  · obtain ⟨Y, hl, hn, sY, πY, φ, hπY, hmod⟩ :=
      hC.exists_isLogTerminalModel_of_isPseudoEffectiveOver hD hU hπ hΔ hA hB hklt hp
    refine ⟨Unit, fun _ => Y, fun _ => hl, fun _ => hn, fun _ => sY, fun _ => πY, fun _ => φ,
      fun _ => hπY, ?_⟩
    exact
      { finite := inferInstance
        isNormalVariety := fun _ => ⟨hmod.isQuasiProjectiveVariety_target.toIsVariety, hn⟩
        isGrothendieckProjective := fun _ =>
          hmod.isNegative.isBirationalContractionOver.isGrothendieckProjective_target
        isBirational := fun _ => hmod.isNegative.isBirationalContractionOver.isBirational
        isOver := fun _ => hmod.isNegative.isBirationalContractionOver.isOver
        exists_isLogTerminalModel := fun Δ' hΔ' _ => by
          obtain rfl := Set.mem_singleton_iff.1 hΔ'
          exact ⟨(), hmod⟩ }
  · refine ⟨PEmpty.{1}, fun _ => X, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => sX, fun _ => π, fun i => i.elim, fun i => i.elim, ?_⟩
    exact
      { finite := inferInstance
        isNormalVariety := fun i => i.elim
        isGrothendieckProjective := fun i => i.elim
        isBirational := fun i => i.elim
        isOver := fun i => i.elim
        exists_isLogTerminalModel := fun Δ' hΔ' hp' => by
          obtain rfl := Set.mem_singleton_iff.1 hΔ'
          exact absurd hp' hp }

end Aux

/-- **Polytopes through a trivial adjoint divisor** (BCHM, proof of Lemma 7.1, first case).
If `ExistenceOfLogTerminalModels n` and `Nonvanishing n` hold and `CoveringProperty ℂ n d'` holds
for every `d' < d`, then `TrivialAdjointCoverProperty n d` holds: klt polytopes of dimension at
most `d` through a boundary `Δ₀` with `K_X + Δ₀ ∼_{ℝ,U} 0` are covered by log terminal models. -/
@[mmp "lem_bfm_cover_trivial"]
public theorem ExistenceOfLogTerminalModels.trivialAdjointCoverProperty_of_forall_lt
    {n d : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    (hP : ∀ d' < d, CoveringProperty ℂ n d') : TrivialAdjointCoverProperty n d := by
  unfold TrivialAdjointCoverProperty
  intro U sU X sX _ _ _ _ _ π K A V 𝒞 hdat hdim ⟨Δ₀, hΔ₀, hlin⟩
  have hπ : π ≫ sU = sX := hdat.comp_eq
  haveI := hdat.isProjectiveVariety
  haveI := hdat.isProjectiveVariety_base
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  haveI : IsNormal U := hdat.isNormalVariety_base.2
  haveI : IsSeparated sU := hdat.isProjectiveVariety_base.toIsVariety.toIsSeparated
  haveI : U.IsSeparated := by
    have h : Limits.terminal.from U = sU ≫ Limits.terminal.from (Spec (.of ℂ)) :=
      Limits.terminal.hom_ext _ _
    refine (Scheme.isSeparated_iff U).2 ?_
    rw [h]
    infer_instance
  obtain ⟨𝒮, h𝒮, hstar⟩ := exists_finset_star_divisors hdat.isRationalPolytope hΔ₀
  have hfacet : ∀ T : {T // T ∈ 𝒮}, OverCover sX sU π n K T.1 := fun T => by
    obtain ⟨hTC, hTne, hTpoly, hTdim⟩ := h𝒮 T.1 T.2
    have hdat' : IsKltPolytopeDatum sX sU π n K A V T.1 :=
      { hdat with
        isRationalPolytope := hTpoly
        nonempty := hTne
        subset := hTC.trans hdat.subset
        isKawamataLogTerminal := fun Δ hΔ => hdat.isKawamataLogTerminal Δ (hTC hΔ) }
    have hd : affineDim ℝ T.1 < d := lt_of_lt_of_le hTdim hdim
    exact OverCover.of_cover hπ (hP (d - 1) (by omega) sX sU π K A V T.1 hdat' (by omega))
  have hsing : OverCover sX sU π n K {Δ₀} := by
    obtain ⟨B, hB, hΔ⟩ := Set.mem_vadd_set.1 (hdat.subset hΔ₀).1
    exact OverCover.singleton hC hD hdat.isProjectiveVariety_base hπ (Δ := Δ₀)
      (A := A.toRDivisor) (B := B) (by rw [← hΔ]; rfl) hdat.isRelativelyAmple
      (DivisorWithCoeffs.isEffective_iff_nonneg.1 hB.2) (hdat.isKawamataLogTerminal Δ₀ hΔ₀)
  let S : Option {T // T ∈ 𝒮} → Set (RDivisor X) := fun j =>
    match j with
    | none => {Δ₀}
    | some T => T.1
  have hunion : OverCover sX sU π n K (⋃ j, S j) :=
    OverCover.iUnion fun j => by
      cases j with
      | none => exact hsing
      | some T => exact hfacet T
  refine hunion.mono fun Θ hΘ hp => ?_
  by_cases hne : Θ = Δ₀
  · exact ⟨Θ, Set.mem_iUnion.2 ⟨none, Set.mem_singleton_iff.2 hne⟩, hp,
      fun Y _ _ sY πY φ _ h => h⟩
  · obtain ⟨T, hT, Δ, hΔT, t, ht0, ht1, hΘeq⟩ := hstar Θ hΘ hne
    have hΔC := (h𝒮 T hT).1 hΔT
    obtain ⟨hpseff, hmod⟩ := transfer hπ hXq hUq ht0 hlin hΘeq
      (hdat.isKawamataLogTerminal Δ hΔC) (hdat.isKawamataLogTerminal Θ hΘ)
    exact ⟨Δ, Set.mem_iUnion.2 ⟨some ⟨T, hT⟩, hΔT⟩, hpseff hp, hmod⟩

end MMP.BCHM
