module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.CoveringProperty
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.TrivialAdjointCoverProperty
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.TrivialAdjointCover
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LocalCover
public import MMP.Analysis.Convex.Polyhedron.Compact
public import MMP.Analysis.Convex.Polyhedron.Vertices
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveClosed
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# The covering property in dimension `d` from smaller dimensions

Let `n` and `d` be natural numbers, and assume `ExistenceOfLogTerminalModels n` and
`Nonvanishing n`. If the covering property `CoveringProperty ℂ n d'` holds for every `d' < d`, then
it holds for `d`: let `π : X ⟶ U` be a morphism of normal projective varieties over `ℂ` with
`dim X = n`, let `K` be a canonical divisor of `X`, `A` an effective `π`-ample `ℚ`-divisor, `V` a
rational affine subspace of the `ℝ`-divisors on `X`, and `𝒞` a rational polytope of dimension at
most `d` such that `(π, A, V, 𝒞)` is a klt polytope datum of dimension `n`; then `𝒞` is covered by
finitely many log terminal models over `U`.

The set of `Δ ∈ 𝒞` with `K + Δ` pseudo-effective over `U` is compact, since pseudo-effectivity is a
closed condition on the coefficients of a convex combination of finitely many points spanning `𝒞`.
Around each point of this set, `TrivialAdjointCoverProperty n d` gives a neighbourhood covered by
finitely many log terminal models, and finitely many of these neighbourhoods cover the compact set.

## Main results

* `ExistenceOfLogTerminalModels.coveringProperty_of_forall_lt`: under
  `ExistenceOfLogTerminalModels n` and `Nonvanishing n`, `CoveringProperty ℂ n d'` for all `d' < d`
  implies `CoveringProperty ℂ n d`.

## Implementation notes

The covering property is `CoveringProperty ℂ n d`, over `ℂ` in `Scheme.{0}`, the setting of
`ExistenceOfLogTerminalModels` and `Nonvanishing`.

Compactness is checked in the coordinates `Δ ↦ (Δ (E i))ᵢ` along the finitely many prime divisors
`E i` supporting `𝒞`, where the topology is that of `ℝ^r`; the neighbourhoods are the sup-norm
balls in these coordinates.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A rational polytope of divisors is the convex hull of finitely many of its points. -/
private theorem exists_convexHull_of_isRationalPolytope' {X : Scheme.{0}} {C : Set (RDivisor X)}
    (hC : RDivisor.IsRationalPolytope C) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → RDivisor X), (∀ i, v i ∈ C) ∧
      C = convexHull ℝ (Set.range v) := by
  classical
  obtain ⟨r, E, hEinj, hsupp, hP⟩ := hC
  obtain ⟨V, hV⟩ := MMP.IsRationalPolytope.exists_finset_eq_convexHull hP
  let emb : (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
    Fintype.linearCombination ℝ (fun i => Finsupp.single (E i) (1 : ℝ))
  have hemb : ∀ x : Fin r → ℝ, ∀ Γ, emb x Γ = ∑ i, if E i = Γ then x i else 0 := by
    intro x Γ
    simp [emb, Fintype.linearCombination_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hemb_crd : ∀ D ∈ C, emb (fun i => D.coeff (E i)) = D := by
    intro D hD
    ext Γ
    change (emb _) Γ = D Γ
    rw [hemb]
    by_cases hΓ : Γ ∈ Set.range E
    · obtain ⟨j, rfl⟩ := hΓ
      rw [Finset.sum_eq_single j]
      · simp [DivisorWithCoeffs.coeff]
      · intro b _ hb
        simp [hEinj.ne hb]
      · simp
    · have h0 : D.coeff Γ = 0 := by
        by_contra h
        exact hΓ (hsupp D hD Γ h)
      rw [Finset.sum_eq_zero]
      · exact h0.symm
      · intro i _
        have : E i ≠ Γ := fun h => hΓ ⟨i, h⟩
        simp [this]
  have hCeq : C = emb '' ((fun D : RDivisor X => fun i => D.coeff (E i)) '' C) := by
    ext D
    constructor
    · intro hD
      exact ⟨_, ⟨D, hD, rfl⟩, hemb_crd D hD⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
      rw [hemb_crd D hD]
      exact hD
  let v : V → RDivisor X := fun q => emb (fun i => ((q.1 i : ℚ) : ℝ))
  have hrange : Set.range v =
      emb '' ((fun (q : Fin r → ℚ) (i : Fin r) => (q i : ℝ)) '' (V : Set (Fin r → ℚ))) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨q.1, q.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  have hhull : C = convexHull ℝ (Set.range v) := by
    rw [hrange, ← LinearMap.image_convexHull, ← hV]
    exact hCeq
  refine ⟨V, inferInstance, v, fun q => ?_, hhull⟩
  rw [hhull]
  exact subset_convexHull ℝ _ ⟨q, rfl⟩

section Families

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A finite family of rational maps covering `S` by log terminal models, with the data
packaged existentially. -/
private def LtmFamily (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX] (π : X ⟶ U) (n : ℕ)
    (K : Divisor X) (S : Set (RDivisor X)) : Prop :=
  ∃ (ι : Type) (Y : ι → Scheme.{0}) (_ : ∀ i, IsLocallyNoetherian (Y i))
      (_ : ∀ i, IsNormal (Y i)) (sY : ∀ i, Y i ⟶ Spec (.of ℂ)) (πY : ∀ i, Y i ⟶ U)
      (φ : ∀ i, X.RationalMap (Y i)), CoversByLogTerminalModels sX π n K S sY πY φ

private theorem LtmFamily.iUnion {π : X ⟶ U} {n : ℕ} {K : Divisor X} {J : Type} [Finite J]
    {S : J → Set (RDivisor X)} (h : ∀ j, LtmFamily sX π n K (S j)) :
    LtmFamily sX π n K (⋃ j, S j) := by
  choose ι Y h1 h2 sY πY φ hcov using h
  refine ⟨Σ j, ι j, fun p => Y p.1 p.2, fun p => h1 p.1 p.2, fun p => h2 p.1 p.2,
    fun p => sY p.1 p.2, fun p => πY p.1 p.2, fun p => φ p.1 p.2, ?_⟩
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

private theorem LtmFamily.mono {π : X ⟶ U} {n : ℕ} {K : Divisor X} {S S' : Set (RDivisor X)}
    (h : LtmFamily sX π n K S)
    (hS : ∀ Δ ∈ S', (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π → Δ ∈ S) :
    LtmFamily sX π n K S' := by
  obtain ⟨ι, Y, h1, h2, sY, πY, φ, hcov⟩ := h
  refine ⟨ι, Y, h1, h2, sY, πY, φ, ?_⟩
  exact
    { finite := hcov.finite
      isNormalVariety := hcov.isNormalVariety
      isGrothendieckProjective := hcov.isGrothendieckProjective
      isBirational := hcov.isBirational
      isOver := hcov.isOver
      exists_isLogTerminalModel := fun Θ hΘ hp =>
        hcov.exists_isLogTerminalModel Θ (hS Θ hΘ hp) hp }

end Families

/-- Assume `ExistenceOfLogTerminalModels n` and `Nonvanishing n`. If `CoveringProperty ℂ n d'`
holds for every `d' < d`, then `CoveringProperty ℂ n d` holds. -/
@[mmp "lem_bfm_cover_step"]
public theorem ExistenceOfLogTerminalModels.coveringProperty_of_forall_lt {n d : ℕ}
    (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    (hP : ∀ d' < d, CoveringProperty ℂ n d') : CoveringProperty ℂ n d := by
  classical
  have hT := hC.trivialAdjointCoverProperty_of_forall_lt hD hP
  intro X U sX sU _ _ _ _ _ π K A V 𝒞 hdat hdim
  haveI := hdat.isProjectiveVariety_base
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  obtain ⟨r, E, hEinj, hsupp, -⟩ := hdat.isRationalPolytope
  obtain ⟨ι, hιfin, v, hvC, hhull⟩ :=
    exists_convexHull_of_isRationalPolytope' hdat.isRationalPolytope
  obtain ⟨Δ₁, hΔ₁⟩ := hdat.nonempty
  haveI : Nonempty ι := by
    have h1 : (convexHull ℝ (Set.range v)).Nonempty := by rw [← hhull]; exact ⟨Δ₁, hΔ₁⟩
    exact Set.range_nonempty_iff_nonempty.1 ((convexHull_nonempty_iff).1 h1)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set v₀ := v i₀ with hv₀
  set F : Set (RDivisor X) :=
    {Δ | Δ ∈ 𝒞 ∧ (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π} with hF
  let cL : RDivisor X →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi fun i => Finsupp.lapply (E i)
  have hcL : ∀ D i, cL D i = D (E i) := fun D i => rfl
  have hCsupp : ∀ D ∈ 𝒞, ∀ P, P ∉ Set.range E → D P = 0 := fun D hD P hP => by
    by_contra h
    exact hP (hsupp D hD P h)
  have hcinj : ∀ D D' : RDivisor X, (∀ P, P ∉ Set.range E → D P = 0) →
      (∀ P, P ∉ Set.range E → D' P = 0) → cL D = cL D' → D = D' := by
    intro D D' h h' hDD
    ext P
    show D P = D' P
    by_cases hP : P ∈ Set.range E
    · obtain ⟨i, rfl⟩ := hP
      have := congrFun hDD i
      rw [hcL, hcL] at this
      exact this
    · rw [h P hP, h' P hP]
  set α : (ι → ℝ) → RDivisor X := fun t => v₀ + ∑ i, t i • (v i - v₀) with hα
  have hαsupp : ∀ t : ι → ℝ, ∀ P, P ∉ Set.range E → α t P = 0 := by
    intro t P hP
    have h0 : v₀ P = 0 := hCsupp _ (hvC i₀) P hP
    simp only [hα, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      Finsupp.sub_apply, h0, hCsupp _ (hvC _) P hP]
    simp
  have hclosed1 : IsClosed {t : ι → ℝ | α t ∈ 𝒞} := by
    have hcomp : IsCompact (cL '' 𝒞) := by
      rw [hhull, LinearMap.image_convexHull]
      exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((Set.finite_range v).image cL)
    have hcont : Continuous fun t : ι → ℝ => cL (α t) := by
      have : (fun t : ι → ℝ => cL (α t)) =
          fun t => cL v₀ + ∑ j, t j • (cL (v j) - cL v₀) := by
        funext t
        simp [hα, map_add, map_sum, map_smul, map_sub]
      rw [this]
      exact continuous_const.add (continuous_finset_sum _ fun j _ =>
        (continuous_apply j).smul continuous_const)
    have : {t : ι → ℝ | α t ∈ 𝒞} = (fun t : ι → ℝ => cL (α t)) ⁻¹' (cL '' 𝒞) := by
      ext t
      constructor
      · intro ht
        exact ⟨α t, ht, rfl⟩
      · rintro ⟨D, hD, hDt⟩
        have := hcinj D (α t) (hCsupp D hD) (hαsupp t) hDt
        show α t ∈ 𝒞
        rw [← this]
        exact hD
    rw [this]
    exact hcomp.isClosed.preimage hcont
  have hCart : ∀ Δ ∈ 𝒞, IsCartierCombination (Divisor.toRDivisor K + Δ) := fun Δ hΔ =>
    (hdat.isKawamataLogTerminal Δ hΔ).2.2.1
  have hclosed2 : IsClosed {t : ι → ℝ | (Divisor.toRDivisor K + α t).IsPseudoEffectiveOver π} := by
    have hDc : ∀ i, IsCartierCombination (v i - v₀) := fun i => by
      have := Helpers_lem_bqp_exceptional_contracted.isCartierCombination_sub'
        (hCart _ (hvC i)) (hCart _ (hvC i₀))
      rwa [add_sub_add_left_eq_sub] at this
    have h := RDivisor.isClosed_setOf_isPseudoEffectiveOver_add_sum_smul
      hdat.isNormalVariety hdat.isNormalVariety_base hUq hdat.comp_eq
      (Divisor.toRDivisor K + v₀) (fun i => v i - v₀) hDc
    simpa only [hα, add_assoc] using h
  have hF_sub : F ⊆ convexHull ℝ (insert v₀ (Set.range v)) := fun Δ hΔ => by
    have hΔ' : Δ ∈ 𝒞 := hΔ.1
    rw [hhull] at hΔ'
    exact convexHull_mono (Set.subset_insert _ _) hΔ'
  have hcompF := isCompact_image_coeFn_of_subset_convexHull (ι := Mori.PrimeDivisor X) v₀ v
    hF_sub (by
      have : {t : ι → ℝ | v₀ + ∑ i, t i • (v i - v₀) ∈ F} =
          {t : ι → ℝ | α t ∈ 𝒞} ∩
            {t : ι → ℝ | (Divisor.toRDivisor K + α t).IsPseudoEffectiveOver π} := rfl
      rw [this]
      exact hclosed1.inter hclosed2)
  have hcompc : IsCompact (cL '' F) := by
    have : cL '' F = (fun f : Mori.PrimeDivisor X → ℝ => fun i : Fin r => f (E i)) ''
        ((fun D : RDivisor X => (⇑D : Mori.PrimeDivisor X → ℝ)) '' F) := by
      rw [Set.image_image]
      rfl
    rw [this]
    exact hcompF.image (continuous_pi fun i => continuous_apply (E i))
  have hloc : ∀ Δ₀ : F, ∃ ε : ℝ, 0 < ε ∧
      LtmFamily sX π n K {Δ ∈ 𝒞 | ∀ P, |Δ P - Δ₀.1 P| < ε} := fun Δ₀ => by
    obtain ⟨ε, hε, ι', Y, h1, h2, sY, πY, φ, -, hcov⟩ :=
      hC.exists_pos_coversByLogTerminalModels hD hT hdat hdim Δ₀.2.1 Δ₀.2.2
    exact ⟨ε, hε, ι', Y, h1, h2, sY, πY, φ, hcov⟩
  choose ε hεpos hεfam using hloc
  let N : F → Set (Fin r → ℝ) := fun Δ₀ => {y | ∀ i, |y i - cL Δ₀.1 i| < ε Δ₀}
  have hNopen : ∀ Δ₀, IsOpen (N Δ₀) := fun Δ₀ => by
    have : N Δ₀ = ⋂ i, (fun y : Fin r → ℝ => |y i - cL Δ₀.1 i|) ⁻¹' Set.Iio (ε Δ₀) := by
      ext y; simp [N]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Iio.preimage ((continuous_apply i).sub continuous_const).abs
  have hcover : cL '' F ⊆ ⋃ Δ₀, N Δ₀ := by
    rintro _ ⟨Δ, hΔ, rfl⟩
    refine Set.mem_iUnion.2 ⟨⟨Δ, hΔ⟩, fun i => ?_⟩
    simpa using hεpos ⟨Δ, hΔ⟩
  obtain ⟨t, ht⟩ := hcompc.elim_finite_subcover N hNopen hcover
  have hfam : LtmFamily sX π n K (⋃ l : {l // l ∈ t},
      {Δ ∈ 𝒞 | ∀ P, |Δ P - l.1.1 P| < ε l.1}) :=
    LtmFamily.iUnion fun l => hεfam l.1
  refine hfam.mono fun Δ hΔ hpsef => ?_
  have hΔF : Δ ∈ F := ⟨hΔ, hpsef⟩
  obtain ⟨l, hl, hmem⟩ := Set.mem_iUnion₂.1 (ht ⟨Δ, hΔF, rfl⟩)
  refine Set.mem_iUnion.2 ⟨⟨l, hl⟩, hΔ, fun P => ?_⟩
  by_cases hP : P ∈ Set.range E
  · obtain ⟨i, rfl⟩ := hP
    exact hmem i
  · rw [hCsupp Δ hΔ P hP, hCsupp l.1 l.2.1 P hP]
    simpa using hεpos l

end MMP.BCHM
