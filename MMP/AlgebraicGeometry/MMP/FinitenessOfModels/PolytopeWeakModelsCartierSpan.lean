module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.Analysis.Convex.Polyhedron.Vertices
public import MMP.Analysis.Convex.Polyhedron.ConvexHull
public import MMP.Analysis.Convex.Polyhedron.RationalAffineImage
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.FiniteCover
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.FiniteWeakModelContractions
public import MMP.AlgebraicGeometry.MMP.AmpleModel.WeakModelLimitOfAmpleModels
public import MMP.AlgebraicGeometry.MMP.AmpleModel.AmpleModelUnique
public import MMP.AlgebraicGeometry.MMP.AmpleModel.AmpleModelFactorsWeakModel
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelTargetIso
public import MMP.AlgebraicGeometry.Singularities.Pair.KltOpenNeighbourhood
public import MMP.AlgebraicGeometry.Morphisms.Birational.SmallLiftPushforward
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelSmallLift
public import MMP.AlgebraicGeometry.Singularities.SmallBirationalAdjointPullback
public import MMP.AlgebraicGeometry.MMP.MinimalModel.QFactorialSmallCrepantModel
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Singularities.Dlt.KltDlt
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalOntoNormal
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# Finiteness of weak log canonical models over a klt rational polytope

Assume `BCHM.ExistenceOfLogTerminalModels n` and `BCHM.Nonvanishing n`. Let `π : X ⟶ U` be a
surjective morphism of normal projective complex varieties with `X` `ℚ`-factorial of dimension `n`,
`A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of the
`ℝ`-divisors on `X` and `𝒞 ⊆ 𝓛_A(V)` a rational polytope such that `(X, Δ)` is klt for every
`Δ ∈ 𝒞`. Let `H₁, …, H_p` be Cartier divisors such that every `ℝ`-divisor on `X` is numerically
equivalent over `U` to a real linear combination of the `H_k`, and `Supp H_k ⊆ Supp Δ` for all `k`
and all `Δ ∈ 𝒞`. Then there are finitely many birational maps `ψⱼ : X ⤏ Zⱼ` over `U`, onto normal
varieties projective over `U`, such that every weak log canonical model `ψ : X ⤏ Z` of `K_X + Δ`
over `U`, for `Δ ∈ 𝒞`, is `ξ ∘ ψⱼ` for some `j` and some isomorphism `ξ : Zⱼ ≅ Z` over `U`.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_weakLogCanonicalModel_family_of_cartierSpan`:
  under `ExistenceOfLogTerminalModels n` and `Nonvanishing n`, the weak log canonical models of
  `K_X + Δ` over `U`, for `Δ` in a klt rational polytope `𝒞 ⊆ 𝓛_A(V)` whose supports contain
  divisors `H_k` spanning `N¹(X/U)`, are finitely many up to isomorphism of the target over `U`.

## Implementation notes

The setting is that of `BCHM.ExistenceOfLogTerminalModels.exists_isLogTerminalModel_family`:
varieties over `ℂ` in `Scheme.{0}`, the scheme-theoretic properties of `X` as instances, `π` a
morphism over `ℂ`, `π ≫ s_U = s_X`, and the canonical divisor `K` of `X` explicit. The hypotheses
that `X` is a normal variety of dimension `n` with canonical divisor `K` are contained in
`Flips.IsKawamataLogTerminal sX n K Δ` for any `Δ ∈ 𝒞`, and the statement is vacuous when `𝒞` is
empty. `ℚ`-factoriality is `Fourfold.IsQFactorial`.

The Cartier divisors `H_k` are a family `H : Fin p → Divisor X` with `(H k).IsCartier`. That every
`ℝ`-divisor `D` is numerically equivalent over `U` to a real linear combination of them is
`Flips.IsWeilNumericallyEquivalentOver ℂ sX π D (∑ k, c k • H k)` for some `c : Fin p → ℝ`.

The finite family is indexed by `Fin l`; each `ψⱼ` is birational and over `U`, onto a normal
variety `Zⱼ` with `π_{Zⱼ}` projective and over `ℂ`. The weak log canonical models `ψ : X ⤏ Z`
range over all `Z : Scheme.{0}` with `π_Z : Z ⟶ U` over `ℂ`, and the composite `ξ ∘ ψⱼ` is
`(ψⱼ).compHom ξ.hom`. The isomorphism `ξ` is moreover over `U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.2
-/

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section PolytopePC

private theorem isRationalPolyhedron_inter' {r : ℕ} {P Q : Set (Fin r → ℝ)}
    (hP : MMP.IsRationalPolyhedron P) (hQ : MMP.IsRationalPolyhedron Q) :
    MMP.IsRationalPolyhedron (P ∩ Q) := by
  classical
  obtain ⟨E₁, I₁, rfl⟩ := hP
  obtain ⟨E₂, I₂, rfl⟩ := hQ
  refine ⟨E₁ ∪ E₂, I₁ ∪ I₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun f hf => hf.elim (h1 f) (h3 f), fun f hf => hf.elim (h2 f) (h4 f)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun f hf => h1 f (Or.inl hf), fun f hf => h2 f (Or.inl hf)⟩,
      fun f hf => h1 f (Or.inr hf), fun f hf => h2 f (Or.inr hf)⟩

private theorem isRationalPolyhedron_ge' {r : ℕ} (a : Fin r → ℚ) :
    MMP.IsRationalPolyhedron {x : Fin r → ℝ | ∀ i, (a i : ℝ) ≤ x i} := by
  classical
  refine ⟨∅, Finset.univ.image (fun i : Fin r => ((Pi.single i 1 : Fin r → ℚ), -a i)), ?_⟩
  ext x
  have key : ∀ (i : Fin r), ∑ j, ((Pi.single i 1 : Fin r → ℚ) j : ℝ) * x j = x i := by
    intro i
    simp [Pi.single_apply, apply_ite (fun q : ℚ => (q : ℝ))]
  simp only [Set.mem_setOf_eq, Finset.notMem_empty, false_imp_iff, implies_true, true_and,
    Finset.mem_image, Finset.mem_univ, forall_exists_index, and_imp, forall_apply_eq_imp_iff,
    MMP.Fourfold.ratAffineForm, key, Rat.cast_neg]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> linarith

private theorem cube_eq_convexHull' {r : ℕ} (ρ : ℚ) (hρ : 0 ≤ ρ) :
    {z : Fin r → ℝ | ∀ i, |z i| ≤ ρ} =
      convexHull ℝ (Set.range fun (s : Fin r → Bool) (i : Fin r) =>
        (((if s i then ρ else -ρ : ℚ)) : ℝ)) := by
  have h1 : {z : Fin r → ℝ | ∀ i, |z i| ≤ ρ} =
      Set.pi Set.univ (fun _ : Fin r => Set.Icc (-(ρ : ℝ)) ρ) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
  have h2 : Set.pi Set.univ (fun _ : Fin r => ({-(ρ : ℝ), (ρ : ℝ)} : Set ℝ)) =
      Set.range fun (s : Fin r → Bool) (i : Fin r) => (((if s i then ρ else -ρ : ℚ)) : ℝ) := by
    ext z
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range]
    constructor
    · intro h
      refine ⟨fun i => decide (z i = ρ), funext fun i => ?_⟩
      by_cases hz : z i = ρ
      · simp [hz]
      · have hs : decide (z i = (ρ : ℝ)) = false := by simp [hz]
        have := (h i).resolve_right hz
        simp only [hs, Bool.false_eq_true, if_false, Rat.cast_neg]
        exact this.symm
    · rintro ⟨s, rfl⟩ i
      by_cases hs : s i <;> simp [hs]
  rw [h1, ← h2, convexHull_pi]
  congr 1
  funext i
  rw [convexHull_pair, segment_eq_Icc (by have : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
                                          linarith)]

private theorem isRationalPolytope_nbhd_coords' {r : ℕ} {Cv : Set (Fin r → ℝ)}
    (hCv : MMP.IsRationalPolytope Cv) (a : Fin r → ℚ) (ρ : ℚ) (hρ : 0 ≤ ρ) :
    MMP.IsRationalPolytope
      {x : Fin r → ℝ | (∀ i, (a i : ℝ) ≤ x i) ∧ ∃ y ∈ Cv, ∀ i, |x i - y i| ≤ ρ} := by
  classical
  obtain ⟨V, hV⟩ := MMP.IsRationalPolytope.exists_finset_eq_convexHull hCv
  set G : Set (Fin r → ℝ) := Set.range fun (s : Fin r → Bool) (i : Fin r) =>
        (((if s i then ρ else -ρ : ℚ)) : ℝ) with hG
  set F : Set (Fin r → ℝ) :=
    (fun (v : Fin r → ℚ) (i : Fin r) => (v i : ℝ)) '' (V : Set (Fin r → ℚ)) with hF
  have hset : {x : Fin r → ℝ | ∃ y ∈ Cv, ∀ i, |x i - y i| ≤ ρ} =
      convexHull ℝ (Set.range fun (p : V × (Fin r → Bool)) (i : Fin r) =>
        ((p.1.1 i + (if p.2 i then ρ else -ρ) : ℚ) : ℝ)) := by
    have e1 : (Set.range fun (p : V × (Fin r → Bool)) (i : Fin r) =>
        ((p.1.1 i + (if p.2 i then ρ else -ρ) : ℚ) : ℝ)) = F + G := by
      ext x
      simp only [Set.mem_range, Set.mem_add, hF, hG, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨⟨⟨v, hv⟩, s⟩, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, _, ⟨s, rfl⟩, by funext i; simp⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨s, rfl⟩, rfl⟩
        exact ⟨⟨⟨v, hv⟩, s⟩, by funext i; simp⟩
    rw [e1, convexHull_add, ← cube_eq_convexHull' ρ hρ, ← hV]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_add]
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨y, hy, x - y, fun i => by simpa using h i, by abel⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨y, hy, fun i => by simpa using hz i⟩
  have hpoly := isRationalPolytope_convexHull (r := r)
    (fun p : V × (Fin r → Bool) => fun i => p.1.1 i + (if p.2 i then ρ else -ρ))
  have e2 : {x : Fin r → ℝ | (∀ i, (a i : ℝ) ≤ x i) ∧ ∃ y ∈ Cv, ∀ i, |x i - y i| ≤ ρ} =
      {x : Fin r → ℝ | ∀ i, (a i : ℝ) ≤ x i} ∩
        convexHull ℝ (Set.range fun (p : V × (Fin r → Bool)) (i : Fin r) =>
          ((p.1.1 i + (if p.2 i then ρ else -ρ) : ℚ) : ℝ)) := by
    rw [← hset]; rfl
  rw [e2]
  exact ⟨isRationalPolyhedron_inter' (isRationalPolyhedron_ge' a) hpoly.1,
    hpoly.2.subset Set.inter_subset_right⟩

/-- A rational polyhedron in `ℝ^r` is closed, so a rational polytope is compact. -/
private theorem isCompact_of_isRationalPolytope' {r : ℕ} {P : Set (Fin r → ℝ)}
    (h : MMP.IsRationalPolytope P) : IsCompact P := by
  obtain ⟨⟨E, I, rfl⟩, hb⟩ := h
  refine Metric.isCompact_of_isClosed_isBounded ?_ hb
  have h1 : IsClosed {x : Fin r → ℝ | ∀ f ∈ E, MMP.Fourfold.ratAffineForm f x = 0} := by
    have : {x : Fin r → ℝ | ∀ f ∈ E, MMP.Fourfold.ratAffineForm f x = 0} =
        ⋂ f ∈ E, {x | MMP.Fourfold.ratAffineForm f x = 0} := by ext; simp
    rw [this]
    exact isClosed_biInter fun f _ =>
      isClosed_eq (MMP.Fourfold.continuous_ratAffineForm f) continuous_const
  have h2 : IsClosed {x : Fin r → ℝ | ∀ f ∈ I, 0 ≤ MMP.Fourfold.ratAffineForm f x} := by
    have : {x : Fin r → ℝ | ∀ f ∈ I, 0 ≤ MMP.Fourfold.ratAffineForm f x} =
        ⋂ f ∈ I, {x | 0 ≤ MMP.Fourfold.ratAffineForm f x} := by ext; simp
    rw [this]
    exact isClosed_biInter fun f _ =>
      isClosed_le continuous_const (MMP.Fourfold.continuous_ratAffineForm f)
  exact h1.inter h2

/-- **A uniform klt radius** on a compact family of klt boundaries with fixed finite support. -/
private theorem exists_uniform_klt_radius {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : MMP.Fourfold.IsQFactorial sX) {n : ℕ} {K : Divisor X} {C : Set (RDivisor X)} {r : ℕ}
    {E : Fin r → Mori.PrimeDivisor X}
    (hsupp : ∀ D ∈ C, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hcomp : IsCompact ((fun D : RDivisor X => fun i => D.coeff (E i)) '' C))
    (hklt : ∀ Δ ∈ C, IsKawamataLogTerminal sX n K Δ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Δ ∈ C, ∀ Δ' : RDivisor X, 0 ≤ Δ' →
      (∀ Γ, Δ'.coeff Γ ≠ 0 → Γ ∈ Set.range E) →
      (∀ i, |Δ'.coeff (E i) - Δ.coeff (E i)| < δ) → IsKawamataLogTerminal sX n K Δ' := by
  classical
  let S : Finset (Mori.PrimeDivisor X) := Finset.univ.image E
  have hr : ∀ Δ : C, ∃ ρ : ℝ, 0 < ρ ∧ ∀ Δ' : RDivisor X, 0 ≤ Δ' → Δ'.support ⊆ S →
      (∀ P, |Δ' P - Δ.1 P| < ρ) → IsKawamataLogTerminal sX n K Δ' := fun Δ =>
    IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_of_abs_sub_lt hX
      (hklt Δ.1 Δ.2) S
  choose ρ hρ hρk using hr
  let coord : RDivisor X → (Fin r → ℝ) := fun D i => D.coeff (E i)
  obtain ⟨δ, hδ, hδc⟩ := lebesgue_number_lemma_of_metric hcomp
    (c := fun Δ : C => Metric.ball (coord Δ.1) (ρ Δ)) (fun _ => Metric.isOpen_ball)
    (by
      rintro _ ⟨Δ, hΔ, rfl⟩
      exact Set.mem_iUnion.2 ⟨⟨Δ, hΔ⟩, Metric.mem_ball_self (hρ ⟨Δ, hΔ⟩)⟩)
  refine ⟨δ, hδ, fun Δ hΔ Δ' h0 hs hclose => ?_⟩
  obtain ⟨Δ₁, hΔ₁⟩ := hδc (coord Δ) ⟨Δ, hΔ, rfl⟩
  have hmem : coord Δ' ∈ Metric.ball (coord Δ₁.1) (ρ Δ₁) := by
    refine hΔ₁ ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq]
    exact hclose i
  rw [Metric.mem_ball, dist_pi_lt_iff (hρ Δ₁)] at hmem
  refine hρk Δ₁ Δ' h0 ?_ ?_
  · intro P hP
    obtain ⟨i, rfl⟩ := hs P (Finsupp.mem_support_iff.1 hP)
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  · intro P
    by_cases hP : P ∈ Set.range E
    · obtain ⟨i, rfl⟩ := hP
      have := hmem i
      rwa [Real.dist_eq] at this
    · have h1 : Δ' P = 0 := by
        by_contra h
        exact hP (hs P h)
      have h2 : Δ₁.1 P = 0 := by
        by_contra h
        exact hP (hsupp Δ₁.1 Δ₁.2 P h)
      rw [h1, h2, sub_zero, abs_zero]
      exact hρ Δ₁

private theorem isRationalPolytope_nbhd {X : Scheme.{0}} {C : Set (RDivisor X)} {r : ℕ}
    {E : Fin r → Mori.PrimeDivisor X} (hE : Function.Injective E)
    (hsupp : ∀ D ∈ C, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hpoly : MMP.IsRationalPolytope ((fun D : RDivisor X => fun i => D.coeff (E i)) '' C))
    (a : Mori.PrimeDivisor X → ℚ) (ρ : ℚ) (hρ : 0 ≤ ρ) :
      RDivisor.IsRationalPolytope {D : RDivisor X | (∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
        (∀ i, (a (E i) : ℝ) ≤ D.coeff (E i)) ∧
        ∃ Δ ∈ C, ∀ i, |D.coeff (E i) - Δ.coeff (E i)| ≤ ρ} := by
  classical
  refine ⟨r, E, hE, fun D hD Γ hΓ => hD.1 Γ hΓ, ?_⟩
  have := isRationalPolytope_nbhd_coords' hpoly (fun i => a (E i)) ρ hρ
  convert this using 1
  ext x
  have hcoef : ∀ j, (∑ i, Finsupp.single (E i) (x i) : RDivisor X).coeff (E j) = x j := by
    intro j
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply,
      hE.eq_iff]
  constructor
  · rintro ⟨D, ⟨_, h2, Δ, hΔ, h3⟩, rfl⟩
    exact ⟨h2, _, ⟨Δ, hΔ, rfl⟩, h3⟩
  · rintro ⟨h2, y, ⟨Δ, hΔ, rfl⟩, h3⟩
    refine ⟨∑ i, Finsupp.single (E i) (x i), ⟨?_, fun i => by rw [hcoef]; exact h2 i, Δ, hΔ,
      fun i => by rw [hcoef]; exact h3 i⟩, funext fun i => hcoef i⟩
    intro Γ hΓ
    by_contra hne
    apply hΓ
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    rintro rfl
    exact hne ⟨i, rfl⟩

private theorem exists_pos_lower_bound {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (δ : ℝ) (hδ : 0 < δ) : ∃ m : ℝ, 0 < m ∧ m ≤ δ ∧ ∀ i, m ≤ g i := by
  classical
  let h : Option ι → ℝ := fun o => o.elim δ g
  obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨none, Finset.mem_univ _⟩ h
  refine ⟨Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ h, ?_, ?_, ?_⟩
  · rw [ho]; cases o <;> simp [h, hδ, hg]
  · exact Finset.inf'_le h (Finset.mem_univ none)
  · intro i; exact Finset.inf'_le h (Finset.mem_univ (some i))

private theorem exists_nbhd_data {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : MMP.Fourfold.IsQFactorial sX) {n : ℕ} {K : Divisor X} {A : QDivisor X}
    (hA0 : ∀ P, 0 ≤ A P) {C : Set (RDivisor X)} (hC : RDivisor.IsRationalPolytope C)
    (hCA : ∀ Δ ∈ C, ∀ P, (A P : ℝ) ≤ Δ P) (hne : C.Nonempty)
    (hklt : ∀ Δ ∈ C, IsKawamataLogTerminal sX n K Δ) :
    ∃ (r : ℕ) (E : Fin r → Mori.PrimeDivisor X) (ρ : ℝ) (C' : Set (RDivisor X)),
      Function.Injective E ∧ 0 < ρ ∧ RDivisor.IsRationalPolytope C' ∧
      (∀ D ∈ C, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
      (∀ Δ' ∈ C', IsKawamataLogTerminal sX n K Δ' ∧ (∀ P, (A P : ℝ) / 2 ≤ Δ' P) ∧
         ∀ Γ, Δ'.coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
      (∀ Δ ∈ C, ∀ Δ' : RDivisor X, 0 ≤ Δ' → (∀ Γ, Δ'.coeff Γ ≠ 0 → Γ ∈ Set.range E) →
         (∀ P, |Δ' P - Δ P| < ρ) → Δ' ∈ C') := by
  classical
  have hC' := hC
  obtain ⟨r, E, hE, hsupp, hpoly⟩ := hC
  have hcomp := isCompact_of_isRationalPolytope' hpoly
  obtain ⟨δ, hδ, hδk⟩ := exists_uniform_klt_radius hX hsupp hcomp hklt
  obtain ⟨m, hm, hmδ, hmg⟩ := exists_pos_lower_bound
    (fun i : Fin r => if 0 < (A (E i) : ℝ) then (A (E i) : ℝ) / 2 else 1)
    (fun i => by split_ifs with h
                 · linarith
                 · norm_num) δ hδ
  obtain ⟨q, hq0, hqm⟩ := exists_rat_btwn hm
  have hnbhd := isRationalPolytope_nbhd hE hsupp hpoly (fun P => A P / 2) q (by exact_mod_cast hq0.le)
  obtain ⟨Δ₀, hΔ₀⟩ := hne
  have hAzero : ∀ P, P ∉ Set.range E → (A P : ℝ) = 0 := by
    intro P hP
    have h1 : Δ₀ P = 0 := by
      by_contra h
      exact hP (hsupp Δ₀ hΔ₀ P h)
    have h2 := hCA Δ₀ hΔ₀ P
    have h3 : (0 : ℝ) ≤ A P := by exact_mod_cast hA0 P
    rw [h1] at h2
    linarith
  refine ⟨r, E, q, _, hE, hq0, hnbhd, hsupp, ?_, ?_⟩
  · rintro Δ' ⟨hs, ha, Δ, hΔ, hclose⟩
    have hA2 : ∀ P, (A P : ℝ) / 2 ≤ Δ' P := by
      intro P
      by_cases hP : P ∈ Set.range E
      · obtain ⟨i, rfl⟩ := hP
        have := ha i
        simpa [DivisorWithCoeffs.coeff_apply] using this
      · have h1 : Δ' P = 0 := by
          by_contra h
          exact hP (hs P h)
        rw [h1, hAzero P hP]; norm_num
    have h0 : 0 ≤ Δ' := fun P => by
      show (0 : ℝ) ≤ Δ' P
      have := hA2 P
      have h3 : (0 : ℝ) ≤ A P := by exact_mod_cast hA0 P
      linarith
    refine ⟨hδk Δ hΔ Δ' h0 hs fun i => lt_of_le_of_lt (hclose i) (hqm.trans_le hmδ), hA2, hs⟩
  · intro Δ hΔ Δ' h0 hs hlt
    refine ⟨hs, fun i => ?_, Δ, hΔ, fun i => (hlt (E i)).le⟩
    have h1 := hlt (E i)
    have h2 := hCA Δ hΔ (E i)
    have h3 : (0 : ℝ) ≤ A (E i) := by exact_mod_cast hA0 (E i)
    have h4 : ((A (E i) / 2 : ℚ) : ℝ) = (A (E i) : ℝ) / 2 := by push_cast; ring
    rw [DivisorWithCoeffs.coeff_apply]
    show ((A (E i) / 2 : ℚ) : ℝ) ≤ Δ' (E i)
    rw [h4]
    by_cases hpos : 0 < (A (E i) : ℝ)
    · have := hmg i
      simp only [hpos, if_true] at this
      have h5 := (abs_lt.1 h1).1
      linarith
    · have : (A (E i) : ℝ) = 0 := le_antisymm (not_lt.1 hpos) h3
      rw [this]
      have := h0 (E i)
      simpa using this

/-- The `ℝ`-divisors supported on `E₁, …, E_r` form a rational affine subspace. -/
private theorem isRationalAffineSubspace_supported {X : Scheme.{0}} {r : ℕ}
    {E : Fin r → Mori.PrimeDivisor X} (hE : Function.Injective E) :
    RDivisor.IsRationalAffineSubspace
      {D : RDivisor X | ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E} := by
  classical
  refine ⟨r, 0, fun i => Finsupp.single (E i) 1, ?_⟩
  have hc : ∀ (t : Fin r → ℝ) (Γ : Mori.PrimeDivisor X),
      (∑ x, t x • QDivisor.toRDivisor (Finsupp.single (E x) (1 : ℚ)) : RDivisor X) Γ =
        ∑ x, if E x = Γ then t x else 0 := by
    intro t Γ
    simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (QDivisor.toRDivisor (Finsupp.single (E x) (1 : ℚ)) : RDivisor X) Γ =
        if E x = Γ then 1 else 0 := by
      rw [← DivisorWithCoeffs.coeff_apply, QDivisor.coeff_toRDivisor]
      by_cases h : E x = Γ
      · subst h; simp [DivisorWithCoeffs.coeff_single_self]
      · simp [DivisorWithCoeffs.coeff_single_of_ne h, h]
    rw [this]; split_ifs <;> simp
  ext D
  simp only [Set.mem_setOf_eq, Set.mem_range, map_zero, zero_add]
  constructor
  · intro hD
    refine ⟨fun i => D (E i), ?_⟩
    ext Γ
    rw [DivisorWithCoeffs.coeff_apply, hc]
    by_cases hΓ : Γ ∈ Set.range E
    · obtain ⟨j, rfl⟩ := hΓ
      rw [Finset.sum_eq_single j]
      · simp; rfl
      · intro i _ hij
        rw [if_neg (fun h => hij (hE h))]
      · simp
    · rw [Finset.sum_eq_zero]
      · by_contra hne
        exact hΓ (hD Γ (Ne.symm hne))
      · intro i _
        rw [if_neg (fun h => hΓ ⟨i, h⟩)]
  · rintro ⟨t, rfl⟩ Γ hΓ
    by_contra hn
    apply hΓ
    rw [DivisorWithCoeffs.coeff_apply, hc]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (fun h => hn ⟨i, h⟩)]

end PolytopePC

section RatMapPC

variable {X Y Z W : Scheme.{u}}

private theorem partialMap_compHom_comp_pc (g : X.PartialMap Y) (f : Y ⟶ Z) (h : Z ⟶ W) :
    (g.compHom f).compHom h = g.compHom (f ≫ h) := by
  cases g
  simp [Scheme.PartialMap.compHom]

private theorem rationalMap_compHom_comp_pc (ψ : X.RationalMap Y) (f : Y ⟶ Z) (h : Z ⟶ W) :
    (ψ.compHom f).compHom h = ψ.compHom (f ≫ h) := by
  obtain ⟨g, rfl⟩ := Scheme.RationalMap.exists_rep ψ
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap, partialMap_compHom_comp_pc]

private theorem rationalMap_compHom_id_pc (ψ : X.RationalMap Y) : ψ.compHom (𝟙 Y) = ψ := by
  obtain ⟨g, rfl⟩ := Scheme.RationalMap.exists_rep ψ
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.PartialMap.compHom_id]

private theorem rationalMap_compHom_inv_pc (ψ : X.RationalMap Y) (η : Y ≅ Z) :
    (ψ.compHom η.hom).compHom η.inv = ψ := by
  rw [rationalMap_compHom_comp_pc, Iso.hom_inv_id, rationalMap_compHom_id_pc]

end RatMapPC

section PDPC

variable {A B : Scheme.{u}}

/-- The isomorphism of posets of points (for the specialization order) induced by an
isomorphism of schemes. -/
private noncomputable def isoOrderIso_pc (η : A ≅ B) : A ≃o B :=
  { toEquiv := (Scheme.homeoOfIso η).toEquiv
    map_rel_iff' := fun {a b} => (Scheme.homeoOfIso η).isInducing.specializes_iff }

private theorem isoOrderIso_apply_pc (η : A ≅ B) (x : A) : isoOrderIso_pc η x = η.hom x := rfl

private theorem coheight_iso_pc (η : A ≅ B) (x : A) :
    Order.coheight (η.hom x) = Order.coheight x := by
  rw [← isoOrderIso_apply_pc]
  exact Order.coheight_orderIso _ x

/-- The prime divisor of `B` with generic point the image of the generic point of `P`. -/
private noncomputable def pdMap_pc (η : A ≅ B) (P : Mori.PrimeDivisor A) : Mori.PrimeDivisor B :=
  AlgebraicGeometry.PrimeDivisor.ofCoheightOne (η.hom P.genericPoint)
    ((coheight_iso_pc η _).trans P.coheight_genericPoint)

private theorem pdMap_genericPoint_pc (η : A ≅ B) (P : Mori.PrimeDivisor A) :
    (pdMap_pc η P).genericPoint = η.hom P.genericPoint :=
  AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _

private theorem pdMap_symm_pc (η : A ≅ B) (P : Mori.PrimeDivisor A) :
    pdMap_pc η.symm (pdMap_pc η P) = P := by
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  change (pdMap_pc η.symm (pdMap_pc η P)).genericPoint = P.genericPoint
  rw [pdMap_genericPoint_pc, pdMap_genericPoint_pc]
  change (η.hom ≫ η.inv) P.genericPoint = P.genericPoint
  rw [Iso.hom_inv_id]; rfl

end PDPC

section TPDPC

variable {X A B : Scheme.{u}}

private theorem coe_transform_eq_closure_singleton_pc [IsReduced X]
    [IsSeparated (A ↘ ⊤_ Scheme)] {φ : X.RationalMap A} (g' : X.PartialMap A)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X)
    (hP : P.genericPoint ∈ g'.domain) :
    (MMP.Mori.RationalMap.transform φ P.idealSheaf.support : Set A) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hZ : closure ((P.idealSheaf.support : Set X) ∩ g'.domain) = P.idealSheaf.support := by
    refine le_antisymm ?_ ?_
    · exact closure_minimal Set.inter_subset_left P.idealSheaf.support.isClosed
    · change P.support ⊆ _
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact closure_mono
        (Set.singleton_subset_iff.mpr ⟨Positivity.PrimeDivisor.genericPoint_mem_support' P, hP⟩)
  rw [← MMP.Positivity.closure_image_eq_transform g' hg' _ hZ, TopologicalSpace.Closeds.coe_closure]
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro _ ⟨q, hq, rfl⟩
    have hq' : P.genericPoint ⤳ g'.domain.ι q := by
      have : g'.domain.ι q ∈ P.support := hq
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
      exact specializes_iff_mem_closure.mpr this
    have h1 := (g'.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
      (x := ⟨P.genericPoint, hP⟩)).mp (by rw [Scheme.Opens.ι_apply]; exact hq')
    exact specializes_iff_mem_closure.mp (h1.map g'.hom.continuous)
  · exact Set.singleton_subset_iff.mpr
      ⟨⟨P.genericPoint, hP⟩, Positivity.PrimeDivisor.genericPoint_mem_support' P, rfl⟩

private theorem tpd_genericPoint_eq_pc [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    {φ : X.RationalMap A} {P : Mori.PrimeDivisor X}
    {E : Mori.PrimeDivisor A} (h : Mori.RationalMap.transformPrimeDivisor φ P = some E)
    (g' : X.PartialMap A) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain) :
    E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩ := by
  have h1 := Mori.RationalMap.support_transformPrimeDivisor h
  rw [coe_transform_eq_closure_singleton_pc g' hg' P hP,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  exact (inseparable_iff_closure_eq.2 h1).eq

/-- If a representative sends the generic point of `P` to that of `E`, the strict transform of
`P` is `E`. -/
private theorem tpd_eq_some_of_genericPoint_eq_pc [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    {φ : X.RationalMap A} {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor A}
    (g' : X.PartialMap A) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain)
    (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [coe_transform_eq_closure_singleton_pc g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

private theorem tpd_compHom_some_pc [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    [IsSeparated (B ↘ ⊤_ Scheme)] {ψ : X.RationalMap A} {P : Mori.PrimeDivisor X}
    {F : Mori.PrimeDivisor A} (h : Mori.RationalMap.transformPrimeDivisor ψ P = some F)
    (η : A ≅ B) :
    Mori.RationalMap.transformPrimeDivisor (ψ.compHom η.hom) P = some (pdMap_pc η F) := by
  obtain ⟨hdef, -⟩ := Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h
  obtain ⟨g', hg'P, hg'⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  have hη := tpd_genericPoint_eq_pc h g' hg' hg'P
  refine tpd_eq_some_of_genericPoint_eq_pc (g'.compHom η.hom) ?_ hg'P ?_
  · rw [Scheme.RationalMap.compHom_toRationalMap, hg']
  · rw [pdMap_genericPoint_pc, hη]
    rfl

private theorem tpd_compHom_pc [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    [IsSeparated (B ↘ ⊤_ Scheme)] (ψ : X.RationalMap A) (P : Mori.PrimeDivisor X) (η : A ≅ B) :
    Mori.RationalMap.transformPrimeDivisor (ψ.compHom η.hom) P =
      (Mori.RationalMap.transformPrimeDivisor ψ P).map (pdMap_pc η) := by
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ P with _ | F
  · rcases h' : Mori.RationalMap.transformPrimeDivisor (ψ.compHom η.hom) P with _ | F'
    · rfl
    · exfalso
      have := tpd_compHom_some_pc h' η.symm
      rw [Iso.symm_hom, rationalMap_compHom_inv_pc] at this
      rw [h] at this
      exact absurd this (by simp)
  · rw [tpd_compHom_some_pc h η]
    rfl

private theorem tpd_hom_pc [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    (η : X ≅ A) (P : Mori.PrimeDivisor X) :
    Mori.RationalMap.transformPrimeDivisor η.hom.toRationalMap P = some (pdMap_pc η P) :=
  tpd_eq_some_of_genericPoint_eq_pc η.hom.toPartialMap rfl trivial
    (by rw [pdMap_genericPoint_pc]; rfl)

end TPDPC

section DivTPC

variable {X A B : Scheme.{u}} {R : Type*} [AddCommMonoid R]

/-- The push-forward of divisors along an isomorphism. -/
private noncomputable def pdPush_pc (η : A ≅ B) :
    DivisorWithCoeffs R A →+ DivisorWithCoeffs R B :=
  DivisorWithCoeffs.mapPrimeDivisors (fun P => some (pdMap_pc η P))

private theorem pdPush_single_pc (η : A ≅ B) (P : Mori.PrimeDivisor A) (r : R) :
    pdPush_pc η (Finsupp.single P r) = Finsupp.single (pdMap_pc η P) r :=
  DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some
    (φ := fun P => some (pdMap_pc η P)) (D := P) (E := pdMap_pc η P) rfl r

private theorem pdPush_symm_pc (η : A ≅ B) (D : DivisorWithCoeffs R A) :
    pdPush_pc η.symm (pdPush_pc η D) = D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single P r => rw [pdPush_single_pc, pdPush_single_pc, pdMap_symm_pc]

private theorem transformDivisor_hom_pc [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    (η : X ≅ A) (D : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor η.hom.toRationalMap D = pdPush_pc η D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single P r =>
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some (tpd_hom_pc η P), pdPush_single_pc]

private theorem transformDivisor_compHom_iso_pc [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    [IsSeparated (B ↘ ⊤_ Scheme)] (ψ : X.RationalMap A) (η : A ≅ B)
    (D : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor (ψ.compHom η.hom) D =
      pdPush_pc η (Mori.RationalMap.transformDivisor ψ D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single P r =>
    rw [Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single,
      tpd_compHom_pc]
    rcases Mori.RationalMap.transformPrimeDivisor ψ P with _ | F
    · simp
    · simp [pdPush_single_pc]

end DivTPC

section CartierPC

/-- The pull-back of a divisor along the identity is the divisor itself. -/
private theorem isPullback_id_pc {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (M : Divisor X)
    (hB : ∀ Z : irreducibleComponents X, (𝟙 X : X ⟶ X) (componentGenericPoint X Z) ∉ M.supp) :
    M.IsPullback (𝟙 X) hB M := by
  intro U φ hφ E hE
  have hmem := E.map_componentGenericPoint_mem (𝟙 X) hE
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hmem (hB E.component)
    (isGenericPoint_componentGenericPoint X E.component).mem
  rw [pullbackComponent_eq hB hφ hmem (isGenericPoint_componentGenericPoint X E.component).mem a
    ha]
  rw [hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  change (φ : RationalFunctions X) E.component = _
  rw [← ha]
  unfold stalkToRationalFunctions
  simp [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- An `ℝ`-divisor pulled back along the identity. -/
private theorem isRCartierPullback_id_pc {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    {D : RDivisor X} (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    MMP.Flips.IsRCartierPullback (𝟙 X) D D :=
  ⟨m, r, L, L, hL, hD, fun j => ⟨fun Z =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 X) (L j) Z,
    isPullback_id_pc (L j) _⟩, hD⟩

private theorem isSeparated_terminal_of_pc {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) : IsSeparated (X ↘ ⊤_ Scheme) := by
  haveI := hX.1.toIsSeparated
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- The `ℝ`-Cartier divisor `D₀` on `A` corresponds to `η_* D₀` on `B`: the latter pulls back to
the former, and conversely. -/
private theorem rcartier_iso_pc {k : Type u} [Field k] {A B : Scheme.{u}}
    [IsIntegral A] [IsLocallyNoetherian A] [IsNormal A]
    [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]
    {sA : A ⟶ Spec (.of k)} {sB : B ⟶ Spec (.of k)}
    (hA : IsNormalVariety k sA) (hB : IsNormalVariety k sB) (η : A ≅ B)
    (hs : η.hom ≫ sB = sA) {D₀ : RDivisor A} (hc : MMP.Flips.IsCartierCombination D₀) :
    MMP.Flips.IsRCartierPullback η.inv D₀ (pdPush_pc η D₀) ∧
      MMP.Flips.IsRCartierPullback η.hom (pdPush_pc η D₀) D₀ := by
  haveI : QuasiCompact sA := hA.1.toQuasiCompact
  haveI : QuasiCompact sB := hB.1.toQuasiCompact
  haveI : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace sA
  haveI : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  haveI := isSeparated_terminal_of_pc hA
  haveI := isSeparated_terminal_of_pc hB
  haveI : IsReduced A := inferInstance
  obtain ⟨D, hD, -⟩ := MMP.Flips.existsUnique_isRCartierPullback η.inv hc
  have hsB : η.inv ≫ sA = sB := by rw [← hs]; simp
  have hBn : IsNormalVariety k (η.inv ≫ sA) := hsB ▸ hB
  have h1 := MMP.Flips.transformDivisor_of_isRCartierPullback hA hBn
    (isBirationalMorphism_of_isIso η.inv) hD
  have h2 : Mori.RationalMap.transformDivisor η.inv.toRationalMap D = pdPush_pc η.symm D :=
    transformDivisor_hom_pc η.symm D
  have h3 : pdPush_pc η D₀ = D := by
    have := pdPush_symm_pc η.symm D
    rw [Iso.symm_symm_eq] at this
    rw [← h1, h2]
    exact this
  rw [h3]
  refine ⟨hD, ?_⟩
  obtain ⟨m, r, L, hL, hDe⟩ := hc
  have hid := isRCartierPullback_id_pc hL (D := D₀) hDe
  exact (MMP.Flips.IsRCartierPullback.comp_iff hD (g := η.hom) (G' := D₀)).1
    (by rw [Iso.hom_inv_id]; exact hid)

end CartierPC

section SmallModelPC

private theorem pdPush_apply_pc {A B : Scheme.{u}} {R : Type*} [AddCommMonoid R] (η : A ≅ B)
    (D : DivisorWithCoeffs R A) (Q : Mori.PrimeDivisor B) :
    pdPush_pc η D Q = D (pdMap_pc η.symm Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h₁ h₂ =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, h₁, h₂]
  | single P r =>
    rw [pdPush_single_pc]
    have key : pdMap_pc η P = Q ↔ P = pdMap_pc η.symm Q :=
      ⟨fun h => by rw [← h, pdMap_symm_pc],
        fun h => by
          rw [h]
          have := pdMap_symm_pc η.symm Q
          rwa [Iso.symm_symm_eq] at this⟩
    simp only [Finsupp.single_apply, key]

private theorem pdPush_topIso_eq_restrictOpen_pc {Z : Scheme.{0}} {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R Z) :
    pdPush_pc (Scheme.topIso Z).symm D = D.restrictOpen ⊤ := by
  refine Finsupp.ext fun Q => ?_
  change _ = (D.restrictOpen ⊤).coeff Q
  rw [DivisorWithCoeffs.coeff_restrictOpen, pdPush_apply_pc]
  change D (pdMap_pc (Scheme.topIso Z).symm.symm Q) = D.coeff _
  congr 1

/-- **Klt is inherited by the open subset `⊤`**, as needed for the `ℚ`-factorial crepant model:
if `ψ : X ⤏ Z` is a weak log canonical model of a klt pair, the pair `(Z, ψ_* Δ)` restricted to
the open subscheme `⊤` is klt. -/
private theorem klt_restrict_top {n : ℕ} {X Z U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    {π : X ⟶ U} {πZ : Z ⟶ U} {K : Divisor X}
    {Δ : RDivisor X} {ψ : X.RationalMap Z} [Nonempty (⊤ : Z.Opens)]
    (hΔ : IsKawamataLogTerminal sX n K Δ) (hZn : IsNormalVariety ℂ sZ)
    (hψ : RationalMap.IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ) :
    haveI : IsNoetherian Z := {}
    haveI : CompactSpace (⊤ : Z.Opens) :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    IsKawamataLogTerminal ((⊤ : Z.Opens).ι ≫ sZ) n
      ((Mori.RationalMap.transformDivisor ψ K).restrictOpen ⊤)
      ((Mori.RationalMap.transformDivisor ψ Δ).restrictOpen ⊤) := by
  classical
  haveI : IsNoetherian Z := {}
  haveI : CompactSpace (⊤ : Z.Opens) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  let ι₀ : Z ≅ (⊤ : Z.Opens).toScheme := (Scheme.topIso Z).symm
  have hs : ι₀.hom ≫ ((⊤ : Z.Opens).ι ≫ sZ) = sZ := by simp [ι₀, Scheme.topIso_hom]
  have hπ : ι₀.hom ≫ ((⊤ : Z.Opens).ι ≫ πZ) = πZ := by simp [ι₀, Scheme.topIso_hom]
  have hO := (RationalMap.isWeakLogCanonicalModel_compHom_iff (ψ₀ := ψ) ι₀ hπ hs).1 hψ
  have hZnO : IsNormalVariety ℂ ((⊤ : Z.Opens).ι ≫ sZ) := hZn.restrictOpen ⊤
  haveI : IsIntegral (⊤ : Z.Opens).toScheme := hZnO.1.toIsIntegral
  haveI : LocallyOfFiniteType ((⊤ : Z.Opens).ι ≫ sZ) := hZnO.1.toLocallyOfFiniteType
  haveI := isSeparated_terminal_of_pc hZn
  haveI := isSeparated_terminal_of_pc hZnO
  have hkO := hO.isNonPositive.isKawamataLogTerminal_transformDivisor hΔ hZnO
  rw [transformDivisor_compHom_iso_pc, transformDivisor_compHom_iso_pc,
    pdPush_topIso_eq_restrictOpen_pc, pdPush_topIso_eq_restrictOpen_pc] at hkO
  exact hkO

private theorem isDominant_of_isBirational_pc {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (h : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := h
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom

/-- **A `ℚ`-factorial small crepant model of the target of a weak log canonical model.** Assume
`ExistenceOfLogTerminalModels n`. If `ψ : X ⤏ Z` is a weak log canonical model of a klt pair
`K + Δ` over `U`, there are a `ℚ`-factorial normal projective variety `Z'` and a projective
birational morphism `ν : Z' ⟶ Z` mapping every prime divisor onto a prime divisor, such that the
lift `ψ' : X ⤏ Z'` of `ψ` is again a weak log canonical model of `K + Δ`. -/
private theorem exists_qfactorial_small_model
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n)
    {U X Z : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Z] [IsNormal Z]
    (hU : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U} {πZ : Z ⟶ U}
    (hπs : π ≫ sU = sX) (hπZs : πZ ≫ sU = sZ)
    {K : Divisor X} {Δ : RDivisor X} {ψ : X.RationalMap Z}
    (hΔ : IsKawamataLogTerminal sX n K Δ)
    (hψ : RationalMap.IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ) :
    ∃ (Z' : Scheme.{0}) (_ : IsLocallyNoetherian Z') (_ : IsNormal Z') (_ : IsIntegral Z')
      (_ : CompactSpace Z') (sZ' : Z' ⟶ Spec (.of ℂ)) (ν : Z' ⟶ Z) (ψ' : X.RationalMap Z')
      (hν : IsBirationalMorphism ν),
      ν ≫ sZ = sZ' ∧ Mori.IsProjectiveVariety ℂ sZ' ∧ Fourfold.IsQFactorial sZ' ∧
      IsGrothendieckProjective ν ∧
      (∀ Q' : Mori.PrimeDivisor Z', ∃ Q : Mori.PrimeDivisor Z, Q.genericPoint = ν Q'.genericPoint) ∧
      ψ'.compHom ν = ψ ∧
      RationalMap.IsWeakLogCanonicalModel sX sZ' π (ν ≫ πZ) n K Δ ψ' ∧
      IsRCartierPullback ν (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))
        (birationalInverseTransform ν hν
          (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))) ∧
      Mori.RationalMap.transformDivisor ψ' (Divisor.toRDivisor K + Δ) =
        birationalInverseTransform ν hν
          (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ)) := by
  classical
  have hbc := hψ.isNonPositive.isBirationalContractionOver
  have hZq := hψ.isQuasiProjectiveVariety_target
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ := hZq.toIsVariety
  have hZn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI := hZv.toIsSeparated
  haveI : Z.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sZ]; infer_instance⟩
  have hZp : Mori.IsProjectiveVariety ℂ sZ :=
    Mori.IsProjectiveVariety.of_isProjective hU hbc.isGrothendieckProjective_target hπZs
  have hkltZ : IsKawamataLogTerminal sZ n (Mori.RationalMap.transformDivisor ψ K)
      (Mori.RationalMap.transformDivisor ψ Δ) :=
    hψ.isNonPositive.isKawamataLogTerminal_transformDivisor hΔ hZn
  haveI : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z, trivial⟩⟩
  obtain ⟨Y, hYI, hYLN, hYN, hYC, sY, hYLF, y, hys, hYp, hYQ, hyp, hyb, KY, Γ, hKY, hkltY, hnef,
    hΓ, hmaps, -⟩ :=
    ExistenceOfLogTerminalModels.exists_isQFactorial_crepant_model hC sZ hZp ⊤
      (Mori.RationalMap.transformDivisor ψ K) hkltZ.2.1 (Mori.RationalMap.transformDivisor ψ Δ)
      (fun _ _ => trivial) (klt_restrict_top hΔ hZn hψ)
  haveI := hYI
  haveI := hYLN
  haveI := hYN
  haveI := hYC
  haveI := hYLF
  have hYv : IsNormalVariety ℂ sY := hkltY.1.isNormalVariety
  haveI : IsProper y := hyp.isProper
  haveI : IsDominant y := hyb.isDominant
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) :=
    Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hZn
  have hνQ' : ∀ Q' : Mori.PrimeDivisor Y, ∃ Q : Mori.PrimeDivisor Z,
      Q.genericPoint = y Q'.genericPoint := fun Q' => hmaps Q' trivial
  have hνQ : ∀ Q' : Mori.PrimeDivisor Y, ∃ Q : Mori.PrimeDivisor Z,
      Mori.RationalMap.transformPrimeDivisor (X := Y) y.toRationalMap Q' = some Q := fun Q' => by
    obtain ⟨Q, hQ⟩ := hνQ' Q'
    exact ⟨Q, (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff y Q' Q).2 hQ.symm⟩
  have hψb : Mori.RationalMap.IsBirational ψ := hbc.isBirational
  haveI hψdom : ψ.IsDominant := isDominant_of_isBirational_pc hψb
  have hψ'y : (ψ.comp (Mori.RationalMap.IsBirational.inverse hyb)).compHom y = ψ := by
    rw [Scheme.RationalMap.comp_compHom ψ _ y,
      Mori.RationalMap.IsInverse.compHom_eq_id hyb.isInverse_inverse, Scheme.RationalMap.comp_id]
  have hD : IsCartierCombination
      (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ)) := by
    obtain ⟨m, r, L, hL, hD, -⟩ := id hψ.isRelativelyNef
    exact ⟨m, r, L, hL, hD⟩
  have hYq : IsNormalVariety ℂ (y ≫ sZ) := hys ▸ hYv
  have hne : ∀ P' : Mori.PrimeDivisor Y,
      Mori.RationalMap.transformPrimeDivisor (X := Y) y.toRationalMap P' ≠ none := fun P' => by
    obtain ⟨Q, hQ⟩ := hνQ P'
    rw [hQ]; exact Option.some_ne_none _
  have hcrep : IsRCartierPullback y
      (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))
      (birationalInverseTransform y hyb
        (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))) := by
    have := isRCartierPullback_add_birationalInverseTransform hZn hYq hyb hne
      (K := (0 : Divisor Z)) (K' := (0 : Divisor Y)) (map_zero _)
      (Θ := Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))
      (by rw [map_zero, zero_add]; exact hD)
    rwa [map_zero, zero_add, map_zero, zero_add] at this
  have hwlc := RationalMap.IsWeakLogCanonicalModel.of_compHom hU hπs hπZs hψ hys hyp hyb hνQ hcrep
    hψ'y
  refine ⟨Y, hYLN, hYN, hYI, hYC, sY, y, ψ.comp (Mori.RationalMap.IsBirational.inverse hyb), hyb,
    hys, hYp, hYQ, hyp, hνQ', hψ'y, hwlc, hcrep, ?_⟩
  exact RationalMap.transformDivisor_comp_inverse_eq_birationalInverseTransform ψ hyb hνQ' _

end SmallModelPC

section KltFactsPC

private theorem isLogCanonical_of_klt_pc {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (h : IsKawamataLogTerminal sX n K Δ) :
    IsLogCanonical sX n K Δ :=
  (isLogCanonical_iff_logDiscrepancy sX n K Δ).2
    ⟨h.1, h.2.1, h.2.2.1, fun F hF b hb => (h.2.2.2 F hF b hb).le⟩

private theorem isLogPair_of_klt_pc {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (h : IsKawamataLogTerminal sX n K Δ) :
    IsLogPair sX Δ :=
  ⟨h.1.isNormalVariety, DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (h.1.isBoundary P).1,
    n, K, h.2.1, h.2.2.1⟩

private theorem transformDivisor_id_pc {X : Scheme.{0}} {R : Type*} [AddCommMonoid R]
    [IsReduced X] [IsSeparated (X ↘ ⊤_ Scheme)] (D : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor (Scheme.Hom.toRationalMap (𝟙 X)) D = D := by
  have h := transformDivisor_hom_pc (Iso.refl X) D
  rw [Iso.refl_hom] at h
  rw [h]
  refine Finsupp.ext fun Q => ?_
  rw [pdPush_apply_pc]
  congr 1
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  exact (pdMap_genericPoint_pc (Iso.refl X).symm Q).trans rfl

/-- **The coefficients of a klt boundary are `< 1`.** -/
private theorem klt_coeff_lt_one_pc {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (h : IsKawamataLogTerminal sX n K Δ)
    (P : Mori.PrimeDivisor X) : Δ.coeff P < 1 := by
  have hXn : IsNormalVariety ℂ sX := h.1.isNormalVariety
  haveI := isSeparated_terminal_of_pc hXn
  have hX1 : IsNormalVariety ℂ (𝟙 X ≫ sX) := by rw [Category.id_comp]; exact hXn
  have hb1 : IsBirationalMorphism (𝟙 X) := isBirationalMorphism_of_isIso (𝟙 X)
  have hK' : K.IsCanonicalDivisor (𝟙 X ≫ sX) n := by rw [Category.id_comp]; exact h.2.1
  have hpush : Mori.RationalMap.transformDivisor (Scheme.Hom.toRationalMap (𝟙 X)) K = K :=
    transformDivisor_id_pc K
  have hpb : IsRCartierPullback (𝟙 X) (Divisor.toRDivisor K + Δ) (Divisor.toRDivisor K + Δ) := by
    obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (𝟙 X) h.2.2.1
    have : G = Divisor.toRDivisor K + Δ := Finsupp.ext fun E =>
      MMP.Fourfold.coeff_eq_of_isRCartierPullback E E rfl hG
    rwa [this] at hG
  exact h.coeff_lt_one_of_isRCartierPullback (𝟙 X) hX1 hb1 hK' hpush hpb P

private theorem reducedPart_eq_zero_of_klt_pc {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (h : IsKawamataLogTerminal sX n K Δ) :
    reducedPart Δ = 0 := by
  ext P
  have h1 := klt_coeff_lt_one_pc h P
  have h0 := (h.1.isBoundary P).1
  simp [DivisorWithCoeffs.roundDown]
  exact ⟨h0, h1⟩

end KltFactsPC

section AmpleStepPC

/-- **An ample model near a klt boundary** (BCHM, proof of Lemma 7.2, Step 5). Let `ψ' : X ⤏ Z'`
be a weak log canonical model of the klt pair `K + Δ` with `Z'` `ℚ`-factorial, and suppose every
`ℝ`-divisor on `X` is numerically equivalent over `U` to a combination of components of `Δ`.
Then there are boundaries `Δ'`, supported on the components of `Δ` and within `ρ` of `Δ`, for which
`ψ'` is an ample model of `K + Δ'`. -/
private theorem exists_ample_nbhd {n : ℕ} {U X Z' : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    {sX : X ⟶ Spec (.of ℂ)} {sZ' : Z' ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsLocallyNoetherian Z'] [IsNormal Z'] [CompactSpace Z']
    {π : X ⟶ U} {πZ' : Z' ⟶ U} [IsDominant π] {K : Divisor X} {Δ : RDivisor X}
    {ψ' : X.RationalMap Z'}
    (hXq : Fourfold.IsQFactorial sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hπ : π ≫ sU = sX) (hπZ' : πZ' ≫ sU = sZ') (hZ'q : Fourfold.IsQFactorial sZ')
    (hΔ : IsKawamataLogTerminal sX n K Δ)
    (hB : ∀ D : RDivisor X, ∃ B' : RDivisor X, B'.support ⊆ Δ.support ∧
      IsWeilNumericallyEquivalentOver ℂ sX π D B')
    (hψ' : RationalMap.IsWeakLogCanonicalModel sX sZ' π πZ' n K Δ ψ')
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Δ' : RDivisor X, (∀ P, |Δ' P - Δ P| < ρ) ∧ 0 ≤ Δ' ∧ Δ'.support ⊆ Δ.support ∧
      IsLogCanonical sX n K Δ' ∧ IsLogPair sX Δ' ∧
      (Divisor.toRDivisor K + Δ').IsPseudoEffectiveOver π ∧
      ∃ H : RDivisor Z', RationalMap.IsAmpleModel sX sZ' π πZ' ψ' (Divisor.toRDivisor K + Δ') H := by
  classical
  have hdlt := hΔ.isDivisoriallyLogTerminal
  have hred : reducedPart Δ = 0 := reducedPart_eq_zero_of_klt_pc hΔ
  let S : Finset (Mori.PrimeDivisor X) := Δ.support
  let Vsub : Submodule ℝ (RDivisor X) := Finsupp.supported ℝ ℝ (↑S : Set (Mori.PrimeDivisor X))
  let V' : AffineSubspace ℝ (RDivisor X) := Vsub.toAffineSubspace
  haveI : FiniteDimensional ℝ V'.direction := by
    rw [Submodule.toAffineSubspace_direction]
    exact LinearEquiv.finiteDimensional
      (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) (↑S : Set (Mori.PrimeDivisor X))).symm
  have hVmem : ∀ B' : RDivisor X, B' ∈ V' ↔ (↑B'.support : Set (Mori.PrimeDivisor X)) ⊆ ↑S :=
    fun B' => Finsupp.mem_supported ℝ B'
  have hΔB : Δ = Divisor.toRDivisor (reducedPart Δ) + Δ := by rw [hred, map_zero, zero_add]
  have hwl := RationalMap.IsWeakLogCanonicalModel.weakLogCanonicalModelBoundaries_eq_closure hXq
    hXp hUn hUp hπ hπZ' hΔ.2.1 hdlt hΔB hB hψ' hZ'q V'
    (fun B' hB' => (hVmem B').2 (by simpa using hB'))
  have hΔe : Δ.IsEffective :=
    DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (hΔ.1.isBoundary P).1
  have hΔW : Δ ∈ weakLogCanonicalModelBoundaries sX sZ' n K π πZ' ψ'
      (Divisor.toRDivisor (reducedPart Δ)) (V' : Set (RDivisor X)) := by
    refine ⟨⟨⟨?_, isLogPair_of_klt_pc hΔ, isLogCanonical_of_klt_pc hΔ⟩,
      hψ'.isPseudoEffectiveOver hUp hπ⟩, hψ'⟩
    rw [hred, map_zero]
    exact Set.mem_vadd_set.2 ⟨Δ, ⟨(hVmem Δ).2 subset_rfl, hΔe⟩, by simp⟩
  have hcl : (⇑Δ : Mori.PrimeDivisor X → ℝ) ∈ closure ((fun D : RDivisor X =>
      (⇑D : Mori.PrimeDivisor X → ℝ)) '' ampleModelBoundaries sX sZ' n K π πZ' ψ'
      (Divisor.toRDivisor (reducedPart Δ)) (V' : Set (RDivisor X))) := by
    have := hΔW
    rw [hwl] at this
    exact this.2
  let T : Set (Mori.PrimeDivisor X → ℝ) :=
    Set.pi (↑S : Set (Mori.PrimeDivisor X)) fun P => Metric.ball (Δ P) ρ
  have hTopen : IsOpen T := isOpen_set_pi S.finite_toSet fun _ _ => Metric.isOpen_ball
  have hΔT : (⇑Δ : Mori.PrimeDivisor X → ℝ) ∈ T := fun P _ => Metric.mem_ball_self hρ
  obtain ⟨f, hfT, Δ', hΔ'A, rfl⟩ := mem_closure_iff.1 hcl T hTopen hΔT
  obtain ⟨⟨⟨hvadd, hpair, hlc⟩, hpe⟩, H, hH⟩ := hΔ'A
  obtain ⟨B1, ⟨hB1V, hB1e⟩, hB1⟩ := Set.mem_vadd_set.1 hvadd
  rw [hred, map_zero, vadd_eq_add, zero_add] at hB1
  subst hB1
  have hsupp : B1.support ⊆ Δ.support := fun P hP => by
    have := (hVmem B1).1 hB1V (Finset.mem_coe.2 hP)
    exact Finset.mem_coe.1 this
  have hnn : 0 ≤ B1 := fun P => by
    show (0 : ℝ) ≤ B1 P
    exact DivisorWithCoeffs.isEffective_iff_nonneg.1 hB1e P
  refine ⟨B1, fun P => ?_, hnn, hsupp, hlc, hpair, hpe, H, hH⟩
  by_cases hP : P ∈ S
  · have := hfT P (Finset.mem_coe.2 hP)
    rw [Metric.mem_ball, Real.dist_eq] at this
    exact this
  · have h1 : B1 P = 0 := by
      by_contra h
      exact hP (hsupp (Finsupp.mem_support_iff.2 h))
    have h2 : Δ P = 0 := by
      by_contra h
      exact hP (Finsupp.mem_support_iff.2 h)
    rw [h1, h2, sub_zero, abs_zero]
    exact hρ

end AmpleStepPC

section FactorStepPC

/-- A log terminal model is a weak log canonical model. -/
private theorem isWeakLogCanonicalModel_of_isLogTerminalModel_pc {X Y U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ) :
    RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ := by
  obtain ⟨W, p, q, hres, hWl, hWn, pD, qD', hpD, hqD', hle, hexc, -⟩ :=
    h.isNegative.exists_commonResolution
  exact ⟨h.isLogCanonical, h.isQuasiProjectiveVariety_target,
    ⟨h.isNegative.isBirationalContractionOver, W, p, q, hres, hWl, hWn, pD, qD', hpD, hqD', hle,
      hexc⟩, h.isRelativelyNef⟩

/-- **Factoring an ample model through a log terminal model** (BCHM, proof of Lemma 7.2,
Step 7). Let `φ : X ⤏ Y` be a log terminal model of the klt pair `K + Δ'`, with `Δ'` big over `U`,
and `ψ'` an ample model of `K + Δ'`. Then there are a contraction `h : Y ⟶ Z''` over `U`,
`h^* H'' ∼_{ℝ,U} φ_*(K + Δ')`, and an isomorphism `χ : Z' ≅ Z''` over `U` with
`χ ∘ ψ' = h ∘ φ`. -/
private theorem exists_factor_through_ltm {n : ℕ} {U X Y Z' : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sZ' : Z' ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsLocallyNoetherian Z'] [IsNormal Z'] [CompactSpace Z']
    {π : X ⟶ U} {πY : Y ⟶ U} {πZ' : Z' ⟶ U} {K : Divisor X} {Δ' : RDivisor X}
    {φ : X.RationalMap Y} {ψ' : X.RationalMap Z'} {H' : RDivisor Z'}
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY) (hπZ' : πZ' ≫ sU = sZ')
    (hΔ' : IsKawamataLogTerminal sX n K Δ') (hbig : Δ'.IsBigOver π)
    (hltm : RationalMap.IsLogTerminalModel sX sY π πY n K Δ' φ)
    (hψ' : RationalMap.IsAmpleModel sX sZ' π πZ' ψ' (Divisor.toRDivisor K + Δ') H') :
    ∃ (Z'' : Scheme.{0}) (_ : IsLocallyNoetherian Z'') (_ : CompactSpace Z'')
      (_ : IsNormal Z'') (sZ'' : Z'' ⟶ Spec (.of ℂ)) (πZ'' : Z'' ⟶ U) (h : Y ⟶ Z'')
      (G : RDivisor Y) (H'' : RDivisor Z'') (χ : Z' ≅ Z''),
      IsContraction ℂ sZ'' sY h ∧ h ≫ πZ'' = πY ∧ πZ'' ≫ sU = sZ'' ∧
      IsGrothendieckProjective πZ'' ∧ IsRCartierPullback h H'' G ∧
      RDivisor.RLinearlyEquivalentOver πY
        (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ')) G ∧
      χ.hom ≫ πZ'' = πZ' ∧ ψ'.compHom χ.hom = φ.compHom h := by
  have hwlc := isWeakLogCanonicalModel_of_isLogTerminalModel_pc hltm
  obtain ⟨Z'', hZl, hZc, hZn, sZ'', πZ'', h, H'', G, hcontr, hhπ, hpb, hlin, hamp⟩ :=
    RationalMap.IsWeakLogCanonicalModel.exists_isAmpleModel_compHom hUn hUp hπ hΔ' hbig hwlc
  haveI := hZl
  haveI := hZc
  haveI := hZn
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hUp hbig.1 hπ
  haveI : IsDominant h := ⟨(IsContraction.surjective hcontr).denseRange⟩
  have hπZ'' : πZ'' ≫ sU = sZ'' :=
    ext_of_isDominant h (by rw [hcontr.comp_eq, ← Category.assoc, hhπ, hπY])
  obtain ⟨χ, hχπ, hχ⟩ := RationalMap.IsAmpleModel.exists_iso hXp hUp hπ hπZ' hπZ'' hψ' hamp
  exact ⟨Z'', hZl, hZc, hZn, sZ'', πZ'', h, G, H'', χ, hcontr, hhπ, hπZ'', hamp.isGrothendieckProjective,
    hpb, hlin, hχπ, hχ⟩

end FactorStepPC

section BackToZPC

/-- **Back to `Z`** (BCHM, proof of Lemma 7.2, Step 8). Let `ν : Z' ⟶ Z` be a small birational
morphism with `ψ'` the lift of the weak log canonical model `ψ`, and `ι : Z' ≅ Z₂` an isomorphism
over `U`. Then `θ = ν ∘ ι⁻¹ : Z₂ ⟶ Z` is a contraction over `U` with `ψ = θ ∘ ψ₂`,
`ψ₂ = ι ∘ ψ'`, `ψ₂` is a weak log canonical model, and `ψ₂_* (K + Δ) = θ^* ψ_* (K + Δ)`. -/
private theorem exists_contraction_of_iso {n : ℕ} {U X Z Z' Z₂ : Scheme.{0}}
    {sZ : Z ⟶ Spec (.of ℂ)} {sX : X ⟶ Spec (.of ℂ)} {sZ' : Z' ⟶ Spec (.of ℂ)}
    {sZ₂ : Z₂ ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [IsIntegral Z'] [IsLocallyNoetherian Z']
    [IsNormal Z'] [IsIntegral Z₂] [IsLocallyNoetherian Z₂] [IsNormal Z₂]
    [CompactSpace Z] [CompactSpace Z'] [CompactSpace Z₂]
    {π : X ⟶ U} {πZ : Z ⟶ U} {πZ₂ : Z₂ ⟶ U} {K : Divisor X} {Δ : RDivisor X}
    {ψ : X.RationalMap Z} {ψ' : X.RationalMap Z'} {ν : Z' ⟶ Z}
    (hν : IsBirationalMorphism ν) (hνs : ν ≫ sZ = sZ') (hνp : IsGrothendieckProjective ν)
    (hψ' : RationalMap.IsWeakLogCanonicalModel sX sZ' π (ν ≫ πZ) n K Δ ψ')
    (hψψ' : ψ'.compHom ν = ψ)
    (hcrep : IsRCartierPullback ν (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))
      (birationalInverseTransform ν hν
        (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))))
    (hpush : Mori.RationalMap.transformDivisor ψ' (Divisor.toRDivisor K + Δ) =
      birationalInverseTransform ν hν
        (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ)))
    (hZn : IsNormalVariety ℂ sZ) (hZ'n : IsNormalVariety ℂ sZ') (hZ₂n : IsNormalVariety ℂ sZ₂)
    (ι : Z' ≅ Z₂) (hιπ : ι.hom ≫ πZ₂ = ν ≫ πZ) (hιs : ι.hom ≫ sZ₂ = sZ') :
    ∃ θ : Z₂ ⟶ Z, IsContraction ℂ sZ sZ₂ θ ∧ θ ≫ πZ = πZ₂ ∧
      (ψ'.compHom ι.hom).compHom θ = ψ ∧
      IsRCartierPullback θ (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))
        (Mori.RationalMap.transformDivisor (ψ'.compHom ι.hom) (Divisor.toRDivisor K + Δ)) ∧
      RationalMap.IsWeakLogCanonicalModel sX sZ₂ π πZ₂ n K Δ (ψ'.compHom ι.hom) := by
  classical
  have hsZ₂ : ι.inv ≫ sZ' = sZ₂ := by rw [← hιs]; simp
  haveI : IsDominant ν := hν.isDominant
  refine ⟨ι.inv ≫ ν, ?_, ?_, ?_, ?_, ?_⟩
  · haveI : IsProper ν := hνp.isProper
    haveI : IsProper ι.inv := inferInstance
    exact (isContraction_and_isConnected_of_isBirationalMorphism hZn hZ₂n.1
      (by rw [Category.assoc, hνs, hsZ₂])
      (MMP.Mori.isBirationalMorphism_comp (isBirationalMorphism_of_isIso ι.inv) hν)).1
  · rw [Category.assoc, ← hιπ]; simp
  · rw [rationalMap_compHom_comp_pc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, hψψ']
  · haveI := isSeparated_terminal_of_pc hZ'n
    haveI := isSeparated_terminal_of_pc hZ₂n
    have hc : IsCartierCombination
        (Mori.RationalMap.transformDivisor ψ' (Divisor.toRDivisor K + Δ)) := by
      obtain ⟨m, r, L, hL, hD, -⟩ := id hψ'.isRelativelyNef
      exact ⟨m, r, L, hL, hD⟩
    obtain ⟨hinv, -⟩ := rcartier_iso_pc hZ'n hZ₂n ι hιs hc
    rw [transformDivisor_compHom_iso_pc]
    rw [hpush] at hinv ⊢
    exact IsRCartierPullback.comp hcrep hinv
  · exact (RationalMap.isWeakLogCanonicalModel_compHom_iff (ψ₀ := ψ') ι hιπ hιs).1 hψ'

end BackToZPC

section FilterPC

/-- **Filtering a finite covering family.** A finite family of rational maps `ψ_a : X ⤏ Z_a` such
that every weak log canonical model of some `K + Δ`, `Δ ∈ 𝒞`, is `ξ ∘ ψ_a` for an isomorphism
`ξ` over `U`, can be filtered to the realised indices: these satisfy the remaining conditions of
the conclusion, by transport along `ξ`. -/
private theorem family_filter {n : ℕ} {U X : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} {K : Divisor X} {𝒞 : Set (RDivisor X)}
    {I : Type} [Finite I] {Zf : I → Scheme.{0}} (hLN : ∀ a, IsLocallyNoetherian (Zf a))
    (hN : ∀ a, IsNormal (Zf a)) (πZf : ∀ a, Zf a ⟶ U) (ψf : ∀ a, X.RationalMap (Zf a))
    (hcov : ∀ Δ ∈ 𝒞, ∀ (Z : Scheme.{0}) [IsLocallyNoetherian Z] [IsNormal Z]
      (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (ψ : X.RationalMap Z), πZ ≫ sU = sZ →
      RationalMap.IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ →
      ∃ (a : I) (ξ : Zf a ≅ Z), ξ.hom ≫ πZ = πZf a ∧ ψ = (ψf a).compHom ξ.hom) :
    ∃ (l : ℕ) (Z' : Fin l → Scheme.{0}) (_ : ∀ j, IsLocallyNoetherian (Z' j))
      (_ : ∀ j, IsNormal (Z' j)) (sZ' : ∀ j, Z' j ⟶ Spec (.of ℂ)) (πZ' : ∀ j, Z' j ⟶ U)
      (ψ' : ∀ j, X.RationalMap (Z' j)),
      (∀ j, πZ' j ≫ sU = sZ' j ∧ IsNormalVariety ℂ (sZ' j) ∧
        IsGrothendieckProjective (πZ' j) ∧ Mori.RationalMap.IsBirational (ψ' j) ∧
        Flips.RationalMap.IsOver π (πZ' j) (ψ' j)) ∧
      ∀ Δ ∈ 𝒞, ∀ (Z : Scheme.{0}) [IsLocallyNoetherian Z] [IsNormal Z]
        (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (ψ : X.RationalMap Z), πZ ≫ sU = sZ →
        RationalMap.IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ →
        ∃ (j : Fin l) (ξ : Z' j ≅ Z), ξ.hom ≫ πZ = πZ' j ∧ ψ = (ψ' j).compHom ξ.hom := by
  classical
  let R : I → Prop := fun a => ∃ Δ ∈ 𝒞, ∃ (Z : Scheme.{0}) (_ : IsLocallyNoetherian Z)
    (_ : IsNormal Z) (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (ψ : X.RationalMap Z),
    πZ ≫ sU = sZ ∧ RationalMap.IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ ∧
    ∃ ξ : Zf a ≅ Z, ξ.hom ≫ πZ = πZf a ∧ ψ = (ψf a).compHom ξ.hom
  haveI : Finite {a : I // R a} := inferInstance
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin {a : I // R a}
  refine ⟨l, fun j => Zf (e.symm j).1, fun j => hLN _, fun j => hN _,
    fun j => πZf (e.symm j).1 ≫ sU, fun j => πZf (e.symm j).1, fun j => ψf (e.symm j).1,
    fun j => ?_, ?_⟩
  · obtain ⟨Δ, hΔ, Z, hZl, hZn, sZ, πZ, ψ, hπZ, hw, ξ, hξπ, hξψ⟩ := (e.symm j).2
    haveI := hLN (e.symm j).1
    haveI := hN (e.symm j).1
    have hs : ξ.hom ≫ sZ = πZf (e.symm j).1 ≫ sU := by
      rw [← hπZ, ← hξπ, Category.assoc]
    rw [hξψ] at hw
    have hw' := (RationalMap.isWeakLogCanonicalModel_compHom_iff ξ hξπ hs).2 hw
    exact ⟨rfl, ⟨hw'.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩,
      hw'.isNonPositive.isBirationalContractionOver.isGrothendieckProjective_target,
      hw'.isNonPositive.isBirationalContractionOver.isBirational,
      hw'.isNonPositive.isBirationalContractionOver.isOver⟩
  · intro Δ hΔ Z _ _ sZ πZ ψ hπZ hw
    obtain ⟨a, ξ, hξπ, hξψ⟩ := hcov Δ hΔ Z sZ πZ ψ hπZ hw
    have ha : R a := ⟨Δ, hΔ, Z, inferInstance, inferInstance, sZ, πZ, ψ, hπZ, hw, ξ, hξπ, hξψ⟩
    refine ⟨e ⟨a, ha⟩, ?_⟩
    suffices h : ∀ c : {a : I // R a}, c = ⟨a, ha⟩ →
        ∃ ξ : Zf c.1 ≅ Z, ξ.hom ≫ πZ = πZf c.1 ∧ ψ = (ψf c.1).compHom ξ.hom from
      h _ (Equiv.symm_apply_apply e _)
    rintro c rfl
    exact ⟨ξ, hξπ, hξψ⟩

/-- Real linear equivalence over a base is reflexive. -/
private theorem rLE_refl_pc {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (π' : X ⟶ U) (D : RDivisor X) : RDivisor.RLinearlyEquivalentOver π' D D :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

end FilterPC

/-- Assume `ExistenceOfLogTerminalModels n` and `Nonvanishing n`. Let `π : X ⟶ U` be a surjective
morphism over `ℂ` of normal projective varieties with `X` `ℚ`-factorial, `K` a canonical divisor of
`X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of the
`ℝ`-divisors on `X` and `𝒞 ⊆ 𝓛_A(V)` a rational polytope such that `(X, Δ)` is klt (of dimension
`n`) for every `Δ ∈ 𝒞`. Let `H₁, …, H_p` be Cartier divisors such that every `ℝ`-divisor on `X`
is numerically equivalent over `U` to a real linear combination of them, with `Supp H_k ⊆ Supp Δ`
for all `k` and `Δ ∈ 𝒞`. Then there are finitely many birational maps `ψⱼ : X ⤏ Zⱼ` over `U`, onto
normal varieties `Zⱼ` projective over `U`, such that every weak log canonical model `ψ : X ⤏ Z` of
`K + Δ` over `U` with `Δ ∈ 𝒞` is `ξ ∘ ψⱼ` for some `j` and some isomorphism `ξ : Zⱼ ≅ Z` over `U`.
-/
@[mmp "lem_bfm_polyope_core"]
public theorem ExistenceOfLogTerminalModels.exists_weakLogCanonicalModel_family_of_cartierSpan
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hUn : IsNormalVariety ℂ sU)
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hXq : Fourfold.IsQFactorial sX)
    {π : X ⟶ U} [Surjective π] (hπ : π ≫ sU = sX) {K : Divisor X}
    {A : QDivisor X} (hA : A.IsEffective) (hAample : IsRelativelyAmple π A.toRDivisor)
    (hAQ : A.IsQCartier)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {𝒞 : Set (RDivisor X)} (h𝒞 : RDivisor.IsRationalPolytope 𝒞)
    (h𝒞V : 𝒞 ⊆ logCanonicalBoundaries sX n K A.toRDivisor V)
    (hklt : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX n K Δ)
    {p : ℕ} {H : Fin p → Divisor X} (hHc : ∀ k, (H k).IsCartier)
    (hHspan : ∀ D : RDivisor X, ∃ c : Fin p → ℝ,
      IsWeilNumericallyEquivalentOver ℂ sX π D (∑ k, c k • Divisor.toRDivisor (H k)))
    (hHsupp : ∀ k, ∀ Δ ∈ 𝒞, (H k).support ⊆ Δ.support) :
    ∃ (l : ℕ) (Z' : Fin l → Scheme.{0}) (_ : ∀ j, IsLocallyNoetherian (Z' j))
      (_ : ∀ j, IsNormal (Z' j)) (sZ' : ∀ j, Z' j ⟶ Spec (.of ℂ)) (πZ' : ∀ j, Z' j ⟶ U)
      (ψ' : ∀ j, X.RationalMap (Z' j)),
      (∀ j, πZ' j ≫ sU = sZ' j ∧ IsNormalVariety ℂ (sZ' j) ∧
        IsGrothendieckProjective (πZ' j) ∧ Mori.RationalMap.IsBirational (ψ' j) ∧
        Flips.RationalMap.IsOver π (πZ' j) (ψ' j)) ∧
      ∀ Δ ∈ 𝒞, ∀ (Z : Scheme.{0}) [IsLocallyNoetherian Z] [IsNormal Z]
        (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (ψ : X.RationalMap Z), πZ ≫ sU = sZ →
        RationalMap.IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ →
        ∃ (j : Fin l) (ξ : Z' j ≅ Z), ξ.hom ≫ πZ = πZ' j ∧ ψ = (ψ' j).compHom ξ.hom := by
  classical
  by_cases hne : 𝒞.Nonempty
  swap
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, ?_⟩⟩
    intro Δ hΔ
    exact absurd ⟨Δ, hΔ⟩ hne
  obtain ⟨Δ₁, hΔ₁⟩ := hne
  have hA0 : ∀ P, 0 ≤ A P := fun P => DivisorWithCoeffs.isEffective_iff_nonneg.1 hA P
  have hCA : ∀ Δ ∈ 𝒞, ∀ P, (A P : ℝ) ≤ Δ P := by
    intro Δ hΔ P
    obtain ⟨B, ⟨-, hBe⟩, hB⟩ := Set.mem_vadd_set.1 (h𝒞V hΔ).1
    have h1 : (0 : ℝ) ≤ B P := DivisorWithCoeffs.isEffective_iff_nonneg.1 hBe P
    rw [← hB]
    simp only [vadd_eq_add, Finsupp.add_apply]
    have h2 : A.toRDivisor P = (A P : ℝ) := rfl
    linarith
  obtain ⟨r, E, ρ, C', hE, hρ, hC'poly, hCsupp, hC'prop, hC'mem⟩ :=
    exists_nbhd_data hXq hA0 h𝒞 hCA ⟨Δ₁, hΔ₁⟩ hklt
  let W : Set (RDivisor X) := {D | ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E}
  have hW : RDivisor.IsRationalAffineSubspace W := isRationalAffineSubspace_supported hE
  let A' : QDivisor X := (1 / 2 : ℚ) • A
  have hA'P : ∀ P, A'.toRDivisor P = (A P : ℝ) / 2 := by
    intro P
    show ((A' P : ℚ) : ℝ) = _
    simp only [A', Finsupp.smul_apply, smul_eq_mul]
    push_cast; ring
  have hA'eq : A'.toRDivisor = (1 / 2 : ℝ) • A.toRDivisor := by
    ext P
    rw [DivisorWithCoeffs.coeff_apply, hA'P]
    show _ = (1 / 2 : ℝ) * ((A P : ℚ) : ℝ)
    ring
  have hA'eff : A'.IsEffective := DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => by
    show (0 : ℚ) ≤ A' P
    simp only [A', Finsupp.smul_apply, smul_eq_mul]
    have := hA0 P
    positivity
  have hA'Q : A'.IsQCartier := MMP.Fourfold.isQCartier_of_isQFactorial sX hXq A'
  have hA'amp : IsRelativelyAmple π A'.toRDivisor := by
    obtain ⟨m, rr, L, hm, hr, hL, hDe⟩ := hAample
    refine ⟨m, (1 / 2 : ℝ) • rr, L, hm, fun j => mul_pos (by norm_num) (hr j), hL, ?_⟩
    rw [hA'eq, hDe, Finset.smul_sum]
    simp [smul_smul]
  have hAsupp : ∀ Γ, A'.toRDivisor.coeff Γ ≠ 0 → Γ ∈ Set.range E := by
    intro Γ hΓ
    by_contra hn
    apply hΓ
    have h1 : Δ₁ Γ = 0 := by
      by_contra h
      exact hn (hCsupp Δ₁ hΔ₁ Γ h)
    have h2 := hCA Δ₁ hΔ₁ Γ
    have h3 : (0 : ℝ) ≤ A Γ := by exact_mod_cast hA0 Γ
    rw [DivisorWithCoeffs.coeff_apply, hA'P]
    rw [h1] at h2
    linarith
  have hC'sub : C' ⊆ logCanonicalBoundaries sX n K A'.toRDivisor W := by
    intro Δ' hΔ'
    obtain ⟨hkl, hhalf, hs⟩ := hC'prop Δ' hΔ'
    refine ⟨Set.mem_vadd_set.2 ⟨Δ' - A'.toRDivisor, ⟨?_, ?_⟩, by simp⟩,
      isLogPair_of_klt_pc hkl, isLogCanonical_of_klt_pc hkl⟩
    · intro Γ hΓ
      by_contra hn
      apply hΓ
      have h1 : Δ' Γ = 0 := by
        by_contra h
        exact hn (hs Γ h)
      have h2 : A'.toRDivisor Γ = 0 := by
        by_contra h
        exact hn (hAsupp Γ h)
      rw [DivisorWithCoeffs.coeff_apply]
      simp [h1, h2]
    · refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
      show (0 : ℝ) ≤ (Δ' - A'.toRDivisor) P
      simp only [Finsupp.sub_apply, hA'P]
      linarith [hhalf P]
  have hC'klt : ∀ Δ' ∈ C', IsKawamataLogTerminal sX n K Δ' := fun Δ' hΔ' => (hC'prop Δ' hΔ').1
  obtain ⟨k, Y, hYl, hYn, sY, πY, φ, hYprops, hcov⟩ :=
    ExistenceOfLogTerminalModels.exists_isLogTerminalModel_family hC hD hUn hU hX hπ hA'eff
      hA'amp hA'Q hW hC'poly hC'sub hC'klt
  haveI hUq : QuasiCompact sU := hU.toIsVariety.toQuasiCompact
  haveI hUc : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI := hU.toIsVariety.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : ∀ i, IsLocallyNoetherian (Y i) := hYl
  haveI : ∀ i, IsNormal (Y i) := hYn
  haveI hYc : ∀ i, CompactSpace (Y i) := fun i => by
    haveI : IsProper (πY i) := (hYprops i).2.1.isProper
    exact QuasiCompact.compactSpace_of_compactSpace (πY i)
  have h1 := fun i : Fin k =>
    exists_finite_contractions_weakLogCanonicalModelBoundaries hX hU hπ (πY i) hW hA'eff hA'Q
      hA'amp (hklt Δ₁ hΔ₁) (φ i) (sY := sY i)
  choose m Z1 sZ1 πZ1 f hf1 huniv1 using h1
  haveI : ∀ i j, IsNormal (Z1 i j) := fun i j => (hf1 i j).1
  haveI : ∀ i j, LocallyOfFiniteType (sZ1 i j) := fun i j =>
    (hf1 i j).2.1.isVariety_target.toLocallyOfFiniteType
  haveI : ∀ i j, IsLocallyNoetherian (Z1 i j) := fun i j =>
    LocallyOfFiniteType.isLocallyNoetherian (sZ1 i j)
  haveI : ∀ i j, QuasiCompact (sZ1 i j) := fun i j =>
    (hf1 i j).2.1.isVariety_target.toQuasiCompact
  haveI : ∀ i j, CompactSpace (Z1 i j) := fun i j =>
    QuasiCompact.compactSpace_of_compactSpace (sZ1 i j)
  have hπZ1 : ∀ i j, πZ1 i j ≫ sU = sZ1 i j := fun i j => by
    haveI : IsDominant (f i j) := ⟨(IsContraction.surjective (hf1 i j).2.1).denseRange⟩
    exact ext_of_isDominant (f i j) (by
      rw [(hf1 i j).2.1.comp_eq, ← Category.assoc, (hf1 i j).2.2.2, (hYprops i).1])
  have h2 := fun (i : Fin k) (j : Fin (m i)) =>
    exists_finite_contractions_weakLogCanonicalModelBoundaries hX hU hπ (πZ1 i j) hV hA hAQ
      hAample (hklt Δ₁ hΔ₁) ((φ i).compHom (f i j)) (sY := sZ1 i j)
  choose l Z2 sZ2 πZ2 g hg2 huniv2 using h2
  haveI : ∀ i j j', IsNormal (Z2 i j j') := fun i j j' => (hg2 i j j').1
  haveI : ∀ i j j', LocallyOfFiniteType (sZ2 i j j') := fun i j j' =>
    (hg2 i j j').2.1.isVariety_target.toLocallyOfFiniteType
  haveI : ∀ i j j', IsLocallyNoetherian (Z2 i j j') := fun i j j' =>
    LocallyOfFiniteType.isLocallyNoetherian (sZ2 i j j')
  refine family_filter (I := Σ i : Fin k, Σ j : Fin (m i), Fin (l i j))
    (Zf := fun a => Z2 a.1 a.2.1 a.2.2) (fun a => inferInstance) (fun a => inferInstance)
    (fun a => πZ2 a.1 a.2.1 a.2.2)
    (fun a => ((φ a.1).compHom (f a.1 a.2.1)).compHom (g a.1 a.2.1 a.2.2)) ?_
  intro Δ hΔ Z _ _ sZ πZ ψ hπZ hψ
  have hΔklt := hklt Δ hΔ
  have hbc := hψ.isNonPositive.isBirationalContractionOver
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ := hψ.isQuasiProjectiveVariety_target.toIsVariety
  have hZn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  obtain ⟨Z', hZ'l, hZ'n, hZ'i, hZ'c, sZ', ν, ψ', hν, hνs, hZ'p, hZ'q, hνp, hνQ, hψψ', hwlc',
    hcrep, hpush⟩ := exists_qfactorial_small_model hC hU hπ hπZ hΔklt hψ
  haveI := hZ'l
  haveI := hZ'n
  haveI := hZ'i
  haveI := hZ'c
  have hπZ' : (ν ≫ πZ) ≫ sU = sZ' := by rw [Category.assoc, hπZ, hνs]
  have hZ'v : AlgebraicGeometry.IsVariety ℂ sZ' := hZ'p.toIsVariety
  have hZ'nv : IsNormalVariety ℂ sZ' := ⟨hZ'v, inferInstance⟩
  have hB : ∀ D : RDivisor X, ∃ B' : RDivisor X, B'.support ⊆ Δ.support ∧
      IsWeilNumericallyEquivalentOver ℂ sX π D B' := by
    intro D
    obtain ⟨c, hc⟩ := hHspan D
    refine ⟨∑ q, c q • Divisor.toRDivisor (H q), ?_, hc⟩
    intro P hP
    rw [Finsupp.mem_support_iff] at hP
    simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] at hP
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    refine hHsupp q Δ hΔ (Finsupp.mem_support_iff.2 fun h => hq ?_)
    have : (Divisor.toRDivisor (H q)) P = 0 := by
      rw [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
      simp [DivisorWithCoeffs.coeff_apply, h]
    rw [this, mul_zero]
  haveI : QuasiCompact sX := hX.toIsVariety.toQuasiCompact
  haveI : IsDominant π := ⟨(Surjective.surj (f := π)).denseRange⟩
  obtain ⟨Δ', hclose, hΔ'0, hΔ'supp, hΔ'lc, hΔ'pair, hΔ'pe, H', hH'⟩ :=
    exists_ample_nbhd hXq hX hUn hU hπ hπZ' hZ'q hΔklt hB hwlc' hρ
  have hΔ'C' : Δ' ∈ C' :=
    hC'mem Δ hΔ Δ' hΔ'0 (fun Γ hΓ => hCsupp Δ hΔ Γ
      (Finsupp.mem_support_iff.1 (hΔ'supp (Finsupp.mem_support_iff.2 hΓ)))) hclose
  obtain ⟨hΔ'klt, hΔ'half, hΔ'supp'⟩ := hC'prop Δ' hΔ'C'
  have hΔ'E : Δ' ∈ pseudoEffectiveBoundaries sX n K π A'.toRDivisor W := ⟨hC'sub hΔ'C', hΔ'pe⟩
  obtain ⟨i, hi⟩ := hcov Δ' ⟨hΔ'C', hΔ'E⟩
  have hΔ'nn : 0 ≤ Δ' - A'.toRDivisor := fun P => by
    show (0 : ℝ) ≤ (Δ' - A'.toRDivisor) P
    simp only [Finsupp.sub_apply, hA'P]
    linarith [hΔ'half P]
  have hbig : Δ'.IsBigOver π :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hU.toIsVariety π hbc.isGrothendieckProjective
      hA'amp hΔ'nn (by rw [add_sub_cancel]; exact rLE_refl_pc _ _)
  obtain ⟨Z'', hZ''l, hZ''c, hZ''n, sZ'', πZ'', h, G, H'', χ, hhc, hhπ, hπZ'', hπZ''p, hpb, hlin,
    hχπ, hχψ⟩ := exists_factor_through_ltm hUn hU hπ (hYprops i).1 hπZ' hΔ'klt hbig hi hH'
  haveI := hZ''l
  haveI := hZ''c
  haveI := hZ''n
  have hWb : Δ' ∈ weakLogCanonicalModelBoundaries sX (sY i) n K π (πY i) (φ i)
      A'.toRDivisor W := ⟨hΔ'E, isWeakLogCanonicalModel_of_isLogTerminalModel_pc hi⟩
  obtain ⟨j, η, hη⟩ := huniv1 i Z'' sZ'' πZ'' h hhc hπZ''p hhπ H'' G hpb Δ' hWb hlin
  let ι : Z' ≅ Z1 i j := χ ≪≫ η.symm
  have hιhom : ι.hom = χ.hom ≫ η.inv := rfl
  haveI : IsDominant (f i j) := ⟨(IsContraction.surjective (hf1 i j).2.1).denseRange⟩
  have hπη : η.hom ≫ πZ'' = πZ1 i j :=
    ext_of_isDominant (f i j) (by rw [← Category.assoc, ← hη, hhπ, (hf1 i j).2.2.2])
  have hιπ : ι.hom ≫ πZ1 i j = ν ≫ πZ := by
    rw [hιhom, Category.assoc, ← hπη, ← Category.assoc η.inv, Iso.inv_hom_id, Category.id_comp,
      hχπ]
  have hιs : ι.hom ≫ sZ1 i j = sZ' := by
    rw [← hπZ1 i j, ← Category.assoc, hιπ, Category.assoc, hπZ, hνs]
  have hψim : (φ i).compHom (f i j) = ψ'.compHom ι.hom := by
    rw [hιhom, ← rationalMap_compHom_comp_pc, hχψ, rationalMap_compHom_comp_pc, hη,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  haveI : IsIntegral (Z1 i j) := (hf1 i j).2.1.isVariety_target.toIsIntegral
  have hZ1n : IsNormalVariety ℂ (sZ1 i j) := ⟨(hf1 i j).2.1.isVariety_target, inferInstance⟩
  obtain ⟨θ, hθc, hθπ, hθψ, hθpb, hθw⟩ :=
    exists_contraction_of_iso hν hνs hνp hwlc' hψψ' hcrep hpush hZn hZ'nv hZ1n ι hιπ hιs
  rw [← hψim] at hθψ hθpb hθw
  have hWb2 : Δ ∈ weakLogCanonicalModelBoundaries sX (sZ1 i j) n K π (πZ1 i j)
      ((φ i).compHom (f i j)) A.toRDivisor V :=
    ⟨⟨h𝒞V hΔ, hψ.isPseudoEffectiveOver hU hπ⟩, hθw⟩
  obtain ⟨l', η₂, hη₂⟩ := huniv2 i j Z sZ πZ θ hθc hbc.isGrothendieckProjective_target hθπ _ _
    hθpb Δ hWb2 (rLE_refl_pc _ _)
  haveI : IsDominant (g i j l') := ⟨(IsContraction.surjective (hg2 i j l').2.1).denseRange⟩
  refine ⟨⟨i, j, l'⟩, η₂, ?_, ?_⟩
  · exact ext_of_isDominant (g i j l') (by
      rw [← Category.assoc, ← hη₂, hθπ, (hg2 i j l').2.2.2])
  · show ψ = (((φ i).compHom (f i j)).compHom (g i j l')).compHom η₂.hom
    rw [rationalMap_compHom_comp_pc, ← hη₂, hθψ]

end MMP.BCHM
