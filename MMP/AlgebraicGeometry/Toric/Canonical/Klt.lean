module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.Divisor.Defs
public import MMP.AlgebraicGeometry.Toric.Canonical.ToricPair
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormOrder
public import MMP.AlgebraicGeometry.Toric.CharacterDivisor
public import MMP.AlgebraicGeometry.Toric.LogForm
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormOrder
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.BlowupDiscrepancy
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Resolution.EtaleBaseChange
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Birational
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.NormalVariety
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Projective
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BoundarySnc
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.LogFormTorusDivisors
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.CharacterTorusDivisors
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BoundaryPrimeDivisors
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BoundaryDivisorCharacters
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.LogFormBoundaryDivisors
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.SmoothSubdivision
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.TorusIso
public import MMP.AlgebraicGeometry.Toric.Canonical.NormalizedBlowupLogFormDivisor
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfFormIsCanonical
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormDivisor
public import MMP.AlgebraicGeometry.Toric.Canonical.CanonicalDivisor
public import MMP.AlgebraicGeometry.Toric.Dimension
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.Analysis.Convex.Fan.SmoothProjectiveRefinement
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveEmbeddingProductBase
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms

/-!
# Toric klt pairs

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral
cone with affine toric variety `X_σ = Spec ℂ[P_σ]`, and let `m ∈ M_ℚ` satisfy `⟨m, v_ρ⟩ > 0` for
the primitive generator `v_ρ` of every ray `ρ ∈ σ(1)`. Then the pair `(X_σ, Δ)` with
`Δ = ∑_{ρ ∈ σ(1)} (1 - ⟨m, v_ρ⟩) D_ρ` is klt. Its coefficients are `< 1`, so `⌊Δ⌋ ≤ 0`; and on a
smooth toric resolution `X' → X_σ` the discrepancy of every exceptional prime divisor `F`, with
ray generator `v_F ∈ σ`, is `⟨m, v_F⟩ - 1 > -1`, while the pair `(X', Δ')` obtained there is snc
with coefficients `< 1`.

## Main results

* `PointedCone.IsRationalPolyhedral.isKltPair_sum_toricDivisor`: for every canonical divisor `K`
  of `X_σ` of dimension `n`, the pair `(X_σ, ∑_ρ (1 - ⟨m, v_ρ⟩) D_ρ)` is klt.

## Implementation notes

The coefficient field is `ℂ`, as in [CLS11], and `ℝ` is replaced by a linearly ordered field `𝕜`;
the lattice `N` is free of finite rank over `ℤ`, and `M` is identified with its dual through the
perfect pairing `p`. The lattices `M` and `N` live in `Type`, which is no loss of generality since
a lattice is isomorphic to some `ℤⁿ`; `M` must share the universe of the coefficient field because
`X_σ` is the spectrum of a `ℂ`-subalgebra of `ℂ[M]`. As in
`PointedCone.IsRationalPolyhedral.isPair_sum_toricDivisor`, `M_ℚ` is the group of linear forms
`N →ₗ[ℤ] ℚ`, and `Δ` is given by its coefficients: at a prime divisor `E` the coefficient is the
sum of `1 - ⟨m, v_ρ⟩` over the rays `ρ` of `σ`, with primitive generator `v_ρ`, whose toric divisor
`D_ρ` is `E`.

The klt condition `Mori.IsKltPair` is relative to a canonical divisor `K` and a dimension `n`; the
statement asserts it for every canonical divisor `K` of `X_σ` of dimension `n` (which forces
`n = rank N`). Integrality, normality and local Noetherianity of `X_σ` are instance arguments,
since the singularity conditions are defined on such schemes; all three hold for the affine toric
variety of a cone over a field.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §11.4
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

section Helpers

open CategoryTheory Opposite

section Transport

/-- The image in `K(X)` of a global section, through `𝒪_X ⟶ 𝒦_X`, is its germ at the generic
point. -/
private theorem rationalFunctionsEquiv_toRationalFunctionsPresheaf' {X : Scheme.{0}}
    [IsIntegral X] (s : Γ(X, ⊤)) :
    Mori.rationalFunctionsEquivFunctionField X
      (Mori.rationalFunctionsPresheafTopEquiv X
        (((Mori.toRationalFunctionsPresheaf X).app (op ⊤)).hom s)) =
      X.germToFunctionField ⊤ s := by
  refine ((Mori.rationalFunctionsEquivFunctionField X).symm_apply_eq.1 ?_).symm
  funext Z
  exact Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) (⊤ : X.Opens) s trivial Z trivial

/-- The extension of function fields along a dominant morphism sends the germ of a global section
to the germ of its pullback. -/
private theorem functionFieldMap_germToFunctionField_top' {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] (g : Y ⟶ X) [IsDominant g] (a : Γ(X, ⊤)) :
    functionFieldMap g (X.germToFunctionField ⊤ a) =
      Y.germToFunctionField ⊤ (g.appTop.hom a) := by
  have hY : genericPoint Y ∈ g ⁻¹ᵁ (⊤ : X.Opens) := trivial
  have hx : g (genericPoint Y) ∈ (⊤ : X.Opens) := trivial
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨g (genericPoint Y), trivial⟩⟩
  haveI : Nonempty (g ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint Y, trivial⟩⟩
  have h1 := MMP.Mori.functionFieldMap_algebraMap_stalk g (genericPoint Y)
    (X.presheaf.germ (⊤ : X.Opens) (g (genericPoint Y)) hx a)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := (⊤ : X.Opens)) hx a] at h1
  erw [Scheme.Hom.germ_stalkMap_apply g (⊤ : X.Opens) (genericPoint Y) hx a] at h1
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := g ⁻¹ᵁ (⊤ : X.Opens)) hY _]
    at h1
  exact h1

/-- The unit of `𝒦_Y(Y)` attached to a nonzero element of the function field. -/
private noncomputable def unitOfNeZero' {Y : Scheme.{0}} [IsIntegral Y] (g : Y.functionField)
    (hg : g ≠ 0) : (Mori.RationalFunctions Y)ˣ :=
  Units.map (Mori.rationalFunctionsEquivFunctionField Y).symm.toMonoidHom (Units.mk0 g hg)

private theorem rationalFunctionsEquivFunctionField_unitOfNeZero' {Y : Scheme.{0}}
    [IsIntegral Y] (g : Y.functionField) (hg : g ≠ 0) :
    Mori.rationalFunctionsEquivFunctionField Y (unitOfNeZero' g hg : Mori.RationalFunctions Y) =
      g := by
  simp [unitOfNeZero']

/-- A relation `g * germ s = germ t` in the function field is the relation of rational
functions. -/
private theorem unitOfNeZero'_rel {Y : Scheme.{0}} [IsIntegral Y] (g : Y.functionField)
    (hg : g ≠ 0) (s t : Γ(Y, ⊤)) (h : g * Y.germToFunctionField ⊤ s = Y.germToFunctionField ⊤ t) :
    (unitOfNeZero' g hg : Mori.RationalFunctions Y) *
        Mori.rationalFunctionsPresheafTopEquiv Y
          (((Mori.toRationalFunctionsPresheaf Y).app (op ⊤)).hom s) =
      Mori.rationalFunctionsPresheafTopEquiv Y
        (((Mori.toRationalFunctionsPresheaf Y).app (op ⊤)).hom t) := by
  apply (Mori.rationalFunctionsEquivFunctionField Y).injective
  rw [map_mul, rationalFunctionsEquivFunctionField_unitOfNeZero',
    rationalFunctionsEquiv_toRationalFunctionsPresheaf',
    rationalFunctionsEquiv_toRationalFunctionsPresheaf']
  exact h

end Transport

section ToricSide

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}

/-- The data `(ρ, v)` of a ray `ρ` of `σ` with primitive generator `v` whose toric divisor is the
ideal sheaf of `E`. -/
private abbrev RayDat (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (E : Mori.PrimeDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N) : Prop :=
  PointedCone.IsRayOf p ρ σ ∧
    TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
    ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
    E.idealSheaf = toricDivisor ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))

include p in
private theorem free_finite_of_perf' : Module.Free ℤ M ∧ Module.Finite ℤ M :=
  ⟨Module.Free.of_equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm,
    Module.Finite.equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm⟩

include p in
private theorem isAddTorsionFree_of_perf' : IsAddTorsionFree M := by
  haveI : Module.Free ℤ M := (free_finite_of_perf' p).1
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

/-- A sum over the pairs `(ρ, v)` attached to `E` is the value at the unique such pair. -/
private theorem finsum_rayDat_eq {G : Type*} [AddCommMonoid G]
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (E : Mori.PrimeDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N} (h : RayDat p σ E ρ v) (f : N → G) :
    ∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N) (_ : RayDat p σ E ρ' v'),
      f v' = f v := by
  classical
  haveI : Module.Finite ℤ M := (free_finite_of_perf' p).2
  obtain ⟨hρ, hv, hρv, hE⟩ := h
  have huniq : ∀ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N),
      RayDat p σ E ρ' v' → ρ' = ρ ∧ v' = v := by
    rintro ρ' v' ⟨hρ', hv', hρv', hE'⟩
    have hρρ' : ρ' = ρ := by
      by_contra hne
      exact (PointedCone.IsRationalPolyhedral.toricDivisor_ne_toricDivisor ℂ hσ p hρ' hρ hne)
        (hE'.symm.trans hE)
    subst hρρ'
    exact ⟨rfl, (PointedCone.IsRayOf.existsUnique_primitive_generator (p := p) hσ hσs
      hρ').unique ⟨hv', hρv'⟩ ⟨hv, hρv⟩⟩
  rw [finsum_eq_single _ ρ]
  · rw [finsum_eq_single _ v]
    · rw [finsum_eq_dif, dif_pos ⟨hρ, hv, hρv, hE⟩]
    · intro v' hv'
      rw [finsum_eq_dif, dif_neg]
      intro hc
      exact hv' (huniq ρ v' hc).2
  · intro ρ' hρ'
    apply finsum_eq_zero_of_forall_eq_zero
    intro v'
    rw [finsum_eq_dif, dif_neg]
    intro hc
    exact hρ' (huniq ρ' v' hc).1

/-- If no pair `(ρ, v)` is attached to `E`, the sum over such pairs vanishes. -/
private theorem finsum_rayDat_eq_zero {G : Type*} [AddCommMonoid G]
    (E : Mori.PrimeDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (h : ¬ ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDat p σ E ρ v)
    (f : N → G) :
    ∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N) (_ : RayDat p σ E ρ' v'),
      f v' = 0 := by
  classical
  apply finsum_eq_zero_of_forall_eq_zero
  intro ρ'
  apply finsum_eq_zero_of_forall_eq_zero
  intro v'
  rw [finsum_eq_dif, dif_neg]
  intro hc
  exact h ⟨ρ', v', hc⟩

include p in
/-- A `ℚ`-valued linear form on `N` has a positive integral multiple of the form `p m'`. -/
private theorem exists_nat_pos_eq_perfPairing' (m : N →ₗ[ℤ] ℚ) :
    ∃ (r : ℕ) (m' : M), 0 < r ∧ ∀ v : N, ((p m' v : ℤ) : ℚ) = r * m v := by
  classical
  let b := Module.Free.chooseBasis ℤ N
  let r : ℕ := ∏ i, (m (b i)).den
  have hr : 0 < r := Finset.prod_pos (fun i _ => (m (b i)).den_pos)
  have hz : ∀ i, ∃ z : ℤ, (r : ℚ) * m (b i) = z := by
    intro i
    obtain ⟨t, ht⟩ : (m (b i)).den ∣ r := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨t * (m (b i)).num, ?_⟩
    rw [ht, Nat.cast_mul, mul_comm ((m (b i)).den : ℚ) t, mul_assoc, Rat.den_mul_eq_num]
    push_cast
    ring
  choose z hz using hz
  let g : N →ₗ[ℤ] ℤ := b.constr ℤ z
  obtain ⟨m', hm'⟩ := (LinearMap.IsPerfPair.bijective_left p).2 g
  refine ⟨r, m', hr, fun v => ?_⟩
  have key : ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ g) = ((r : ℤ) • m) := by
    refine b.ext fun i => ?_
    simp [g, hz]
  have := congrArg (fun L : N →ₗ[ℤ] ℚ => L v) key
  simpa [hm'] using this

private lemma single_mem_supportedSubalgebra'' {S : AddSubmonoid M} {m : M} (hm : m ∈ S) (c : ℂ) :
    (AddMonoidAlgebra.single m c : AddMonoidAlgebra ℂ M) ∈ supportedSubalgebra ℂ S := by
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.coeff_single]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)

/-- A character `χ^{m₀}` is a quotient of two nonzero elements of `ℂ[P_σ]`. -/
private theorem exists_ab_character (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (m₀ : M) :
    ∃ (a b : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))), b ≠ 0 ∧
      (a : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.of' ℂ M m₀ * b := by
  classical
  obtain ⟨m₁, hm₁, m₂, hm₂, hsub⟩ := exists_mem_toricMonoid_sub_eq p hσ hσs m₀
  have hunit : ∀ m : M, IsUnit (AddMonoidAlgebra.single m (1 : ℂ) : AddMonoidAlgebra ℂ M) := by
    intro m
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-m) 1) ?_
    rw [AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def]
  let a : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    ⟨AddMonoidAlgebra.single m₁ 1, single_mem_supportedSubalgebra'' hm₁ 1⟩
  let b : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    ⟨AddMonoidAlgebra.single m₂ 1, single_mem_supportedSubalgebra'' hm₂ 1⟩
  have hb0 : b ≠ 0 := fun h => (hunit m₂).ne_zero (congrArg Subtype.val h)
  refine ⟨a, b, hb0, ?_⟩
  show (AddMonoidAlgebra.single m₁ (1 : ℂ) : AddMonoidAlgebra ℂ M) =
    AddMonoidAlgebra.of' ℂ M m₀ * AddMonoidAlgebra.single m₂ 1
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  rw [← hsub]
  abel

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **The toric data on `X_σ`.** For the character `χ^{-m'}` with `p m' = r m`, the Cartier divisor
`div(χ^{-m'})` is `r (K + Δ)` for `K = div(θ)`, with local equation `χ^{-m'}`; and the
coefficients of `Δ` are `< 1`. -/
private theorem toric_X_data (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsNormal (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [CompactSpace (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) :
        affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ))]
    (φ : AddMonoidAlgebra ℂ M →+*
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
    (hφ : ∀ a : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      φ (a : AddMonoidAlgebra ℂ M) =
        (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
          (genericPoint (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) trivial
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (m : N →ₗ[ℤ] ℚ)
    (hm : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 0 < m v)
    (Δ : Mori.QDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hΔ : ∀ E : Mori.PrimeDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      Δ.coeff E = ∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N)
        (_ : PointedCone.IsRayOf p ρ σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) =
            Set.range (fun n : ℕ => n • v) ∧
          ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
          E.idealSheaf = toricDivisor ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
        (1 - m v)) :
    letI sX : affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ) :=
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    (∀ P : Mori.PrimeDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        Δ.coeff P < 1) ∧
      ∃ (r : ℕ) (m' : M) (D : Mori.Divisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))),
        0 < r ∧ (∀ v : N, ((p m' v : ℤ) : ℚ) = r * m v) ∧
        Mori.Divisor.toQDivisor D = (r : ℤ) • (Mori.Divisor.toQDivisor
          (Mori.topFormDivisor sX (logForm ℂ
            (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b :
              Mori.RationalTopForms sX n)) + Δ) ∧ D.IsCartier ∧
        ∀ Γ : Mori.PrimeDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
          D.coeff Γ = (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).ord
            (φ (AddMonoidAlgebra.of' ℂ M (-m'))) Γ.genericPoint := by
  haveI := (free_finite_of_perf' p).1
  haveI := (free_finite_of_perf' p).2
  haveI := isAddTorsionFree_of_perf' p
  letI := Mori.functionFieldAlgebra (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
  letI := φ.toAlgebra
  obtain ⟨r, m', hr, hm'⟩ := exists_nat_pos_eq_perfPairing' p m
  obtain ⟨a, b₀, hb₀, hab⟩ := exists_ab_character p hσ hσs (-m')
  have hunit : IsUnit (AddMonoidAlgebra.of' ℂ M (-m')) :=
    IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' ℂ M m') (by
      simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.one_def])
  have hu : φ (AddMonoidAlgebra.of' ℂ M (-m')) ≠ 0 := (hunit.map φ).ne_zero
  have hrel : φ (AddMonoidAlgebra.of' ℂ M (-m')) *
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
          (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b₀) =
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
          (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a) := by
    have h1 := hφ b₀
    have h2 := hφ a
    have e : φ (AddMonoidAlgebra.of' ℂ M (-m')) * φ (b₀ : AddMonoidAlgebra ℂ M) =
        φ (a : AddMonoidAlgebra ℂ M) := by
      rw [← map_mul, ← hab]
    rw [h1, h2] at e
    exact e
  set ψ := unitOfNeZero' (φ (AddMonoidAlgebra.of' ℂ M (-m'))) hu with hψdef
  have hψ := unitOfNeZero'_rel _ hu _ _ hrel
  have hcoeff := fun E => PointedCone.IsRationalPolyhedral.coeff_principalDivisor_character p hσ
    hσs (-m') a b₀ hb₀ hab ψ hψ E
  have hΔE : ∀ E ρ v, RayDat p σ E ρ v → Δ.coeff E = 1 - m v := fun E ρ v h => by
    rw [hΔ E]
    exact finsum_rayDat_eq p hσ hσs E h (fun v => 1 - m v)
  have hΔE0 : ∀ E, ¬ (∃ ρ v, RayDat p σ E ρ v) → Δ.coeff E = 0 := fun E h => by
    rw [hΔ E]
    exact finsum_rayDat_eq_zero p E h (fun v => 1 - m v)
  have hψE : ∀ E ρ v, RayDat p σ E ρ v → (Mori.principalDivisor ψ).coeff E = p (-m') v :=
    fun E ρ v h => by
      rw [hcoeff E]
      exact finsum_rayDat_eq p hσ hσs E h (fun v => p (-m') v)
  have hψE0 : ∀ E, ¬ (∃ ρ v, RayDat p σ E ρ v) → (Mori.principalDivisor ψ).coeff E = 0 :=
    fun E h => by
      rw [hcoeff E]
      exact finsum_rayDat_eq_zero p E h (fun v => p (-m') v)
  have hordE : ∀ E ρ v, RayDat p σ E ρ v →
      E.ordForm (Mori.RationalTopForms.toPluriForms (Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
        (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) = -1 :=
    fun E ρ v h => by
      rw [PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm p hσ hσs φ hφ b E,
        if_pos ⟨ρ, h.1, h.2.2.2⟩]
  have hordE0 : ∀ E, ¬ (∃ ρ v, RayDat p σ E ρ v) →
      E.ordForm (Mori.RationalTopForms.toPluriForms (Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
        (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) = 0 := by
    intro E hE
    rw [PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm p hσ hσs φ hφ b E, if_neg]
    rintro ⟨ρ, hρ, hEρ⟩
    obtain ⟨v, ⟨hv, hρv⟩, -⟩ := hρ.existsUnique_primitive_generator hσ hσs
    exact hE ⟨ρ, v, hρ, hv, hρv, hEρ⟩
  refine ⟨fun E => ?_, r, m', Mori.principalDivisor ψ, hr, hm', ?_,
    Mori.Divisor.isCartier_principalDivisor ψ, ?_⟩
  · by_cases hd : ∃ ρ v, RayDat p σ E ρ v
    · obtain ⟨ρ, v, h⟩ := hd
      rw [hΔE E ρ v h]
      have := hm ρ v h.1 h.2.1 h.2.2.1
      linarith
    · rw [hΔE0 E hd]
      norm_num
  · refine Mori.DivisorWithCoeffs.ext' fun E => ?_
    rw [Mori.Divisor.coeff_toQDivisor, Mori.DivisorWithCoeffs.coeff_smul,
      Mori.DivisorWithCoeffs.coeff_add, Mori.Divisor.coeff_toQDivisor]
    change _ = (r : ℤ) • (((Mori.PrimeDivisor.ordForm E (Mori.RationalTopForms.toPluriForms
      (Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
      (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) : ℤ) : ℚ) +
        Δ.coeff E)
    by_cases hd : ∃ ρ v, RayDat p σ E ρ v
    · obtain ⟨ρ, v, h⟩ := hd
      rw [hψE E ρ v h, hordE E ρ v h, hΔE E ρ v h]
      have h1 := hm' v
      simp only [map_neg, LinearMap.neg_apply, Int.cast_neg, zsmul_eq_mul, Int.cast_natCast]
      rw [h1]
      push_cast
      ring
    · rw [hψE0 E hd, hordE0 E hd, hΔE0 E hd]
      simp
  · intro Γ
    rw [Mori.coeff_principalDivisor,
      Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
      hψdef, rationalFunctionsEquivFunctionField_unitOfNeZero']

end ToricSide

section Resolution

open Limits MMP.Mori

local notation "PDiv" => MMP.Mori.PrimeDivisor

private theorem finite_irreducibleComponents_aux' {X : Scheme.{0}} [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI : IsNoetherian U.toScheme := {}
  haveI : TopologicalSpace.NoetherianSpace U := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

private theorem finite_irreducibleComponents_blowUp_aux' {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) :
    ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite := by
  haveI : IsLocallyNoetherian (blowUp I) :=
    LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  intro U hU
  exact finite_irreducibleComponents_aux' U hU

/-- The ideal sheaf of a nonempty monomial ideal is nonzero. -/
private theorem ofIdealTop_monomialIdeal_ne_bot_aux' {k : Type} [Field k] {M : Type}
    [AddCommGroup M] (P : AddSubmonoid M) {A : Set M} (hA : A.Nonempty) (hAP : A ⊆ P) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (MMP.supportedSubalgebra k P))).inv.hom (MMP.monomialIdeal k P A)) ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have h1 := congrArg (fun J : (Spec (CommRingCat.of (MMP.supportedSubalgebra k P))).IdealSheafData =>
    J.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal] at h1
  rw [show (homOfLE (le_top (a := (⊤ : (Spec (CommRingCat.of (MMP.supportedSubalgebra k P))).Opens)))) =
    𝟙 _ from rfl, CategoryTheory.op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
    Ideal.map_id] at h1
  have h2 : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (MMP.supportedSubalgebra k P))).inv.hom
      (MMP.monomialIdeal k P A) = ⊥ := h1.trans (congrFun Scheme.IdealSheafData.ideal_bot _)
  have hinj : Function.Injective
      (Scheme.ΓSpecIso (CommRingCat.of (MMP.supportedSubalgebra k P))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h3 := (Ideal.map_eq_bot_iff_of_injective hinj).1 h2
  have hmem : (⟨AddMonoidAlgebra.of' k M a, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact hAP ha⟩ : MMP.supportedSubalgebra k P) ∈ MMP.monomialIdeal k P A :=
    Ideal.subset_span ⟨a, ha, rfl⟩
  rw [h3] at hmem
  have h4 : AddMonoidAlgebra.of' k M a = 0 := congrArg Subtype.val ((Ideal.mem_bot).1 hmem)
  rw [AddMonoidAlgebra.of'_apply] at h4
  simp at h4

/-- An affine morphism locally of finite type is quasi-projective: the structure sheaf is
relatively ample. -/
private lemma isQuasiProjective_of_isAffineHom' {X S : Scheme.{0}} (f : X ⟶ S) [IsAffineHom f]
    [LocallyOfFiniteType f] : IsQuasiProjective f := by
  refine ⟨⟨inferInstance, inferInstance⟩, Stacks.Ample.unitModule X,
    Stacks.Ample.isInvertibleModule_unit X, ?_⟩
  refine (Stacks.AmpleBridge.isRelativelyAmple_iff_isRelativelyAmple f
    (Stacks.Ample.unitModule X)).mp ?_
  refine (Stacks.RelativeAmple.isRelativelyAmple_unitModule_iff f).mpr ?_
  intro V hV
  have : IsAffine (f ⁻¹ᵁ V).toScheme := hV.preimage f
  infer_instance

/-- The map induced on top forms by an algebra map is `KaehlerDifferential.mapExteriorPower`. -/
private theorem topFormsMap_eq_mapExteriorPower'' {k A B : Type} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (d : ℕ)
    (x : ⋀[A]^d Ω[A⁄k]) :
    Mori.topFormsMap k A B d x = KaehlerDifferential.mapExteriorPower k A B d x := by
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A d (M := Ω[A⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [KaehlerDifferential.mapExteriorPower_ιMulti, Mori.topFormsMap_ιMulti]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]

/-- The logarithmic form is compatible with extension of the field `K` to `K'`. -/
private theorem topFormsMap_logForm' {k : Type} [CommRing k] {M : Type*} [AddCommGroup M]
    {K K' : Type} [CommRing K] [CommRing K'] [iK : Algebra k K] [iK' : Algebra k K']
    [iKK : Algebra K K'] [iT : IsScalarTower k K K'] [iM : Algebra (AddMonoidAlgebra k M) K]
    [iM' : Algebra (AddMonoidAlgebra k M) K']
    (hc : ∀ z : AddMonoidAlgebra k M,
      algebraMap K K' (algebraMap (AddMonoidAlgebra k M) K z) =
        algebraMap (AddMonoidAlgebra k M) K' z)
    {n : ℕ} (m : Fin n → M) :
    Mori.topFormsMap k K K' n (logForm k K m) = logForm k K' m := by
  unfold logForm
  rw [Mori.topFormsMap_ιMulti]
  congr 1
  funext i
  rw [map_smul, KaehlerDifferential.map_D, hc, ← algebraMap_smul K', hc]

/-- The extension of function fields of a dominant morphism of integral schemes is compatible
with the pull-back of global sections. -/
private theorem germ_appTop_eq_functionFieldMap' {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] (f : Y ⟶ X) [IsDominant f] (a : Γ(X, ⊤)) :
    (Y.presheaf.germ ⊤ (genericPoint Y) (TopologicalSpace.Opens.mem_top _)).hom (f.appTop a) =
      functionFieldMap f ((X.presheaf.germ ⊤ (genericPoint X)
        (TopologicalSpace.Opens.mem_top _)).hom a) := by
  have key : X.germToFunctionField ⊤ ≫ (X.presheaf.stalkCongr
      (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
      f.stalkMap (genericPoint Y) = f.appTop ≫ Y.presheaf.germ ⊤ (genericPoint Y)
        (TopologicalSpace.Opens.mem_top _) := by
    rw [Scheme.germToFunctionField, TopCat.Presheaf.stalkCongr_hom]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [Scheme.Hom.germ_stalkMap]
    rfl
  exact congr($(key.symm).hom a)

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}

open scoped Classical in
/-- A smooth projective resolution `π : Y ⟶ X` of a normal variety, with a snc divisor
`S` of the prime divisors of `Y` over which the form `ω` has a pole and the characters have a
non-trivial order given by a vector `v F ∈ σ`. -/
private structure ToricRes (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    {X : Scheme.{0}} [IsIntegral X] (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX] {n : ℕ}
    (ω : Mori.RationalTopForms sX n) (χ : M → X.functionField) where
  Y : Scheme.{0}
  [isIntegral : IsIntegral Y]
  [isLocallyNoetherian : IsLocallyNoetherian Y]
  [isNormal : IsNormal Y]
  π : Y ⟶ X
  [isProper : IsProper π]
  [isDominant : IsDominant π]
  hY : Mori.IsNormalVariety ℂ (π ≫ sX)
  hbir : Mori.IsBirationalMorphism π
  hsm : Mori.IsSmoothScheme (π ≫ sX)
  S : Finset (PDiv Y)
  hsnc : Mori.DivisorWithCoeffs.IsSNC (π ≫ sX) (∑ F ∈ S, Finsupp.single F (1 : ℤ))
  v : PDiv Y → N
  hv : ∀ F ∈ S, (1 : 𝕜) ⊗ₜ[ℤ] v F ∈ σ ∧ (1 : 𝕜) ⊗ₜ[ℤ] v F ≠ 0
  hordθ : ∀ F : PDiv Y,
    F.ordForm (Mori.pullbackRationalPluriForms sX π (ω.toPluriForms sX)) =
      if F ∈ S then -1 else 0
  hordχ : ∀ (m' : M) (F : PDiv Y),
    Y.ord (functionFieldMap π (χ m')) F.genericPoint = if F ∈ S then p m' (v F) else 0

set_option maxHeartbeats 800000 in
/-- `exists_ray_linearitySubdivision_ord_character` for a general ideal sheaf `ℐ = I_A`. -/
private theorem exists_ray_ord_character_of_eq (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (hAσ : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (ℐ : (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData)
    (hℐ : ℐ = Scheme.IdealSheafData.ofIdealTop
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
        (monomialIdeal ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))
    (hI : ∀ U : (blowUp ℐ).Opens, IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    [IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)]
    [IsLocallyNoetherian (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)]
    (φ : M → (Mori.RationalFunctions
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI))ˣ)
    (hφ : ∀ m : M, ∃ a b : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      b ≠ 0 ∧ (a : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.of' ℂ M m * b ∧
      (φ m : Mori.RationalFunctions _) *
          Mori.rationalFunctionsPresheafTopEquiv _
            (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
              ((normalizedBlowUp _ hI).appTop.hom
                ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
                  (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b))) =
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((normalizedBlowUp _ hI).appTop.hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
                (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a))))
    (D : Mori.PrimeDivisor (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI))
    (hD : Disjoint D.support ((normalizedBlowUp _ hI).base ⁻¹' Set.range (Spec.map
      (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base)) :
    ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N),
      ρ ∈ linearitySubdivision 𝕜 p σ A hA ∧
      Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N))) = 1 ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
      ∀ m : M, Mori.PrimeDivisor.ord D (φ m) = p m v := by
  subst hℐ
  refine PointedCone.IsRationalPolyhedral.exists_ray_linearitySubdivision_ord_character p hσ hσs
    A hA hAσ hI φ ?_ D hD
  exact hφ

set_option maxHeartbeats 3200000 in
open scoped Classical in
/-- **A smooth toric resolution adapted to the logarithmic form and the characters.** The
normalized blow-up of `X_σ` along a monomial ideal `I_A`, with `A` given by the smooth projective
refinement theorem. -/
private theorem exists_toricRes (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsNormal (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) :
        affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ))]
    (φ : AddMonoidAlgebra ℂ M →+*
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
    (hφ : ∀ a : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      φ (a : AddMonoidAlgebra ℂ M) =
        (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
          (genericPoint (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) trivial
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M) :
    letI sX : affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ) :=
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    Nonempty (ToricRes p σ sX (logForm ℂ
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b :
        Mori.RationalTopForms sX n) (fun m => φ (AddMonoidAlgebra.of' ℂ M m))) := by
  classical
  set sX : affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) with hsX
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  have hvar : MMP.Mori.IsVariety ℂ sX := MMP.isVariety_affineToricVariety p hσ
  haveI : IsAffineHom sX := inferInstance
  have hQP : Mori.IsQuasiProjectiveVariety ℂ sX :=
    ⟨isQuasiProjective_of_isAffineHom' sX⟩
  obtain ⟨A, hA, hAσ, hsmooth, -⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_isSmooth (ι := Fin 0) p hσ hσs
      (fun e => e.elim0)
  set P := toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) with hP
  let ℐ : (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom (monomialIdeal ℂ P (A : Set M)))
  have hℐ : ℐ = Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom (monomialIdeal ℂ P (A : Set M))) := rfl
  have hℐ0 : ℐ ≠ ⊥ := ofIdealTop_monomialIdeal_ne_bot_aux' P (by exact_mod_cast hA) hAσ
  have hI := finite_irreducibleComponents_blowUp_aux' ℐ
  have hXV := isNormalVariety_normalizedBlowUp sX hvar ℐ hℐ0 hI
  have hsm := PointedCone.IsRationalPolyhedral.smooth_normalizedBlowUp p hσ hσs A hA hAσ hsmooth
    ℐ hℐ hI
  have hbir := isBirationalMorphism_normalizedBlowUp sX hvar ℐ hℐ0 hI
  have hproj := isProjectiveMorphism_of_isGrothendieckProjective_of_isQuasiProjectiveVariety ℂ sX
    hQP (normalizedBlowUp ℐ hI) (isGrothendieckProjective_normalizedBlowUp sX hvar ℐ hℐ0 hI)
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI) :=
    hXV.1.toIsIntegral
  haveI : IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI) :=
    hXV.2
  haveI : Mori.IsVariety ℂ (normalizedBlowUp ℐ hI ≫ sX) := hXV.1
  haveI : LocallyOfFiniteType (normalizedBlowUp ℐ hI ≫ sX) := hXV.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI) :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizedBlowUp ℐ hI ≫ sX)
  haveI : IsDominant (normalizedBlowUp ℐ hI) := hbir.isDominant
  haveI : IsProper (normalizedBlowUp ℐ hI) := isProper_of_isProjectiveMorphism _ hproj
  -- the boundary
  have hfin := PointedCone.IsRationalPolyhedral.finite_setOf_primeDivisor_disjoint_normalizedBlowUp
    (k := ℂ) p hσ hσs (A := (A : Set M)) A.finite_toSet (by simpa using hA) hAσ hI
  let 𝒟 := hfin.toFinset
  have hD𝒟 : ∀ D, D ∈ 𝒟 ↔ Disjoint D.support ((normalizedBlowUp ℐ hI).base ⁻¹' Set.range
      (Spec.map (CommRingCat.ofHom (supportedSubalgebra ℂ P).val.toRingHom)).base) := by
    intro D
    simp [𝒟]
    exact Iff.rfl
  have hsnc := PointedCone.IsRationalPolyhedral.isSNC_sum_primeDivisor_normalizedBlowUp p hσ hσs
    A hA hAσ hsmooth hI 𝒟 hD𝒟
  -- the identification of the function field of the blow-up
  have hnN : Module.finrank ℤ N = n := by
    have e := LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)
    have h1 : Module.finrank ℤ M = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have h2 := Module.finrank_linearMap ℤ ℤ N ℤ
    simp at h2
    rw [← h1, e.finrank_eq, h2]
  have hnX : topologicalKrullDim (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) = n := by
    rw [PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety ℂ p hσ hσs, hnN]
  have hnX' : topologicalKrullDim
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI) = n := by
    rw [← MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX
      (normalizedBlowUp ℐ hI ≫ sX) hbir]
    exact hnX
  let φ' : AddMonoidAlgebra ℂ M →+*
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField :=
    (functionFieldMap (normalizedBlowUp ℐ hI)).comp φ
  have hφ' : ∀ a : supportedSubalgebra ℂ P,
      φ' (a : AddMonoidAlgebra ℂ M) =
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).presheaf.germ ⊤
          (genericPoint
            (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)) trivial
          ((normalizedBlowUp ℐ hI).appTop
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ P))).inv a)) := by
    intro a
    have h1 : φ' (a : AddMonoidAlgebra ℂ M) =
        functionFieldMap (normalizedBlowUp ℐ hI) (φ (a : AddMonoidAlgebra ℂ M)) := rfl
    rw [h1, hφ a]
    exact (germ_appTop_eq_functionFieldMap' (normalizedBlowUp ℐ hI) _).symm
  have hθK : (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b :
      Mori.RationalTopForms sX n) ≠ 0 := by
    obtain ⟨D, hD, -⟩ :=
      PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor (k := ℂ) p hσ hσs
    exact (PointedCone.IsRationalPolyhedral.hasDivisor_logForm p hσ hσs (fun f => hφ f) b D hD).1
  have hord : ∀ E : PDiv
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI),
      E.ordForm (Mori.pullbackRationalPluriForms sX (normalizedBlowUp ℐ hI)
        (Mori.RationalTopForms.toPluriForms sX
          (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b))) =
        if E ∈ 𝒟 then -1 else 0 := by
    intro E
    letI := Mori.functionFieldAlgebra (normalizedBlowUp ℐ hI ≫ sX)
    letI iM' : Algebra (AddMonoidAlgebra ℂ M)
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField :=
      φ'.toAlgebra
    letI := Mori.functionFieldMapAlgebra (normalizedBlowUp ℐ hI)
    haveI := Mori.isScalarTower_functionFieldMap sX (normalizedBlowUp ℐ hI)
    have hmap := topFormsMap_logForm' (k := ℂ)
      (K := (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
      (K' := (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField)
      (iM := φ.toAlgebra) (iM' := iM') (fun z => rfl) ⇑b
    have hne : (logForm ℂ
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField
        ⇑b : Mori.RationalTopForms (normalizedBlowUp ℐ hI ≫ sX) n) ≠ 0 := by
      have hbij : Function.Bijective (algebraMap
          (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
            (blowUp ℐ) hI).functionField) := hbir.functionFieldMap_bijective
      have hinj := (MMP.FourfoldProofs.FractionalLogComplexProof.mapExteriorPower_bijective ℂ _ _
        hbij n).1
      intro h0
      apply hθK
      apply hinj
      rw [← topFormsMap_eq_mapExteriorPower'', hmap, map_zero]
      exact h0
    rw [MMP.ProgramBaseChange.pullbackRationalPluriForms_toPluriForms_eq sX
      (normalizedBlowUp ℐ hI) hnX hnX' _ _ hmap.symm hne]
    by_cases hE : E ∈ 𝒟
    · rw [if_pos hE]
      exact PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm_normalizedBlowUp_of_disjoint
        p hσ hσs A hAσ hA ℐ hℐ hI φ' hφ' b E ((hD𝒟 E).1 hE)
    · rw [if_neg hE]
      exact PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm_normalizedBlowUp
        p hσ hσs A hAσ hA ℐ hℐ hI φ' hφ' b E (fun hd => hE ((hD𝒟 E).2 hd))
  -- the characters on the blow-up
  have hχne : ∀ m : M,
      functionFieldMap (normalizedBlowUp ℐ hI) (φ (AddMonoidAlgebra.of' ℂ M m)) ≠ 0 := by
    intro m
    have hunit : IsUnit (AddMonoidAlgebra.of' ℂ M m) :=
      IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' ℂ M (-m)) (by
        simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.one_def])
    exact (map_ne_zero _).mpr (hunit.map φ).ne_zero
  let χY : M → (Mori.RationalFunctions
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI))ˣ :=
    fun m => unitOfNeZero' _ (hχne m)
  have hχY : ∀ m : M, ∃ a b : supportedSubalgebra ℂ P, b ≠ 0 ∧
      (a : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.of' ℂ M m * b ∧
      (χY m : Mori.RationalFunctions
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((normalizedBlowUp ℐ hI).appTop.hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ P))).inv.hom b))) =
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((normalizedBlowUp ℐ hI).appTop.hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ P))).inv.hom a))) := by
    intro m
    obtain ⟨a, b₀, hb₀, hab⟩ := exists_ab_character p hσ hσs m
    refine ⟨a, b₀, hb₀, hab, unitOfNeZero'_rel _ _ _ _ ?_⟩
    rw [← functionFieldMap_germToFunctionField_top' (normalizedBlowUp ℐ hI),
      ← functionFieldMap_germToFunctionField_top' (normalizedBlowUp ℐ hI), ← map_mul]
    congr 1
    have h1 := hφ b₀
    have h2 := hφ a
    have e : φ (AddMonoidAlgebra.of' ℂ M m) * φ (b₀ : AddMonoidAlgebra ℂ M) =
        φ (a : AddMonoidAlgebra ℂ M) := by
      rw [← map_mul, ← hab]
    rw [h1, h2] at e
    exact e
  have hordD : ∀ D : PDiv
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI), D ∈ 𝒟 →
      ∃ v : N, ((1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ ∧ (1 : 𝕜) ⊗ₜ[ℤ] v ≠ 0) ∧ ∀ m : M,
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).ord
          (functionFieldMap (normalizedBlowUp ℐ hI) (φ (AddMonoidAlgebra.of' ℂ M m)))
          D.genericPoint = p m v := by
    intro D hD
    obtain ⟨ρ, v, hρ, hfin1, hv, hρv, hordχ⟩ :=
      exists_ray_ord_character_of_eq p hσ hσs A hA hAσ ℐ hℐ hI χY hχY D ((hD𝒟 D).1 hD)
    have h1 : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ ρ := by
      rw [hρv]
      exact Submodule.subset_span rfl
    refine ⟨v, ⟨?_, ?_⟩, fun m => ?_⟩
    · obtain ⟨a, ha, σa, hσa, mm, hmm, hρ'⟩ := hρ
      have h2 : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := h1
      rw [hρ'] at h2
      have h3 : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (σa : Set (𝕜 ⊗[ℤ] N)) := h2.1
      rw [hσa] at h3
      exact h3.1
    · intro h0
      rw [hρv, h0] at hfin1
      have hbot : _root_.PointedCone.hull 𝕜 ({0} : Set (𝕜 ⊗[ℤ] N)) = ⊥ := by
        simp [_root_.PointedCone.hull]
      have h2 : ((_root_.PointedCone.hull 𝕜 ({0} : Set (𝕜 ⊗[ℤ] N)) :
          _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)) = {0} := by
        rw [hbot]; rfl
      rw [h2, Submodule.span_zero_singleton, finrank_bot] at hfin1
      exact absurd hfin1 (by norm_num)
    · have := hordχ m
      rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField'
        D (χY m)] at this
      have e : Mori.rationalFunctionsEquivFunctionField
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)
          (χY m : Mori.RationalFunctions
            (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)) =
          functionFieldMap (normalizedBlowUp ℐ hI) (φ (AddMonoidAlgebra.of' ℂ M m)) :=
        rationalFunctionsEquivFunctionField_unitOfNeZero' _ (hχne m)
      rw [e] at this
      exact this
  have hordD0 : ∀ D : PDiv
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI), D ∉ 𝒟 →
      ∀ m : M,
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).ord
          (functionFieldMap (normalizedBlowUp ℐ hI) (φ (AddMonoidAlgebra.of' ℂ M m)))
          D.genericPoint = 0 := by
    intro D hD m
    have hnd : ¬ Disjoint D.support ((normalizedBlowUp ℐ hI).base ⁻¹' Set.range
        (Spec.map (CommRingCat.ofHom (supportedSubalgebra ℂ P).val.toRingHom)).base) :=
      fun h => hD ((hD𝒟 D).2 h)
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    obtain ⟨a, b₀, hb₀, hab, hrel⟩ := hχY m
    have := PointedCone.IsRationalPolyhedral.ord_character_normalizedBlowUp_eq_zero p hσ hσs A hAσ
      hA ℐ hℐ hI m a b₀ hb₀ hab (χY m) hrel D ⟨x, hx1, hx2⟩
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField'
      D (χY m)] at this
    have e : Mori.rationalFunctionsEquivFunctionField
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)
        (χY m : Mori.RationalFunctions
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)) =
        functionFieldMap (normalizedBlowUp ℐ hI) (φ (AddMonoidAlgebra.of' ℂ M m)) :=
      rationalFunctionsEquivFunctionField_unitOfNeZero' _ (hχne m)
    rw [e] at this
    exact this
  choose! vF hvF using hordD
  exact ⟨{ Y := Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI
           π := normalizedBlowUp ℐ hI
           hY := hXV
           hbir := hbir
           hsm := (Mori.isSmoothScheme_iff _).mpr hsm
           S := 𝒟
           hsnc := hsnc
           v := vF
           hv := fun F hF => (hvF F hF).1
           hordθ := hord
           hordχ := fun m' F => by
             by_cases hF : F ∈ 𝒟
             · rw [if_pos hF]
               exact (hvF F hF).2 m'
             · rw [if_neg hF]
               exact hordD0 F hF m' }⟩

end Resolution

section Final

private theorem pos_of_mem_hull {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] (L : V →ₗ[𝕜] 𝕜) (G : Set V)
    (hG : ∀ g ∈ G, 0 < L g) {u : V} (hu : u ∈ PointedCone.hull 𝕜 G) :
    0 ≤ L u ∧ (L u = 0 → u = 0) := by
  induction hu using Submodule.span_induction with
  | mem g hg => exact ⟨(hG g hg).le, fun h => absurd h (hG g hg).ne'⟩
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨by rw [map_add]; exact add_nonneg hx.1 hy.1, fun h => ?_⟩
    rw [map_add] at h
    have h1 : L x = 0 := le_antisymm (by linarith [hx.1, hy.1]) hx.1
    have h2 : L y = 0 := le_antisymm (by linarith [hx.1, hy.1]) hy.1
    rw [hx.2 h1, hy.2 h2, add_zero]
  | smul a x _ hx =>
    have hc : (a • x : V) = (a : 𝕜) • x := rfl
    rw [hc, map_smul, smul_eq_mul]
    refine ⟨mul_nonneg a.2 hx.1, fun h => ?_⟩
    rcases mul_eq_zero.mp h with h0 | h0
    · rw [h0, zero_smul]
    · rw [hx.2 h0, smul_zero]

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}

/-- A nonzero lattice vector of `σ` pairs positively with `m`, if `m` is positive on the primitive
generators of the rays of `σ`. -/
private theorem pos_of_mem_cone (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (m : N →ₗ[ℤ] ℚ)
    (hm : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 0 < m v)
    {v : N} (hv : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ) (hv0 : (1 : 𝕜) ⊗ₜ[ℤ] v ≠ 0) : 0 < m v := by
  let m𝕜 : N →ₗ[ℤ] 𝕜 := (Rat.castHom 𝕜).toAddMonoidHom.toIntLinearMap ∘ₗ m
  let L : 𝕜 ⊗[ℤ] N →ₗ[𝕜] 𝕜 :=
    TensorProduct.AlgebraTensorModule.lift ((LinearMap.lsmul 𝕜 (N →ₗ[ℤ] 𝕜)).flip m𝕜)
  have hL : ∀ w : N, L ((1 : 𝕜) ⊗ₜ[ℤ] w) = ((m w : ℚ) : 𝕜) := by
    intro w
    simp [L, m𝕜]
  have hgen := PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hσ hσs
  have hv' : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ _root_.PointedCone.hull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) ''
      {v | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}) := by
    rw [← hgen]
    exact hv
  have key := pos_of_mem_hull L _ (fun g hg => by
    obtain ⟨w, ⟨ρ, hρ, hw, hρw⟩, rfl⟩ := hg
    rw [hL]
    exact_mod_cast hm ρ w hρ hw hρw) hv'
  have hpos : 0 < L ((1 : 𝕜) ⊗ₜ[ℤ] v) :=
    lt_of_le_of_ne key.1 fun h => hv0 (key.2 h.symm)
  rw [hL] at hpos
  exact_mod_cast hpos

include p in
/-- The function field of `X_σ` is a `ℂ[M]`-algebra extending `ℂ[P_σ] → ℂ(X_σ)`. -/
private theorem exists_ringHom_functionField (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))] :
    ∃ φ : AddMonoidAlgebra ℂ M →+*
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField,
      ∀ a : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        φ (a : AddMonoidAlgebra ℂ M) =
          (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
            (genericPoint (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) trivial
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a) := by
  classical
  haveI := (free_finite_of_perf' p).1
  haveI := (free_finite_of_perf' p).2
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra ℂ M) := inferInstance
  haveI : IsDomain (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  set R := supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) with hR
  let toFF : R →+* (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    ((affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
      (genericPoint (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (TopologicalSpace.Opens.mem_top _)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  letI : Algebra R (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    toFF.toAlgebra
  haveI : IsFractionRing R (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField := by
    haveI : IsDomain (CommRingCat.of R) := ‹IsDomain R›
    exact AlgebraicGeometry.functionField_isFractionRing_of_affine (CommRingCat.of R)
  haveI := PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ
    hσs ℂ (FractionRing (AddMonoidAlgebra ℂ M))
  let e : FractionRing (AddMonoidAlgebra ℂ M) ≃ₐ[R]
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    IsLocalization.algEquiv (nonZeroDivisors R) _ _
  exact ⟨(RingHomClass.toRingHom e).comp (algebraMap (AddMonoidAlgebra ℂ M)
    (FractionRing (AddMonoidAlgebra ℂ M))), fun f => e.commutes f⟩

end Final

section Abstract

open Limits MMP.Mori

local notation "PDiv" => MMP.Mori.PrimeDivisor

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX]

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **Klt from a smooth log resolution.** Let `X` be a normal variety with a nonzero rational top
form `ω`, `r (K_ω + Δ) = div(u⁻¹)` Cartier with the global local equation `u`, and
`π : Y ⟶ X` a smooth proper birational model, with snc divisor `S` such that `ord_F(π^*ω) = -1`
on `S` and `0` elsewhere, and `ord_F(π^*u) = -r c_F` on `S` and `0` elsewhere, with `c_F > 0` on
`S`. Then `(X, Δ)` is klt if every coefficient of `Δ` is `< 1`. -/
private theorem isKltPair_of_resolution
    (hX : IsNormalVariety ℂ sX) {n : ℕ} (hn : topologicalKrullDim X = n)
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {ω : RationalTopForms sX n} (hω : ω ≠ 0)
    {Δ : QDivisor X} (hΔ1 : ∀ P : PDiv X, Δ.coeff P < 1)
    {r : ℕ} (hr : 0 < r) {D : Divisor X}
    (hD : Divisor.toQDivisor D = (r : ℤ) • (Divisor.toQDivisor (topFormDivisor sX ω) + Δ))
    (hDc : D.IsCartier) {u : X.functionField} (hu : u ≠ 0)
    (hloc : ∀ Γ : PDiv X, D.coeff Γ = X.ord u Γ.genericPoint)
    {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (π : Y ⟶ X)
    [IsProper π] [IsDominant π]
    (hY : IsNormalVariety ℂ (π ≫ sX)) (hbir : IsBirationalMorphism π)
    (hsm : IsSmoothScheme (π ≫ sX))
    (S : Finset (PDiv Y))
    (hsnc : DivisorWithCoeffs.IsSNC (π ≫ sX) (∑ F ∈ S, Finsupp.single F (1 : ℤ)))
    (c : PDiv Y → ℚ) (hc : ∀ F ∈ S, 0 < c F)
    (hω_ord : ∀ F : PDiv Y,
      F.ordForm (pullbackRationalPluriForms sX π (ω.toPluriForms sX)) =
        if F ∈ S then -1 else 0)
    (hu_ord : ∀ F : PDiv Y,
      ((Y.ord (functionFieldMap π u) F.genericPoint : ℤ) : ℚ) =
        if F ∈ S then -((r : ℚ) * c F) else 0) :
    IsKltPair sX n K Δ := by
  haveI hvar : MMP.Mori.IsVariety ℂ sX := hX.1
  haveI : MMP.Mori.IsVariety ℂ (π ≫ sX) := hY.1
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (π ≫ sX)
  have hdimY : topologicalKrullDim Y = n := by
    rw [← MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (π ≫ sX) hbir]
    exact hn
  obtain ⟨KY, hKY⟩ := exists_isCanonicalDivisor_of_isSmoothScheme (π ≫ sX) hsm hdimY
  have hK₀ : (topFormDivisor sX ω).IsCanonicalDivisor sX n :=
    MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor hX hn hω
  have hlin : (topFormDivisor sX ω).LinearlyEquivalent K :=
    MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hX hn hω hK
  have hQ : (Divisor.toQDivisor (topFormDivisor sX ω) + Δ).IsQCartier :=
    ⟨(r : ℤ), by exact_mod_cast hr.ne', D, hD, hDc⟩
  have hP : IsPair sX Δ := ⟨hX, n, _, hK₀, hQ⟩
  -- the crepant boundary
  let ΔY : QDivisor Y := ∑ F ∈ S, Finsupp.single F (1 - c F)
  have hΔYc : ∀ F, DivisorWithCoeffs.coeff ΔY F = if F ∈ S then 1 - c F else 0 := by
    intro F
    simp only [ΔY, DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply, Finsupp.single_apply]
    by_cases hF : F ∈ S
    · simp [hF]
    · simp [hF]
  have hcrep : IsCrepantBoundary sX n (topFormDivisor sX ω) Δ π hY hbir ΔY := by
    refine MMP.Spreading.isCrepantBoundary_of_localEquations hX hn hY hbir hdimY hω hr hD hDc
      (fun F => ⟨⊤, u, hu, trivial, fun Γ _ => hloc Γ, ?_⟩)
    rw [hu_ord F, hω_ord F, hΔYc F]
    by_cases hF : F ∈ S <;> simp [hF] <;> ring
  have hΔYsnc : DivisorWithCoeffs.IsSNC (π ≫ sX) ΔY := by
    refine hsnc.of_support_subset ?_
    intro F hF
    have hFS : F ∈ S := by
      by_contra hFS
      rw [Finsupp.mem_support_iff] at hF
      have h0 := hΔYc F
      rw [if_neg hFS] at h0
      exact hF h0
    simp [Finsupp.mem_support_iff, Finsupp.finset_sum_apply, Finsupp.single_apply, hFS]
  have hΔYlt : ∀ F, DivisorWithCoeffs.coeff ΔY F < 1 := by
    intro F
    rw [hΔYc F]
    split_ifs with h
    · linarith [hc F h]
    · norm_num
  have hkltY : IsKltPair (π ≫ sX) n KY ΔY := isKltPair_of_isSNC (π ≫ sX) hY hsm hKY hΔYsnc hΔYlt
  obtain ⟨δ, hδ, hδ1, hδc⟩ : ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧ ∀ F ∈ S, δ ≤ c F := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨1, one_pos, le_rfl, by simp⟩
    · obtain ⟨F₀, hF₀, hmin⟩ := S.exists_min_image c hS
      exact ⟨min 1 (c F₀), lt_min one_pos (hc F₀ hF₀), min_le_left _ _,
        fun F hF => (min_le_right _ _).trans (hmin F hF)⟩
  have hΔYle : ∀ F, DivisorWithCoeffs.coeff ΔY F ≤ 1 - δ := by
    intro F
    rw [hΔYc F]
    split_ifs with h
    · linarith [hδc F h]
    · linarith
  have hmin := IsCrepantBoundary.discrep_eq_min hP hK₀ hKY hcrep
  have hdisc : (-1 : EReal) < discrep sX n (topFormDivisor sX ω) Δ := by
    rw [hmin]
    refine lt_min hkltY.2.1 ?_
    refine lt_of_lt_of_le (b := (((-(1 - δ) : ℚ) : ℝ) : EReal)) ?_ (le_sInf ?_)
    · have h1 : (-1 : ℝ) < ((-(1 - δ) : ℚ) : ℝ) := by
        push_cast
        have : (0 : ℝ) < δ := by exact_mod_cast hδ
        linarith
      simpa using (EReal.coe_lt_coe_iff.mpr h1)
    · rintro _ ⟨E, a, -, ha, rfl⟩
      have h := ha.eq (hcrep E)
      rw [h]
      refine EReal.coe_le_coe_iff.mpr ?_
      have := hΔYle E
      have h2 : (-(1 - δ) : ℚ) ≤ -(DivisorWithCoeffs.coeff ΔY E) := by linarith
      exact_mod_cast h2
  refine ⟨⟨hX, hK, hQ.add_of_linearlyEquivalent hlin⟩, ?_, roundDown_nonpos_iff.mpr hΔ1⟩
  exact lt_of_lt_of_le hdisc (le_discrep_iff.mpr fun D' a hD' ha =>
    discrep_le hD' (MMP.Spreading.isDiscrepancy_of_linearlyEquivalent ha hlin))

end Abstract

end Helpers

set_option maxHeartbeats 3200000 in
/-- **Toric klt pairs.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a strictly convex rational polyhedral cone,
where `N` is a lattice with dual `M` under the perfect pairing `p`, and let
`m ∈ M_ℚ = Hom(N, ℚ)` with `⟨m, v_ρ⟩ > 0` for the primitive generator `v_ρ` of every ray `ρ` of
`σ`. Let `Δ` be the `ℚ`-divisor `∑_{ρ ∈ σ(1)} (1 - ⟨m, v_ρ⟩) D_ρ` on the affine toric variety
`X_σ = Spec ℂ[P_σ]`. Then for every canonical divisor `K` of `X_σ` of dimension `n`, the pair
`(X_σ, Δ)` is klt. -/
@[mmp "lem_tsr_toric_klt"]
public theorem PointedCone.IsRationalPolyhedral.isKltPair_sum_toricDivisor
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsNormal (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    (m : N →ₗ[ℤ] ℚ)
    (hm : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 0 < m v)
    (Δ : Mori.QDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hΔ : ∀ E : Mori.PrimeDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      Δ.coeff E = ∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N)
        (_ : PointedCone.IsRayOf p ρ σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) =
            Set.range (fun n : ℕ => n • v) ∧
          ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
          E.idealSheaf = toricDivisor ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
        (1 - m v))
    {n : ℕ} {K : Mori.Divisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))}
    (hK : K.IsCanonicalDivisor
      (Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))) n) :
    Mori.IsKltPair
      (Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
      n K Δ := by
  classical
  haveI := (free_finite_of_perf' p).1
  haveI := (free_finite_of_perf' p).2
  haveI := isAddTorsionFree_of_perf' p
  set sX : affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) with hsX
  have hvar : Mori.IsVariety ℂ sX := isVariety_affineToricVariety p hσ
  haveI : LocallyOfFiniteType sX := hvar.toLocallyOfFiniteType
  haveI : QuasiCompact sX := hvar.toQuasiCompact
  haveI : CompactSpace (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    QuasiCompact.compactSpace_of_compactSpace sX
  have hX : Mori.IsNormalVariety ℂ sX := ⟨hvar, inferInstance⟩
  have hn : topologicalKrullDim (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) = n :=
    hK.topologicalKrullDim_eq
  have hnN : Module.finrank ℤ N = n := by
    have h := PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety ℂ p hσ hσs
    rw [h] at hn
    exact_mod_cast hn
  have hMN : Module.finrank ℤ M = n := by
    have e := LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)
    have h2 := Module.finrank_linearMap ℤ ℤ N ℤ
    simp at h2
    rw [e.finrank_eq, h2, hnN]
  let b : Module.Basis (Fin n) ℤ M := Module.finBasisOfFinrankEq ℤ M hMN
  obtain ⟨φ, hφ⟩ := exists_ringHom_functionField p hσ hσs
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  obtain ⟨hΔ1, r, m', D, hr, hm', hD, hDc, hloc⟩ := toric_X_data p hσ hσs φ hφ b m hm Δ hΔ
  obtain ⟨R⟩ := exists_toricRes p hσ hσs φ hφ b
  haveI := R.isIntegral
  haveI := R.isLocallyNoetherian
  haveI := R.isNormal
  haveI := R.isProper
  haveI := R.isDominant
  have hθK : (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b :
      Mori.RationalTopForms sX n) ≠ 0 := by
    obtain ⟨D', hD', -⟩ :=
      PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor (k := ℂ) p hσ hσs
    exact (PointedCone.IsRationalPolyhedral.hasDivisor_logForm p hσ hσs (fun f => hφ f) b D'
      hD').1
  have hunit : IsUnit (AddMonoidAlgebra.of' ℂ M (-m')) :=
    IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' ℂ M m') (by
      simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.one_def])
  have hu : φ (AddMonoidAlgebra.of' ℂ M (-m')) ≠ 0 := (hunit.map φ).ne_zero
  have hpos : ∀ F ∈ R.S, 0 < m (R.v F) := fun F hF =>
    pos_of_mem_cone p hσ hσs m hm (R.hv F hF).1 (R.hv F hF).2
  have hu_ord : ∀ F : Mori.PrimeDivisor R.Y,
      ((R.Y.ord (functionFieldMap R.π (φ (AddMonoidAlgebra.of' ℂ M (-m')))) F.genericPoint : ℤ) :
        ℚ) = if F ∈ R.S then -((r : ℚ) * m (R.v F)) else 0 := by
    intro F
    have h := R.hordχ (-m') F
    by_cases hF : F ∈ R.S
    · rw [if_pos hF] at h ⊢
      change _ = _ at h
      rw [h]
      simp only [map_neg, LinearMap.neg_apply, Int.cast_neg, hm' (R.v F)]
    · rw [if_neg hF] at h ⊢
      change _ = _ at h
      rw [h]
      simp
  exact isKltPair_of_resolution hX hn hK hθK hΔ1 hr hD hDc hu hloc R.π R.hY R.hbir R.hsm R.S
    R.hsnc (fun F => m (R.v F)) hpos R.hordθ hu_ord

end MMP

end
