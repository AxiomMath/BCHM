module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.NormalVariety
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.Charts
public import MMP.AlgebraicGeometry.Dimension.VarietyDimensionFormula
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toric.Dimension
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.Analysis.Convex.Fan.LinearityCone

/-!
# The dimension of a toric normalized blow-up

Let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral cone, let `A ⊆ P_σ` be a finite nonempty
set of lattice points, and let `π : X_{σ,A} → X_σ` be the normalized blow-up of the affine toric
variety `X_σ = Spec ℂ[P_σ]` along the monomial ideal sheaf `I_A`. Then `X_{σ,A}` has dimension
`rank N`.

Indeed `X_{σ,A}` is a variety, so its dimension is the dimension of the local ring at any closed
point `x`. Such a point lies in a chart `U_a ≅ X_{σ_a}`, and `X_{σ_a}` is an affine toric variety
of dimension `rank N`; the local rings of `X_{σ,A}` at `x` and of `X_{σ_a}` at the corresponding
closed point agree.

## Main results

* `PointedCone.IsRationalPolyhedral.topologicalKrullDim_normalizedBlowUp`:
  `dim X_{σ,A} = rank N`.

## Implementation notes

The lattice `N` is a free `ℤ`-module of finite rank, perfectly paired with `M` by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and the reals are replaced by an arbitrary linearly ordered field `𝕜`.
A cone is a salient rational polyhedral pointed cone. The ideal sheaf `I_A` is
`AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop` of the image of `monomialIdeal ℂ P_σ A`
under the inverse of `AlgebraicGeometry.Scheme.ΓSpecIso`, and `X_{σ,A}` is the source of
`normalizedBlowUp I_A hI`, where `hI` is the finiteness condition on the irreducible
components of the blow-up under which the normalization is defined. The dimension of a scheme is
the Krull dimension `topologicalKrullDim` of its underlying space, and the rank of `N` is
`Module.finrank ℤ N`. The group `M` lives in `Type`, the universe of `ℂ`, so that `X_{σ,A}` is a
scheme over `ℂ` in the same universe.

Both hypotheses on the data are needed: for `A = ∅` the ideal `I_A` is zero and `X_{σ,A}` is
empty, and if `σ` contains a line then `X_σ`, hence `X_{σ,A}`, has dimension less than `rank N`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

open CategoryTheory AlgebraicGeometry TensorProduct

public section

namespace MMP

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- The ideal sheaf of a nonempty monomial ideal is nonzero. -/
private theorem ofIdealTop_monomialIdeal_ne_bot' {M : Type*} [AddCommGroup M] (P : AddSubmonoid M)
    {A : Set M} (hA : A.Nonempty) (hAP : A ⊆ P) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom (monomialIdeal ℂ P A)) ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have h1 := congrArg (fun J : (Spec (CommRingCat.of (supportedSubalgebra ℂ P))).IdealSheafData =>
    J.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal] at h1
  rw [show (homOfLE (le_top (a := (⊤ : (Spec (CommRingCat.of (supportedSubalgebra ℂ P))).Opens)))) =
    𝟙 _ from rfl, CategoryTheory.op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
    Ideal.map_id] at h1
  have h2 : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom
      (monomialIdeal ℂ P A) = ⊥ := h1.trans (congrFun Scheme.IdealSheafData.ideal_bot _)
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h3 := (Ideal.map_eq_bot_iff_of_injective hinj).1 h2
  have hmem : (⟨AddMonoidAlgebra.of' ℂ M a, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact hAP ha⟩ : supportedSubalgebra ℂ P) ∈ monomialIdeal ℂ P A :=
    Ideal.subset_span ⟨a, ha, rfl⟩
  rw [h3] at hmem
  have h4 : AddMonoidAlgebra.of' ℂ M a = 0 := congrArg Subtype.val ((Ideal.mem_bot).1 hmem)
  rw [AddMonoidAlgebra.of'_apply] at h4
  simp at h4

/-- If a closed point `h y` of an integral scheme `X` locally of finite type over a field lies in
the image of an open immersion `h : Y ⟶ X` from an integral scheme `Y` locally of finite type
over the field, then `X` and `Y` have the same dimension. -/
private theorem topologicalKrullDim_eq_of_isOpenImmersion {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType f]
    [IsIntegral Y] [LocallyOfFiniteType g] (h : Y ⟶ X) [IsOpenImmersion h] {y : Y}
    (hy : IsClosed ({h y} : Set X)) : topologicalKrullDim X = topologicalKrullDim Y := by
  have hy' : IsClosed ({y} : Set Y) := by
    have : ({y} : Set Y) = h.base ⁻¹' {h y} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun hz => hz ▸ rfl, fun hz => h.isOpenEmbedding.injective hz⟩
    rw [this]
    exact hy.preimage h.continuous
  let W : TopologicalSpace.IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have h1 := (dimension_formula_of_isGenericPoint f (W := W) (η := genericPoint X)
    (genericPoint_spec X)).2.2.1 (h y) hy
  have h2 := (dimension_formula_of_isGenericPoint g (W := ⟨Set.univ,
    IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩) (η := genericPoint Y)
    (genericPoint_spec Y)).2.2.1 y hy'
  have h3 : ringKrullDim (X.presheaf.stalk (h y)) = ringKrullDim (Y.presheaf.stalk y) :=
    (asIso (h.stalkMap y)).commRingCatIsoToRingEquiv.ringKrullDim
  rw [← h1, ← h2, h3]

/-- An integral scheme locally of finite type over `ℂ` with an open immersion from an affine
toric variety `X_τ` through a closed point has dimension `rank N`. -/
private theorem topologicalKrullDim_eq_finrank_of_isOpenImmersion_affineToricVariety
    {𝕜 : Type*} {M : Type} {N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Module.Finite ℤ M] [IsAddTorsionFree M]
    (S : Set (𝕜 ⊗[ℤ] N)) (τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (hS : (τ : Set _) = S)
    (hτ : PointedCone.IsRationalPolyhedral τ) (hτs : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [IsIntegral X] [LocallyOfFiniteType f]
    (h : affineToricVariety ℂ 𝕜 p S ⟶ X) [IsOpenImmersion h] {y : affineToricVariety ℂ 𝕜 p S}
    (hy : IsClosed ({h y} : Set X)) :
    topologicalKrullDim X = (Module.finrank ℤ N : WithBot ℕ∞) := by
  subst hS
  haveI hvar := isVariety_affineToricVariety (k := ℂ) p hτ
  haveI : IsIntegral (affineToricVariety ℂ 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) :=
    AlgebraicGeometry.IsVariety.toIsIntegral (k := ℂ) (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))))))
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))))) :=
    hvar.toLocallyOfFiniteType
  rw [topologicalKrullDim_eq_of_isOpenImmersion f (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))))) h hy]
  exact PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety ℂ p hτ hτs

/-- **Dimension of a toric normalized blow-up.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational
polyhedral cone, `A ⊆ P_σ` finite and nonempty, and `X_{σ,A}` the source of the normalized
blow-up `π : X_{σ,A} ⟶ X_σ` along the monomial ideal sheaf `I_A`. Then
`dim X_{σ,A} = rank N`. -/
@[mmp "lem_tsr_normalized_blowup_dimension"]
public theorem PointedCone.IsRationalPolyhedral.topologicalKrullDim_normalizedBlowUp
    {𝕜 : Type*} {M : Type} {N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (hAσ : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hI : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
          (monomialIdeal ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite) :
    topologicalKrullDim (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) =
      (Module.finrank ℤ N : WithBot ℕ∞) := by
  classical
  haveI hfree : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  have hvar := isVariety_affineToricVariety (k := ℂ) p hσ
  have hI0 := ofIdealTop_monomialIdeal_ne_bot' (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (A := (A : Set M)) (by simpa using hA) hAσ
  have hNV := isNormalVariety_normalizedBlowUp _ hvar _ hI0 hI
  let g := normalizedBlowUp _ hI ≫ Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
  have hX'var : IsVariety ℂ g := hNV.1
  haveI hint : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    AlgebraicGeometry.IsVariety.toIsIntegral (k := ℂ) g
  haveI : LocallyOfFiniteType g := hX'var.toLocallyOfFiniteType
  obtain ⟨x, -, hx⟩ := (closedPoints_of_locallyOfFiniteType_field ℂ).2.1 g Set.univ isClosed_univ
    (Set.univ_nonempty)
  have hch := PointedCone.IsRationalPolyhedral.exists_opens_iso_affineToricVariety_of_normalizedBlowUp
    p hσ hσs A hA hAσ hI
  obtain ⟨U, ι, hcov, -⟩ := hch
  have hxU : x ∈ (⨆ a, U a) := by rw [hcov]; trivial
  obtain ⟨a, hxa⟩ := TopologicalSpace.Opens.mem_iSup.1 hxU
  obtain ⟨τ, hτset, hτ, hτs⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA a.2
  obtain ⟨y, hy⟩ := (Scheme.homeoOfIso (ι a)).surjective ⟨x, hxa⟩
  have hyx : ((ι a).hom ≫ (U a).ι) y = x := by
    have := congrArg Subtype.val hy
    exact this
  refine topologicalKrullDim_eq_finrank_of_isOpenImmersion_affineToricVariety p _ τ hτset hτ hτs
    g ((ι a).hom ≫ (U a).ι) (y := y) ?_
  rw [hyx]
  exact hx

end MMP

end
