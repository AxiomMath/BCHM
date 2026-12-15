module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.RingTheory.MonoidAlgebra.MonomialIdeal
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyBasic
public import MMP.AlgebraicGeometry.Morphisms.Birational.NormalizationFinite

/-!
# The normalized blow-up of a monomial ideal is an isomorphism over the torus

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral
cone, and let `A ⊆ P_σ` be a finite nonempty set of lattice points of the dual cone. Let
`π : X_{σ,A} → X_σ` be the normalized blow-up of `X_σ = Spec k[P_σ]` along the monomial ideal
`I_A = (χ^a : a ∈ A)`. Then `π` restricts to an isomorphism `π⁻¹(ι_σ(T_N)) → ι_σ(T_N)`, where
`ι_σ : T_N = Spec k[M] → X_σ` is induced by the inclusion `k[P_σ] ⊆ k[M]`.

## Main results

* `PointedCone.IsRationalPolyhedral.isIso_normalizedBlowUp_restrict_torus`: the restriction
  `π ∣_ U` of the normalized blow-up to the open `U = ι_σ(T_N)` is an isomorphism.

## Implementation notes

[CLS11] works over `ℂ` with real cones; here `k` is an arbitrary field and the cone lives over an
arbitrary linearly ordered field `𝕜`. The lattices are encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` finite and free.

The ideal sheaf `I_A` on `X_σ` is `Scheme.IdealSheafData.ofIdealTop` of the image of
`monomialIdeal k P_σ A` under `Scheme.ΓSpecIso`; it is passed as `ℐ` together with the equation
`hℐ` defining it, so that the finiteness hypothesis `hI` under which `normalizedBlowUp` is formed
can refer to it.

The image `ι_σ(T_N)` is open (it is the principal open set `D(χ^m)` of a suitable `m ∈ P_σ`),
and is given here as an open `U` of `X_σ` together with the equation `hU` identifying its
underlying set with the range of `ι_σ`. The restriction of `π` over `U` is Mathlib's
`morphismRestrict`, `π ∣_ U : π⁻¹ᵁ U ⟶ U`.

The monomial ideal `I_A` is the unit ideal at every point of `U`, since some `χ^a` is a unit of
`k[M]`; hence the blow-up `μ` of `X_σ` along `I_A` is an isomorphism over `U`. As `X_σ` is normal,
so is `U`, hence so is `μ⁻¹(U) ≅ U`, and the normalization `ν` of the blow-up is an isomorphism
over `μ⁻¹(U)`. Then `π = ν ≫ μ` restricts to the composite of two isomorphisms over `U`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], Chapter 11
-/

open TensorProduct CategoryTheory AlgebraicGeometry

public section

universe u

namespace MMP

/-- If `f ∣_ V` is an isomorphism, so is `f ∣_ U` for every open `U ≤ V`. -/
private theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens}
    (h : U ≤ V) [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  have e := morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U)
  have h1 : IsIso (f ∣_ V ∣_ (V.ι ⁻¹ᵁ U)) := inferInstance
  have h2 : IsIso (f ∣_ V.ι ''ᵁ (V.ι ⁻¹ᵁ U)) := by
    have := (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme) e).1
      ((MorphismProperty.isomorphisms.iff _).2 h1)
    exact (MorphismProperty.isomorphisms.iff _).1 this
  have h3 : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 h
  rwa [h3] at h2

/-- A scheme with an open immersion into a normal scheme is normal. -/
private theorem isNormal_of_isOpenImmersion' {A B : Scheme.{u}} [IsNormal B] (f : A ⟶ B)
    [IsOpenImmersion f] : IsNormal A := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · haveI := IsNormal.stalk_isDomain (X := B) (f x)
    haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
    exact (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  · haveI := IsNormal.stalk_normal (X := B) (f x)
    haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
    exact (IsIntegrallyClosed.of_equiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv)

private theorem isUnit_of'' {k M : Type*} [Field k] [AddCommGroup M] (m : M) :
    IsUnit (AddMonoidAlgebra.of' k M m) :=
  IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k M (-m)) (by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def])

/-- The monomial ideal sheaf is the unit ideal at every point of the image of the torus. -/
private theorem le_support_compl {k M : Type*} [Field k] [AddCommGroup M] (P : AddSubmonoid M)
    {A : Set M} {a : M} (ha : a ∈ A) (haP : a ∈ P)
    (U : (Spec (CommRingCat.of (supportedSubalgebra k P))).Opens)
    (hU : (U : Set (Spec (CommRingCat.of (supportedSubalgebra k P)))) =
      Set.range (Spec.map (CommRingCat.ofHom (supportedSubalgebra k P).val.toRingHom)).base) :
    U ≤ (Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra k P))).inv.hom
        (monomialIdeal k P A))).support.compl := by
  intro x hx
  have hx' : x ∈ Set.range
      (Spec.map (CommRingCat.ofHom (supportedSubalgebra k P).val.toRingHom)).base := hU ▸ hx
  obtain ⟨w, rfl⟩ := hx'
  let r : supportedSubalgebra k P := ⟨AddMonoidAlgebra.of' k M a, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact haP⟩
  have hmem : r ∈ monomialIdeal k P A := Ideal.subset_span ⟨a, ha, rfl⟩
  have hJ := Ideal.mem_map_of_mem (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra k P))).inv.hom hmem
  intro hsupp
  have hsupp' : (Spec.map (CommRingCat.ofHom (supportedSubalgebra k P).val.toRingHom)).base w ∈
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra k P))).inv.hom
        (monomialIdeal k P A))).support : Set _) := hsupp
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.mem_zeroLocus_iff] at hsupp'
  apply hsupp' _ hJ
  rw [basicOpen_eq_of_affine]
  simp only [Iso.inv_hom_id_apply]
  show PrimeSpectrum.comap (supportedSubalgebra k P).val.toRingHom w ∈
    (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (supportedSubalgebra k P)))
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  intro h
  exact w.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ (show (r : AddMonoidAlgebra k M) ∈ w.asIdeal from h)
      (isUnit_of'' a))

/-- **The normalized blow-up is an isomorphism over the torus.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient
rational polyhedral cone, `A ⊆ P_σ` finite and nonempty, and `π : X_{σ,A} → X_σ` the normalized
blow-up of `X_σ` along the monomial ideal sheaf `I_A`. If `U ⊆ X_σ` is the open set
`ι_σ(T_N)`, then `π ∣_ U : π⁻¹(U) → U` is an isomorphism. -/
@[mmp "lem_tsr_normalized_blowup_torus_iso"]
public theorem PointedCone.IsRationalPolyhedral.isIso_normalizedBlowUp_restrict_torus
    {k : Type*} [Field k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hA₀ : A.Nonempty)
    (ℐ : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData)
    (hℐ : ℐ = Scheme.IdealSheafData.ofIdealTop
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
        (monomialIdeal k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))
    (hI : ∀ V : (blowUp ℐ).Opens, IsCompact (V : Set (blowUp ℐ)) →
      (irreducibleComponents V).Finite)
    (U : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).Opens)
    (hU : (U : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) =
      Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base) :
    IsIso (normalizedBlowUp ℐ hI ∣_ U) := by
  haveI : IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k p hσ hσs
  obtain ⟨a, ha⟩ := hA₀
  have hle : U ≤ ℐ.support.compl := by
    rw [hℐ]
    exact le_support_compl _ ha (hA ha) U hU
  haveI : IsIso (blowUpToBase ℐ ∣_ ℐ.support.compl) := isIso_blowUpToBase_restrict_compl_support ℐ
  haveI hμ : IsIso (blowUpToBase ℐ ∣_ U) := isIso_morphismRestrict_of_le _ hle
  haveI : IsNormal ((blowUpToBase ℐ ⁻¹ᵁ U : (blowUp ℐ).Opens) : Scheme) :=
    isNormal_of_isOpenImmersion' (blowUpToBase ℐ ∣_ U)
  have hν : IsIso (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp ℐ) hI ∣_
      (blowUpToBase ℐ ⁻¹ᵁ U)) :=
    Scheme.isIso_normalization_restrict_of_isNormal _ hI _ inferInstance
  show IsIso ((Stacks.AlgebraicGeometry.Normalization.normalization (blowUp ℐ) hI ≫
    blowUpToBase ℐ) ∣_ U)
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hν hμ

end MMP

end
