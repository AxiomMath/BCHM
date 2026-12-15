module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Toric.LogForm
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Birational
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.Charts
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BoundaryPrimeDivisors
public import MMP.AlgebraicGeometry.Toric.Divisor.PrimeDivisorOutsideTorus
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormOrder
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormLocalRing
import all MMP.AlgebraicGeometry.Toric.NormalizedBlowup.Charts
import all MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BoundaryPrimeDivisors
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Resolution.CurveOnSurface.WeakSequenceLengthBound
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Toric.Boundary.UnionToricDivisors
public import MMP.AlgebraicGeometry.Toric.Boundary.TorusComplement

/-!
# The logarithmic form along boundary divisors of a toric normalized blow-up

Let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral cone, `A ⊆ P_σ` a finite nonempty set of
lattice points and `π : X_{σ,A} → X_σ` the normalized blow-up of the affine toric variety
`X_σ = Spec k[P_σ]` along the monomial ideal sheaf `I_A`. Since `π` is birational, the function
field of `X_{σ,A}` is identified with `k(M)`, and for a basis `m₁, …, mₙ` of `M` the logarithmic
form `θ = dχ^{m₁}/χ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}/χ^{mₙ}` is a rational top form on `X_{σ,A}`. Its order
along every prime divisor `D` of `X_{σ,A}` contained in the complement of `π⁻¹(ι_σ(T_N))` is `-1`.

Indeed, `X_{σ,A}` is covered by affine toric charts `X_{σ_a}`, compatibly with the
identifications of function fields; a prime divisor `D` avoiding `π⁻¹(ι_σ(T_N))` meets some
chart in a prime divisor avoiding its torus, which is a toric divisor `D_ρ` of that chart, and
`ord_{D_ρ}(θ) = -1`.

## Main results

* `PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm_normalizedBlowUp_of_disjoint`:
  for a prime divisor `D` of `X_{σ,A}` disjoint from `π⁻¹(ι_σ(T_N))`, `ord_D(θ) = -1`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary field `k` and `ℝ` by a linearly ordered
field `𝕜`; the lattices are encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of
finite rank. The field `k` and the group `M` live in one universe, so that `X_σ` and `X_{σ,A}` are
schemes over `Spec k` in that universe.

The ideal sheaf `I_A` is `Scheme.IdealSheafData.ofIdealTop` of the image of
`monomialIdeal k P_σ A` in the global sections of `X_σ`; it is passed as `ℐ` with the equation `hℐ`
defining it, and `hI` is the finiteness condition under which `normalizedBlowUp` is formed. The
scheme `X_{σ,A}` is the source of `π = normalizedBlowUp ℐ hI`; it is a scheme over `k` through `π`
followed by the structure morphism `Spec k[P_σ] → Spec k`. Integrality and local Noetherianity
of `X_{σ,A}`, needed to form orders along prime divisors, are instance arguments.

The identification of the function field `K` of `X_{σ,A}` with `k(M)` is a ring homomorphism
`φ : k[M] → K` restricting on `k[P_σ] ⊆ k[M]` to the map `k[P_σ] = Γ(X_σ, 𝒪) → Γ(X_{σ,A}, 𝒪) → K`
induced by `π`; `θ` is formed in `K` through `φ`. Such a `φ` exists and is unique since `π` is
birational and `k[M]` is obtained from `k[P_σ]` by inverting characters.

A prime divisor `D` is contained in the complement of `π⁻¹(ι_σ(T_N))` when the support of its
ideal sheaf is disjoint from the preimage under `π` of the set-theoretic range of
`ι_σ : Spec k[M] → X_σ`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal embeddings I*][KKMS73], I.2
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §8.2
-/

open TensorProduct AlgebraicGeometry CategoryTheory

public section

namespace MMP

universe u

section Helpers

/-- A prime divisor of the normalized blow-up disjoint from the torus preimage comes from a toric
divisor of an affine toric chart `X_{τ}`, `τ ⊆ σ`, which maps to the normalized blow-up by an open
immersion over `X_σ`. -/
private theorem chart_aux {k : Type u} [Field k] {𝕜 : Type*} {M : Type u} {N : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (ℐ : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData) (hℐ : ℐ ≠ ⊥)
    (hI : ∀ U : (blowUp ℐ).Opens, IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (W : A → (blowUp ℐ).Opens)
    (γ : ∀ a : A, (W a).toScheme ≅
      Spec (.of (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))))
    (hRT : ∀ a : A, supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
    (hcov : ⨆ a, W a = ⊤)
    (hcomp : ∀ a : A, (γ a).hom ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hRT a)).toRingHom) =
        (W a).ι ≫ blowUpToBase ℐ)
    (D : Mori.PrimeDivisor
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI))
    (hD : Disjoint (D.idealSheaf.support : Set _)
        ((normalizedBlowUp ℐ hI).base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
          (supportedSubalgebra k (toricMonoid 𝕜 p
            (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base)) :
    ∃ (τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (_ : PointedCone.IsRationalPolyhedral τ)
      (_ : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
      (hτσ : (τ : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)))
      (j : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)
      (_ : IsOpenImmersion j)
      (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))
      (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)),
      j ≫ normalizedBlowUp ℐ hI = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (supportedSubalgebra_mono_of_le_k (toricMonoid_anti p hτσ))).toRingHom) ∧
      OpenWeilRestriction.primeDivisorMap j E = D ∧ PointedCone.IsRayOf p ρ τ ∧
      E.idealSheaf = toricDivisor k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) := by
  classical
  haveI := moduleFinite_of_perfPair p
  haveI := moduleFree_of_perfPair p
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  haveI := isDomain_addMonoidAlgebra_k k M
  haveI hBint : IsIntegral (blowUp ℐ) := isIntegral_blowUp ℐ hℐ
  have hlin : ∀ a : A, ∃ τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), (τ : Set (𝕜 ⊗[ℤ] N)) =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (a : M)) u = orderFunction 𝕜 p A hA u} ∧
      PointedCone.IsRationalPolyhedral τ ∧ (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient := fun a =>
    PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA a.2
  choose τ hτ hτr hτs using hlin
  have hmon : ∀ a : A, AddSubmonoid.nsmulSaturation (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) =
      toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N)) := fun a => by
    rw [hτ a]; exact nsmulSaturation_sMon p hσ A hA a.2
  have hle : ∀ a : A, supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) ≤
      supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N))) := fun a =>
    supportedSubalgebra_mono_of_le_k ((le_nsmulSaturation _).trans (hmon a).le)
  have hτσ : ∀ a : A, (τ a : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := fun a u hu => by
    rw [hτ a] at hu; exact hu.1
  have hRQ : ∀ a : A, supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N))) := fun a =>
    supportedSubalgebra_mono_of_le_k (toricMonoid_anti p (hτσ a))
  have hex : ∀ a : A, ∃ e : (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).toScheme ≅
      Spec (.of (supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N))))),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hle a)).toRingHom) ≫
        (γ a).inv ≫ (W a).ι =
        (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ≫ (blowUp ℐ).normalization hI := by
    intro a
    haveI : Nontrivial (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a)) :=
      inferInstance
    haveI : Nonempty (W a) := ⟨(γ a).inv.base (Classical.arbitrary _)⟩
    have hWa : IsAffineOpen (W a) := by
      haveI : IsAffine (W a).toScheme := IsAffine.of_isIso (γ a).hom
      exact this
    letI : Algebra (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
        (supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N)))) :=
      (Subalgebra.inclusion (hle a)).toRingHom.toAlgebra
    haveI := isIntegralClosure_supportedSubalgebra_k (fg_sMon p hσ A a)
      (sMon_generates p hσ hσs A a) (hmon a) (hle a)
    haveI := isFractionRing_supportedSubalgebra (R := k) (sMon_generates p hσ hσs A a)
    haveI : IsScalarTower (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
        (supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N))))
        (FractionRing (AddMonoidAlgebra k M)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact exists_iso_preimage_normalization_of_iso (blowUp ℐ) hI hWa (γ a)
      (Q := supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N))))
      (K0 := FractionRing (AddMonoidAlgebra k M))
  choose e he using hex
  have hcompInc : ∀ a : A, Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hle a)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hRT a)).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hRQ a)).toRingHom) := fun a => by
    rw [← Spec.map_comp]; rfl
  have hq : ∀ a : A, (e a).symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ≫
      (blowUp ℐ).normalization hI =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hle a)).toRingHom) ≫
        (γ a).inv ≫ (W a).ι := fun a => by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (he a).symm
  have hO2 : ∀ a : A, (e a).symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ≫
      normalizedBlowUp ℐ hI =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hRQ a)).toRingHom) := by
    intro a
    have hπ : normalizedBlowUp ℐ hI = ((blowUp ℐ).normalization hI) ≫ blowUpToBase ℐ := rfl
    calc (e a).symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ≫ normalizedBlowUp ℐ hI
        = ((e a).symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ≫
            (blowUp ℐ).normalization hI) ≫ blowUpToBase ℐ := by
          rw [hπ]; simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hle a)).toRingHom) ≫
            (γ a).inv ≫ ((W a).ι ≫ blowUpToBase ℐ) := by
          rw [hq a]; simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hle a)).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hRT a)).toRingHom) := by
          rw [← hcomp a, Iso.inv_hom_id_assoc]
      _ = _ := hcompInc a
  have hcovU : ⨆ a : A, ((blowUp ℐ).normalization hI) ⁻¹ᵁ W a = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
  have hjπ : ∀ a : A, ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι) ≫
      normalizedBlowUp ℐ hI =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hRQ a)).toRingHom) := fun a => by
    exact (Category.assoc _ _ _).trans (hO2 a)
  have hη : ∀ a : A, Spec.map (CommRingCat.ofHom
      (supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom) ≫
      ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι) ≫ normalizedBlowUp ℐ hI =
      Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom) :=
    fun a => by
    rw [hjπ a, ← Spec.map_comp]; rfl
  have hξ : D.genericPoint ∈ (⨆ a : A, ((blowUp ℐ).normalization hI) ⁻¹ᵁ W a : Scheme.Opens _) := by
    rw [hcovU]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 hξ
  haveI : IsOpenImmersion (e a).inv := inferInstance
  haveI : IsOpenImmersion (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι := inferInstance
  haveI hjopen : IsOpenImmersion ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι) :=
    IsOpenImmersion.comp _ _
  have hmem : D.genericPoint ∈ Set.range ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι) := by
    have h1 : D.genericPoint ∈ Set.range (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι := by
      rw [Scheme.Opens.range_ι]; exact ha
    obtain ⟨y0, hy0⟩ := h1
    refine ⟨(e a).hom y0, ?_⟩
    have h2 : (e a).inv.base ((e a).hom.base y0) = y0 := by
      have := congrArg (fun f => f.base y0) (e a).hom_inv_id
      simpa using this
    show (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι.base ((e a).inv.base ((e a).hom.base y0)) = _
    rw [h2]
    exact hy0
  obtain ⟨E, hE⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff
    ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι) D).2 hmem
  have hgen : D.genericPoint =
      ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι) E.genericPoint := by
    rw [← hE]
    exact OpenWeilRestriction.genericPoint_primeDivisorMap
      ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι) E
  have hdisj : Disjoint (E.idealSheaf.support : Set (affineToricVariety k 𝕜 p
      (τ a : Set (𝕜 ⊗[ℤ] N)))) (Set.range (Spec.map (CommRingCat.ofHom
      (supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base) := by
    rw [Set.disjoint_left]
    rintro x hxE ⟨y, rfl⟩
    have hxE' : (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base y ∈
        closure {E.genericPoint} := by
      rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact hxE
    have h1 : ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι).base
        ((Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base y)
        ∈ closure {D.genericPoint} := by
      have := image_closure_subset_closure_image
        ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι).base.hom.continuous
        ⟨_, hxE', rfl⟩
      rw [Set.image_singleton] at this
      rw [hgen]
      exact this
    have h2 : ((e a).inv ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι).base
        ((Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (τ a : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base y)
        ∈ D.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact h1
    refine Set.disjoint_left.1 hD h2 ⟨y, ?_⟩
    have := congrArg (fun f => f.base y) (hη a)
    exact this.symm
  obtain ⟨ρ, hρ, hEρ⟩ :=
    PointedCone.IsRationalPolyhedral.exists_isRayOf_idealSheaf_eq_toricDivisor
      (k := k) p (hτr a) (hτs a) E hdisj
  exact ⟨τ a, hτr a, hτs a, hτσ a, _, hjopen, E, ρ, hjπ a, hE, hρ, hEρ⟩

section Transport

open MMP.Mori

/-- The logarithmic form is carried to the logarithmic form by an extension of fields compatible
with the characters. -/
private theorem topFormsMap_logForm {k M : Type*} [Field k] [AddCommGroup M] {K K' : Type*}
    [Field K] [Field K'] [Algebra k K] [Algebra k K']
    [Algebra (AddMonoidAlgebra k M) K] [Algebra (AddMonoidAlgebra k M) K'] [Algebra K K']
    [IsScalarTower k K K']
    (hM : ∀ x, algebraMap K K' (algebraMap (AddMonoidAlgebra k M) K x) =
      algebraMap (AddMonoidAlgebra k M) K' x) {n : ℕ} (m : Fin n → M) :
    topFormsMap k K K' n (logForm k K m) = logForm k K' m := by
  unfold logForm
  rw [topFormsMap_ιMulti]
  congr 1
  funext i
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul K', hM, hM]

/-- Along an open immersion, the local ring at the generic point of a prime divisor of the source
maps onto that of the image divisor, inside the function fields. -/
private theorem range_map_functionFieldMap_eq {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (j : Y ⟶ X) [IsOpenImmersion j] [IsDominant j] {E : Mori.PrimeDivisor Y}
    {D : Mori.PrimeDivisor X} (hE : D.genericPoint = j E.genericPoint) :
    (algebraMap D.localRing X.functionField).range.map (functionFieldMap j) =
      (algebraMap E.localRing Y.functionField).range := by
  have hsp : j E.genericPoint ⤳ D.genericPoint := hE ▸ specializes_rfl
  have hiso := MMP.Positivity.isIso_stalkSpecializes_of_eq hE.symm hsp
  have hbij : Function.Bijective
      ((X.presheaf.stalkSpecializes hsp ≫ j.stalkMap E.genericPoint).hom) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    infer_instance
  ext z
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨_, (MMP.Positivity.functionFieldMap_algebraMap_stalkSpecializes j hsp r).symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨r, hr⟩ := hbij.2 s
    refine ⟨algebraMap D.localRing X.functionField r, ⟨r, rfl⟩, ?_⟩
    rw [MMP.Positivity.functionFieldMap_algebraMap_stalkSpecializes j hsp r]
    exact congrArg _ hr

/-- Two ring maps out of `B` into a field, agreeing on a subring `A` with `B ⊆ Frac A`, and one
of which is injective, are equal. -/
private theorem ringHom_eq_of_agree_of_isFractionRing {A B K0 F : Type*} [CommRing A]
    [Nontrivial A] [CommRing B] [Field K0] [Field F] [Algebra A B] [Algebra A K0] [Algebra B K0]
    [IsScalarTower A B K0] [IsFractionRing A K0] [IsFractionRing B K0] (f g : B →+* F)
    (hfg : ∀ a : A, f (algebraMap A B a) = g (algebraMap A B a)) (hg : Function.Injective g) :
    f = g := by
  have hAB : Function.Injective (algebraMap A B) := by
    intro a a' h
    apply IsFractionRing.injective A K0
    rw [IsScalarTower.algebraMap_apply A B K0, IsScalarTower.algebraMap_apply A B K0, h]
  ext b
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := A) (algebraMap B K0 b)
  have hs0 : algebraMap A K0 s ≠ 0 := by
    have := nonZeroDivisors.ne_zero hs
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K0)).2 this
  have h1 : b * algebraMap A B s = algebraMap A B r := by
    apply IsFractionRing.injective B K0
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← hrs]
    rw [div_mul_cancel₀ _ hs0]
  have h2 : f b * f (algebraMap A B s) = g b * g (algebraMap A B s) := by
    rw [← map_mul, ← map_mul, h1, hfg]
  have hs1 : g (algebraMap A B s) ≠ 0 := by
    rw [map_ne_zero_iff _ hg]
    exact (map_ne_zero_iff _ hAB).2 (nonZeroDivisors.ne_zero hs)
  rw [hfg s] at h2
  exact mul_right_cancel₀ hs1 h2

/-- `g^*` of the germ of a global section at the generic point is the germ of `g^♯` of it. -/
private theorem functionFieldMap_germ_top {X Y : Scheme.{u}} (g : Y ⟶ X) [IsIntegral X]
    [IsIntegral Y] [IsDominant g] (a : Γ(X, ⊤)) :
    functionFieldMap g (X.presheaf.germ ⊤ (genericPoint X) trivial a) =
      Y.presheaf.germ ⊤ (genericPoint Y) trivial (g.appTop a) := by
  have key : X.presheaf.germ ⊤ (genericPoint X) trivial ≫
      (X.presheaf.stalkCongr (Inseparable.of_eq (map_genericPoint_of_isDominant g).symm)).hom ≫
        g.stalkMap (genericPoint Y) = g.appTop ≫ Y.presheaf.germ ⊤ (genericPoint Y) trivial := by
    simp only [TopCat.Presheaf.stalkCongr_hom]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc (F := X.presheaf) (x := g (genericPoint Y))]
    exact Scheme.Hom.germ_stalkMap g ⊤ _ _
  exact congrArg (fun f => f.hom a) key

/-- The identification `φ : k[M] → k(X_{σ,A})` induces, through a chart `X_τ → X_{σ,A}` over `X_σ`,
the identification of `k[M]` with a subring of the function field of `X_τ`. -/
private theorem phi_chart {k : Type u} [Field k] {𝕜 : Type*} {M : Type u} {N : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (hτ : PointedCone.IsRationalPolyhedral τ)
    (hτs : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hτσ : (τ : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)))
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    [IsIntegral (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))]
    (j : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶ Y) [IsDominant j]
    (hjπ : j ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (supportedSubalgebra_mono_of_le_k (toricMonoid_anti p hτσ))).toRingHom))
    (φ : AddMonoidAlgebra k M →+* Y.functionField)
    (hφ : ∀ a : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      φ (a : AddMonoidAlgebra k M) =
        Y.presheaf.germ ⊤ (genericPoint Y) trivial
          (π.appTop ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a)))
    (a : supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) :
    functionFieldMap j (φ (a : AddMonoidAlgebra k M)) =
      (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
        (genericPoint (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) trivial
        ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
          (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))))).inv a) := by
  classical
  haveI := moduleFinite_of_perfPair p
  haveI := moduleFree_of_perfPair p
  haveI := isDomain_addMonoidAlgebra_k k M
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  haveI : IsFractionRing (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (FractionRing (AddMonoidAlgebra k M)) :=
    PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ hσs k _
  haveI : IsFractionRing (supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))
      (FractionRing (AddMonoidAlgebra k M)) :=
    PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hτ hτs k _
  letI : Algebra (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) :=
    (Subalgebra.inclusion
      (supportedSubalgebra_mono_of_le_k (toricMonoid_anti p hτσ))).toRingHom.toAlgebra
  haveI : IsScalarTower (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))
      (FractionRing (AddMonoidAlgebra k M)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) →+*
      (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    (functionFieldMap j).comp (φ.comp (supportedSubalgebra k
      (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)
  let g : supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) →+*
      (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    ((affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
        (genericPoint (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) trivial).hom.comp
      (Scheme.ΓSpecIso (.of (supportedSubalgebra k
          (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
  have hg : Function.Injective g := by
    have h1 : Function.Injective (Scheme.germToFunctionField
      (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) ⊤).hom :=
      Scheme.germToFunctionField_injective _ ⊤
    exact h1.comp (ConcreteCategory.bijective_of_isIso _).1
  have hfg : ∀ a : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      f (algebraMap _ _ a) = g (algebraMap _ _ a) := by
    intro a
    show functionFieldMap j (φ (a : AddMonoidAlgebra k M)) = _
    rw [hφ a, functionFieldMap_germ_top]
    have h2 : j.appTop (π.appTop ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
          (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a)) =
        (Scheme.ΓSpecIso (.of (supportedSubalgebra k
          (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))))).inv (algebraMap _ _ a) := by
      have := congrArg (fun F => F.hom a) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Subalgebra.inclusion
          (supportedSubalgebra_mono_of_le_k (toricMonoid_anti p hτσ))).toRingHom))
      rw [← hjπ, Scheme.Hom.comp_appTop] at this
      exact this.symm
    rw [h2]
    rfl
  exact RingHom.congr_fun (ringHom_eq_of_agree_of_isFractionRing
    (K0 := FractionRing (AddMonoidAlgebra k M)) f g hfg hg) a

/-- The extension of function fields of a dominant morphism of `k`-schemes is `k`-linear. -/
private theorem functionFieldMap_comp_algebraMap {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    (f : Y ⟶ X) [IsDominant f] (h : f ≫ sX = sY) :
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra sY
    (functionFieldMap f).comp (algebraMap k X.functionField) = algebraMap k Y.functionField := by
  subst h
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  letI := functionFieldMapAlgebra f
  haveI := isScalarTower_functionFieldMap sX f
  exact RingHom.ext fun c => (IsScalarTower.algebraMap_apply k X.functionField Y.functionField c).symm

end Transport

end Helpers

set_option maxHeartbeats 1600000 in
/-- **The logarithmic form along boundary divisors of a normalized blow-up.** Let
`σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational polyhedral cone, `A ⊆ P_σ` finite and nonempty,
`π : X_{σ,A} → X_σ` the normalized blow-up of `X_σ` along the monomial ideal sheaf `I_A`, `b` a
basis of `M`, and `φ : k[M] → K` the identification of `k[M]` with a subring of the function field
`K` of `X_{σ,A}` extending the map on `k[P_σ]` induced by `π`. Then for every prime divisor `D` of
`X_{σ,A}` disjoint from `π⁻¹(ι_σ(T_N))`, the order `ord_D(θ_b)` of the logarithmic form
`θ_b = logForm k K b` is `-1`. -/
@[mmp "lem_tsr_normalized_blowup_divisors"]
public theorem
    PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm_normalizedBlowUp_of_disjoint
    {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hA₀ : A.Nonempty)
    (ℐ : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData)
    (hℐ : ℐ = Scheme.IdealSheafData.ofIdealTop
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
        (monomialIdeal k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))
    (hI : ∀ V : (blowUp ℐ).Opens, IsCompact (V : Set (blowUp ℐ)) →
      (irreducibleComponents V).Finite)
    [IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)]
    [IsLocallyNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)]
    (φ : AddMonoidAlgebra k M →+*
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField)
    (hφ : ∀ a : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      φ (a : AddMonoidAlgebra k M) =
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).presheaf.germ ⊤
          (genericPoint
            (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)) trivial
          ((normalizedBlowUp ℐ hI).appTop
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a)))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
    (D : Mori.PrimeDivisor
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI))
    (hD : Disjoint (D.idealSheaf.support : Set _)
      ((normalizedBlowUp ℐ hI).base ⁻¹'
        Set.range (Spec.map (CommRingCat.ofHom
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base)) :
    letI sX' : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI ⟶
        Spec (.of k) :=
      normalizedBlowUp ℐ hI ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    letI := Mori.functionFieldAlgebra sX'
    letI := φ.toAlgebra
    Mori.PrimeDivisor.ordForm D
        (Mori.RationalTopForms.toPluriForms sX'
          (logForm k
            (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField
            ⇑b)) = -1 := by
  subst hℐ
  have hℐ0 := ofIdealTop_monomialIdeal_ne_bot_k (k := k)
    (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A := (A : Set M)) (by simpa using hA₀) hA
  obtain ⟨W, γ, hcov, hcomp, -⟩ :=
    exists_opens_iso_spec_supportedSubalgebra_of_blowUp_monomialIdeal (k := k)
      (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M) hA
  have hRT : ∀ a : A, supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) := fun a =>
    supportedSubalgebra_mono_of_le_k le_sup_left
  obtain ⟨τ, hτr, hτs, hτσ, j, hj, E, ρ, hjπ, hE, hρ, hEρ⟩ :=
    chart_aux p hσ hσs A hA₀ _ hℐ0 hI (fun a => W ⟨a.1, a.2⟩)
      (fun a => γ ⟨a.1, a.2⟩) hRT hcov (fun a => hcomp ⟨a.1, a.2⟩) D hD
  haveI := moduleFinite_of_perfPair p
  haveI := moduleFree_of_perfPair p
  haveI hMtf : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  have hvar := isVariety_affineToricVariety (k := k) p hτr
  haveI hCint : IsIntegral (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) :=
    hvar.toIsIntegral
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k
      (supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))))) :=
    hvar.toLocallyOfFiniteType
  haveI hCnoeth : IsLocallyNoetherian (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) :=
    LocallyOfFiniteType.isLocallyNoetherian (Spec.map (CommRingCat.ofHom (algebraMap k
      (supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))))))
  haveI hCnorm : IsNormal (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k p hτr hτs
  haveI hXnorm : IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    Scheme.isNormal_normalizationScheme _ hI
  haveI hjdom : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  -- the identification of `k[M]` with a subring of the function field of the chart
  let φC : AddMonoidAlgebra k M →+*
      (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    (functionFieldMap j).comp φ
  have hφC : ∀ a : supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))),
      φC (a : AddMonoidAlgebra k M) =
        (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
          (genericPoint (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) trivial
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
            (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))))).inv a) := fun a =>
    phi_chart p hσ hσs hτr hτs hτσ _ j hjπ φ hφ a
  have htoric := PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm p hτr hτs φC hφC
    b E
  have hsC : j ≫ (normalizedBlowUp _ hI ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))) =
      Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))))) := by
    rw [← Category.assoc, hjπ, ← Spec.map_comp]
    rfl
  have hθk := functionFieldMap_comp_algebraMap _ _ j hsC
  have hgen : D.genericPoint = j E.genericPoint := by
    rw [← hE]
    exact OpenWeilRestriction.genericPoint_primeDivisorMap j E
  have hrange := range_map_functionFieldMap_eq j hgen
  rw [if_pos ⟨ρ, hρ, hEρ⟩] at htoric
  letI instX : Algebra k (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI).functionField :=
    Mori.functionFieldAlgebra (normalizedBlowUp _ hI ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
  letI instC : Algebra k (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    Mori.functionFieldAlgebra (Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))))))
  letI instφ : Algebra (AddMonoidAlgebra k M)
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI).functionField :=
    φ.toAlgebra
  letI instφC : Algebra (AddMonoidAlgebra k M)
      (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).functionField := φC.toAlgebra
  have key := Mori.PrimeDivisor.ordForm_toPluriForms_eq_of_map_range_eq (functionFieldMap j)
    hθk hrange (n := n)
    (logForm k (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)
    (logForm k (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI).functionField
      ⇑b) ?_
  · exact key.symm.trans htoric
  · letI := (functionFieldMap j).toAlgebra
    haveI : IsScalarTower k
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI).functionField
        (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))).functionField :=
      .of_algebraMap_eq' hθk.symm
    exact topFormsMap_logForm (fun x => rfl) _

end MMP

end
