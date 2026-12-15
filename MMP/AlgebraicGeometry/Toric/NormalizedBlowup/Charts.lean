module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.FaceOpen
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BlowupCharts
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Birational
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyNonzeroIdeal
public import MMP.AlgebraicGeometry.Normalization.IntegralAffineOpen
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraIntegralClosure
public import MMP.Analysis.Convex.RationalCone.SaturationEqToricMonoid
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain
public import MMP.Analysis.Convex.RationalCone.ToricMonoidDualPresentation
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.Analysis.Convex.RationalCone.ToricMonoidGenerates
public import MMP.Analysis.Convex.Fan.LinearityCone
public import MMP.Analysis.Convex.Fan.LinearityConeInequalities
public import MMP.Analysis.Convex.Fan.LinearityConeInter
public import MMP.Analysis.Convex.Fan.LinearityConeDifferenceDual
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.AlgebraicGeometry.Morphisms.Birational.NormalizationFinite

/-!
# Charts of the normalized blow-up of a monomial ideal

Let `σ ⊆ N_ℝ` be a cone, `A ⊆ P_σ` a finite nonempty set of lattice points and
`π : X_{σ,A} → X_σ` the normalized blow-up of `X_σ` along the monomial ideal `I_A`. For `a ∈ A`
let `σ_a = {u ∈ σ : ⟨a, u⟩ = ψ_A(u)}` be the linearity cone of the order function `ψ_A`. Then
`X_{σ,A}` is covered by open subschemes `U_a`, `a ∈ A`, with isomorphisms `ι_a : X_{σ_a} ≅ U_a`
such that

* `π ∘ ι_a` is the toric morphism `X_{σ_a} → X_σ` of the identity of `N`;
* `ι_a⁻¹(U_a ∩ U_b)` is the image of the open immersion `X_{σ_a ∩ σ_b} → X_{σ_a}`, and `ι_a`,
   `ι_b` restrict to the same morphism `X_{σ_a ∩ σ_b} → U_a ∩ U_b`;
* `π⁻¹(ι_σ(T_N)) = ι_a(ι_{σ_a}(T_N))`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_opens_iso_affineToricVariety_of_normalizedBlowUp`:
  open subschemes `U_a` covering `X_{σ,A}` and isomorphisms `ι_a : X_{σ_a} ≅ U_a` with `π ∘ ι_a`
  toric, compatible on overlaps `U_a ∩ U_b`, and with `π⁻¹(ι_σ(T_N)) = ι_a(ι_{σ_a}(T_N))`.

## Implementation notes

The lattice `N` is a free `ℤ`-module of finite rank, perfectly paired with `M` by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and the reals are replaced by an arbitrary linearly ordered field `𝕜`.
The base field `k` is arbitrary. A cone is a salient rational polyhedral pointed cone. The
linearity cone `σ_a` is written as its underlying set
`{u ∈ σ | ⟨1 ⊗ₜ a, u⟩ = orderFunction 𝕜 p A hA u}`, as in `linearitySubdivision`, and `X_{σ_a}` is
`affineToricVariety k 𝕜 p` of that set.

The ideal sheaf `I_A` is `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop` of the image of
`monomialIdeal k P_σ A` under the inverse of `AlgebraicGeometry.Scheme.ΓSpecIso`, and `π` is
`normalizedBlowUp I_A hI`; the finiteness condition `hI` on the blow-up is a proposition, so the
statement does not depend on its proof.

The open immersion `X_{σ_a ∩ σ_b} → X_{σ_a}` and the morphism `X_{σ_a ∩ σ_b} → X_{σ_b}` are the
toric morphisms of the identity of `N`. That `ι_a` and `ι_b` restrict to the same isomorphism
onto `U_a ∩ U_b` is stated as the equality of the two composites `X_{σ_a ∩ σ_b} → X_{σ,A}`. The
torus `T_N` is `Spec k[M]` and `ι_τ : T_N → X_τ` is `Spec` of the inclusion `k[P_τ] ⊆ k[M]`;
images and preimages are taken on underlying sets.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2,
  Theorem 10
-/

open CategoryTheory AlgebraicGeometry TensorProduct

public section

universe u

namespace MMP

/-! ### Monoid-level facts about the charts -/

private theorem pairingBaseChange_flip_tmul {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (m : M) (u : 𝕜 ⊗[ℤ] N) :
    pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] m) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c n => simp [mul_comm]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]

private theorem moduleFinite_of_perfPair {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] : Module.Finite ℤ M :=
  Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm

private theorem moduleFree_of_perfPair {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    Module.Free ℤ M :=
  Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm

/-- The dual cone of `S_a = P_σ + ∑ ℕ (b - a)` is the linearity cone `σ_a`. -/
private theorem dualCone_sMon {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (A : Finset M) (hA : A.Nonempty) {a : M}
    (ha : a ∈ A) :
    (dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 ''
      ((toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⊔
        AddSubmonoid.closure ((fun b ↦ b - a) '' (A : Set M)) : AddSubmonoid M) : Set M)) :
        Set (𝕜 ⊗[ℤ] N)) =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) u = orderFunction 𝕜 p A hA u} := by
  rw [setOf_mem_and_pairingBaseChange_eq_orderFunction p σ A hA ha]
  obtain ⟨S, hSP, -, hσS⟩ :=
    PointedCone.IsRationalPolyhedral.exists_finset_subset_toricMonoid_dual_eq_hull p hσ
  ext u
  rw [SetLike.mem_coe, PointedCone.mem_dual]
  constructor
  · intro h
    have key : ∀ s ∈ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⊔
        AddSubmonoid.closure ((fun b ↦ b - a) '' (A : Set M)) : AddSubmonoid M),
        0 ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] s) u := fun s hs => h ⟨s, hs, rfl⟩
    refine ⟨?_, fun b hb => ?_⟩
    · rw [hσS, SetLike.mem_coe, PointedCone.mem_dual]
      rintro _ ⟨s, hs, rfl⟩
      exact key s (AddSubmonoid.mem_sup_left (hSP hs))
    · have := key (b - a) (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨b, hb, rfl⟩))
      simpa using this
  · rintro ⟨hu, hd⟩ _ ⟨s, hs, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := AddSubmonoid.mem_sup.1 hs
    clear hs
    have h1 : 0 ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] x) u := by
      have := (PointedCone.mem_dual.1 hx) (show u ∈ (σ : Set (𝕜 ⊗[ℤ] N)) from hu)
      change 0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] x) at this
      rwa [pairingBaseChange_flip_tmul] at this
    have h2 : 0 ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] y) u := by
      induction hy using AddSubmonoid.closure_induction with
      | mem z hz =>
        obtain ⟨b, hb, rfl⟩ := hz
        exact hd b hb
      | zero => simp
      | add x y _ _ hx hy =>
        rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply]; exact add_nonneg hx hy
    show 0 ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (x + y)) u
    rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
    exact add_nonneg h1 h2

private theorem fg_sMon {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (A : Finset M) (a : M) :
    (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⊔
      AddSubmonoid.closure ((fun b ↦ b - a) '' (A : Set M)) : AddSubmonoid M).FG := by
  haveI := moduleFinite_of_perfPair p
  exact (fg_toricMonoid p hσ).sup
    ((AddSubmonoid.fg_iff _).2 ⟨_, rfl, A.finite_toSet.image _⟩)

private theorem sMon_generates {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (a : M) (m : M) :
    ∃ s ∈ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⊔
      AddSubmonoid.closure ((fun b ↦ b - a) '' (A : Set M)) : AddSubmonoid M),
    ∃ s' ∈ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⊔
      AddSubmonoid.closure ((fun b ↦ b - a) '' (A : Set M)) : AddSubmonoid M), m = s - s' := by
  obtain ⟨x, hx, y, hy, h⟩ := exists_mem_toricMonoid_sub_eq p hσ hσs m
  exact ⟨x, AddSubmonoid.mem_sup_left hx, y, AddSubmonoid.mem_sup_left hy, h.symm⟩

private theorem nsmulSaturation_sMon {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (A : Finset M) (hA : A.Nonempty) {a : M} (ha : a ∈ A) :
    AddSubmonoid.nsmulSaturation (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⊔
      AddSubmonoid.closure ((fun b ↦ b - a) '' (A : Set M)) : AddSubmonoid M) =
    toricMonoid 𝕜 p
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) u = orderFunction 𝕜 p A hA u} := by
  haveI := moduleFinite_of_perfPair p
  haveI := moduleFree_of_perfPair p
  rw [AddSubmonoid.nsmulSaturation_eq_toricMonoid (𝕜 := 𝕜) p (fg_sMon p hσ A a),
    dualCone_sMon p hσ A hA ha]

private theorem le_nsmulSaturation {M : Type*} [AddCommGroup M] (S : AddSubmonoid M) :
    S ≤ AddSubmonoid.nsmulSaturation S := fun m hm => ⟨1, one_ne_zero, by simpa using hm⟩

private theorem isDomain_addMonoidAlgebra (k M : Type*) [Field k] [AddCommGroup M]
    [Module.Free ℤ M] :
    IsDomain (AddMonoidAlgebra k M) := by
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  infer_instance

/-- `k[sat S]` is the integral closure of `k[S]` in `k(M)`. -/
private theorem isIntegralClosure_supportedSubalgebra {k M : Type*} [Field k] [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {S P' : AddSubmonoid M} (hS : S.FG)
    (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s')
    (hP' : AddSubmonoid.nsmulSaturation S = P')
    (hle : supportedSubalgebra k S ≤ supportedSubalgebra k P') :
    letI : Algebra (supportedSubalgebra k S) (supportedSubalgebra k P') :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    IsIntegralClosure (supportedSubalgebra k P') (supportedSubalgebra k S)
      (FractionRing (AddMonoidAlgebra k M)) := by
  subst hP'
  letI : Algebra (supportedSubalgebra k S)
      (supportedSubalgebra k (AddSubmonoid.nsmulSaturation S)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := isDomain_addMonoidAlgebra k M
  have hinj : Function.Injective (algebraMap (AddMonoidAlgebra k M)
      (FractionRing (AddMonoidAlgebra k M))) := IsFractionRing.injective _ _
  have hset := coe_integralClosure_supportedSubalgebra_eq_image_nsmulSaturation (k := k) hS hSM
  refine ⟨fun x y h => Subtype.ext (hinj h), fun {x} => ?_⟩
  have : IsIntegral (supportedSubalgebra k S) x ↔
      x ∈ (integralClosure (supportedSubalgebra k S) (FractionRing (AddMonoidAlgebra k M)) :
        Set (FractionRing (AddMonoidAlgebra k M))) := Iff.rfl
  rw [this, hset]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, y.2, rfl⟩

/-- The toric morphism of the identity of `N` is `Spec` of the inclusion of the monoid algebras. -/
private theorem toricMorphism_id_eq {𝕜 M N : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (k : Type*) [CommRing k] {σ σ' : Set (𝕜 ⊗[ℤ] N)}
    (hσ : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) σ σ') (hle) :
    toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) hσ =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (hle : supportedSubalgebra k (toricMonoid 𝕜 p σ') ≤
          supportedSubalgebra k (toricMonoid 𝕜 p σ))).toRingHom) := by
  unfold toricMorphism
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

/-- **The charts of the normalization over a chart.** -/
private theorem exists_ringEquiv_integralClosure
    {Γ T Q K K0 : Type*} [CommRing Γ] [CommRing T] [CommRing Q] [Field K] [Field K0]
    [Algebra Γ K] [IsFractionRing Γ K] [Algebra T K0] [IsFractionRing T K0]
    [Algebra T Q] [Algebra Q K0] [IsScalarTower T Q K0] [IsIntegralClosure Q T K0]
    (σ : Γ ≃+* T) :
    ∃ θ : integralClosure Γ K ≃+* Q,
      ∀ g : Γ, θ (algebraMap Γ (integralClosure Γ K) g) = algebraMap T Q (σ g) := by
  let κ : K ≃+* K0 := IsFractionRing.ringEquivOfRingEquiv σ
  have hκ : ∀ g, κ (algebraMap Γ K g) = algebraMap T K0 (σ g) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap σ
  have hinj : Function.Injective (algebraMap Q K0) := IsIntegralClosure.algebraMap_injective Q T K0
  have hmem : ∀ x : K, IsIntegral Γ x ↔ ∃ y : Q, algebraMap Q K0 y = κ x := by
    intro x
    rw [← IsIntegralClosure.isIntegral_iff (R := T) (A := Q) (B := K0)]
    constructor
    · intro hx
      exact IsIntegral.map_of_comp_eq (σ : Γ →+* T) (κ : K →+* K0)
        (RingHom.ext fun g => (hκ g).symm) hx
    · intro hx
      have := IsIntegral.map_of_comp_eq (σ.symm : T →+* Γ) (κ.symm : K0 →+* K)
        (RingHom.ext fun t => by
          show algebraMap Γ K (σ.symm t) = κ.symm (algebraMap T K0 t)
          rw [eq_comm, RingEquiv.symm_apply_eq, hκ, RingEquiv.apply_symm_apply]) hx
      simpa using this
  let s : Subring K0 := (algebraMap Q K0).range
  have hs : ((integralClosure Γ K).toSubring).map (κ : K →+* K0) = s := by
    ext z
    simp only [Subring.mem_map, Subalgebra.mem_toSubring, mem_integralClosure_iff,
      RingHom.mem_range, s]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).1 hx
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, κ x = algebraMap Q K0 y := ⟨κ.symm (algebraMap Q K0 y), by simp⟩
      refine ⟨x, (hmem x).2 ⟨y, hx.symm⟩, hx⟩
  let e1 : (integralClosure Γ K).toSubring ≃+* ((integralClosure Γ K).toSubring).map (κ : K →+* K0) :=
    RingEquiv.subringMap κ
  let e2 : Q ≃+* s := RingEquiv.ofBijective (algebraMap Q K0).rangeRestrict
    ⟨hinj.codRestrict _, fun ⟨z, ⟨y, hy⟩⟩ => ⟨y, Subtype.ext hy⟩⟩
  let e3 : (integralClosure Γ K).toSubring ≃+* integralClosure Γ K := RingEquiv.refl _
  refine ⟨e3.symm.trans (e1.trans ((RingEquiv.subringCongr hs).trans e2.symm)), fun g => ?_⟩
  apply hinj
  have h1 : ∀ c : integralClosure Γ K, algebraMap Q K0
      ((e3.symm.trans (e1.trans ((RingEquiv.subringCongr hs).trans e2.symm))) c) = κ c.1 := by
    intro c
    have : e2 ((e3.symm.trans (e1.trans ((RingEquiv.subringCongr hs).trans e2.symm))) c) =
        (RingEquiv.subringCongr hs) (e1 (e3.symm c)) := by
      simp
    have h2 := congrArg Subtype.val this
    exact h2
  rw [h1, ← IsScalarTower.algebraMap_apply T Q K0]
  exact hκ g

/-! ### The normalization over an affine open -/

/-- The relative normalization depends on the morphism only up to isomorphism of its source. -/
private noncomputable def normIsoOfIso {X X' Y : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
    [QuasiSeparated f'] (e : X ≅ X') (H : f = e.hom ≫ f') :
    f.normalization ≅ f'.normalization where
  hom := f.normalizationDesc (e.hom ≫ f'.toNormalization) f'.fromNormalization (by simp [H])
  inv := f'.normalizationDesc (e.inv ≫ f.toNormalization) f.fromNormalization (by simp [H])
  hom_inv_id := by
    refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ (by simp) (by simp)
    simp
  inv_hom_id := by
    refine Scheme.Hom.normalization.hom_ext f' _ _ f'.fromNormalization ?_ (by simp) (by simp)
    simp

private theorem normIsoOfIso_hom_fromNormalization {X X' Y : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
    [QuasiSeparated f'] (e : X ≅ X') (H : f = e.hom ≫ f') :
    (normIsoOfIso f f' e H).hom ≫ f'.fromNormalization = f.fromNormalization := by
  simp [normIsoOfIso]

private theorem isIso_residue_genericPoint' (X : AlgebraicGeometry.Scheme.{u}) [IsIntegral X] :
    IsIso (X.residue (genericPoint X)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨(IsLocalRing.residue X.functionField).injective, X.residue_surjective _⟩

/-- The normalization of an integral scheme `X` (at the generic point) and the normalization in
the coproduct of the residue fields at generic points are isomorphic over `X`. -/
private theorem exists_iso_integralNormalization (X : AlgebraicGeometry.Scheme.{u})
    [IsIntegral X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    ∃ φ : MMP.Intersection.Scheme.integralNormalization X ≅ X.normalizationScheme hX,
      φ.hom ≫ X.normalization hX = MMP.Intersection.Scheme.fromIntegralNormalization X := by
  have hfin := MMP.finite_irreducibleComponents_of_isIntegral X
  have := X.quasiCompactFromGenericPointResidueFields hfin
  have := X.quasiSeparatedFromGenericPointResidueFields
  have := isIso_residue_genericPoint' X
  refine ⟨normIsoOfIso _ _
    ((asIso (Spec.map (X.residue (genericPoint X)))).symm ≪≫
      asIso (MMP.specFunctionFieldToGenericPointResidueSpectrum X))
    (by
      simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
        MMP.specFunctionFieldToGenericPointResidueSpectrum_comp]
      simp [AlgebraicGeometry.Scheme.fromSpecResidueField]),
    normIsoOfIso_hom_fromNormalization _ _ _ _⟩

private theorem exists_iso_of_iso_comp {X X' Y : Scheme.{u}} (φ : X ≅ X') (ν : X' ⟶ Y)
    (ν' : X ⟶ Y) (hν' : φ.hom ≫ ν = ν') (W : Y.Opens) {C : CommRingCat.{u}} (j : Spec C ⟶ Y)
    (e' : (ν' ⁻¹ᵁ W).toScheme ≅ Spec C) (he' : e'.hom ≫ j = (ν' ⁻¹ᵁ W).ι ≫ ν') :
    ∃ e : (ν ⁻¹ᵁ W).toScheme ≅ Spec C, e.hom ≫ j = (ν ⁻¹ᵁ W).ι ≫ ν := by
  subst hν'
  refine ⟨(Scheme.Hom.preimageIso φ.hom (ν ⁻¹ᵁ W)).symm ≪≫ e', ?_⟩
  have h := Scheme.Hom.preimageIso_inv_ι φ.hom (ν ⁻¹ᵁ W)
  have h' : (Scheme.Hom.preimageIso φ.hom (ν ⁻¹ᵁ W)).inv ≫ (φ.hom ⁻¹ᵁ ν ⁻¹ᵁ W).ι ≫ φ.hom ≫ ν =
      (ν ⁻¹ᵁ W).ι ≫ ν := by
    rw [← Category.assoc, ← Category.assoc] at *
    rw [h]
  exact (Category.assoc _ _ _).trans ((congrArg _ he').trans h')

/-- For the normalization `ν : Ỹ → Y` of an integral scheme `Y` and a nonempty affine open `W`,
`ν⁻¹W` is isomorphic over `W` to the spectrum of the integral closure of `Γ(Y, W)` in the function
field. -/
private theorem exists_iso_preimage_normalization (Y : Scheme.{u}) [IsIntegral Y]
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite)
    {W : Y.Opens} (hW : IsAffineOpen W) [Nonempty W] :
    ∃ e : ((Y.normalization hY) ⁻¹ᵁ W).toScheme ≅
        Spec (.of (integralClosure Γ(Y, W) Y.functionField)),
      e.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap Γ(Y, W) (integralClosure Γ(Y, W) Y.functionField))) ≫ hW.fromSpec =
        ((Y.normalization hY) ⁻¹ᵁ W).ι ≫ Y.normalization hY := by
  obtain ⟨φ, hφ⟩ := exists_iso_integralNormalization Y hY
  obtain ⟨-, e', he'⟩ :=
    MMP.Intersection.Scheme.isAffineOpen_preimage_fromIntegralNormalization_and_exists_iso Y hW
  exact exists_iso_of_iso_comp φ (Y.normalization hY) _ hφ W _ e' (by simpa using he')

private theorem exists_commRingCatIso_spec {Γ T : CommRingCat.{u}} (δ : Spec Γ ≅ Spec T) :
    ∃ ι : Γ ≅ T, Spec.map ι.hom = δ.inv := by
  obtain ⟨a, ha⟩ := Spec.map_surjective δ.inv
  obtain ⟨b, hb⟩ := Spec.map_surjective δ.hom
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply Spec.map_injective
    rw [Spec.map_comp, ha, hb, Spec.map_id]
    exact δ.hom_inv_id
  · apply Spec.map_injective
    rw [Spec.map_comp, ha, hb, Spec.map_id]
    exact δ.inv_hom_id

/-- If `W ⊆ Y` is a nonempty open isomorphic to `Spec T`, with `Q` the integral closure of `T` in
a fraction field `K0` of `T`, then `ν⁻¹W ≅ Spec Q` over `W`. -/
private theorem exists_iso_preimage_normalization_of_iso (Y : Scheme.{u}) [IsIntegral Y]
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite)
    {W : Y.Opens} (hW : IsAffineOpen W) [Nonempty W]
    {T : Type u} [CommRing T] (γ : W.toScheme ≅ Spec (.of T))
    {Q : Type u} [CommRing Q] [Algebra T Q] {K0 : Type*} [Field K0] [Algebra T K0]
    [IsFractionRing T K0] [Algebra Q K0] [IsScalarTower T Q K0] [IsIntegralClosure Q T K0] :
    ∃ e : ((Y.normalization hY) ⁻¹ᵁ W).toScheme ≅ Spec (.of Q),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap T Q)) ≫ γ.inv ≫ W.ι =
        ((Y.normalization hY) ⁻¹ᵁ W).ι ≫ Y.normalization hY := by
  obtain ⟨e0, he0⟩ := exists_iso_preimage_normalization Y hY hW
  haveI := functionField_isFractionRing_of_isAffineOpen Y W hW
  obtain ⟨ι, hι⟩ := exists_commRingCatIso_spec (hW.isoSpec.symm ≪≫ γ)
  let σ : Γ(Y, W) ≃+* T := ι.commRingCatIsoToRingEquiv
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_integralClosure (K := Y.functionField) (K0 := K0) (Q := Q) σ
  let ε : Spec (.of (integralClosure Γ(Y, W) Y.functionField)) ≅ Spec (.of Q) :=
    Scheme.Spec.mapIso (θ.toCommRingCatIso.symm).op
  refine ⟨e0 ≪≫ ε, ?_⟩
  have hε : ε.hom = Spec.map (CommRingCat.ofHom θ.symm.toRingHom) := rfl
  have hγ : γ.inv = Spec.map ι.hom ≫ hW.isoSpec.inv := by
    rw [hι]; simp
  have key : Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T Q)) ≫ γ.inv =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (integralClosure Γ(Y, W) Y.functionField)))
        ≫ hW.isoSpec.inv := by
    rw [hγ, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext g
    exact congrArg Subtype.val (θ.symm_apply_eq.2 (hθ g).symm)
  rw [Iso.trans_hom, hε]
  calc e0.hom ≫ Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap T Q)) ≫ γ.inv ≫ W.ι
      = e0.hom ≫ (Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap T Q)) ≫ γ.inv) ≫ W.ι := by
        simp only [Category.assoc]
    _ = e0.hom ≫ (Spec.map (CommRingCat.ofHom
          (algebraMap Γ(Y, W) (integralClosure Γ(Y, W) Y.functionField)))
          ≫ hW.isoSpec.inv) ≫ W.ι := by rw [key]
    _ = e0.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap Γ(Y, W) (integralClosure Γ(Y, W) Y.functionField))) ≫ hW.fromSpec := by
        rw [Category.assoc, hW.isoSpec_inv_ι]
    _ = _ := he0

/-! ### Gluing -/

/-- Two morphisms into `B` agree if they agree after composing with a separated `μ` which is an
isomorphism over an open `D` of the base, provided the composite meets `D`. -/
private theorem eq_of_comp_eq_of_isIso_restrict {X0 B V : Scheme.{u}} (μ : B ⟶ X0)
    [IsSeparated μ] (D : X0.Opens) [IsIso (μ ∣_ D)] [IsReduced V] [IrreducibleSpace V]
    (g g' : V ⟶ B) (h : g ≫ μ = g' ≫ μ)
    (hne : (((g ≫ μ) ⁻¹ᵁ D : V.Opens) : Set V).Nonempty) : g = g' := by
  set V₀ : V.Opens := (g ≫ μ) ⁻¹ᵁ D with hV₀
  haveI : Nonempty V₀ := hne.to_subtype
  haveI : IsDominant V₀.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact V₀.isOpen.dense hne⟩
  refine ext_of_isDominant_of_isSeparated μ h V₀.ι ?_
  have hr : ∀ k : V ⟶ B, k ≫ μ = g ≫ μ → Set.range (V₀.ι ≫ k) ⊆ Set.range (μ ⁻¹ᵁ D).ι := by
    intro k hk
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : (g ≫ μ) (V₀.ι x) ∈ D := x.2
    rw [← hk] at hx
    exact hx
  let l := IsOpenImmersion.lift (μ ⁻¹ᵁ D).ι (V₀.ι ≫ g) (hr g rfl)
  let l' := IsOpenImmersion.lift (μ ⁻¹ᵁ D).ι (V₀.ι ≫ g') (hr g' h.symm)
  have hl : l ≫ (μ ⁻¹ᵁ D).ι = V₀.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hl' : l' ≫ (μ ⁻¹ᵁ D).ι = V₀.ι ≫ g' := IsOpenImmersion.lift_fac _ _ _
  have hll : l = l' := by
    rw [← cancel_mono (μ ∣_ D), ← cancel_mono D.ι, Category.assoc, Category.assoc,
      morphismRestrict_ι, ← Category.assoc, hl, ← Category.assoc, hl', Category.assoc,
      Category.assoc, h]
  rw [← hl, ← hl', hll]

/-- Two ring maps out of `Q`, a subring of the fraction field of `T`, agreeing on `T`, with `T`
embedded in a domain, are equal. -/
private theorem ringHom_ext_of_isFractionRing {T Q D K0 : Type*} [CommRing T] [Nontrivial T]
    [CommRing Q]
    [CommRing D] [IsDomain D] [Field K0] [Algebra T Q] [Algebra T K0] [Algebra Q K0]
    [IsScalarTower T Q K0] [IsFractionRing T K0] (hQ : Function.Injective (algebraMap Q K0))
    (ψ ψ' : Q →+* D) (h : ∀ t, ψ (algebraMap T Q t) = ψ' (algebraMap T Q t))
    (hinj : ∀ t, ψ (algebraMap T Q t) = 0 → t = 0) : ψ = ψ' := by
  ext x
  obtain ⟨t, s, hs, hts⟩ := IsFractionRing.div_surjective (A := T) (algebraMap Q K0 x)
  have hs0 : algebraMap T K0 s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hsne : s ≠ 0 := fun h0 => hs0 (by simp [h0])
  have key : x * algebraMap T Q s = algebraMap T Q t := by
    apply hQ
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← hts]
    field_simp
  have h1 : ψ x * ψ (algebraMap T Q s) = ψ (algebraMap T Q t) := by rw [← map_mul, key]
  have h2 : ψ' x * ψ' (algebraMap T Q s) = ψ' (algebraMap T Q t) := by rw [← map_mul, key]
  have hne : ψ (algebraMap T Q s) ≠ 0 := fun h0 => hsne (hinj s h0)
  rw [← h s, ← h t] at h2
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- A morphism `Spec D ⟶ X'` which agrees after composing with the normalization `ν` with a
morphism factoring through the chart `ν⁻¹ W ≅ Spec Q` is that morphism. -/
private theorem eq_of_comp_eq_of_chart {X' B : Scheme.{u}} (ν : X' ⟶ B) (Wa : B.Opens)
    {T Q D : Type u} {K0 : Type*} [CommRing T] [Nontrivial T] [CommRing Q] [CommRing D]
    [IsDomain D] [Field K0]
    [Algebra T Q] [Algebra T K0] [Algebra Q K0] [IsScalarTower T Q K0] [IsFractionRing T K0]
    (hQ : Function.Injective (algebraMap Q K0))
    (ia : Spec (.of Q) ≅ (ν ⁻¹ᵁ Wa).toScheme) (m : Spec (.of T) ⟶ B) [Mono m]
    (him : ia.hom ≫ (ν ⁻¹ᵁ Wa).ι ≫ ν = Spec.map (CommRingCat.ofHom (algebraMap T Q)) ≫ m)
    (ψ : Q →+* D) (hψ : ∀ t, ψ (algebraMap T Q t) = 0 → t = 0)
    (f' : Spec (.of D) ⟶ X')
    (h : f' ≫ ν = Spec.map (CommRingCat.ofHom ψ) ≫ ia.hom ≫ (ν ⁻¹ᵁ Wa).ι ≫ ν) :
    f' = Spec.map (CommRingCat.ofHom ψ) ≫ ia.hom ≫ (ν ⁻¹ᵁ Wa).ι := by
  have hr : Set.range f' ⊆ Set.range (ν ⁻¹ᵁ Wa).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hF : (Spec.map (CommRingCat.ofHom ψ) ≫ ia.hom ≫ (ν ⁻¹ᵁ Wa).ι) x ∈
        Set.range (ν ⁻¹ᵁ Wa).ι :=
      ⟨(Spec.map (CommRingCat.ofHom ψ) ≫ ia.hom) x, rfl⟩
    rw [Scheme.Opens.range_ι] at hF
    have e : ν (f' x) = ν ((Spec.map (CommRingCat.ofHom ψ) ≫ ia.hom ≫ (ν ⁻¹ᵁ Wa).ι) x) :=
      congrArg (fun g : Spec (.of D) ⟶ B => g x) h
    show ν (f' x) ∈ Wa
    rw [e]
    exact hF
  let k := IsOpenImmersion.lift (ν ⁻¹ᵁ Wa).ι f' hr
  have hk : k ≫ (ν ⁻¹ᵁ Wa).ι = f' := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨ψ', hψ'⟩ := Spec.map_surjective (k ≫ ia.inv)
  have hν : Spec.map ψ' ≫ Spec.map (CommRingCat.ofHom (algebraMap T Q)) ≫ m =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap T Q)) ≫ m := by
    calc Spec.map ψ' ≫ Spec.map (CommRingCat.ofHom (algebraMap T Q)) ≫ m
        = Spec.map ψ' ≫ ia.hom ≫ (ν ⁻¹ᵁ Wa).ι ≫ ν := by rw [him]
      _ = k ≫ ia.inv ≫ ia.hom ≫ (ν ⁻¹ᵁ Wa).ι ≫ ν := by rw [hψ', Category.assoc]
      _ = f' ≫ ν := by rw [Iso.inv_hom_id_assoc, ← Category.assoc, hk]
      _ = _ := by rw [h, ← him]
  have h2 : Spec.map ψ' ≫ Spec.map (CommRingCat.ofHom (algebraMap T Q)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap T Q)) := by
    rw [← cancel_mono m]
    simpa only [Category.assoc] using hν
  rw [← Spec.map_comp, ← Spec.map_comp] at h2
  have h3 := Spec.map_injective h2
  have hψψ' : ψ = ψ'.hom := by
    refine ringHom_ext_of_isFractionRing hQ ψ ψ'.hom (fun t => ?_) hψ
    exact (congrArg (fun f => f.hom t) h3).symm
  have hψ'eq : ψ' = CommRingCat.ofHom ψ := CommRingCat.hom_ext hψψ'.symm
  calc f' = k ≫ (ν ⁻¹ᵁ Wa).ι := hk.symm
    _ = (k ≫ ia.inv) ≫ ia.hom ≫ (ν ⁻¹ᵁ Wa).ι := by simp
    _ = Spec.map ψ' ≫ ia.hom ≫ (ν ⁻¹ᵁ Wa).ι := by rw [hψ']
    _ = _ := by rw [hψ'eq]

/-- If the opens `U_b` cover `X'`, `π` restricts on `U_b ≅ Y_b` to `j_b`, and the preimage of the
torus `T` under `j_b` is the image of `t_b : T ⟶ Y_b`, with `t_b(T)` contained in every `U_a`, then
the preimage of `T` under `π` is the image of `T` in each chart. -/
private theorem preimage_range_eq {X0 X' T : Scheme.{u}} (π : X' ⟶ X0) {ι : Type*}
    (Y : ι → Scheme.{u}) (Ub : ι → X'.Opens) (hcov : ⨆ b, Ub b = ⊤)
    (e : ∀ b, Y b ≅ (Ub b).toScheme) (j : ∀ b, Y b ⟶ X0) (t : ∀ b, T ⟶ Y b) (tσ : T ⟶ X0)
    (he : ∀ b, (e b).hom ≫ (Ub b).ι ≫ π = j b) (htj : ∀ b, t b ≫ j b = tσ)
    (hK : ∀ b (y : Y b), (j b).base y ∈ Set.range tσ.base → y ∈ Set.range (t b).base)
    (hU : ∀ a b (w : T), (Ub b).ι.base ((e b).hom.base ((t b).base w)) ∈ Ub a) (a : ι) :
    π.base ⁻¹' Set.range tσ.base = Set.range (t a ≫ (e a).hom ≫ (Ub a).ι).base := by
  have key : ∀ c, ∀ x ∈ Ub c, π.base x ∈ Set.range tσ.base →
      ∃ w, (t c ≫ (e c).hom ≫ (Ub c).ι).base w = x := by
    intro c x hxc hπ
    obtain ⟨y0, rfl⟩ : x ∈ Set.range (Ub c).ι.base := by rwa [Scheme.Opens.range_ι]
    obtain ⟨y, rfl⟩ : ∃ y, (e c).hom.base y = y0 :=
      ⟨(e c).inv.base y0, by simpa using congrArg (fun f => f.base y0) (e c).inv_hom_id⟩
    have hπj : π.base ((Ub c).ι.base ((e c).hom.base y)) = (j c).base y := by
      rw [← he c]; rfl
    rw [hπj] at hπ
    obtain ⟨w, rfl⟩ := hK c y hπ
    exact ⟨w, rfl⟩
  ext x
  constructor
  · intro hx
    have hx' : x ∈ (⨆ b, Ub b : X'.Opens) := by rw [hcov]; trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.1 hx'
    obtain ⟨w, hw⟩ := key b x hb hx
    have hxa : x ∈ Ub a := hw ▸ hU a b w
    exact key a x hxa hx
  · rintro ⟨w, rfl⟩
    refine ⟨w, ?_⟩
    have := congrArg (fun f => f.base w) (show (t a ≫ (e a).hom ≫ (Ub a).ι) ≫ π = tσ by
      rw [Category.assoc, Category.assoc, he a, htj a])
    exact this.symm

/-- The preimage of the torus of `X_σ` in `X_τ` is the torus of `X_τ`, for a cone `τ ⊆ σ`. -/
private theorem torus_preimage_eq {k 𝕜 M N : Type*} [Field k] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hτ : PointedCone.IsRationalPolyhedral τ) (hτs : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hτσ : (τ : Set (𝕜 ⊗[ℤ] N)) ⊆ σ) {S : Set (𝕜 ⊗[ℤ] N)} (hS : S = (τ : Set (𝕜 ⊗[ℤ] N)))
    (hle : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (toricMonoid 𝕜 p S)) :
    (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)).base ⁻¹'
        Set.range (Spec.map (CommRingCat.ofHom
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base =
      Set.range (Spec.map (CommRingCat.ofHom
          (supportedSubalgebra k (toricMonoid 𝕜 p S)).val.toRingHom)).base := by
  classical
  subst hS
  obtain ⟨m0, hm0, hray⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hmem : ∀ x : M, ∀ T : Set (𝕜 ⊗[ℤ] N), x ∈ toricMonoid 𝕜 p T ↔
      ∀ u ∈ T, 0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] x) := fun _ _ => Iff.rfl
  have hm0τ : m0 ∈ toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) :=
    (hmem _ _).2 fun u hu => (hmem _ _).1 hm0 u (hτσ hu)
  have key : ∀ (l : N) (x : M), pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] l)
      ((1 : 𝕜) ⊗ₜ[ℤ] x) = ((p x l : ℤ) : 𝕜) := by
    intro l x
    simp
  have hker : ∀ u ∈ (σ : Set (𝕜 ⊗[ℤ] N)),
      pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m0) = 0 → u = 0 := by
    intro u hu h0
    have e := PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hσ hσs
    have hu' : u ∈ _root_.PointedCone.hull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) ''
      {v | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}) := by
      rw [← e]; exact hu
    have := Submodule.span_induction
      (p := fun u _ => 0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m0) ∧
        (pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m0) = 0 → u = 0)) ?_ ?_ ?_ ?_ hu'
    · exact this.2 h0
    · rintro _ ⟨v, ⟨ρ, hρ1, hρ2, hρ3⟩, rfl⟩
      have h1 := hray ρ hρ1 v hρ3
      rw [key]
      have h2 : (1 : 𝕜) ≤ ((p m0 v : ℤ) : 𝕜) := by exact_mod_cast h1
      refine ⟨by linarith, fun h => by linarith⟩
    · simp
    · intro a b _ _ ha hb
      rw [map_add, LinearMap.add_apply]
      refine ⟨add_nonneg ha.1 hb.1, fun h => ?_⟩
      have h1 : pairingBaseChange 𝕜 p.flip a ((1 : 𝕜) ⊗ₜ[ℤ] m0) = 0 := by linarith [ha.1, hb.1]
      have h2 : pairingBaseChange 𝕜 p.flip b ((1 : 𝕜) ⊗ₜ[ℤ] m0) = 0 := by linarith [ha.1, hb.1]
      rw [ha.2 h1, hb.2 h2, add_zero]
    · rintro ⟨c, hc⟩ y _ hy
      show 0 ≤ pairingBaseChange 𝕜 p.flip (c • y) _ ∧ (pairingBaseChange 𝕜 p.flip (c • y) _ = 0 →
        (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) • y = 0)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg hc hy.1, fun h => ?_⟩
      rcases mul_eq_zero.1 h with hc0 | hy0
      · have : (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) = 0 := Subtype.ext hc0
        rw [this, zero_smul]
      · rw [hy.2 hy0]; simp
  have hrayτ : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ τ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m0 v := by
    intro ρ v hρ _ hρv
    obtain ⟨m, -, hm⟩ := hρ.1
    have hvρ : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ ρ := by
      rw [hρv]; exact Submodule.subset_span rfl
    have hvτ : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ τ := by
      have : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := hvρ
      rw [hm] at this
      exact this.1
    have hvσ : ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈ (σ : Set (𝕜 ⊗[ℤ] N)) := hτσ hvτ
    have hnn : 0 ≤ p m0 v := by
      have := (hmem _ _).1 hm0 _ hvσ
      rw [key] at this
      exact_mod_cast this
    by_contra hlt
    have h0 : p m0 v = 0 := by omega
    have hz : (1 : 𝕜) ⊗ₜ[ℤ] v = 0 := hker _ hvσ (by rw [key, h0]; simp)
    have hρ0 : ∀ y ∈ ρ, y = 0 := by
      intro y hy
      rw [hρv] at hy
      obtain ⟨r, -, hr⟩ := PointedCone.mem_hull_singleton.1 hy
      rw [← hr, hz]; simp
    have hbot : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      intro y hy
      exact hρ0 y hy
    have := hρ.2
    rw [hbot] at this
    simp at this
  obtain ⟨-, h1⟩ := PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    (k := k) p hσ hσs hm0 (fun ρ v hρ _ hρv => hray ρ hρ v hρv)
  obtain ⟨-, h2⟩ := PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    (k := k) p hτ hτs hm0τ hrayτ
  rw [h1, h2]
  exact congrArg SetLike.coe
    (SpecMap_preimage_basicOpen (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) _)

private theorem toricMonoid_anti {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {S S' : Set (𝕜 ⊗[ℤ] N)} (h : S ⊆ S') :
    toricMonoid 𝕜 p S' ≤ toricMonoid 𝕜 p S := fun _ hm =>
  PointedCone.mem_dual.2 fun _ hu => PointedCone.mem_dual.1 hm (h hu)

private theorem supportedSubalgebra_mono_of_le {k M : Type*} [Field k] [AddCommGroup M]
    {S S' : AddSubmonoid M} (h : S ≤ S') : supportedSubalgebra k S ≤ supportedSubalgebra k S' :=
  AddMonoidAlgebra.supported_mono (SetLike.coe_subset_coe.mpr h)

private theorem finiteType_supportedSubalgebra {k M : Type*} [Field k] [AddCommGroup M]
    {P : AddSubmonoid M}
    (hfg : P.FG) : Algebra.FiniteType k (supportedSubalgebra k P) := by
  classical
  obtain ⟨G, hG, hGfin⟩ := (AddSubmonoid.fg_iff P).mp hfg
  rw [← Subalgebra.fg_iff_finiteType]
  refine ⟨hGfin.toFinset.image (fun m => AddMonoidAlgebra.of' k M m), ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro f hf
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hf
    obtain ⟨m, hmG, rfl⟩ := hf
    have hmP : m ∈ P := hG ▸ AddSubmonoid.subset_closure hmG
    rw [AddMonoidAlgebra.of'_apply]
    show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
    rw [AddMonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨m, hmP, rfl⟩
  · intro f hf
    have hf' : f ∈ AddMonoidAlgebra.supported k k (P : Set M) := hf
    rw [AddMonoidAlgebra.supported_eq_span_single] at hf'
    have hle : Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) ≤
        (Algebra.adjoin k (↑(hGfin.toFinset.image
          (fun m => AddMonoidAlgebra.of' k M m)) : Set (AddMonoidAlgebra k M))).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      rw [← hG] at hm
      induction hm using AddSubmonoid.closure_induction with
      | mem x hx =>
        refine Algebra.subset_adjoin ?_
        simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
        exact ⟨x, hx, rfl⟩
      | zero =>
        have : (AddMonoidAlgebra.single (0 : M) (1 : k)) = 1 := rfl
        simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, this]
        exact Subalgebra.one_mem _
      | add x y hx hy ihx ihy =>
        have : (AddMonoidAlgebra.single (x + y) (1 : k)) =
            AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
        simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule] at ihx ihy ⊢
        rw [this]
        exact Subalgebra.mul_mem _ ihx ihy
    exact hle hf'

/-- The image of the toric morphism of a face is a principal open set. -/
private theorem range_toricMorphism_eq_basicOpen {k 𝕜 M N : Type*} [Field k] [Field 𝕜]
    [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hτ : PointedCone.IsRationalPolyhedral τ) {S X : Set (𝕜 ⊗[ℤ] N)} (hS : S = (τ : Set _))
    {m : M} (hm : m ∈ toricMonoid 𝕜 p S)
    (hX : X = S ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})
    (h : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) X S) :
    Set.range (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
        (σ := X) (σ' := S) h).base =
      ((PrimeSpectrum.basicOpen (⟨AddMonoidAlgebra.of' k M m, by
        classical
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
          (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)⟩ :
        supportedSubalgebra k (toricMonoid 𝕜 p S))) :
          Set (PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p S)))) := by
  subst hS
  subst hX
  exact (PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
    p hτ hm).2

private theorem isUnit_of' {k M : Type*} [Field k] [AddCommGroup M] (m : M) :
    IsUnit (AddMonoidAlgebra.of' k M m) :=
  IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k M (-m)) (by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def])

/-- The image of the torus lies in the principal open set of every unit character. -/
private theorem torus_mem_basicOpen {k M : Type*} [Field k] [AddCommGroup M] (S : AddSubmonoid M)
    (x : supportedSubalgebra k S) (hx : IsUnit (x : AddMonoidAlgebra k M))
    (w : PrimeSpectrum (AddMonoidAlgebra k M)) :
    (Spec.map (CommRingCat.ofHom (supportedSubalgebra k S).val.toRingHom)).base w ∈
      (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum (supportedSubalgebra k S))) := by
  show PrimeSpectrum.comap (supportedSubalgebra k S).val.toRingHom w ∈
    (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum (supportedSubalgebra k S)))
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  intro h
  exact w.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ (show (x : AddMonoidAlgebra k M) ∈ w.asIdeal from h) hx)

/-- The ideal sheaf of a nonempty monomial ideal is nonzero. -/
private theorem ofIdealTop_monomialIdeal_ne_bot {k M : Type*} [Field k] [AddCommGroup M]
    (P : AddSubmonoid M)
    {A : Set M} (hA : A.Nonempty) (hAP : A ⊆ P) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra k P))).inv.hom (monomialIdeal k P A)) ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have h1 := congrArg (fun J : (Spec (CommRingCat.of (supportedSubalgebra k P))).IdealSheafData =>
    J.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal] at h1
  rw [show (homOfLE (le_top (a := (⊤ : (Spec (CommRingCat.of (supportedSubalgebra k P))).Opens)))) =
    𝟙 _ from rfl, CategoryTheory.op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
    Ideal.map_id] at h1
  have h2 : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k P))).inv.hom
      (monomialIdeal k P A) = ⊥ := h1.trans (congrFun Scheme.IdealSheafData.ideal_bot _)
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k P))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h3 := (Ideal.map_eq_bot_iff_of_injective hinj).1 h2
  have hmem : (⟨AddMonoidAlgebra.of' k M a, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact hAP ha⟩ : supportedSubalgebra k P) ∈ monomialIdeal k P A :=
    Ideal.subset_span ⟨a, ha, rfl⟩
  rw [h3] at hmem
  have h4 : AddMonoidAlgebra.of' k M a = 0 := congrArg Subtype.val ((Ideal.mem_bot).1 hmem)
  rw [AddMonoidAlgebra.of'_apply] at h4
  simp at h4

/-- The monoid `S_a = P_σ + ∑ ℕ (b - a)`. -/
private noncomputable abbrev sMon {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (𝕜 ⊗[ℤ] N))
    (A : Finset M) (a : M) : AddSubmonoid M :=
  toricMonoid 𝕜 p σ ⊔ AddSubmonoid.closure ((fun b ↦ b - a) '' (A : Set M))

/-- The charts of the normalized blow-up, for the ideal sheaf `ℐ` and charts of the blow-up. -/
private theorem charts_aux {k 𝕜 M N : Type*} [Field k] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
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
    (hmem : ∀ a b : A, AddMonoidAlgebra.of' k M ((b : M) - a) ∈
      supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
    (hover : ∀ a b : A, (γ a).inv ⁻¹ᵁ ((W a).ι ⁻¹ᵁ W b) =
      PrimeSpectrum.basicOpen (⟨AddMonoidAlgebra.of' k M ((b : M) - a), hmem a b⟩ :
        supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))) :
    let σa : M → Set (𝕜 ⊗[ℤ] N) := fun a ↦
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) u = orderFunction 𝕜 p A hA u}
    ∃ (U : A → (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI).Opens)
      (ι : ∀ a : A, affineToricVariety k 𝕜 p (σa a) ≅ (U a).toScheme),
      ⨆ a, U a = ⊤ ∧
      (∀ a : A, (ι a).hom ≫ (U a).ι ≫ normalizedBlowUp _ hI =
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
          (σ := σa a) (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
          (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1)) ∧
      (∀ a b : A,
        ((ι a).hom ⁻¹ᵁ ((U a).ι ⁻¹ᵁ U b) : Set (affineToricVariety k 𝕜 p (σa a))) =
          Set.range (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
            (fun _ _ ↦ rfl) (σ := σa a ∩ σa b) (σ' := σa a)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1)).base ∧
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
            (σ := σa a ∩ σa b) (σ' := σa a)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1) ≫ (ι a).hom ≫ (U a).ι =
          toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
            (σ := σa a ∩ σa b) (σ' := σa b)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.2) ≫ (ι b).hom ≫ (U b).ι) ∧
      ∀ a : A,
        (normalizedBlowUp _ hI).base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
            (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base =
          Set.range (Spec.map (CommRingCat.ofHom
            (supportedSubalgebra k (toricMonoid 𝕜 p (σa a))).val.toRingHom) ≫
              (ι a).hom ≫ (U a).ι).base := by
  intro σa
  classical
  haveI := moduleFinite_of_perfPair p
  haveI := moduleFree_of_perfPair p
  haveI : IsNoetherianRing (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) := by
    haveI := finiteType_supportedSubalgebra (k := k) (M := M) (fg_toricMonoid p hσ)
    exact Algebra.FiniteType.isNoetherianRing k _
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  haveI := isDomain_addMonoidAlgebra k M
  haveI hBint : IsIntegral (blowUp ℐ) := isIntegral_blowUp ℐ hℐ
  haveI : IsProper (blowUpToBase ℐ) := isProper_blowUpToBase ℐ
  haveI : IsIso (blowUpToBase ℐ ∣_ ℐ.support.compl) :=
    isIso_blowUpToBase_restrict_compl_support ℐ
  have hsupp : ℐ.support ≠ ⊤ := fun h => hℐ (Scheme.IdealSheafData.support_eq_top_iff.mp h)
  have hmon : ∀ a : A, AddSubmonoid.nsmulSaturation (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) =
      toricMonoid 𝕜 p (σa a) := fun a => nsmulSaturation_sMon p hσ A hA a.2
  have hle : ∀ a : A, supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) ≤
      supportedSubalgebra k (toricMonoid 𝕜 p (σa a)) := fun a =>
    supportedSubalgebra_mono_of_le ((le_nsmulSaturation _).trans (hmon a).le)
  have hσaσ : ∀ a : A, σa a ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := fun a u hu => hu.1
  have hRQ : ∀ a : A, supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (toricMonoid 𝕜 p (σa a)) := fun a =>
    supportedSubalgebra_mono_of_le (toricMonoid_anti p (hσaσ a))
  have hex : ∀ a : A, ∃ e : (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).toScheme ≅
      Spec (.of (supportedSubalgebra k (toricMonoid 𝕜 p (σa a)))),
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
        (supportedSubalgebra k (toricMonoid 𝕜 p (σa a))) :=
      (Subalgebra.inclusion (hle a)).toRingHom.toAlgebra
    haveI := isIntegralClosure_supportedSubalgebra (fg_sMon p hσ A a)
      (sMon_generates p hσ hσs A a) (hmon a) (hle a)
    haveI := isFractionRing_supportedSubalgebra (R := k) (sMon_generates p hσ hσs A a)
    haveI : IsScalarTower (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
        (supportedSubalgebra k (toricMonoid 𝕜 p (σa a))) (FractionRing (AddMonoidAlgebra k M)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact exists_iso_preimage_normalization_of_iso (blowUp ℐ) hI hWa (γ a)
      (Q := supportedSubalgebra k (toricMonoid 𝕜 p (σa a)))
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
  have hT1 : ∀ a : A, toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
      (fun _ _ ↦ rfl) (σ := σa a) (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
      (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hRQ a)).toRingHom) :=
    fun a => toricMorphism_id_eq p k _ (hRQ a)
  have hpre : ∀ a b : A, ((e a).symm.hom ⁻¹ᵁ
      ((((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ⁻¹ᵁ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W b))) =
      PrimeSpectrum.basicOpen (⟨AddMonoidAlgebra.of' k M ((b : M) - a),
        (hle a) (hmem a b)⟩ : supportedSubalgebra k (toricMonoid 𝕜 p (σa a))) := by
    intro a b
    have h1 : ((e a).symm.hom ⁻¹ᵁ
        ((((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ⁻¹ᵁ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W b))) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hle a)).toRingHom) ⁻¹ᵁ
          ((γ a).inv ⁻¹ᵁ ((W a).ι ⁻¹ᵁ W b)) := by
      show ((e a).symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ≫
        (blowUp ℐ).normalization hI) ⁻¹ᵁ W b = _
      rw [hq a]
      rfl
    rw [h1, hover a b]
    exact SpecMap_preimage_basicOpen _ _
  refine ⟨fun a => ((blowUp ℐ).normalization hI) ⁻¹ᵁ W a, fun a => (e a).symm, hcovU,
    fun a => by rw [hT1 a]; exact hO2 a, ?_, ?_⟩
  · intro a b
    obtain ⟨τa, hτa, hτar, hτas⟩ :=
      PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA a.2
    have hbm : ((b : M) - a) ∈ toricMonoid 𝕜 p (σa a) :=
      one_tmul_sub_mem_dualConeBaseChange_setOf_eq_orderFunction p σ A hA a b.2
    have hX : σa a ∩ σa b = σa a ∩ {u | pairingBaseChange 𝕜 p.flip u
        ((1 : 𝕜) ⊗ₜ[ℤ] ((b : M) - a)) = 0} := by
      refine (setOf_mem_and_pairingBaseChange_eq_orderFunction_inter p σ A hA a b).trans ?_
      ext u
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, pairingBaseChange_flip_tmul]
      exact Iff.rfl
    refine ⟨?_, ?_⟩
    · exact (congrArg SetLike.coe (hpre a b)).trans
        (range_toricMorphism_eq_basicOpen p hτar hτa.symm hbm hX
          (fun u hu => by rw [LinearMap.baseChange_id]; exact hu.1)).symm
    · beta_reduce
      have hQa : supportedSubalgebra k (toricMonoid 𝕜 p (σa a)) ≤
          supportedSubalgebra k (toricMonoid 𝕜 p (σa a ∩ σa b)) :=
        supportedSubalgebra_mono_of_le (toricMonoid_anti p Set.inter_subset_left)
      have hQb : supportedSubalgebra k (toricMonoid 𝕜 p (σa b)) ≤
          supportedSubalgebra k (toricMonoid 𝕜 p (σa a ∩ σa b)) :=
        supportedSubalgebra_mono_of_le (toricMonoid_anti p Set.inter_subset_right)
      have hRV : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
          supportedSubalgebra k (toricMonoid 𝕜 p (σa a ∩ σa b)) := (hRQ a).trans hQa
      refine (congrArg (fun f => f ≫ (e a).symm.hom ≫
        (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι) (toricMorphism_id_eq p k _ hQa)).trans ?_
      refine Eq.trans ?_ (congrArg (fun f => f ≫ (e b).symm.hom ≫
        (((blowUp ℐ).normalization hI) ⁻¹ᵁ W b).ι) (toricMorphism_id_eq p k _ hQb)).symm
      haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σa a ∩ σa b))) :=
        isDomain_supportedSubalgebra _
      have hgπ : ∀ (c : A) (hc : supportedSubalgebra k (toricMonoid 𝕜 p (σa c)) ≤
          supportedSubalgebra k (toricMonoid 𝕜 p (σa a ∩ σa b))),
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hc).toRingHom) ≫ (e c).symm.hom ≫
            (((blowUp ℐ).normalization hI) ⁻¹ᵁ W c).ι ≫ ((blowUp ℐ).normalization hI) ≫
              blowUpToBase ℐ =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRV).toRingHom) := by
        intro c hc
        have := hO2 c
        rw [show normalizedBlowUp ℐ hI = ((blowUp ℐ).normalization hI) ≫ blowUpToBase ℐ from rfl]
          at this
        rw [this, ← Spec.map_comp]
        rfl
      have hga : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hQa).toRingHom) ≫
          (e a).symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a).ι ≫
            (blowUp ℐ).normalization hI) ≫ blowUpToBase ℐ =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRV).toRingHom) := by
        simpa only [Category.assoc] using hgπ a hQa
      have hgb : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hQb).toRingHom) ≫
          (e b).symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W b).ι ≫
            (blowUp ℐ).normalization hI) ≫ blowUpToBase ℐ =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRV).toRingHom) := by
        simpa only [Category.assoc] using hgπ b hQb
      have hdense : DenseRange (Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion hRV).toRingHom)).base := by
        show DenseRange (PrimeSpectrum.comap (Subalgebra.inclusion hRV).toRingHom)
        rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
          (RingHom.injective_iff_ker_eq_bot (Subalgebra.inclusion hRV).toRingHom).1
            (Subalgebra.inclusion_injective hRV)]
        exact bot_le
      have hDne : (SetLike.coe ℐ.support.compl).Nonempty := by
        by_contra h
        apply hsupp
        rw [Set.not_nonempty_iff_eq_empty] at h
        ext x
        simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
        by_contra hx
        have : x ∈ SetLike.coe ℐ.support.compl := hx
        rw [h] at this
        exact this
      obtain ⟨v, hv⟩ := hdense.exists_mem_open (TopologicalSpace.Opens.isOpen _) hDne
      have hgg := eq_of_comp_eq_of_isIso_restrict (blowUpToBase ℐ) ℐ.support.compl _ _
        (hga.trans hgb.symm) (by rw [hga]; exact ⟨v, hv⟩)
      letI : Algebra (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
          (supportedSubalgebra k (toricMonoid 𝕜 p (σa a))) :=
        (Subalgebra.inclusion (hle a)).toRingHom.toAlgebra
      haveI := isIntegralClosure_supportedSubalgebra (fg_sMon p hσ A a)
        (sMon_generates p hσ hσs A a) (hmon a) (hle a)
      haveI := isFractionRing_supportedSubalgebra (R := k) (sMon_generates p hσ hσs A a)
      haveI : IsScalarTower (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
          (supportedSubalgebra k (toricMonoid 𝕜 p (σa a))) (FractionRing (AddMonoidAlgebra k M)) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : Nontrivial (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a)) :=
        inferInstance
      have hb := eq_of_comp_eq_of_chart ((blowUp ℐ).normalization hI) (W a)
        (K0 := FractionRing (AddMonoidAlgebra k M))
        (IsIntegralClosure.algebraMap_injective
          (supportedSubalgebra k (toricMonoid 𝕜 p (σa a)))
          (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
          (FractionRing (AddMonoidAlgebra k M)))
        (e a).symm ((γ a).inv ≫ (W a).ι) (hq a)
        (Subalgebra.inclusion hQa).toRingHom
        (fun t ht => by
          have h2 := congrArg Subtype.val ht
          exact Subtype.ext h2)
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hQb).toRingHom) ≫ (e b).symm.hom ≫
          (((blowUp ℐ).normalization hI) ⁻¹ᵁ W b).ι)
        (by simpa only [Category.assoc] using hgg.symm)
      exact hb.symm
  · intro a
    have hK : ∀ b : A, (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (hRQ b)).toRingHom)).base ⁻¹' Set.range (Spec.map
          (CommRingCat.ofHom (supportedSubalgebra k
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base =
        Set.range (Spec.map (CommRingCat.ofHom
          (supportedSubalgebra k (toricMonoid 𝕜 p (σa b))).val.toRingHom)).base := by
      intro b
      obtain ⟨τ, hτ, hτr, hτs⟩ :=
        PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA b.2
      exact torus_preimage_eq p hσ hσs hτr hτs (fun u hu => by
        have : u ∈ {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (b : M)) u =
          orderFunction 𝕜 p A hA u} := hτ ▸ hu
        exact this.1) hτ.symm (hRQ b)
    have hU : ∀ (a b : A) (w : Spec (.of (AddMonoidAlgebra k M))),
        (((blowUp ℐ).normalization hI) ⁻¹ᵁ W b).ι.base ((e b).symm.hom.base
          ((Spec.map (CommRingCat.ofHom (supportedSubalgebra k
            (toricMonoid 𝕜 p (σa b))).val.toRingHom)).base w)) ∈
          ((blowUp ℐ).normalization hI) ⁻¹ᵁ W a := by
      intro a b w
      have h1 : (Spec.map (CommRingCat.ofHom (supportedSubalgebra k
          (toricMonoid 𝕜 p (σa b))).val.toRingHom)).base w ∈ ((e b).symm.hom ⁻¹ᵁ
          ((((blowUp ℐ).normalization hI) ⁻¹ᵁ W b).ι ⁻¹ᵁ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W a))) := by
        rw [hpre b a]
        exact torus_mem_basicOpen (toricMonoid 𝕜 p (σa b)) _ (isUnit_of' _) w
      exact h1
    exact preimage_range_eq (T := Spec (.of (AddMonoidAlgebra k M))) (normalizedBlowUp ℐ hI)
      (fun b : A => affineToricVariety k 𝕜 p (σa b))
      (fun b => ((blowUp ℐ).normalization hI) ⁻¹ᵁ W b) hcovU (fun b => (e b).symm)
      (fun b => Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hRQ b)).toRingHom))
      (fun b => Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σa b))).val.toRingHom))
      (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom))
      hO2 (fun b => by rw [← Spec.map_comp]; rfl)
      (fun b y hy => by rw [← hK b]; exact hy) hU a

set_option maxHeartbeats 2000000 in
-- The unification of the statement with the abstract charts is expensive.
private theorem charts_main
    {k 𝕜 M N : Type*} [Field k] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (hAσ : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hI : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
          (monomialIdeal k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite) :
    let σa : M → Set (𝕜 ⊗[ℤ] N) := fun a ↦
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) u = orderFunction 𝕜 p A hA u}
    ∃ (U : A → (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI).Opens)
      (ι : ∀ a : A, affineToricVariety k 𝕜 p (σa a) ≅ (U a).toScheme),
      ⨆ a, U a = ⊤ ∧
      (∀ a : A, (ι a).hom ≫ (U a).ι ≫ normalizedBlowUp _ hI =
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
          (σ := σa a) (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
          (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1)) ∧
      (∀ a b : A,
        ((ι a).hom ⁻¹ᵁ ((U a).ι ⁻¹ᵁ U b) : Set (affineToricVariety k 𝕜 p (σa a))) =
          Set.range (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
            (fun _ _ ↦ rfl) (σ := σa a ∩ σa b) (σ' := σa a)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1)).base ∧
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
            (σ := σa a ∩ σa b) (σ' := σa a)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1) ≫ (ι a).hom ≫ (U a).ι =
          toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
            (σ := σa a ∩ σa b) (σ' := σa b)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.2) ≫ (ι b).hom ≫ (U b).ι) ∧
      ∀ a : A,
        (normalizedBlowUp _ hI).base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
            (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base =
          Set.range (Spec.map (CommRingCat.ofHom
            (supportedSubalgebra k (toricMonoid 𝕜 p (σa a))).val.toRingHom) ≫
              (ι a).hom ≫ (U a).ι).base := by
  obtain ⟨W, γ, hcov, hcomp, hover⟩ :=
    exists_opens_iso_spec_supportedSubalgebra_of_blowUp_monomialIdeal (k := k)
      (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M) hAσ
  have hℐ := ofIdealTop_monomialIdeal_ne_bot (k := k) (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (A := (A : Set M)) (by simpa using hA) hAσ
  have hcov' : ⨆ a : A, W ⟨a.1, a.2⟩ = ⊤ := hcov
  have hmem : ∀ a b : A, AddMonoidAlgebra.of' k M ((b : M) - a) ∈
      supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) := fun a b => by
    classical
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨b, b.2, rfl⟩)
  have hRT : ∀ a : A, supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) := fun a =>
    supportedSubalgebra_mono_of_le le_sup_left
  have key := charts_aux p hσ hσs A hA _ hℐ hI (fun a => W ⟨a.1, a.2⟩)
    (fun a => γ ⟨a.1, a.2⟩) hRT hcov' (fun a => hcomp ⟨a.1, a.2⟩) hmem
    (fun a b => hover ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)
  exact key

/-- **Charts of the normalized blow-up** (KKMS I.2, Thm. 10). Let `k` be a field,
`σ ⊆ 𝕜 ⊗[ℤ] N` a salient rational polyhedral cone, `A ⊆ P_σ` finite and nonempty, and
`π : X_{σ,A} ⟶ X_σ` the normalized blow-up along the monomial ideal `I_A`. With
`σ_a = {u ∈ σ | ⟨a, u⟩ = ψ_A(u)}`, there are opens `U_a` covering `X_{σ,A}` and isomorphisms
`ι_a : X_{σ_a} ≅ U_a` such that `π ∘ ι_a` is the toric morphism of `id_N`, `ι_a⁻¹(U_a ∩ U_b)` is
the image of `X_{σ_a ∩ σ_b} → X_{σ_a}` with `ι_a`, `ι_b` agreeing on `X_{σ_a ∩ σ_b}`, and
`π⁻¹(ι_σ(T_N)) = ι_a(ι_{σ_a}(T_N))`. -/
@[mmp "lem_tsr_normalized_blowup_charts"]
public theorem PointedCone.IsRationalPolyhedral.exists_opens_iso_affineToricVariety_of_normalizedBlowUp
    {k 𝕜 M N : Type*} [Field k] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (hAσ : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hI : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
          (monomialIdeal k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite) :
    let σa : M → Set (𝕜 ⊗[ℤ] N) := fun a ↦
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) u = orderFunction 𝕜 p A hA u}
    ∃ (U : A → (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI).Opens)
      (ι : ∀ a : A, affineToricVariety k 𝕜 p (σa a) ≅ (U a).toScheme),
      ⨆ a, U a = ⊤ ∧
      (∀ a : A, (ι a).hom ≫ (U a).ι ≫ normalizedBlowUp _ hI =
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
          (σ := σa a) (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
          (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1)) ∧
      (∀ a b : A,
        ((ι a).hom ⁻¹ᵁ ((U a).ι ⁻¹ᵁ U b) : Set (affineToricVariety k 𝕜 p (σa a))) =
          Set.range (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
            (fun _ _ ↦ rfl) (σ := σa a ∩ σa b) (σ' := σa a)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1)).base ∧
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
            (σ := σa a ∩ σa b) (σ' := σa a)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1) ≫ (ι a).hom ≫ (U a).ι =
          toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
            (σ := σa a ∩ σa b) (σ' := σa b)
            (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.2) ≫ (ι b).hom ≫ (U b).ι) ∧
      ∀ a : A,
        (normalizedBlowUp _ hI).base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
            (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base =
          Set.range (Spec.map (CommRingCat.ofHom
            (supportedSubalgebra k (toricMonoid 𝕜 p (σa a))).val.toRingHom) ≫
              (ι a).hom ≫ (U a).ι).base := by
  exact charts_main p hσ hσs A hA hAσ hI

end MMP

end
