module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.RingTheory.MonoidAlgebra.MonomialIdeal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.FaceOpen
public import MMP.Analysis.Convex.RationalCone.FaceLatticeFunctionals
public import MMP.Analysis.Convex.Fan.LinearityCone
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BlowupCharts
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraFractionRing
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Normalization.IntegrallyClosedOfNormalSpec
import all MMP.AlgebraicGeometry.Toric.NormalizedBlowup.Charts

/-!
# Cones of the linearity subdivision give charts of the normalized blow-up

Let `σ ⊆ N_ℝ` be a cone, `A ⊆ P_σ` a finite nonempty set of lattice points of the dual cone,
and `π : X_{σ,A} → X_σ` the normalized blow-up of `X_σ` along the monomial ideal
`I_A = (χ^a : a ∈ A)`. For every cone `τ` of the linearity subdivision `Σ_A` of `σ` there is an
open immersion `j : X_τ → X_{σ,A}` with `π ∘ j = X_{id_N}`, the toric morphism `X_τ → X_σ` of
the identity of `N`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_isOpenImmersion_comp_normalizedBlowUp_eq_toricMorphism`:
  for every `τ ∈ Σ_A` there is an open immersion `j : X_τ ⟶ X_{σ,A}` with `j ≫ π` the toric
  morphism of `id_N`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary field `k` and `ℝ` by an arbitrary linearly
ordered field `𝕜`. The lattices are a finite free `ℤ`-module `N` and a module `M` perfectly paired
with it by `p`. A cone is a rational polyhedral (`PointedCone.IsRationalPolyhedral`) salient
pointed cone.

The monomial ideal sheaf `I_A` on `X_σ = Spec k[P_σ]` is `Scheme.IdealSheafData.ofIdealTop` of the
image of `monomialIdeal k P_σ A` under `Scheme.ΓSpecIso`. The argument `hI` is the finiteness
condition under which `normalizedBlowUp` is formed. The toric morphism of `id_N` is `toricMorphism`
with `φ = ψ = LinearMap.id`; it is defined since every member of `Σ_A` lies in `σ`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open TensorProduct CategoryTheory AlgebraicGeometry

public section

namespace MMP

/-! ### Field-generic versions of the saturation facts -/

private theorem isDomain_addMonoidAlgebra_k {k : Type*} [Field k] (M : Type*) [AddCommGroup M]
    [Module.Free ℤ M] : IsDomain (AddMonoidAlgebra k M) := by
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  infer_instance

private lemma single_mem_supportedSubalgebra_aux_k {R M : Type*} [CommRing R] [AddCommGroup M]
    {S : _root_.AddSubmonoid M} {s : M} (hs : s ∈ S) (c : R) :
    AddMonoidAlgebra.single s c ∈ supportedSubalgebra R S := by
  have h : AddMonoidAlgebra.single s c ∈ AddMonoidAlgebra.supported R R (S : Set M) := by
    rw [AddMonoidAlgebra.supported_eq_span_single]
    have : AddMonoidAlgebra.single s c = c • AddMonoidAlgebra.single s (1 : R) := by
      rw [AddMonoidAlgebra.smul_single]; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  exact h

private lemma isIntegral_algebraMap_single_k {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
    {S : _root_.AddSubmonoid M} {m : M} (hm : m ∈ AddSubmonoid.nsmulSaturation S) :
    IsIntegral (supportedSubalgebra k S) (algebraMap (AddMonoidAlgebra k M)
      (FractionRing (AddMonoidAlgebra k M)) (AddMonoidAlgebra.single m (1 : k))) := by
  obtain ⟨n, hn, hnm⟩ := hm
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_
  have : (algebraMap (AddMonoidAlgebra k M) (FractionRing (AddMonoidAlgebra k M))
      (AddMonoidAlgebra.single m (1 : k))) ^ n =
      algebraMap (supportedSubalgebra k S) (FractionRing (AddMonoidAlgebra k M))
        ⟨AddMonoidAlgebra.single (n • m) (1 : k), single_mem_supportedSubalgebra_aux_k hnm 1⟩ := by
    rw [← map_pow, AddMonoidAlgebra.single_pow]
    simp only [one_pow]
    rfl
  rw [this]
  exact isIntegral_algebraMap

private lemma isIntegral_algebraMap_of_mem_k {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
    {S : _root_.AddSubmonoid M} {f : AddMonoidAlgebra k M}
    (hf : f ∈ supportedSubalgebra k (AddSubmonoid.nsmulSaturation S)) :
    IsIntegral (supportedSubalgebra k S) (algebraMap (AddMonoidAlgebra k M)
      (FractionRing (AddMonoidAlgebra k M)) f) := by
  have hf' : f ∈ AddMonoidAlgebra.supported k k
      ((AddSubmonoid.nsmulSaturation S : _root_.AddSubmonoid M) : Set M) := hf
  rw [AddMonoidAlgebra.supported_eq_span_single] at hf'
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact isIntegral_algebraMap_single_k hm
  | zero => simpa using isIntegral_zero
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    refine IsIntegral.mul ?_ hx
    have : algebraMap (AddMonoidAlgebra k M) (FractionRing (AddMonoidAlgebra k M))
        (algebraMap k (AddMonoidAlgebra k M) c) =
        algebraMap (supportedSubalgebra k S) (FractionRing (AddMonoidAlgebra k M))
          (algebraMap k (supportedSubalgebra k S) c) := rfl
    rw [this]
    exact isIntegral_algebraMap

private lemma isIntegrallyClosed_supportedSubalgebra_nsmulSaturation_k
    {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {S : _root_.AddSubmonoid M} (hS : S.FG) (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s') :
    IsIntegrallyClosed (supportedSubalgebra k (AddSubmonoid.nsmulSaturation S)) := by
  haveI : IsDomain (supportedSubalgebra k (AddSubmonoid.nsmulSaturation S)) :=
    isDomain_supportedSubalgebra _
  let p : M →ₗ[ℤ] Module.Dual ℤ M →ₗ[ℤ] ℤ := Module.Dual.eval ℤ M
  haveI : p.IsPerfPair := inferInstance
  obtain ⟨hσ, hσs⟩ := AddSubmonoid.isRationalPolyhedral_dualConeBaseChange_and_salient
    (𝕜 := ℚ) p hS hSM
  have hN := PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k (𝕜 := ℚ) p hσ hσs
  have heq := AddSubmonoid.nsmulSaturation_eq_toricMonoid (𝕜 := ℚ) p hS
  unfold affineToricVariety at hN
  rw [← heq] at hN
  exact isIntegrallyClosed_of_isNormal_spec _

private theorem coe_integralClosure_supportedSubalgebra_eq_image_nsmulSaturation_k
    {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {S : _root_.AddSubmonoid M} (hS : S.FG) (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s') :
    (integralClosure (supportedSubalgebra k S) (FractionRing (AddMonoidAlgebra k M)) :
        Set (FractionRing (AddMonoidAlgebra k M))) =
      algebraMap (AddMonoidAlgebra k M) (FractionRing (AddMonoidAlgebra k M)) ''
        (supportedSubalgebra k (AddSubmonoid.nsmulSaturation S) :
          Set (AddMonoidAlgebra k M)) := by
  have hle : S ≤ AddSubmonoid.nsmulSaturation S := fun m hm => ⟨1, one_ne_zero, by simpa using hm⟩
  have hSle : supportedSubalgebra k S ≤ supportedSubalgebra k (AddSubmonoid.nsmulSaturation S) := by
    intro f hf
    have hf' : f ∈ AddMonoidAlgebra.supported k k (S : Set M) := hf
    exact AddMonoidAlgebra.supported_mono (by exact_mod_cast hle) hf'
  have hSM' : ∀ m : M, ∃ s ∈ AddSubmonoid.nsmulSaturation S,
      ∃ s' ∈ AddSubmonoid.nsmulSaturation S, m = s - s' := fun m => by
    obtain ⟨s, hs, s', hs', h⟩ := hSM m
    exact ⟨s, hle hs, s', hle hs', h⟩
  haveI := isIntegrallyClosed_supportedSubalgebra_nsmulSaturation_k (k := k) hS hSM
  haveI := isFractionRing_supportedSubalgebra (R := k) hSM'
  ext y
  constructor
  · intro hy
    have hy' : IsIntegral (supportedSubalgebra k S) y := hy
    letI : Algebra (supportedSubalgebra k S)
        (supportedSubalgebra k (AddSubmonoid.nsmulSaturation S)) :=
      (Subalgebra.inclusion hSle).toRingHom.toAlgebra
    haveI : IsScalarTower (supportedSubalgebra k S)
        (supportedSubalgebra k (AddSubmonoid.nsmulSaturation S))
        (FractionRing (AddMonoidAlgebra k M)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h2 := hy'.tower_top (A := supportedSubalgebra k (AddSubmonoid.nsmulSaturation S))
    obtain ⟨f, hf⟩ := (IsIntegrallyClosed.isIntegral_iff
      (R := supportedSubalgebra k (AddSubmonoid.nsmulSaturation S))
      (K := FractionRing (AddMonoidAlgebra k M))).1 h2
    exact ⟨f.1, f.2, hf⟩
  · rintro ⟨f, hf, rfl⟩
    exact isIntegral_algebraMap_of_mem_k hf

/-- `k[sat S]` is the integral closure of `k[S]` in `k(M)`. -/
private theorem isIntegralClosure_supportedSubalgebra_k {k : Type*} [Field k] {M : Type*}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] {S P' : AddSubmonoid M} (hS : S.FG)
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
  haveI := isDomain_addMonoidAlgebra_k (k := k) M
  have hinj : Function.Injective (algebraMap (AddMonoidAlgebra k M)
      (FractionRing (AddMonoidAlgebra k M))) := IsFractionRing.injective _ _
  have hset := coe_integralClosure_supportedSubalgebra_eq_image_nsmulSaturation_k (k := k) hS hSM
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

private theorem supportedSubalgebra_mono_of_le_k {k : Type*} [CommRing k] {M : Type*}
    [AddCommGroup M] {S S' : AddSubmonoid M} (h : S ≤ S') :
    supportedSubalgebra k S ≤ supportedSubalgebra k S' :=
  AddMonoidAlgebra.supported_mono (SetLike.coe_subset_coe.mpr h)

private theorem finiteType_supportedSubalgebra_k {k : Type*} [Field k] {M : Type*}
    [AddCommGroup M] {P : AddSubmonoid M}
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

/-- The ideal sheaf of a nonempty monomial ideal is nonzero. -/
private theorem ofIdealTop_monomialIdeal_ne_bot_k {k : Type*} [Field k] {M : Type*}
    [AddCommGroup M] (P : AddSubmonoid M)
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
  have hinj : Function.Injective
      (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k P))).inv.hom :=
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

/-- A single chart of the normalized blow-up: the part of the proof of the charts theorem that
does not involve the coefficient field. -/
private theorem chart_single {k : Type*} [Field k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (ℐ : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData) (hℐ : ℐ ≠ ⊥)
    (hI : ∀ U : (blowUp ℐ).Opens, IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (a : A) (W : (blowUp ℐ).Opens)
    (γ : W.toScheme ≅ Spec (.of (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))))
    (hRT : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
    (hcomp : γ.hom ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom) =
        W.ι ≫ blowUpToBase ℐ)
    {S : Set (𝕜 ⊗[ℤ] N)}
    (hS : S = {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (a : M)) u =
      orderFunction 𝕜 p A hA u})
    (hSσ : ∀ u ∈ S, u ∈ (σ : Set (𝕜 ⊗[ℤ] N))) :
    ∃ (U : (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI).Opens)
      (ι : affineToricVariety k 𝕜 p S ≅ U.toScheme),
      ι.hom ≫ U.ι ≫ normalizedBlowUp _ hI =
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
          (σ := S) (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
          (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hSσ u hu) := by
  classical
  haveI := moduleFinite_of_perfPair p
  haveI := moduleFree_of_perfPair p
  haveI : IsNoetherianRing (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) := by
    haveI := finiteType_supportedSubalgebra_k (k := k) (M := M) (fg_toricMonoid p hσ)
    exact Algebra.FiniteType.isNoetherianRing k _
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  haveI := isDomain_addMonoidAlgebra_k (k := k) M
  haveI hBint : IsIntegral (blowUp ℐ) := isIntegral_blowUp ℐ hℐ
  have hmon : AddSubmonoid.nsmulSaturation (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) =
      toricMonoid 𝕜 p S := by
    rw [hS]; exact nsmulSaturation_sMon p hσ A hA a.2
  have hle : supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) ≤
      supportedSubalgebra k (toricMonoid 𝕜 p S) :=
    supportedSubalgebra_mono_of_le_k ((le_nsmulSaturation _).trans hmon.le)
  have hRQ : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (toricMonoid 𝕜 p S) :=
    supportedSubalgebra_mono_of_le_k (toricMonoid_anti p hSσ)
  have hex : ∃ e : (((blowUp ℐ).normalization hI) ⁻¹ᵁ W).toScheme ≅
      Spec (.of (supportedSubalgebra k (toricMonoid 𝕜 p S))),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫
        γ.inv ≫ W.ι =
        (((blowUp ℐ).normalization hI) ⁻¹ᵁ W).ι ≫ (blowUp ℐ).normalization hI := by
    haveI : Nontrivial (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a)) :=
      inferInstance
    haveI : Nonempty W := ⟨γ.inv.base (Classical.arbitrary _)⟩
    have hWa : IsAffineOpen W := by
      haveI : IsAffine W.toScheme := IsAffine.of_isIso γ.hom
      exact this
    letI : Algebra (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
        (supportedSubalgebra k (toricMonoid 𝕜 p S)) :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI := isIntegralClosure_supportedSubalgebra_k (fg_sMon p hσ A a)
      (sMon_generates p hσ hσs A a) hmon hle
    haveI := isFractionRing_supportedSubalgebra (R := k) (sMon_generates p hσ hσs A a)
    haveI : IsScalarTower (supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a))
        (supportedSubalgebra k (toricMonoid 𝕜 p S)) (FractionRing (AddMonoidAlgebra k M)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact exists_iso_preimage_normalization_of_iso (blowUp ℐ) hI hWa γ
      (Q := supportedSubalgebra k (toricMonoid 𝕜 p S))
      (K0 := FractionRing (AddMonoidAlgebra k M))
  obtain ⟨e, he⟩ := hex
  have hq : e.symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W).ι ≫
      (blowUp ℐ).normalization hI =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫ γ.inv ≫ W.ι := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact he.symm
  have hcompInc : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRQ).toRingHom) := by
    rw [← Spec.map_comp]; rfl
  have hO2 : e.symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W).ι ≫
      normalizedBlowUp ℐ hI =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRQ).toRingHom) := by
    have hπ : normalizedBlowUp ℐ hI = ((blowUp ℐ).normalization hI) ≫ blowUpToBase ℐ := rfl
    calc e.symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W).ι ≫ normalizedBlowUp ℐ hI
        = (e.symm.hom ≫ (((blowUp ℐ).normalization hI) ⁻¹ᵁ W).ι ≫
            (blowUp ℐ).normalization hI) ≫ blowUpToBase ℐ := by
          rw [hπ]; simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫
            γ.inv ≫ (W.ι ≫ blowUpToBase ℐ) := by
          rw [hq]; simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom) := by
          rw [← hcomp, Iso.inv_hom_id_assoc]
      _ = _ := hcompInc
  exact ⟨((blowUp ℐ).normalization hI) ⁻¹ᵁ W, e.symm,
    hO2.trans (toricMorphism_id_eq p k _ hRQ).symm⟩

/-- **Cones of the linearity subdivision give charts of the normalized blow-up.** Let
`σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational polyhedral cone, `A ⊆ P_σ` finite and nonempty, and
`π : X_{σ,A} ⟶ X_σ` the normalized blow-up of `X_σ` along the monomial ideal `I_A`. For every
`τ ∈ Σ_A` there is an open immersion `j : X_τ ⟶ X_{σ,A}` with `j ≫ π` the toric morphism
`X_τ ⟶ X_σ` of `id_N`. -/
@[mmp "lem_tsr_ak_upstairs_chart_subdivision_chart"]
public theorem PointedCone.IsRationalPolyhedral.exists_isOpenImmersion_comp_normalizedBlowUp_eq_toricMorphism
    {k : Type*} [Field k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (hAσ : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hI : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
          (monomialIdeal k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hτ : τ ∈ linearitySubdivision 𝕜 p σ A hA) :
    ∃ j : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI,
      IsOpenImmersion j ∧
      j ≫ normalizedBlowUp _ hI =
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
          (σ := (τ : Set (𝕜 ⊗[ℤ] N))) (σ' := (σ : Set (𝕜 ⊗[ℤ] N))) (fun u hu ↦ by
            rw [LinearMap.baseChange_id]
            obtain ⟨a, -, σa, hσa, m, -, hm⟩ := hτ
            have hu' : u ∈ (τ : Set (𝕜 ⊗[ℤ] N)) := hu
            rw [hm, hσa] at hu'
            exact hu'.1.1) := by
  classical
  haveI := moduleFinite_of_perfPair p
  obtain ⟨a, haA, σa, hσa, hface⟩ := hτ
  obtain ⟨σa', hσa', hσar', -⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA haA
  have hσaeq : σa' = σa := SetLike.coe_injective (hσa'.trans hσa.symm)
  have hσar : PointedCone.IsRationalPolyhedral σa := hσaeq ▸ hσar'
  obtain ⟨Φ, hΦ, hΦf⟩ := PointedCone.IsRationalPolyhedral.exists_finset_isExposedFaceOf_eq hσar p
  obtain ⟨m, hmΦ, hτm⟩ := hΦf τ hface
  have hm : m ∈ toricMonoid 𝕜 p (σa : Set (𝕜 ⊗[ℤ] N)) := hΦ hmΦ
  have hτσa : ∀ u ∈ (τ : Set (𝕜 ⊗[ℤ] N)), u ∈ (σa : Set (𝕜 ⊗[ℤ] N)) := fun u hu => by
    rw [hτm] at hu; exact hu.1
  have hσaσ : ∀ u ∈ (σa : Set (𝕜 ⊗[ℤ] N)), u ∈ (σ : Set (𝕜 ⊗[ℤ] N)) := fun u hu => by
    rw [hσa] at hu; exact hu.1
  have hτσ : ∀ u ∈ (τ : Set (𝕜 ⊗[ℤ] N)), u ∈ (σ : Set (𝕜 ⊗[ℤ] N)) := fun u hu =>
    hσaσ u (hτσa u hu)
  obtain ⟨W, γ, -, hcomp, -⟩ :=
    exists_opens_iso_spec_supportedSubalgebra_of_blowUp_monomialIdeal (k := k)
      (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M) hAσ
  have hℐ := ofIdealTop_monomialIdeal_ne_bot_k (k := k)
    (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A := (A : Set M)) (by simpa using hA) hAσ
  have hRT : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra k (sMon p (σ : Set (𝕜 ⊗[ℤ] N)) A a) :=
    supportedSubalgebra_mono_of_le_k le_sup_left
  obtain ⟨U, ι, hι⟩ := chart_single p hσ hσs A hA _ hℐ hI ⟨a, haA⟩ (W ⟨a, haA⟩) (γ ⟨a, haA⟩)
    hRT (hcomp ⟨a, haA⟩) hσa hσaσ
  have hope : IsOpenImmersion (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
      (fun _ _ ↦ rfl) (σ := (τ : Set (𝕜 ⊗[ℤ] N))) (σ' := (σa : Set (𝕜 ⊗[ℤ] N)))
      (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hτσa u hu)) := by
    have key : ∀ {T : Set (𝕜 ⊗[ℤ] N)}
        (hT : T = (σa : Set (𝕜 ⊗[ℤ] N)) ∩
          {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})
        (hT' : ∀ u ∈ T, u ∈ (σa : Set (𝕜 ⊗[ℤ] N))),
        IsOpenImmersion (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
          (fun _ _ ↦ rfl) (σ := T) (σ' := (σa : Set (𝕜 ⊗[ℤ] N)))
          (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hT' u hu)) := by
      intro T hT hT'
      subst hT
      exact (PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
        (k := k) p hσar hm).1
    exact key hτm hτσa
  refine ⟨toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
      (fun _ _ ↦ rfl) (σ := (τ : Set (𝕜 ⊗[ℤ] N))) (σ' := (σa : Set (𝕜 ⊗[ℤ] N)))
      (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hτσa u hu) ≫ ι.hom ≫ U.ι, ?_, ?_⟩
  · haveI := hope
    infer_instance
  · have hle1 : supportedSubalgebra k (toricMonoid 𝕜 p (σa : Set (𝕜 ⊗[ℤ] N))) ≤
        supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) :=
      supportedSubalgebra_mono_of_le_k (toricMonoid_anti p hτσa)
    have hle2 : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
        supportedSubalgebra k (toricMonoid 𝕜 p (σa : Set (𝕜 ⊗[ℤ] N))) :=
      supportedSubalgebra_mono_of_le_k (toricMonoid_anti p hσaσ)
    have hle3 : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
        supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))) :=
      supportedSubalgebra_mono_of_le_k (toricMonoid_anti p hτσ)
    rw [Category.assoc, Category.assoc, hι]
    refine (congrArg₂ (· ≫ ·) (toricMorphism_id_eq p k _ hle1)
      (toricMorphism_id_eq p k _ hle2)).trans ?_
    refine Eq.trans ?_ (toricMorphism_id_eq p k _ hle3).symm
    rw [← Spec.map_comp]
    rfl

end MMP

end
