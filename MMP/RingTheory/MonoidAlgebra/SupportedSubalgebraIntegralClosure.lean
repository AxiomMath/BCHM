module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.Analysis.Convex.RationalCone.Saturation
public import MMP.Analysis.Convex.RationalCone.SaturationEqToricMonoid
public import MMP.Analysis.Convex.RationalCone.SubmonoidDualCone
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Normalization.IntegrallyClosedOfNormalSpec
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraFractionRing

/-!
# The normalization of a monoid algebra

Let `k` be a field, `M` a lattice and `S ⊆ M` a finitely generated submonoid such that every
element of `M` is a difference of two elements of `S`. Then the integral closure of the monoid
algebra `k[S]` in the fraction field `k(M)` of `k[M]` is `k[sat(S)]`, where
`sat(S) = {m ∈ M : n • m ∈ S for some n ≥ 1}` is the saturation of `S`.

For `m ∈ sat(S)` with `n • m ∈ S`, the character `χ^m` is a root of `T^n - χ^{n • m}`, so
`k[sat(S)]` is integral over `k[S]`; conversely `k[sat(S)]` is the coordinate ring of the
normal affine toric variety of the dual cone of `S`, hence integrally closed in its fraction
field `k(M)`.

## Main results

* `coe_integralClosure_supportedSubalgebra_eq_image_nsmulSaturation`: the integral closure of
  `k[S]` in `k(M)` is the image of `k[sat(S)]`.

## Implementation notes

A lattice is a finite free `ℤ`-module `M`; `k[M]` is `AddMonoidAlgebra k M`, `k(M)` is
`FractionRing (AddMonoidAlgebra k M)`, and `k[S]` is `supportedSubalgebra k S`, which acts on
`k(M)` through `k[M]`. The equality is one of subsets of `k(M)`: the integral closure, a
subalgebra of `k(M)` over `k[S]`, has as underlying set the image of `k[sat(S)] ⊆ k[M]` under
the embedding `k[M] → k(M)`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, §1.3
-/

@[expose] public section

namespace MMP

open AlgebraicGeometry

private lemma single_mem_supportedSubalgebra_aux {R M : Type*} [CommRing R] [AddCommGroup M]
    {S : _root_.AddSubmonoid M} {s : M} (hs : s ∈ S) (c : R) :
    AddMonoidAlgebra.single s c ∈ supportedSubalgebra R S := by
  have h : AddMonoidAlgebra.single s c ∈ AddMonoidAlgebra.supported R R (S : Set M) := by
    rw [AddMonoidAlgebra.supported_eq_span_single]
    have : AddMonoidAlgebra.single s c = c • AddMonoidAlgebra.single s (1 : R) := by
      rw [AddMonoidAlgebra.smul_single]; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  exact h

private lemma isIntegral_algebraMap_single {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
    {S : _root_.AddSubmonoid M} {m : M} (hm : m ∈ AddSubmonoid.nsmulSaturation S) :
    IsIntegral (supportedSubalgebra k S) (algebraMap (AddMonoidAlgebra k M)
      (FractionRing (AddMonoidAlgebra k M)) (AddMonoidAlgebra.single m (1 : k))) := by
  obtain ⟨n, hn, hnm⟩ := hm
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_
  have : (algebraMap (AddMonoidAlgebra k M) (FractionRing (AddMonoidAlgebra k M))
      (AddMonoidAlgebra.single m (1 : k))) ^ n =
      algebraMap (supportedSubalgebra k S) (FractionRing (AddMonoidAlgebra k M))
        ⟨AddMonoidAlgebra.single (n • m) (1 : k), single_mem_supportedSubalgebra_aux hnm 1⟩ := by
    rw [← map_pow, AddMonoidAlgebra.single_pow]
    simp only [one_pow]
    rfl
  rw [this]
  exact isIntegral_algebraMap

private lemma isIntegral_algebraMap_of_mem {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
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
    exact isIntegral_algebraMap_single hm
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

private lemma isIntegrallyClosed_supportedSubalgebra_nsmulSaturation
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

/-- **The normalization of a monoid algebra.** For a field `k` and a finitely generated submonoid
`S` of a lattice `M` with `S - S = M`, the integral closure of `k[S]` in the fraction field `k(M)`
of `k[M]` is `k[sat(S)]`. -/
@[mmp "lem_tsr_saturation_normalization"]
public theorem coe_integralClosure_supportedSubalgebra_eq_image_nsmulSaturation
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
  haveI := isIntegrallyClosed_supportedSubalgebra_nsmulSaturation (k := k) hS hSM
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
    exact isIntegral_algebraMap_of_mem hf

end MMP

end
