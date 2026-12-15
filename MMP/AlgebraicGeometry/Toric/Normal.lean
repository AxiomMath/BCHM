module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tsr_affine_toric_variety
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents
public import MMP.Formalized.def_tsr_monomial_valuation
public import MMP.Formalized.lem_tsr_lib_laurent_normal
public import MMP.Formalized.lem_tsr_monomial_valuation_is_valuation
public import MMP.Formalized.lem_tsr_monomial_valuation_multiplicative
public import MMP.Formalized.lem_tsr_monomial_valuation_ultrametric
public import MMP.Formalized.lem_tsr_toric_algebra_intersection
public import MMP.Formalized.lem_tsr_toric_variety_function_field

/-!
# Affine toric varieties are normal

Let `N` be a finite free `ℤ`-module, `M` a module perfectly paired with it by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and `σ` a salient rational polyhedral pointed cone in `𝕜 ⊗[ℤ] N` over a
linearly ordered field `𝕜`. For a field `k`, the affine toric variety `affineToricVariety k 𝕜 p σ`,
the spectrum of `supportedSubalgebra k (toricMonoid 𝕜 p σ)`, is a normal scheme. The subalgebra is
a domain with fraction field that of `AddMonoidAlgebra k M`, and it consists of those elements of
the integrally closed domain `AddMonoidAlgebra k M` on which the monomial valuations
`monomialValuation k p v` of the rays of `σ` are nonnegative. Every element of the fraction field
integral over the subalgebra is therefore integral over `AddMonoidAlgebra k M`, and has
nonnegative valuation at every ray, so it lies in the subalgebra.

## Main results

* `PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety`: for a salient rational
  polyhedral cone `σ`, the scheme `affineToricVariety k 𝕜 p σ` is normal.

## Implementation notes

Cox, Little and Schenck [CLS11] work over `ℂ` with `𝕜 = ℝ`; in
`PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety` the coefficient field `k` and the
ordered field `𝕜` are arbitrary. Normality of a scheme is `AlgebraicGeometry.IsNormal`: every
stalk is an integrally closed domain.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], Theorem 1.3.5
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §2.1
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

private lemma withTop_add_sub_cancel_aux (x y : WithTop ℤ) (h : y ≠ ⊤) : x + y - y = x := by
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp h
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [← WithTop.coe_add]
    simp

private lemma withTop_sum_aux {K : Type*} [Field K] (w : K → WithTop ℤ) (h0 : w 0 = ⊤)
    (hadd : ∀ a b, min (w a) (w b) ≤ w (a + b)) (t : WithTop ℤ) (g : ℕ → K) (s : Finset ℕ)
    (hs : ∀ i ∈ s, t ≤ w (g i)) : t ≤ w (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hs a (Finset.mem_insert_self a s))
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))) (hadd _ _)

/-- A function `w : K → ℤ ∪ {⊤}` that is finite on nonzero elements, multiplicative,
ultrametric, and nonnegative on the image of a ring `S` is nonnegative on every element of `K`
integral over `S`. -/
private lemma zero_le_of_isIntegral_aux {K S : Type*} [Field K] [CommRing S] [Algebra S K]
    (w : K → WithTop ℤ) (hne : ∀ φ, φ ≠ 0 → w φ ≠ ⊤) (h0 : w 0 = ⊤)
    (hmul : ∀ a b, w (a * b) = w a + w b) (hadd : ∀ a b, min (w a) (w b) ≤ w (a + b))
    (hS : ∀ s : S, 0 ≤ w (algebraMap S K s)) (x : K) (hx : IsIntegral S x) : 0 ≤ w x := by
  classical
  have h1 : w 1 = 0 := by
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (hne 1 one_ne_zero)
    have := hmul 1 1
    rw [mul_one, ← hc, ← WithTop.coe_add] at this
    have : c = c + c := WithTop.coe_injective this
    rw [← hc]; norm_cast; omega
  have hm1 : w (-1) = 0 := by
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (hne (-1) (neg_ne_zero.mpr one_ne_zero))
    have := hmul (-1) (-1)
    rw [neg_mul_neg, one_mul, h1, ← hc, ← WithTop.coe_add] at this
    have : 0 = c + c := WithTop.coe_injective this
    rw [← hc]; norm_cast; omega
  have hneg : ∀ y, w (-y) = w y := fun y => by
    rw [← neg_one_mul, hmul, hm1, zero_add]
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [h0] at hlt; exact absurd hlt (not_lt.mpr le_top)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (hne x hx0)
  have hcneg : c < 0 := by
    rw [← hc] at hlt; exact_mod_cast hlt
  have hpow : ∀ i : ℕ, w (x ^ i) = (((i : ℤ) * c : ℤ) : WithTop ℤ) := by
    intro i
    induction i with
    | zero => simp [h1]
    | succ i ih =>
      rw [pow_succ, hmul, ih, ← hc, ← WithTop.coe_add]
      congr 1; push_cast; ring
  obtain ⟨q, hq, hq0⟩ := hx
  have hsum : x ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree,
      algebraMap S K (q.coeff i) * x ^ i = 0 := by
    rw [hq.as_sum] at hq0
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum] using hq0
  set n := q.natDegree
  have hxn : x ^ n = -∑ i ∈ Finset.range n, algebraMap S K (q.coeff i) * x ^ i :=
    eq_neg_of_add_eq_zero_left hsum
  have hbound : (((((n : ℤ) - 1) * c : ℤ)) : WithTop ℤ) ≤
      w (∑ i ∈ Finset.range n, algebraMap S K (q.coeff i) * x ^ i) := by
    refine withTop_sum_aux w h0 hadd _ _ _ fun i hi => ?_
    have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by
      have := Finset.mem_range.mp hi; omega
    rw [hmul, hpow]
    have hS' := hS (q.coeff i)
    generalize w (algebraMap S K (q.coeff i)) = d at hS'
    induction d using WithTop.recTopCoe with
    | top => simp
    | coe d =>
      have hd : 0 ≤ d := by exact_mod_cast hS'
      rw [← WithTop.coe_add]
      have key : ((n : ℤ) - 1) * c ≤ d + (i : ℤ) * c := by nlinarith
      exact WithTop.coe_le_coe.mpr key
  have := hbound
  rw [← hneg, ← hxn, hpow] at this
  have h2 : ((n : ℤ) - 1) * c ≤ (n : ℤ) * c := by exact_mod_cast this
  nlinarith

/-- A module perfectly paired with a free `ℤ`-module is torsion-free. -/
private theorem isAddTorsionFree_of_isPerfPair_aux {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] : IsAddTorsionFree M := by
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

private lemma monomialValuation_algebraMap_aux {k M N K : Type*} [CommRing k] [IsDomain k]
    [AddCommGroup M] [IsAddTorsionFree M] [AddCommGroup N] [CommRing K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : N) (f : AddMonoidAlgebra k M) :
    monomialValuation k p u (algebraMap (AddMonoidAlgebra k M) K f) =
      f.infDegree (fun m => ((p m u : ℤ) : WithTop ℤ)) := by
  classical
  have hspec := IsLocalization.sec_spec (nonZeroDivisors (AddMonoidAlgebra k M))
    (algebraMap (AddMonoidAlgebra k M) K f)
  set s := IsLocalization.sec (nonZeroDivisors (AddMonoidAlgebra k M))
    (algebraMap (AddMonoidAlgebra k M) K f) with hs
  have hf : s.1 = f * (s.2 : AddMonoidAlgebra k M) := by
    apply IsFractionRing.injective (AddMonoidAlgebra k M) K
    rw [map_mul, ← hspec]
  have hg : (s.2 : AddMonoidAlgebra k M) ≠ 0 := nonZeroDivisors.coe_ne_zero s.2
  have hfin : (s.2 : AddMonoidAlgebra k M).infDegree
      (fun m => ((p m u : ℤ) : WithTop ℤ)) ≠ ⊤ := by
    intro htop
    unfold AddMonoidAlgebra.infDegree at htop
    rw [Finset.inf_eq_top_iff] at htop
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr
      (fun h0 => hg (AddMonoidAlgebra.ext (h0.trans (by simp))))
    exact WithTop.coe_ne_top (htop m hm)
  unfold monomialValuation
  rw [← hs, hf, infDegree_pairing_mul]
  exact withTop_add_sub_cancel_aux _ _ hfin

/-- **Affine toric varieties are normal.** For a strictly convex rational polyhedral cone
`σ ⊆ N_ℝ` and a field `k`, the affine toric variety `X_σ = Spec k[P_σ]` is a normal scheme. -/
@[mmp "lem_tsr_toric_variety_normal"]
public theorem PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety
    (k : Type*) [Field k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := by
  classical
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_isPerfPair_aux p
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  obtain ⟨-, -, hdom, hint⟩ := isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra
    (k := k) (Module.Free.chooseBasis ℤ M)
  haveI := hdom
  haveI := hint
  set S := supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
  let K := FractionRing (AddMonoidAlgebra k M)
  haveI : IsFractionRing S K :=
    PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ hσs k K
  have hset := PointedCone.IsRationalPolyhedral.coe_supportedSubalgebra_toricMonoid_eq_setOf_isRayOf
    k p hσ hσs
  have hIC : IsIntegrallyClosed S := by
    rw [isIntegrallyClosed_iff K]
    intro x hx
    obtain ⟨f, hf⟩ := (isIntegrallyClosed_iff K).1 hint (hx.tower_top (A := AddMonoidAlgebra k M))
    have hmem : f ∈ S := by
      have : f ∈ (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :
          Set (AddMonoidAlgebra k M)) := by
        rw [hset]
        intro ρ hρ v h1 h2
        rw [← monomialValuation_algebraMap_aux (K := K) p v f, hf]
        refine zero_le_of_isIntegral_aux (S := S) (monomialValuation k p v) ?_ ?_ ?_ ?_ ?_ x hx
        · exact fun φ hφ => (monomialValuation_ne_top_and_mul k p v).1 φ hφ
        · rw [← map_zero (algebraMap (AddMonoidAlgebra k M) K),
            monomialValuation_algebraMap_aux (K := K) p v 0]
          simp [AddMonoidAlgebra.infDegree]
        · exact (monomialValuation_ne_top_and_mul k p v).2
        · exact fun a b => min_le_monomialValuation_add k p v a b
        · intro s
          have hs' : (s : AddMonoidAlgebra k M) ∈
              (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :
                Set (AddMonoidAlgebra k M)) := s.2
          rw [hset] at hs'
          exact (monomialValuation_algebraMap_aux (K := K) p v (s : AddMonoidAlgebra k M)) ▸
            hs' ρ hρ v h1 h2
      exact this
    exact ⟨⟨f, hmem⟩, hf⟩
  exact isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed S)

end MMP

end
