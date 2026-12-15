module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.Chart.ExistsSmoothChart
public import MMP.Analysis.Convex.RationalCone.HullBasisToricMonoid
public import MMP.Analysis.Convex.RationalCone.HullBasisRays
public import MMP.Analysis.Convex.RationalCone.HullBasisPrimitiveGenerators
public import MMP.Analysis.Convex.RationalCone.HullBasisSalient
public import MMP.AlgebraicGeometry.Toric.Smooth.PolynomialLocalization
public import MMP.AlgebraicGeometry.Toric.FaceOpen
public import MMP.AlgebraicGeometry.Toric.ToricBoundaryPreimage
public import MMP.AlgebraicGeometry.Singularities.Snc.BoundaryPreimageDivisor
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.AlgebraicGeometry.Toric.Boundary.TorusComplement
public import MMP.Analysis.Convex.RationalCone.SupportingFace
public import MMP.Analysis.Convex.RationalCone.ExposedFaceRationalPolyhedral

/-!
# Removing horizontal divisors

Let `(B, D_B)` be an snc pair over a field `k` (`IsSNCPair`), `X` a smooth variety over `k`, `D_X`
a divisor on `X` and `f : X → B` a dominant morphism which is toroidal with respect to `(D_X, D_B)`
(`IsToroidal`). Then `f` is also toroidal with respect to `(f⁻¹(D_B)_red, D_B)`, where
`f⁻¹(D_B)_red` is the divisorial part of `f⁻¹(D_B)` (`Mori.preimageDivisor`): every closed point
`x ∈ X` has a toroidal chart of `f` with respect to `(f⁻¹(D_B)_red, D_B)` (`ToroidalChart`), with
lattice `N`, cone `σ' ⊆ N_ℝ = ℝ ⊗ N` and linear map `φ : N → ℤ^n`, such that `σ'` is smooth
(`PointedCone.IsSmooth`) and `φ(v_ρ) ≠ 0` for the primitive generator `v_ρ ∈ N` of every ray `ρ` of
`σ'` (`PointedCone.IsRayOf`). The divisor `f⁻¹(D_B)_red` contains no component of `D_X` dominating
`B`.

Starting from a chart of `f` at `x` with smooth cone `σ = cone(e_1, …, e_r)`, where `e_1, …, e_r`
is part of a basis of `N` with dual basis `e_l^*`, one passes to the face `σ'` spanned by the `e_l`
with `φ(e_l) ≠ 0`. Let `X_σ` be the affine toric variety of `σ` and `X_σ → 𝔸^n` the toric morphism
induced by `φ`. The coordinates `x_l = χ^{e_l^*}` of `X_σ` with `φ(e_l) = 0` do not occur in the
pullbacks of the coordinates of `𝔸^n`, so translating them gives an automorphism of `X_σ` over
`𝔸^n` carrying a neighbourhood of the image of `x` in `X_σ` onto the open subset `X_{σ'}`. On
`X_{σ'}` the preimage of the coordinate hyperplanes of `𝔸^n` is the toric boundary `∂X_{σ'}`, so
composing the chart with the automorphism gives a chart of `f` at `x` with cone `σ'` which pulls
`f⁻¹(D_B)_red` back to `∂X_{σ'}`.

## Main results

* `IsToroidal.exists_toroidalChart_preimageDivisor_isSmooth`: every closed point of `X` has a
  toroidal chart of `f` for `(f⁻¹(D_B)_red, D_B)` with smooth cone and no ray in the kernel of `φ`.

## Implementation notes

* "`X` is a smooth variety" is the pair of hypotheses `AlgebraicGeometry.IsVariety k (f ≫ sB)`
  and `Smooth (f ≫ sB)`. The base field is an arbitrary field `k` in place of `ℂ`.
* `D_X` is not assumed to be reduced, nor to satisfy `f⁻¹(Supp D_B) ⊆ Supp D_X`: the chart for
  `(f⁻¹(D_B)_red, D_B)` uses only the étale data of a chart for `(D_X, D_B)`, and the pullback of
  `f⁻¹(D_B)_red` to `X_{σ'}` is computed from `f⁻¹(Supp D_B)` alone.
* The condition `φ(v_ρ) ≠ 0` is stated for every `v ∈ N` with `ρ = ℝ_{≥0} (1 ⊗ v)`. The primitive
  generator `v_ρ` is such an element and every other one is a positive multiple of it, so this is
  equivalent to `φ(v_ρ) ≠ 0`. Rays are taken with respect to the evaluation pairing of
  `Module.Dual ℤ N`, as for the toric boundary in `ToroidalChart`.
* Over a field `k` which is not algebraically closed the image of `x` in `X_σ` need not be a
  rational point, so the translation `x_l ↦ x_l + λ_l` is taken with `λ_l ∈ {0, 1}`, chosen
  according to whether `x_l` vanishes at the image of `x`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00],
  Proposition 3.1
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section Translation

open MvPolynomial

variable {k ι S : Type*} [CommRing k] [Fintype ι] [DecidableEq ι] [CommRing S] [Algebra k S]

/-- The translation of the coordinates `x_i ↦ x_i + a_i` of a polynomial ring. -/
private noncomputable def translateAlg (a : ι → k) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => X i + C (a i)

private theorem translateAlg_comp_apply (a b : ι → k) (p : MvPolynomial ι k) :
    translateAlg b (translateAlg a p) = translateAlg (fun i => a i + b i) p := by
  have : (translateAlg b).comp (translateAlg a) = translateAlg (fun i => a i + b i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translateAlg, aeval_X]
    ring
  exact congrArg (fun F => F p) this

private theorem translateAlg_zero_apply (p : MvPolynomial ι k) :
    translateAlg (0 : ι → k) p = p := by
  have : translateAlg (0 : ι → k) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translateAlg]
  exact congrArg (fun F => F p) this

/-- A translation of the variables extends to an automorphism of a localization of the
polynomial ring at a monomial in variables which are not translated. -/
private theorem exists_translation (φ₀ : MvPolynomial ι k →ₐ[k] S) (s : Finset ι)
    (hloc : letI := φ₀.toRingHom.toAlgebra
      IsLocalization.Away (∏ i ∈ sᶜ, X i : MvPolynomial ι k) S)
    (a : ι → k) (ha : ∀ i ∉ s, a i = 0) :
    ∃ Θ : S ≃ₐ[k] S, ∀ p, Θ (φ₀ p) = φ₀ (translateAlg a p) := by
  letI : Algebra (MvPolynomial ι k) S := φ₀.toRingHom.toAlgebra
  have key : ∀ a : ι → k, (∀ i ∉ s, a i = 0) →
      ∃ T : S →ₐ[k] S, ∀ p, T (φ₀ p) = φ₀ (translateAlg a p) := by
    intro a ha
    have hu : IsUnit ((φ₀.toRingHom.comp (translateAlg a).toRingHom)
        (∏ i ∈ sᶜ, X i : MvPolynomial ι k)) := by
      have : translateAlg a (∏ i ∈ sᶜ, X i : MvPolynomial ι k) = ∏ i ∈ sᶜ, X i := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        have : a i = 0 := ha i (by simpa using hi)
        simp [translateAlg, this]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this]
      exact IsLocalization.Away.algebraMap_isUnit (S := S) (∏ i ∈ sᶜ, X i : MvPolynomial ι k)
    let T0 := IsLocalization.Away.lift (S := S) (∏ i ∈ sᶜ, X i : MvPolynomial ι k) hu
    have hT0 : ∀ p, T0 (φ₀ p) = φ₀ (translateAlg a p) := fun p =>
      IsLocalization.Away.lift_eq (S := S) (∏ i ∈ sᶜ, X i : MvPolynomial ι k) hu p
    refine ⟨{ T0 with commutes' := fun c => ?_ }, hT0⟩
    have h1 : algebraMap k S c = φ₀ (C c) := by simp
    show T0 (algebraMap k S c) = algebraMap k S c
    rw [h1, hT0]
    simp [translateAlg]
  obtain ⟨T, hT⟩ := key a ha
  obtain ⟨T', hT'⟩ := key (-a) (fun i hi => by simp [ha i hi])
  have hcomp : ∀ (T T' : S →ₐ[k] S) (a b : ι → k), (∀ p, T (φ₀ p) = φ₀ (translateAlg a p)) →
      (∀ p, T' (φ₀ p) = φ₀ (translateAlg b p)) → (∀ i, a i + b i = 0) →
      T'.comp T = AlgHom.id k S := by
    intro T T' a b hT hT' hab
    have : (T'.comp T).toRingHom = (AlgHom.id k S).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (∏ i ∈ sᶜ, X i : MvPolynomial ι k))
      refine RingHom.ext fun p => ?_
      show T' (T (φ₀ p)) = φ₀ p
      rw [hT, hT', translateAlg_comp_apply]
      have : (fun i => a i + b i) = 0 := funext hab
      rw [this, translateAlg_zero_apply]
    exact AlgHom.ext fun y => by simpa using congrArg (fun F => F y) this
  have h1 := hcomp T T' a (-a) hT hT' (fun i => by simp)
  have h2 := hcomp T' T (-a) a hT' hT (fun i => by simp)
  refine ⟨AlgEquiv.ofAlgHom T T' h2 h1, fun p => hT p⟩

end Translation

section Toric

open MvPolynomial

variable {k : Type*} [CommRing k] {N ι : Type*} [AddCommGroup N] [Fintype ι] [DecidableEq ι]

/-- The coordinate `x_i = χ^{e_i^*}` of `k[P_σ]` for `σ = cone(e_i : i ∈ s)`. -/
private noncomputable def toricGen (b : Module.Basis ι ℤ N) (s : Finset ι) (i : ι) :
    supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (_root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι)) :
        Set (ℝ ⊗[ℤ] N))) :=
  ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis i), by
        classical
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = b.dualBasis i ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩

private theorem toricGen_val (b : Module.Basis ι ℤ N) (s : Finset ι) (i : ι) :
    (toricGen (k := k) b s i).1 =
      (AddMonoidAlgebra.single (b.dualBasis i) (1 : k) : AddMonoidAlgebra k (Module.Dual ℤ N)) := by
  simp [toricGen, AddMonoidAlgebra.of'_apply]

private theorem toricPhi0_monomial_val (b : Module.Basis ι ℤ N) (s : Finset ι) (d : ι →₀ ℕ) :
    (aeval (R := k) (toricGen (k := k) b s) (monomial d 1)).1 =
      (AddMonoidAlgebra.single (∑ i, d i • b.dualBasis i) (1 : k) :
        AddMonoidAlgebra k (Module.Dual ℤ N)) := by
  classical
  rw [aeval_monomial]
  simp only [map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun i => by simp)]
  rw [show (∏ i, toricGen (k := k) b s i ^ d i).1 = ∏ i, (toricGen (k := k) b s i).1 ^ d i from
    map_prod (Subalgebra.val _) _ _ |>.trans (by simp)]
  simp only [toricGen_val, AddMonoidAlgebra.single_pow, one_pow]
  rw [AddMonoidAlgebra.prod_single]
  simp

private theorem toricPhi0_prod_val (b : Module.Basis ι ℤ N) (s : Finset ι) (T : Finset ι) :
    (aeval (R := k) (toricGen (k := k) b s) (∏ i ∈ T, X i : MvPolynomial ι k)).1 =
      (AddMonoidAlgebra.single (∑ i ∈ T, b.dualBasis i) (1 : k) :
        AddMonoidAlgebra k (Module.Dual ℤ N)) := by
  classical
  rw [map_prod]
  rw [show (∏ i ∈ T, aeval (R := k) (toricGen (k := k) b s) (X i)).1 =
      ∏ i ∈ T, (aeval (R := k) (toricGen (k := k) b s) (X i)).1 from
    map_prod (Subalgebra.val _) _ _ |>.trans (by simp)]
  simp only [aeval_X, toricGen_val]
  rw [AddMonoidAlgebra.prod_single]
  simp

/-- The translation automorphism of the coordinate ring of a smooth cone. -/
private theorem toric_translation [Nontrivial k] (b : Module.Basis ι ℤ N) (s H : Finset ι)
    (hHs : H ⊆ s) (a : ι → k) (ha : ∀ i ∉ H, a i = 0) (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N))
    (hσ : σ = _root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι))) :
    ∃ Θ : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) ≃ₐ[k]
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))),
      (∀ (y : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))))
        (μ : Module.Dual ℤ N),
        y.1 = (AddMonoidAlgebra.single μ (1 : k) : AddMonoidAlgebra k (Module.Dual ℤ N)) →
        (∀ i ∈ H, μ (b i) = 0) → Θ y = y) ∧
      (∀ (y : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))) (l : ι),
        y.1 = (AddMonoidAlgebra.single (b.dualBasis l) (1 : k) :
          AddMonoidAlgebra k (Module.Dual ℤ N)) →
        Θ y = y + algebraMap k _ (a l)) := by
  classical
  subst hσ
  have hloc : letI := (aeval (R := k) (toricGen (k := k) b s)).toRingHom.toAlgebra
      IsLocalization.Away (∏ i ∈ sᶜ, X i : MvPolynomial ι k)
        (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          (_root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι)) :
            Set (ℝ ⊗[ℤ] N)))) :=
    isLocalization_away_prod_X_toricMonoid_hull_basis (k := k) (𝕜 := ℝ) b s
  obtain ⟨Θ, hΘ⟩ := exists_translation (aeval (R := k) (toricGen (k := k) b s)) s hloc a
    (fun i hi => ha i (fun hiH => hi (hHs hiH)))
  refine ⟨Θ, ?_, ?_⟩
  · intro y μ hy hμH
    have hμP : μ ∈ (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (_root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι)) :
          Set (ℝ ⊗[ℤ] N)) : Set (Module.Dual ℤ N)) := by
      have h := y.2
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported] at h
      have hmem : μ ∈ (y.1).coeff.support := by
        rw [hy, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff]; simp
      exact h hmem
    have hset := coe_toricMonoid_hull_basis (𝕜 := ℝ) b (↑s : Set ι)
    obtain ⟨c, hc, hμc⟩ := (Set.ext_iff.1 hset μ).1 hμP
    have hcμ : ∀ i, μ (b i) = c i := by
      intro i
      rw [hμc]
      simp [Finset.sum_apply, Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
    set n : ℕ := ∑ i, (c i).natAbs with hn
    have hdnn : ∀ i, 0 ≤ c i + if i ∈ s then 0 else (n : ℤ) := by
      intro i
      by_cases his : i ∈ s
      · simp [his, hc i (by simpa using his)]
      · have h1 : (c i).natAbs ≤ n :=
          Finset.single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        simp only [his, if_false]
        omega
    let d : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
      (c i + if i ∈ s then 0 else (n : ℤ)).toNat
    have hd : ∀ i, (d i : ℤ) = c i + if i ∈ s then 0 else (n : ℤ) := fun i =>
      Int.toNat_of_nonneg (hdnn i)
    have hdH : ∀ i ∈ H, d i = 0 := by
      intro i hiH
      have h0 : c i = 0 := by rw [← hcμ]; exact hμH i hiH
      have : (d i : ℤ) = 0 := by rw [hd, h0]; simp [hHs hiH]
      exact_mod_cast this
    set φ₀ := aeval (R := k) (toricGen (k := k) b s) with hφ₀
    have hu : IsUnit (φ₀ (∏ i ∈ sᶜ, X i : MvPolynomial ι k)) := by
      letI : Algebra (MvPolynomial ι k) _ := φ₀.toRingHom.toAlgebra
      haveI := hloc
      exact IsLocalization.Away.algebraMap_isUnit (∏ i ∈ sᶜ, X i : MvPolynomial ι k)
    have hkey : y * (φ₀ (∏ i ∈ sᶜ, X i : MvPolynomial ι k)) ^ n = φ₀ (monomial d 1) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hy, hφ₀, toricPhi0_prod_val,
        toricPhi0_monomial_val, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
        one_pow, mul_one]
      congr 1
      have e1 : ∑ i, d i • b.dualBasis i = ∑ i, (c i + if i ∈ s then 0 else (n : ℤ)) •
          b.dualBasis i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← natCast_zsmul, hd]
      rw [e1]
      simp only [add_smul, Finset.sum_add_distrib]
      rw [← hμc]
      congr 1
      have : ∀ i, (if i ∈ s then (0 : ℤ) else (n : ℤ)) • b.dualBasis i =
          if i ∈ sᶜ then n • b.dualBasis i else 0 := by
        intro i; by_cases h : i ∈ s <;> simp [h]
      simp only [this]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.smul_sum]
    have hΘu : Θ (φ₀ (∏ i ∈ sᶜ, X i : MvPolynomial ι k)) =
        φ₀ (∏ i ∈ sᶜ, X i : MvPolynomial ι k) := by
      rw [hΘ]
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have : a i = 0 := ha i (fun hiH => (Finset.mem_compl.1 hi) (hHs hiH))
      simp [translateAlg, this]
    have hΘm : Θ (φ₀ (monomial d 1)) = φ₀ (monomial d 1) := by
      rw [hΘ]
      congr 1
      have hm : (monomial d 1 : MvPolynomial ι k) = ∏ i, X i ^ d i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
      rw [hm, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow]
      by_cases hiH : i ∈ H
      · simp [hdH i hiH]
      · have : a i = 0 := ha i hiH
        simp [translateAlg, this]
    have h1 : Θ y * (φ₀ (∏ i ∈ sᶜ, X i : MvPolynomial ι k)) ^ n =
        y * (φ₀ (∏ i ∈ sᶜ, X i : MvPolynomial ι k)) ^ n := by
      have e : Θ (y * (φ₀ (∏ i ∈ sᶜ, X i : MvPolynomial ι k)) ^ n) =
          Θ y * (φ₀ (∏ i ∈ sᶜ, X i : MvPolynomial ι k)) ^ n := by
        rw [map_mul, map_pow, hΘu]
      rw [← e, hkey, hΘm]
    exact (hu.pow n).mul_left_inj.1 h1
  · intro y l hy
    have : y = aeval (R := k) (toricGen (k := k) b s) (X l) := by
      apply Subtype.ext
      rw [hy, aeval_X, toricGen_val]
    rw [this, hΘ]
    simp [translateAlg]

end Toric

section Boundary

/-- The preimage of the boundary of `𝔸^n` under the toric morphism of `φ` is the toric
boundary, provided `φ` does not vanish on any ray generator. -/
private theorem preimage_toricMorphism_orth_eq_toricBoundary_support {k : Type*} [CommRing k]
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (hray : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} → φ v ≠ 0) :
    (toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hφσ).base ⁻¹'
        PrimeSpectrum.zeroLocus
          {∏ j : Fin n, (⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j⟩ :
            supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
              {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
                (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
                (1 ⊗ₜ LinearMap.proj j)}))} =
      ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
        Set (affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)) := by
  classical
  set m : Module.Dual ℤ N := φ.dualMap (∑ j : Fin n, LinearMap.proj j) with hm_def
  have h1 : ∀ (m' : Module.Dual ℤ (Fin n → ℤ)) (u : ℝ ⊗[ℤ] N),
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] φ.dualMap m') =
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        (φ.baseChange ℝ u) ((1 : ℝ) ⊗ₜ[ℤ] m') := by
    intro m' u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hsum : ∀ w : ℝ ⊗[ℤ] (Fin n → ℤ),
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip w
        ((1 : ℝ) ⊗ₜ[ℤ] (∑ j : Fin n, (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)))) =
      ∑ j : Fin n, pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip w
        ((1 : ℝ) ⊗ₜ[ℤ] (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ))) := by
    intro w
    rw [TensorProduct.tmul_sum, map_sum]
  have hmP : m ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N)) := by
    intro u hu
    change 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
      ((1 : ℝ) ⊗ₜ[ℤ] φ.dualMap (∑ j : Fin n, LinearMap.proj j))
    rw [h1, hsum]
    exact Finset.sum_nonneg fun j _ => hφσ hu j
  have hmem : AddMonoidAlgebra.of' k (Module.Dual ℤ N) m ∈
      supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N))) := by
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hmP)
  have hray' : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ →
      TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
      1 ≤ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) m v := by
    intro ρ v hρ _ h3
    have hv : (1 : ℝ) ⊗ₜ[ℤ] v ∈ (σ : Set (ℝ ⊗[ℤ] N)) := by
      obtain ⟨m0, _, he⟩ := hρ.1
      have : (1 : ℝ) ⊗ₜ[ℤ] v ∈ (ρ : Set (ℝ ⊗[ℤ] N)) := by
        rw [h3]
        exact Submodule.subset_span rfl
      rw [he] at this
      exact this.1
    have hw := hφσ hv
    have hφv : φ.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℤ] v) = (1 : ℝ) ⊗ₜ[ℤ] φ v := by simp
    rw [hφv] at hw
    have hc : ∀ j : Fin n, pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        ((1 : ℝ) ⊗ₜ[ℤ] φ v) ((1 : ℝ) ⊗ₜ[ℤ] (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ))) =
        ((φ v j : ℤ) : ℝ) := by
      intro j; simp
    have hnn : ∀ j, 0 ≤ φ v j := by
      intro j
      have := hw j
      rw [hc] at this
      exact_mod_cast this
    have hne : ∃ j, φ v j ≠ 0 := by
      by_contra hcon
      exact hray ρ v hρ h3 (funext fun j => by_contra fun h => hcon ⟨j, h⟩)
    obtain ⟨j, hj⟩ := hne
    have hpm : (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) m v =
        ∑ l : Fin n, φ v l := by
      simp [hm_def]
    rw [hpm]
    have hj1 : 1 ≤ φ v j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
    exact hj1.trans (Finset.single_le_sum (f := fun l => φ v l) (fun l _ => hnn l)
      (Finset.mem_univ j))
  have hopen := (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    (k := k) (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσ hσs hmP hray').2
  have hcompl := PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support
    (k := k) (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσ hσs
  have hpull : (toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hφσ).base ⁻¹'
        PrimeSpectrum.zeroLocus
          {∏ j : Fin n, (⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j⟩ :
            supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
              {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
                (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
                (1 ⊗ₜ LinearMap.proj j)}))} =
      PrimeSpectrum.zeroLocus {(⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) m, hmem⟩ :
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))))} := by
    unfold toricMorphism
    refine (PrimeSpectrum.preimage_comap_zeroLocus _ _).trans ?_
    rw [Set.image_singleton]
    congr 2
    apply Subtype.ext
    simp only [map_prod]
    rw [SubmonoidClass.coe_finset_prod]
    simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.coe_codRestrict, AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
      AddMonoidAlgebra.mapDomainAlgHom_apply, Finsupp.mapDomain_single]
    simp only [map_sum, AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe]
    simp only [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.of'_apply,
      AddMonoidAlgebra.prod_single, Finset.prod_const_one]
    rw [hm_def, map_sum]
  rw [hpull, ← hcompl, hopen, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact (compl_compl _).symm

end Boundary

section Pullbacks

private theorem zeroLocus_spec_inv {A : Type u} [CommRing A] (a : A) :
    (Spec (.of A)).zeroLocus {(Scheme.ΓSpecIso (.of A)).inv a} =
      (PrimeSpectrum.zeroLocus {a} : Set (PrimeSpectrum A)) := by
  rw [Scheme.zeroLocus_singleton, basicOpen_eq_of_affine]
  exact (congrArg compl (PrimeSpectrum.basicOpen_eq_zeroLocus_compl a)).trans (compl_compl _)

private theorem preimage_homOfVector_zeroLocus {X S : Scheme.{u}} (f : X ⟶ S) {ι : Type u}
    [Fintype ι] (v : ι → Γ(X, ⊤)) :
    (AffineSpace.homOfVector f v).base ⁻¹'
        ((𝔸(ι; S)).zeroLocus {∏ j, AffineSpace.coord S j} : Set 𝔸(ι; S)) =
      X.zeroLocus {∏ j, v j} := by
  rw [Scheme.preimage_zeroLocus, Set.image_singleton]
  congr 2
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => AffineSpace.homOfVector_appTop_coord f v j

private theorem preimage_comp_homOfVector {Y S₀ : Scheme.{u}} {R : Type u} [CommRing R]
    (t : Y ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ S₀) {ι : Type u} [Fintype ι] (r : ι → R) :
    (t ≫ AffineSpace.homOfVector s (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀)) =
      t.base ⁻¹' (PrimeSpectrum.zeroLocus {∏ j, r j} : Set (PrimeSpectrum R)) := by
  have : (t ≫ AffineSpace.homOfVector s (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀)) =
      t.base ⁻¹' ((AffineSpace.homOfVector s
        (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) := rfl
  rw [this, preimage_homOfVector_zeroLocus, ← map_prod, zeroLocus_spec_inv]

private theorem preimage_eq_aux {X B V W Y S₀ : Scheme.{u}} (f : X ⟶ B) (q : V ⟶ B)
    (p : W ⟶ pullback f q) {ι : Type u} [Fintype ι] (s : V ⟶ S₀) (z : ι → Γ(V, ⊤))
    (T : Y ⟶ 𝔸(ι; S₀)) (c : W ⟶ pullback T (AffineSpace.homOfVector s z))
    (hc : c ≫ pullback.snd _ _ = p ≫ pullback.snd f q) (S : Set B)
    (hS : q.base ⁻¹' S = V.zeroLocus {∏ j, z j}) :
    (p ≫ pullback.fst f q).base ⁻¹' (f.base ⁻¹' S) =
      (c ≫ pullback.fst _ _).base ⁻¹'
        (T.base ⁻¹' ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) := by
  have h1 : (p ≫ pullback.fst f q).base ⁻¹' (f.base ⁻¹' S) =
      (p ≫ pullback.snd f q).base ⁻¹' (V.zeroLocus {∏ j, z j}) := by
    rw [← hS]
    have e1 : p ≫ pullback.fst f q ≫ f = p ≫ pullback.snd f q ≫ q := by rw [pullback.condition]
    exact congrArg (fun φ : W ⟶ B => φ.base ⁻¹' S) e1
  have h2 : (c ≫ pullback.fst _ _).base ⁻¹'
        (T.base ⁻¹' ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) =
      (c ≫ pullback.snd _ _).base ⁻¹' (V.zeroLocus {∏ j, z j}) := by
    rw [← preimage_homOfVector_zeroLocus s z]
    have e1 : c ≫ pullback.fst T (AffineSpace.homOfVector s z) ≫ T =
        c ≫ pullback.snd T (AffineSpace.homOfVector s z) ≫ AffineSpace.homOfVector s z := by
      rw [pullback.condition]
    exact congrArg (fun φ : W ⟶ 𝔸(ι; S₀) => φ.base ⁻¹'
      ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) e1
  rw [h1, h2, hc]

/-- Restricting an étale morphism `c : W ⟶ X_σ ×_A V` to the preimage of the open
`X_τ ×_A V`, for an open immersion `j : X_τ ⟶ X_σ`. -/
private theorem exists_restrict_pullback {Xτ Xσ A V W : Scheme.{u}} (j : Xτ ⟶ Xσ)
    [IsOpenImmersion j] [QuasiCompact j] (G : Xσ ⟶ A) (G' : Xτ ⟶ A) (hG : j ≫ G = G')
    (z : V ⟶ A) (c : W ⟶ pullback G z) [Etale c] (w : W) (s' : Xτ)
    (hs' : j.base s' = (c ≫ pullback.fst G z).base w) :
    ∃ (W' : Scheme.{u}) (ι : W' ⟶ W) (cc : W' ⟶ pullback G' z) (w' : W'),
      IsOpenImmersion ι ∧ QuasiCompact ι ∧ Etale cc ∧ ι.base w' = w ∧
      cc ≫ pullback.snd G' z = ι ≫ c ≫ pullback.snd G z ∧
      (cc ≫ pullback.fst G' z).base w' = s' := by
  subst hG
  let J : pullback (j ≫ G) z ⟶ pullback G z :=
    pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _) (by simp [pullback.condition])
  have hJfst : J ≫ pullback.fst G z = pullback.fst _ _ ≫ j := by simp [J]
  have hJsnd : J ≫ pullback.snd G z = pullback.snd _ _ := by simp [J]
  have hT : IsPullback (pullback.fst (j ≫ G) z) J j (pullback.fst G z) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd G z) (v₂₂ := G) (h₃₁ := z) ?_ hJfst.symm
      (IsPullback.of_hasPullback G z)
    rw [hJsnd]
    exact IsPullback.of_hasPullback (j ≫ G) z
  haveI : IsOpenImmersion J :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hT inferInstance
  haveI : QuasiCompact J := MorphismProperty.of_isPullback (P := @QuasiCompact) hT inferInstance
  obtain ⟨y, hy1, hy2⟩ := Scheme.Pullback.exists_preimage_pullback (f := j)
    (g := pullback.fst G z) s' (c.base w) hs'
  let e := hT.isoPullback
  have hy2' : (pullback.snd j (pullback.fst G z)).base y = c.base w := hy2
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ↑(pullback (j ≫ G) z),
      (pullback.fst (j ≫ G) z).base a = s' ∧ J.base a = c.base w := by
    refine ⟨e.inv.base y, ?_, ?_⟩
    · have h := hT.isoPullback_inv_fst
      rw [← hy1, ← h]
      rfl
    · have h := hT.isoPullback_inv_snd
      rw [← hy2', ← h]
      rfl
  obtain ⟨w', hw'1, hw'2⟩ := Scheme.Pullback.exists_preimage_pullback (f := J) (g := c) a w
    ha2
  refine ⟨pullback J c, pullback.snd J c, pullback.fst J c, w', ?_, ?_, ?_, hw'2, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · infer_instance
  · rw [← hJsnd, ← Category.assoc, pullback.condition, Category.assoc]
  · rw [← ha1, ← hw'1]
    rfl

/-- A nonempty quasi-compact open subscheme of a variety is a variety. -/
private theorem isVariety_comp_of_isOpenImmersion {k : Type u} [Field k] {W' W : Scheme.{u}}
    (ι : W' ⟶ W) [IsOpenImmersion ι] [QuasiCompact ι] (g : W ⟶ Spec (.of k))
    [AlgebraicGeometry.IsVariety k g] (w' : W') : AlgebraicGeometry.IsVariety k (ι ≫ g) := by
  haveI : Nonempty W' := ⟨w'⟩
  haveI : IsIntegral W' := isIntegral_of_isOpenImmersion ι
  exact AlgebraicGeometry.IsVariety.mk

/-- Restriction of an étale chart `c` after translating by an automorphism `θ` of `X_σ` over
`A`. -/
private theorem exists_restrict_pullback_translate {Xτ Xσ A V W : Scheme.{u}} (j : Xτ ⟶ Xσ)
    [IsOpenImmersion j] [QuasiCompact j] (θ : Xσ ⟶ Xσ) [IsIso θ] (G : Xσ ⟶ A) (G' : Xτ ⟶ A)
    (hG : j ≫ G = G') (hθ : θ ≫ G = G)
    (z : V ⟶ A) (c : W ⟶ pullback G z) (hc : Etale c) (w : W) (s' : Xτ)
    (hs' : j.base s' = θ.base ((c ≫ pullback.fst G z).base w)) :
    ∃ (W' : Scheme.{u}) (ι : W' ⟶ W) (cc : W' ⟶ pullback G' z) (w' : W'),
      IsOpenImmersion ι ∧ QuasiCompact ι ∧ Etale cc ∧ ι.base w' = w ∧
      cc ≫ pullback.snd G' z = ι ≫ c ≫ pullback.snd G z := by
  haveI := hc
  let T : pullback G z ⟶ pullback G z :=
    pullback.map G z G z θ (𝟙 V) (𝟙 A) (by simpa using hθ.symm) (by simp)
  haveI : IsIso T := by
    refine ⟨pullback.map G z G z (inv θ) (𝟙 V) (𝟙 A) ?_ (by simp), ?_, ?_⟩
    · rw [← cancel_epi θ, ← Category.assoc, hθ]; simp
    · ext <;> simp [T]
    · ext <;> simp [T]
  haveI : Etale (c ≫ T) := inferInstance
  have hfst : (c ≫ T ≫ pullback.fst G z) = c ≫ pullback.fst G z ≫ θ := by
    simp [T]
  have hsnd : T ≫ pullback.snd G z = pullback.snd G z := by simp [T]
  obtain ⟨W', ι, cc, w', h1, h2, h3, h4, h5, h6⟩ :=
    exists_restrict_pullback j G G' hG z (c ≫ T) w s'
      (by
        rw [hs']
        show θ.base ((c ≫ pullback.fst G z).base w) = (c ≫ T ≫ pullback.fst G z).base w
        rw [hfst]; rfl)
  refine ⟨W', ι, cc, w', h1, h2, h3, h4, ?_⟩
  rw [h5, Category.assoc, hsnd]

end Pullbacks

section Cone

/-- The face `σ ∩ m^⊥` of a pointed cone `σ`, as a pointed cone. -/
private def faceCone {N M : Type*} [AddCommGroup N] [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (m : M) :
    _root_.PointedCone ℝ (ℝ ⊗[ℤ] N) where
  carrier := (σ : Set (ℝ ⊗[ℤ] N)) ∩
    {u | pairingBaseChange ℝ p.flip u ((1 : ℝ) ⊗ₜ[ℤ] m) = 0}
  add_mem' := fun {a b} ha hb => ⟨σ.add_mem ha.1 hb.1, by
    have h1 : pairingBaseChange ℝ p.flip a ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := ha.2
    have h2 : pairingBaseChange ℝ p.flip b ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := hb.2
    change pairingBaseChange ℝ p.flip (a + b) ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_add, LinearMap.add_apply, h1, h2, add_zero]⟩
  zero_mem' := ⟨σ.zero_mem, by
    change pairingBaseChange ℝ p.flip 0 ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := fun r a ha => ⟨Submodule.smul_mem σ r ha.1, by
    have h1 : pairingBaseChange ℝ p.flip a ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := ha.2
    change pairingBaseChange ℝ p.flip ((r : ℝ) • a) ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_smul, LinearMap.smul_apply, h1, smul_zero]⟩

variable {N ι : Type*} [AddCommGroup N] [Fintype ι] [DecidableEq ι]

private theorem faceCone_eq_hull (b : Module.Basis ι ℤ N) (s H s' : Finset ι) (hHs : H ⊆ s)
    (hs' : ∀ i, i ∈ s' ↔ i ∈ s ∧ i ∉ H) (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N))
    (hσ : σ = _root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι))) :
    (∑ l ∈ H, b.dualBasis l) ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N)) ∧
    faceCone (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ (∑ l ∈ H, b.dualBasis l) =
      _root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s' : Set ι)) := by
  classical
  subst hσ
  set m : Module.Dual ℤ N := ∑ l ∈ H, b.dualBasis l with hm
  have hmP : m ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (_root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι)) :
        Set (ℝ ⊗[ℤ] N)) := by
    have hset := coe_toricMonoid_hull_basis (𝕜 := ℝ) b (↑s : Set ι)
    have : m ∈ (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (_root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι)) :
        Set (ℝ ⊗[ℤ] N)) : Set (Module.Dual ℤ N)) := by
      rw [hset]
      refine ⟨fun i => if i ∈ H then 1 else 0, fun i _ => by dsimp only; split_ifs <;> simp, ?_⟩
      simp [hm, ite_smul]
    exact this
  refine ⟨hmP, ?_⟩
  have hℓ : ∀ i, pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip
      ((1 : ℝ) ⊗ₜ[ℤ] b i) ((1 : ℝ) ⊗ₜ[ℤ] m) = if i ∈ H then 1 else 0 := by
    intro i
    simp [hm, Module.Basis.dualBasis_apply_self, Finsupp.single_apply, Finset.sum_apply]
  have hnn : ∀ x ∈ _root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι)),
      0 ≤ (pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip).flip ((1 : ℝ) ⊗ₜ[ℤ] m) x :=
    fun x hx => hmP hx
  have key := PointedCone.hull_inter_ker_eq_hull _ _ hnn
  have h2 : {u ∈ (fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set ι) |
      (pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip).flip
        ((1 : ℝ) ⊗ₜ[ℤ] m) u = 0} = (fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s' : Set ι) := by
    ext u
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h0⟩
      have h0' : (if i ∈ H then (1 : ℝ) else 0) = 0 := by
        rw [← hℓ]; exact h0
      have hiH : i ∉ H := by
        intro h; rw [if_pos h] at h0'; exact one_ne_zero h0'
      exact ⟨i, (hs' i).2 ⟨hi, hiH⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨his, hiH⟩ := (hs' i).1 hi
      refine ⟨⟨i, his, rfl⟩, ?_⟩
      show pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip
        ((1 : ℝ) ⊗ₜ[ℤ] b i) ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
      rw [hℓ, if_neg hiH]
  rw [h2] at key
  apply SetLike.coe_injective
  exact key

private theorem tmul_mem_hull_basis_iff' (b : Module.Basis ι ℤ N) (i : ι) (n : N) :
    (1 : ℝ) ⊗ₜ[ℤ] n ∈ (_root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] b i} :
        _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) ↔ ∃ k : ℕ, k • b i = n := by
  classical
  constructor
  · intro hm
    obtain ⟨r, hr, h⟩ := PointedCone.mem_hull_singleton.1 hm
    have hc : ∀ j, r • (b.repr (b i) j : ℝ) = (b.repr n j : ℝ) := by
      intro j
      have := congrArg (fun x => (b.baseChange ℝ).repr x j) h
      simpa [Module.Basis.baseChange_repr_tmul] using this
    have hj : ∀ j, j ≠ i → b.repr n j = 0 := by
      intro j hji
      have := hc j
      simp [Finsupp.single_apply, hji] at this
      exact_mod_cast this.symm
    have hi : (b.repr n i : ℝ) = r := by
      have := hc i
      simpa using this.symm
    have hpos : 0 ≤ b.repr n i := by
      have : (0 : ℝ) ≤ (b.repr n i : ℝ) := hi ▸ hr
      exact_mod_cast this
    refine ⟨(b.repr n i).toNat, b.repr.injective ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [Int.toNat_of_nonneg hpos]
    · simp [Finsupp.single_apply, hji, hj j hji]
  · rintro ⟨k, rfl⟩
    refine PointedCone.mem_hull_singleton.2 ⟨k, by positivity, ?_⟩
    simp [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℝ]

/-- A ray of the cone spanned by `b i`, `i ∈ s'`, on whose generators `φ` does not vanish. -/
private theorem ray_apply_ne_zero [Module.Free ℤ N] [Module.Finite ℤ N] {n : ℕ}
    (b : Module.Basis ι ℤ N)
    (s' : Finset ι) (φ : N →ₗ[ℤ] (Fin n → ℤ)) (hφ : ∀ i ∈ s', φ (b i) ≠ 0)
    (σ' ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N))
    (hσ' : σ' = _root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s' : Set ι)))
    (v : N)
    (hρ : PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ')
    (h : ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v}) : φ v ≠ 0 := by
  classical
  subst hσ'
  have hbij := PointedCone.bijOn_hull_basis_isRayOf (R := ℤ) (𝕜 := ℝ)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) b (↑s' : Set ι)
  obtain ⟨i, hi, hρi⟩ := hbij.surjOn (show ρ ∈ {ρ | PointedCone.IsRayOf
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ
    (_root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s' : Set ι)))} from hρ)
  have hv : (1 : ℝ) ⊗ₜ[ℤ] v ∈ (_root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] b i} :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) := by
    have : (fun i => _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] b i}) i = ρ := hρi
    rw [show _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] b i} = ρ from this, h]
    exact Submodule.subset_span rfl
  obtain ⟨kk, hkk⟩ := (tmul_mem_hull_basis_iff' b i v).1 hv
  intro hφv
  rw [← hkk, map_nsmul] at hφv
  have hk0 : kk = 0 := by
    rcases smul_eq_zero.1 hφv with h0 | h0
    · exact h0
    · exact absurd h0 (hφ i (by simpa using hi))
  subst hk0
  have hv0 : v = 0 := by rw [← hkk]; simp
  subst hv0
  have hρ0 : ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (0 : N)} := h
  have hb : (1 : ℝ) ⊗ₜ[ℤ] b i ∈ ρ := by
    have : (fun i => _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] b i}) i = ρ := hρi
    rw [← this]
    exact Submodule.subset_span rfl
  rw [hρ0] at hb
  obtain ⟨r, -, hr⟩ := PointedCone.mem_hull_singleton.1 hb
  simp at hr
  have : (b.baseChange ℝ) i = 0 := by
    rw [Module.Basis.baseChange_apply]; exact hr.symm
  exact (b.baseChange ℝ).ne_zero i this

private theorem exists_reindex_hull {n : ℕ} (b : Module.Basis (Fin n) ℤ N)
    (s' : Finset (Fin n)) :
    ∃ b' : Module.Basis (Fin n) ℤ N, s'.card ≤ n ∧
      _root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s' : Set (Fin n))) =
      _root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b' i) ''
        {i : Fin n | (i : ℕ) < s'.card}) := by
  classical
  have hr : s'.card ≤ n := by simpa using Finset.card_le_univ s'
  have hcard : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < s'.card)).card = s'.card := by
    rw [Fin.card_filter_val_lt]; omega
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq
    (Finset.univ.filter (fun i : Fin n => (i : ℕ) < s'.card)) s' hcard
  refine ⟨b.reindex σ.symm, hr, ?_⟩
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_setOf_eq, Module.Basis.reindex_apply, Equiv.symm_symm]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i ∈ Finset.map σ.toEmbedding
        (Finset.univ.filter (fun i : Fin n => (i : ℕ) < s'.card)) := by
      rw [hσ]; exact hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 this
    exact ⟨j, by simpa using hj, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨σ i, ?_, rfl⟩
    rw [← hσ]
    exact Finset.mem_map.2 ⟨i, by simpa using hi, rfl⟩

end Cone

section Divisor

open TopologicalSpace

/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private theorem supp_preimageDivisor_eq {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B)
    (hcod : ∀ T : IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  have hcover : ∀ y ∈ Z', ∃ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧
      y ∈ T := by
    intro y hy
    have hy' : y ∈ ⋃₀ S := hSeq ▸ hy
    obtain ⟨t₀, ht₀, hyt₀⟩ := hy'
    have hfin : {t | t ∈ S ∧ y ∈ t}.Finite := hSfin.subset fun t ht => ht.1
    obtain ⟨t, ht⟩ := hfin.exists_maximal ⟨t₀, ht₀, hyt₀⟩
    refine ⟨t, ⟨⟨hSirr t ht.1.1, hSeq ▸ Set.subset_sUnion_of_mem ht.1.1⟩, ?_⟩, ht.1.2⟩
    rintro T' ⟨hT'i, hT'Z⟩ htT'
    obtain ⟨t', ht'S, hT't'⟩ := hsub T' hT'i hT'Z
    have := ht.2 (y := t') ⟨ht'S, hT't' (htT' ht.1.2)⟩ (htT'.trans hT't')
    exact hT't'.trans this
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  have hcoeff : ∀ E : AlgebraicGeometry.PrimeDivisor X,
      (preimageDivisor f Z).coeff E ≠ 0 ↔ Pr E := by
    intro E
    rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hfin.mem_toFinset]
  ext y
  rw [SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨E, hE, hyE⟩
    exact ((hcoeff E).mp hE).1.2 hyE
  · intro hy
    obtain ⟨T, hT, hyT⟩ := hcover y hy
    have hTc : IsClosed T := by
      have : closure T ⊆ T := hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure
      exact closure_subset_iff_isClosed.mp this
    let C : IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
    have hC : Order.coheight C = 1 := hcod C hT
    set e := irreducibleSetEquivPoints (α := X) with he
    have hCe : e.symm (e C) = C := e.symm_apply_apply C
    have hCη : (T : Set X) = closure {e C} := by
      have : ((e.symm (e C) : IrreducibleCloseds X) : Set X) = T := by rw [hCe]; rfl
      rw [← this]; rfl
    have hco : Order.coheight (e C) = 1 := by rw [Order.coheight_orderIso]; exact hC
    refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_, ?_⟩
    · rw [hcoeff]
      show Maximal _ (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
      exact hT
    · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
      exact hyT

/-- The support of the divisorial part of the preimage of the boundary of an snc pair is the
preimage of the boundary. -/
private theorem supp_preimageDivisor_eq_preimage {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB) {f : X ⟶ B} [IsDominant f]
    (hX : AlgebraicGeometry.IsVariety k (f ≫ sB)) :
    ((preimageDivisor f DB.supp).supp : Set X) = f.base ⁻¹' (DB.supp : Set B) := by
  classical
  haveI := hX
  haveI hloc : IsLocallyNoetherian X := by
    haveI := hX.toLocallyOfFiniteType
    exact LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  haveI : LocallyOfFiniteType (f ≫ sB) := hX.toLocallyOfFiniteType
  haveI : QuasiCompact (f ≫ sB) := hX.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : NoetherianSpace X := inferInstance
  haveI : IsIntegral X := hX.toIsIntegral
  refine supp_preimageDivisor_eq f DB.supp ?_
  intro T hT
  obtain ⟨E, hE⟩ := hB.exists_primeDivisor_support_eq_of_maximal f hT
  set e := irreducibleSetEquivPoints (α := X) with he
  have hTE : T = e.symm E.genericPoint := by
    apply TopologicalSpace.IrreducibleCloseds.ext
    rw [← hE, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    rfl
  rw [hTE, Order.coheight_orderIso]
  exact E.coheight_genericPoint

end Divisor

section Orth

/-- The identification of the orthant toric variety with affine space `𝔸^n`. -/
private noncomputable def orthMap (k : Type u) [Field k] (n : ℕ) :
    affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) =>
          (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            rw [AddMonoidAlgebra.coeff_single]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j.down⟩)

private theorem preimage_orthMap {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
    (t : Y ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    (t ≫ orthMap k n).base ⁻¹'
        ((𝔸(ULift.{u} (Fin n); Spec (.of k))).zeroLocus
          {∏ j, AffineSpace.coord (Spec (.of k)) j} : Set 𝔸(ULift.{u} (Fin n); Spec (.of k))) =
      t.base ⁻¹' PrimeSpectrum.zeroLocus
          {∏ j : Fin n, (⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j⟩ :
            supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
              {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
                (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
                (1 ⊗ₜ LinearMap.proj j)}))} := by
  refine (preimage_comp_homOfVector t _ _).trans ?_
  congr 3
  exact (Fintype.prod_equiv Equiv.ulift _ _ (fun j => rfl))

/-- The toric morphism of a face composed with the toric morphism of `φ` is the toric morphism
of `φ` on the face. -/
private theorem toricMorphism_id_comp {k : Type*} [CommRing k] {N : Type} [AddCommGroup N]
    {n : ℕ} (φ : N →ₗ[ℤ] (Fin n → ℤ)) {τ σ : Set (ℝ ⊗[ℤ] N)}
    {σ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))}
    (h1 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ)
    (h2 : Set.MapsTo (φ.baseChange ℝ) σ σ') (h3 : Set.MapsTo (φ.baseChange ℝ) τ σ') :
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)) LinearMap.id LinearMap.id
      (fun _ _ => rfl) h1 ≫
      toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
        φ φ.dualMap (fun _ _ => rfl) h2 =
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
      φ φ.dualMap (fun _ _ => rfl) h3 := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

end Orth

section SchemeLevel

private theorem theta_comp_eq {k : Type*} [CommRing k] {M M' : Type*} [AddCommMonoid M]
    [AddCommMonoid M'] {Pσ : AddSubmonoid M} {Pτ : AddSubmonoid M'}
    (ρ : supportedSubalgebra k Pτ →ₐ[k] supportedSubalgebra k Pσ) (ψ : M' →+ M)
    (hρ : ∀ x, (ρ x).1 = AddMonoidAlgebra.mapDomain ψ x.1)
    (Θ : supportedSubalgebra k Pσ →ₐ[k] supportedSubalgebra k Pσ)
    (hfix : ∀ (y : supportedSubalgebra k Pσ) (m' : M'),
      y.1 = (AddMonoidAlgebra.single (ψ m') (1 : k) : AddMonoidAlgebra k M) → Θ y = y)
    (x : supportedSubalgebra k Pτ) : Θ (ρ x) = ρ x := by
  classical
  have hx : x.1 ∈ AddMonoidAlgebra.supported k k (Pτ : Set M') := x.2
  rw [AddMonoidAlgebra.supported_eq_span_single] at hx
  have key : ∃ w : supportedSubalgebra k Pτ, w.1 = x.1 ∧ Θ (ρ w) = ρ w := by
    refine Submodule.span_induction
      (p := fun z _ => ∃ w : supportedSubalgebra k Pτ, w.1 = z ∧ Θ (ρ w) = ρ w) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, hm, rfl⟩
      have hmem : (AddMonoidAlgebra.single m (1 : k) : AddMonoidAlgebra k M') ∈
          supportedSubalgebra k Pτ := by
        show _ ∈ AddMonoidAlgebra.supported k k (Pτ : Set M')
        rw [AddMonoidAlgebra.mem_supported]
        intro z hz
        rw [Finset.mem_coe, AddMonoidAlgebra.coeff_single] at hz
        have := Finsupp.support_single_subset hz
        rw [Finset.mem_singleton] at this
        subst this
        exact hm
      refine ⟨⟨_, hmem⟩, rfl, hfix _ m ?_⟩
      rw [hρ]
      show AddMonoidAlgebra.mapDomain ψ (AddMonoidAlgebra.single m (1 : k)) = _
      simp
    · exact ⟨0, rfl, by simp⟩
    · rintro _ _ _ _ ⟨w₁, h₁, e₁⟩ ⟨w₂, h₂, e₂⟩
      exact ⟨w₁ + w₂, by simp [h₁, h₂], by rw [map_add, map_add, e₁, e₂]⟩
    · rintro c _ _ ⟨w, h, e⟩
      exact ⟨c • w, by simp [h], by rw [map_smul, map_smul, e]⟩
  obtain ⟨w, hw, e⟩ := key
  have : w = x := Subtype.ext hw
  rw [this] at e
  exact e

private theorem spec_equiv_comp_toricMorphism {k : Type*} [CommRing k] {N : Type}
    [AddCommGroup N]
    {n : ℕ} (φ : N →ₗ[ℤ] (Fin n → ℤ)) {σ : Set (ℝ ⊗[ℤ] N)} {τ : Set (ℝ ⊗[ℤ] (Fin n → ℤ))}
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ τ)
    (Θ : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ) ≃ₐ[k]
      supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ))
    (hfix : ∀ (y : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ))
      (m' : Module.Dual ℤ (Fin n → ℤ)),
      y.1 = (AddMonoidAlgebra.single (φ.dualMap m') (1 : k) :
        AddMonoidAlgebra k (Module.Dual ℤ N)) → Θ y = y) :
    Spec.map (CommRingCat.ofHom Θ.toRingEquiv.toRingHom) ≫
      toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
        φ φ.dualMap (fun _ _ => rfl) hmaps =
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
        φ φ.dualMap (fun _ _ => rfl) hmaps := by
  classical
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  exact theta_comp_eq _ φ.dualMap.toAddMonoidHom (fun x => rfl) Θ.toAlgHom hfix x

end SchemeLevel

private theorem single_mem_supportedSubalgebra' {k M : Type*} [CommRing k] [AddCommMonoid M]
    (P : AddSubmonoid M) {q : M} (hq : q ∈ P) (c : k) :
    (AddMonoidAlgebra.single q c : AddMonoidAlgebra k M) ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

/-- **Removing horizontal divisors.** Let `(B, D_B)` be an snc pair over `k`, `X` a smooth
variety over `k` and `f : X ⟶ B` a dominant morphism which is toroidal with respect to
`(D_X, D_B)`. Then every closed point `x` of `X` has a toroidal chart of `f` with respect to
`(f⁻¹(D_B)_red, D_B)` whose cone `σ'` is smooth and such that `φ v ≠ 0` for every ray `ρ` of `σ'`
and every `v` generating `ρ`, in particular for the primitive generator `v_ρ`. -/
@[mmp "prop_tsr_remove_horizontal"]
public theorem IsToroidal.exists_toroidalChart_preimageDivisor_isSmooth {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB)
    {f : X ⟶ B} [IsDominant f] (hX : AlgebraicGeometry.IsVariety k (f ≫ sB)) [Smooth (f ≫ sB)]
    {DX : Divisor X} (hf : IsToroidal sB DB f DX) {x : X} (hx : x ∈ closedPoints X) :
    ∃ c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x,
      letI := c.addCommGroup
      PointedCone.IsSmooth c.σ ∧
        ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
          PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
          ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
          c.φ v ≠ 0 := by
  classical
  obtain ⟨c, hcs⟩ := hf.exists_toroidalChart_isSmooth hx
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  obtain ⟨n', b, r, hr, hσ⟩ := hcs
  set s : Finset (Fin n') := Finset.univ.filter (fun i => (i : ℕ) < r) with hs_def
  have hσs : c.σ = _root_.PointedCone.hull ℝ
      ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set (Fin n'))) := by
    rw [hσ]
    congr 2
    ext i
    simp [hs_def]
  set H : Finset (Fin n') := s.filter (fun i => c.φ (b i) = 0) with hH_def
  set s' : Finset (Fin n') := s.filter (fun i => c.φ (b i) ≠ 0) with hs'_def
  have hHs : H ⊆ s := Finset.filter_subset _ _
  have hs'mem : ∀ i, i ∈ s' ↔ i ∈ s ∧ i ∉ H := by
    intro i
    simp only [hs'_def, hH_def, Finset.mem_filter]
    tauto
  obtain ⟨hmP, hface⟩ := faceCone_eq_hull b s H s' hHs hs'mem c.σ hσs
  set m : Module.Dual ℤ c.N := ∑ l ∈ H, b.dualBasis l with hm_def
  let τ := faceCone (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.σ m
  have hτset : (τ : Set (ℝ ⊗[ℤ] c.N)) = (c.σ : Set (ℝ ⊗[ℤ] c.N)) ∩
      {u | pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] m) = 0} := rfl
  have hτσ : τ ≤ c.σ := fun u hu => hu.1
  have hexp : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) τ c.σ :=
    ⟨(1 : ℝ) ⊗ₜ[ℤ] m, hmP, hτset⟩
  have hrp := PointedCone.IsExposedFaceOf.isRationalPolyhedral_and_salient hexp
    c.isRationalPolyhedral c.salient
  have hmaps : Set.MapsTo (c.φ.baseChange ℝ) (τ : Set (ℝ ⊗[ℤ] c.N))
      {u | ∀ j : Fin c.n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} :=
    c.mapsTo.mono_left (SetLike.coe_subset_coe.mpr hτσ)
  have hτhull : τ = _root_.PointedCone.hull ℝ
      ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s' : Set (Fin n'))) := hface
  have hray : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ τ →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} → c.φ v ≠ 0 := fun ρ v hρ h =>
    ray_apply_ne_zero b s' c.φ (fun i hi => (Finset.mem_filter.1 hi).2) τ ρ hτhull v hρ h
  have hsmooth : PointedCone.IsSmooth τ := by
    obtain ⟨b', hr', he⟩ := exists_reindex_hull b s'
    exact ⟨n', b', s'.card, hr', hτhull.trans he⟩
  have hopen := PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
    (k := k) (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral hmP
  let j := toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := LinearMap.id) LinearMap.id LinearMap.id (fun _ _ => rfl)
    (σ := (τ : Set (ℝ ⊗[ℤ] c.N))) (σ' := (c.σ : Set (ℝ ⊗[ℤ] c.N)))
    (fun u hu => by rw [LinearMap.baseChange_id]; exact hτσ hu)
  haveI : IsOpenImmersion j := hopen.1
  haveI : QuasiCompact j := inferInstance
  let Gσ := toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)))
    c.φ c.φ.dualMap (fun _ _ => rfl) c.mapsTo
  let Gτ := toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)))
    c.φ c.φ.dualMap (fun _ _ => rfl) hmaps
  have hjG : j ≫ Gσ = Gτ := toricMorphism_id_comp (k := k) c.φ _ c.mapsTo hmaps
  haveI := c.etale_c
  let P00 : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) := (c.c ≫ pullback.fst _ _).base c.w
  let P0 : PrimeSpectrum (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)))) := P00
  let a : Fin n' → k := fun l =>
    if l ∈ H ∧ ∃ y : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))),
      y.1 = (AddMonoidAlgebra.single (b.dualBasis l) (1 : k) :
        AddMonoidAlgebra k (Module.Dual ℤ c.N)) ∧ y ∈ P0.asIdeal then 1 else 0
  have ha : ∀ i ∉ H, a i = 0 := by
    intro i hi
    simp [a, hi]
  obtain ⟨Θ, hΘ1, hΘ2⟩ := toric_translation b s H hHs a ha c.σ hσs
  have hfix : ∀ (y : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))))
      (m' : Module.Dual ℤ (Fin c.n → ℤ)),
      y.1 = (AddMonoidAlgebra.single (c.φ.dualMap m') (1 : k) :
        AddMonoidAlgebra k (Module.Dual ℤ c.N)) → Θ y = y := by
    intro y m' hy
    refine hΘ1 y _ hy (fun i hi => ?_)
    have : c.φ (b i) = 0 := (Finset.mem_filter.1 hi).2
    simp [LinearMap.dualMap_apply, this]
  let θ : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)) :=
    Spec.map (CommRingCat.ofHom Θ.toRingEquiv.toRingHom)
  haveI : IsIso θ := by
    have : IsIso (CommRingCat.ofHom Θ.toRingEquiv.toRingHom) :=
      (RingEquiv.toCommRingCatIso Θ.toRingEquiv).isIso_hom
    exact inferInstance
  have hθG : θ ≫ Gσ = Gσ := spec_equiv_comp_toricMorphism c.φ c.mapsTo Θ hfix
  have hzP : ∀ l ∈ s, b.dualBasis l ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    intro l hl
    have hset := coe_toricMonoid_hull_basis (𝕜 := ℝ) b (↑s : Set (Fin n'))
    rw [hσs]
    have : b.dualBasis l ∈ (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (_root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] b i) '' (s : Set (Fin n'))) :
          Set (ℝ ⊗[ℤ] c.N)) : Set (Module.Dual ℤ c.N)) := by
      rw [hset]
      exact ⟨fun i => if i = l then 1 else 0, fun i _ => by dsimp only; split_ifs <;> simp,
        by simp [ite_smul]⟩
    exact this
  let zfun : Fin n' → supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
    fun l => if h : l ∈ s then ⟨AddMonoidAlgebra.single (b.dualBasis l) 1,
      single_mem_supportedSubalgebra' _ (hzP l h) 1⟩ else 0
  have hzval : ∀ l ∈ s, (zfun l).1 = (AddMonoidAlgebra.single (b.dualBasis l) (1 : k) :
      AddMonoidAlgebra k (Module.Dual ℤ c.N)) := by
    intro l hl
    simp [zfun, hl]
  let Ym : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
    ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ c.N) m, by
      simpa [AddMonoidAlgebra.of'_apply] using single_mem_supportedSubalgebra' _ hmP (1 : k)⟩
  have hYm : Ym = ∏ l ∈ H, zfun l := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_finset_prod]
    rw [Finset.prod_congr rfl (fun l hl => hzval l (hHs hl)), AddMonoidAlgebra.prod_single]
    simp [Ym, AddMonoidAlgebra.of'_apply, hm_def]
  have hΘY : Θ Ym = ∏ l ∈ H, (zfun l + algebraMap k _ (a l)) := by
    rw [hYm, map_prod]
    exact Finset.prod_congr rfl fun l hl => hΘ2 (zfun l) l (hzval l (hHs hl))
  have hnot : Θ Ym ∉ P0.asIdeal := by
    rw [hΘY]
    intro hmem
    haveI := P0.isPrime
    obtain ⟨l, hl, hl'⟩ := (Ideal.IsPrime.prod_mem_iff).1 hmem
    by_cases hc : ∃ y : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))),
        y.1 = (AddMonoidAlgebra.single (b.dualBasis l) (1 : k) :
          AddMonoidAlgebra k (Module.Dual ℤ c.N)) ∧ y ∈ P0.asIdeal
    · have ha1 : a l = 1 := if_pos ⟨hl, hc⟩
      obtain ⟨y, hy1, hy2⟩ := hc
      have : y = zfun l := Subtype.ext (by rw [hy1, hzval l (hHs hl)])
      rw [this] at hy2
      rw [ha1, map_one] at hl'
      have h1 : (1 : supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)))) ∈
          P0.asIdeal := by
        have := P0.asIdeal.sub_mem hl' hy2
        simpa using this
      exact P0.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · have ha0 : a l = 0 := if_neg (fun h => hc h.2)
      rw [ha0, map_zero, add_zero] at hl'
      exact hc ⟨zfun l, hzval l (hHs hl), hl'⟩
  have hmemJ : θ.base P00 ∈ Set.range j.base := by
    have hrange : Set.range j.base = ((PrimeSpectrum.basicOpen Ym : TopologicalSpace.Opens _) :
        Set (PrimeSpectrum (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)))))) :=
      hopen.2
    rw [hrange]
    refine (PrimeSpectrum.mem_basicOpen _ _).2 ?_
    show Ym ∉ Ideal.comap Θ.toRingEquiv.toRingHom P0.asIdeal
    rw [Ideal.mem_comap]
    exact hnot
  obtain ⟨s'pt, hs'pt⟩ := hmemJ
  obtain ⟨W', ι, cc, w', hι, hqc, hcc, hιw, hsnd⟩ := exists_restrict_pullback_translate j θ
    (Gσ ≫ orthMap k c.n) (Gτ ≫ orthMap k c.n) (by rw [← Category.assoc, hjG])
    (by rw [← Category.assoc, hθG]) _ c.c c.etale_c c.w s'pt hs'pt
  haveI := hι
  haveI := hqc
  haveI := hcc
  have e1 : Etale (ι ≫ c.p) := by
    haveI := c.etale_p
    infer_instance
  have e2 : ((ι ≫ c.p) ≫ pullback.fst f c.q).base w' = x := by
    rw [Category.assoc]
    show (c.p ≫ pullback.fst f c.q).base (ι.base w') = x
    rw [hιw]
    exact c.fst_apply
  have e3 : ((ι ≫ c.p) ≫ pullback.snd f c.q).base w' = c.b' := by
    rw [Category.assoc]
    show (c.p ≫ pullback.snd f c.q).base (ι.base w') = c.b'
    rw [hιw]
    exact c.snd_apply
  have e4 : AlgebraicGeometry.IsVariety k ((ι ≫ c.p) ≫ pullback.snd f c.q ≫ c.q ≫ sB) := by
    haveI := c.isVariety
    rw [Category.assoc]
    exact isVariety_comp_of_isOpenImmersion ι _ w'
  have e5 : cc ≫ pullback.snd _ _ = (ι ≫ c.p) ≫ pullback.snd f c.q := by
    calc cc ≫ pullback.snd _ _ = ι ≫ c.c ≫ pullback.snd _ _ := hsnd
      _ = ι ≫ c.p ≫ pullback.snd f c.q := congrArg (fun g => ι ≫ g) c.c_snd
      _ = (ι ≫ c.p) ≫ pullback.snd f c.q := (Category.assoc _ _ _).symm
  have e6 : ((ι ≫ c.p) ≫ pullback.fst f c.q).base ⁻¹'
      ((preimageDivisor f DB.supp).supp : Set X) =
      (cc ≫ pullback.fst _ _).base ⁻¹'
        ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          τ).support : Set _) := by
    rw [supp_preimageDivisor_eq_preimage hB hX]
    have hz : c.q.base ⁻¹' (DB.supp : Set B) =
        c.V.zeroLocus {∏ j : ULift.{u} (Fin c.n), c.z j.down} := by
      rw [c.isSNCChart.preimage_supp]
      congr 2
      exact (Fintype.prod_equiv Equiv.ulift _ _ (fun j => rfl)).symm
    rw [preimage_eq_aux f c.q (ι ≫ c.p) _ _ (Gτ ≫ orthMap k c.n) cc e5 (DB.supp : Set B) hz]
    congr 1
    rw [preimage_orthMap]
    exact preimage_toricMorphism_orth_eq_toricBoundary_support hrp.1 hrp.2 c.φ hmaps hray
  refine ⟨⟨c.V, c.q, c.b', c.n, c.z, c.i, c.isSNCChart, c.N, τ, hrp.1, hrp.2, c.φ, hmaps,
    c.surjective, W', ι ≫ c.p, e1, w', e2, e3, e4, cc, hcc, e5, e6⟩, ?_⟩
  exact ⟨hsmooth, hray⟩

end MMP
