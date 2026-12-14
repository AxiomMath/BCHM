module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_lg_equivariant_embedding_scalar`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_lg_equivariant_embedding_scalar` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_lg_equivariant_embedding_scalar

open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra


attribute [local instance] MvPolynomial.gradedAlgebra


open MvPolynomial in
/-- The ring endomorphism `xⱼ ↦ c xⱼ` of `R[xᵢ : i ∈ ι]`. -/
noncomputable def scaleHom {R : Type*} [CommRing R] {ι : Type*} (c : Rˣ) :
    MvPolynomial ι R →+* MvPolynomial ι R :=
  (MvPolynomial.aeval fun j => (C (c : R) * X j : MvPolynomial ι R)).toRingHom

open MvPolynomial in
lemma scaleHom_monomial {R : Type*} [CommRing R] {ι : Type*} (c : Rˣ) (m : ι →₀ ℕ)
    (a : R) :
    scaleHom c (monomial m a) = C ((c : R) ^ (m.sum fun _ k => k)) * monomial m a := by
  simp only [scaleHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial, algebraMap_eq]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← C_pow, ← map_prod, monomial_eq]
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  simp [Finsupp.prod, mul_assoc, mul_left_comm, mul_comm]

open MvPolynomial in
lemma scaleHom_of_mem {R : Type*} [CommRing R] {ι : Type*} (c : Rˣ) {d : ℕ}
    {y : MvPolynomial ι R} (hy : y ∈ homogeneousSubmodule ι R d) :
    scaleHom c y = C ((c : R) ^ d) * y := by
  rw [mem_homogeneousSubmodule] at hy
  conv_lhs => rw [y.as_sum]
  conv_rhs => rw [y.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [scaleHom_monomial]
  have := hy (mem_support_iff.mp hm)
  have h2 : (m.sum fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [h2]

open MvPolynomial in
lemma psi_apply_of_mem {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (A : Matrix ι ι R) (c : Rˣ)
    (φ ψ : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule ι R)
    (hφC : ∀ a : R, φ (MvPolynomial.C a) = MvPolynomial.C a)
    (hφX : ∀ j, φ (MvPolynomial.X j) = ∑ l, MvPolynomial.C (A j l) * MvPolynomial.X l)
    (hψC : ∀ a : R, ψ (MvPolynomial.C a) = MvPolynomial.C a)
    (hψX : ∀ j, ψ (MvPolynomial.X j) = ∑ l, MvPolynomial.C ((c : R) * A j l) * MvPolynomial.X l)
    {d : ℕ} {x : MvPolynomial ι R} (hx : x ∈ homogeneousSubmodule ι R d) :
    ψ x = C ((c : R) ^ d) * φ x := by
  have h : (ψ : MvPolynomial ι R →+* MvPolynomial ι R) =
      (scaleHom c).comp (φ : MvPolynomial ι R →+* MvPolynomial ι R) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp [hφC, hψC, scaleHom]
    · simp only [RingHom.coe_comp, Function.comp_apply]
      simp only [GradedRingHom.coe_toRingHom, hφX, hψX, scaleHom, map_sum, map_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X, algebraMap_eq, C_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
  have := congrArg (fun f => f x) h
  simp only [RingHom.coe_comp, Function.comp_apply] at this
  show (ψ : MvPolynomial ι R →+* MvPolynomial ι R) x = _
  rw [this]
  exact scaleHom_of_mem c (φ.map_mem hx)

open MvPolynomial in
lemma awayι_comp_map_eq_of_units {R : Type*} [CommRing R] {ι : Type*} (c : Rˣ)
    (φ ψ : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule ι R)
    (hφ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R) ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)))
    (hψ : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R) ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)))
    (hs : ∀ {d : ℕ} {x : MvPolynomial ι R}, x ∈ homogeneousSubmodule ι R d →
      ψ x = C ((c : R) ^ d) * φ x)
    {i : ℕ} (hi : 0 < i) (t : MvPolynomial ι R) (ht : t ∈ homogeneousSubmodule ι R i) :
    Proj.awayι (homogeneousSubmodule ι R) (φ t) (φ.2 ht) hi ≫ Proj.map φ hφ =
      Proj.awayι (homogeneousSubmodule ι R) (φ t) (φ.2 ht) hi ≫ Proj.map ψ hψ := by
  have hψt : ψ t = φ t * C ((c : R) ^ i) := by rw [hs ht, mul_comm]
  have hφt : φ t = ψ t * C (((c⁻¹ : Rˣ) : R) ^ i) := by
    rw [hψt, mul_assoc, ← C_mul, ← mul_pow]; simp
  have hg2 : C (((c⁻¹ : Rˣ) : R) ^ i) ∈ homogeneousSubmodule ι R 0 :=
    (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ _)
  have h2 : Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap
      (homogeneousSubmodule ι R) hg2 hφt)) ≫
      Proj.awayι (homogeneousSubmodule ι R) (ψ t) (ψ.2 ht) hi =
      Proj.awayι (homogeneousSubmodule ι R) (φ t) (φ.2 ht) hi :=
    Proj.SpecMap_awayMap_awayι (homogeneousSubmodule ι R) (ψ.2 ht) hi hg2 hφt
  have hring : (HomogeneousLocalization.awayMap (homogeneousSubmodule ι R) hg2 hφt).comp
      (HomogeneousLocalization.Away.map ψ t) = HomogeneousLocalization.Away.map φ t := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ ht z
    rw [RingHom.comp_apply, HomogeneousLocalization.Away.map_mk,
      HomogeneousLocalization.Away.map_mk]
    apply HomogeneousLocalization.val_injective
    have hψa : ψ a = C ((c : R) ^ (n • i)) * φ a := hs ha
    rw [HomogeneousLocalization.val_awayMap, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk]
    simp only [Localization.mk_eq_mk', Localization.awayLift]
    rw [IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    have e1 : IsLocalization.mk' (Localization (Submonoid.powers (φ t))) (φ a)
        (⟨φ t ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (φ t)) *
        algebraMap (MvPolynomial ι R) (Localization (Submonoid.powers (φ t))) (φ t ^ n) =
        algebraMap (MvPolynomial ι R) (Localization (Submonoid.powers (φ t))) (φ a) :=
      IsLocalization.mk'_spec (Localization (Submonoid.powers (φ t))) (φ a)
        (⟨φ t ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (φ t))
    have e2 : ψ t ^ n = φ t ^ n * C ((c : R) ^ (n • i)) := by
      rw [hψt, mul_pow, ← C_pow, ← pow_mul, smul_eq_mul, mul_comm n i]
    simp only [e2, hψa, map_mul]
    rw [← e1]
    ring
  rw [Proj.awayι_comp_map φ hφ hi t ht]
  conv_rhs => rw [← h2, Category.assoc, Proj.awayι_comp_map ψ hψ hi t ht, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]

end Helpers_lem_tzn1_lg_equivariant_embedding_scalar
