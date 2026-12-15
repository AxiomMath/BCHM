module
public import MMP.Formalized.lem_tzn2_stacks_smooth_normal
public import MMP.RingTheory.MvPolynomial.KummerQuotient
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic

/-!
# The Kummer cover of a smooth chart is a normal domain

Let `V₁` be an affine variety over a field `k`, `v₁ ∈ V₁` a point and `ζ_1, …, ζ_r ∈ 𝒪(V₁)`
functions vanishing at `v₁` such that `ζ = (ζ_1, …, ζ_r) : V₁ ⟶ 𝔸^r` is smooth, and let
`a_1, …, a_r ≥ 1` be integers. Then the ring `𝒪(V₁)[S_1, …, S_r] / (S_l^{a_l} - ζ_l)_l` is a
domain which is integrally closed in its fraction field. This is the ring of the Kummer cover of
`V₁`, the fibre product of `ζ` with the map `𝔸^r ⟶ 𝔸^r` given by `T_l ↦ S_l^{a_l}`.

The Kummer cover is smooth over `k`, as the base change of `ζ` along `𝔸^r ⟶ 𝔸^r` followed by
`𝔸^r ⟶ Spec k`, hence normal; it is finite and flat over the connected `V₁` with a single point
over `v₁`, hence connected, so it is integral.

## Main results

* `isDomain_and_isIntegrallyClosed_mvPolynomial_quotient_X_pow_sub_C`: the Kummer cover of a smooth
  chart is a normal domain.

## Implementation notes

* In [AK00] the result is stated over `ℂ`; it holds over any field `k`.
* Affine `r`-space is `𝔸(ULift (Fin r); Spec k)` and `ζ` is
  `AlgebraicGeometry.AffineSpace.homOfVector` of the `ζ_l`, with the index type lifted to the
  universe of the schemes. That every `ζ_l` vanishes at `v₁` is `v₁ ∈ V₁.zeroLocus (range ζ)`.
* The ring is the quotient of `MvPolynomial (Fin r) Γ(V₁, ⊤)` by the ideal spanned by the
  `X l ^ a l - C (ζ l)`; "integrally closed in its fraction field" is `IsIntegrallyClosed`.
* The domain property is proved on rings instead of by connectedness: the ring is free over `𝒪(V₁)`
  on the monomials `S^m` with `m < a` (via `kummerReduce`), hence integral over `𝒪(V₁)`. Every
  minimal prime then lies over `0` and goes up to a prime lying over the prime ideal of `v₁`, of
  which there is exactly one, so the normal ring has a single minimal prime
  (`isDomain_quotient_kummerIdeal`).

## References

* [D. Abramovich and K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace MMP

section KummerTensor

open TensorProduct

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] {r : ℕ} (ζ : Fin r → A)
  (a : Fin r → ℕ) [Algebra (MvPolynomial (ULift.{u} (Fin r)) k) A]
  [Algebra (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k)]

/-- The Kummer ring of `A` maps to the base change of `A` along `T_l ↦ S_l^{a_l}`. -/
public theorem exists_ringHom_kummerQuotient_tensorProduct
    (hζ : ∀ l, algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) A (X (ULift.up l)) = ζ l)
    (hX : ∀ l, algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k)
      (X (ULift.up l)) = X l ^ a l) :
    ∃ Φ : MvPolynomial (Fin r) A ⧸ kummerIdeal ζ a →+*
        (MvPolynomial (Fin r) k ⊗[MvPolynomial (ULift.{u} (Fin r)) k] A),
      (∀ l, Φ (Ideal.Quotient.mk _ (X l)) = X l ⊗ₜ[MvPolynomial (ULift.{u} (Fin r)) k] 1) ∧
        ∀ y : A, Φ (algebraMap A _ y) = 1 ⊗ₜ[MvPolynomial (ULift.{u} (Fin r)) k] y := by
  let Φ₀ : MvPolynomial (Fin r) A →+*
      (MvPolynomial (Fin r) k ⊗[MvPolynomial (ULift.{u} (Fin r)) k] A) :=
    MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.includeRight :
        A →ₐ[MvPolynomial (ULift.{u} (Fin r)) k]
          (MvPolynomial (Fin r) k ⊗[MvPolynomial (ULift.{u} (Fin r)) k] A)).toRingHom
      fun l => (X l) ⊗ₜ[MvPolynomial (ULift.{u} (Fin r)) k] (1 : A)
  have hΦ : kummerIdeal ζ a ≤ RingHom.ker Φ₀ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [map_sub, map_pow, Φ₀, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    rw [sub_eq_zero, Algebra.TensorProduct.tmul_pow, one_pow, ← hX,
      Algebra.TensorProduct.tmul_one_eq_one_tmul, hζ]
    rfl
  refine ⟨Ideal.Quotient.lift _ Φ₀ fun x hx => hΦ hx, fun l => ?_, fun y => ?_⟩
  · show Φ₀ (X l) = _
    simp [Φ₀]
  · show Φ₀ (C y) = _
    simp [Φ₀]

/-- The base change of `A` along `T_l ↦ S_l^{a_l}` maps to the Kummer ring of `A`. -/
public theorem exists_ringHom_tensorProduct_kummerQuotient
    (hζ : ∀ l, algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) A (X (ULift.up l)) = ζ l)
    (hC : ∀ c : k, algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k)
      (C c) = C c)
    (hX : ∀ l, algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k)
      (X (ULift.up l)) = X l ^ a l) :
    ∃ Ψ : (MvPolynomial (Fin r) k ⊗[MvPolynomial (ULift.{u} (Fin r)) k] A) →+*
        MvPolynomial (Fin r) A ⧸ kummerIdeal ζ a,
      (∀ l, Ψ (X l ⊗ₜ[MvPolynomial (ULift.{u} (Fin r)) k] 1) = Ideal.Quotient.mk _ (X l)) ∧
      (∀ c : k, Ψ (C c ⊗ₜ[MvPolynomial (ULift.{u} (Fin r)) k] 1) =
        algebraMap A _ (algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) A (C c))) ∧
        ∀ y : A, Ψ (1 ⊗ₜ[MvPolynomial (ULift.{u} (Fin r)) k] y) = algebraMap A _ y := by
  set R := MvPolynomial (Fin r) A ⧸ kummerIdeal ζ a with hR
  have hsc : IsScalarTower (MvPolynomial (ULift.{u} (Fin r)) k) A R := inferInstance
  let mk := Ideal.Quotient.mk (kummerIdeal ζ a)
  let fR : MvPolynomial (Fin r) k →+* R :=
    MvPolynomial.eval₂Hom
      ((algebraMap A R).comp
        ((algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) A).comp
          (C : k →+* MvPolynomial (ULift.{u} (Fin r)) k)))
      fun l => mk (X l)
  have hmk : ∀ l, mk (X l) ^ a l = mk (C (ζ l)) := fun l => by
    rw [← map_pow, Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨l, rfl⟩
  have key : fR.comp (algebraMap (MvPolynomial (ULift.{u} (Fin r)) k)
      (MvPolynomial (Fin r) k)) = algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) R := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, hC, fR, MvPolynomial.eval₂Hom_C]
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (ULift.{u} (Fin r)) k) A R]
    · obtain ⟨l⟩ := i
      simp only [RingHom.comp_apply, hX, fR, MvPolynomial.eval₂Hom_X', map_pow]
      rw [hmk, IsScalarTower.algebraMap_apply (MvPolynomial (ULift.{u} (Fin r)) k) A R, hζ]
      rfl
  let f : MvPolynomial (Fin r) k →ₐ[MvPolynomial (ULift.{u} (Fin r)) k] R :=
    { fR with commutes' := fun b => RingHom.congr_fun key b }
  let g : A →ₐ[MvPolynomial (ULift.{u} (Fin r)) k] R := IsScalarTower.toAlgHom _ A R
  let Ψ : (MvPolynomial (Fin r) k ⊗[MvPolynomial (ULift.{u} (Fin r)) k] A) →+* R :=
    (Algebra.TensorProduct.productMap f g).toRingHom
  have hΨl : ∀ x : MvPolynomial (Fin r) k,
      Ψ (x ⊗ₜ[MvPolynomial (ULift.{u} (Fin r)) k] (1 : A)) = fR x := fun x => by
    simp [Ψ, Algebra.TensorProduct.productMap_apply_tmul, f]
  refine ⟨Ψ, fun l => (hΨl _).trans (by simp [fR]; rfl),
    fun c => (hΨl _).trans (by simp [fR]; rfl), fun y => ?_⟩
  simp [Ψ, Algebra.TensorProduct.productMap_apply_tmul, g]
  rfl

end KummerTensor

open TensorProduct in
/-- The Kummer ring of `A` over a ring map `k[T] → A` is isomorphic to the base change of `A` along
`T_l ↦ S_l^{a_l}`. -/
public theorem nonempty_ringEquiv_kummerQuotient_tensorProduct {k : Type u} [CommRing k]
    {A : Type u} [CommRing A]
    {r : ℕ} (ψ : MvPolynomial (ULift.{u} (Fin r)) k →+* A) (a : Fin r → ℕ) :
    letI : Algebra (MvPolynomial (ULift.{u} (Fin r)) k) A := ψ.toAlgebra
    letI : Algebra (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k) :=
      (MvPolynomial.eval₂Hom (C : k →+* MvPolynomial (Fin r) k)
        fun i => X i.down ^ a i.down).toAlgebra
    Nonempty (MvPolynomial (Fin r) A ⧸ kummerIdeal (fun l => ψ (X ⟨l⟩)) a ≃+*
      (MvPolynomial (Fin r) k ⊗[MvPolynomial (ULift.{u} (Fin r)) k] A)) := by
  let θ : MvPolynomial (ULift.{u} (Fin r)) k →+* MvPolynomial (Fin r) k :=
    MvPolynomial.eval₂Hom (C : k →+* MvPolynomial (Fin r) k) fun i => X i.down ^ a i.down
  letI : Algebra (MvPolynomial (ULift.{u} (Fin r)) k) A := ψ.toAlgebra
  letI : Algebra (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k) := θ.toAlgebra
  have hC : ∀ c : k, algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k)
      (C c) = C c := fun c => MvPolynomial.eval₂Hom_C _ _ _
  have hX : ∀ l, algebraMap (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k)
      (X (ULift.up l)) = X l ^ a l := fun l => MvPolynomial.eval₂Hom_X' _ _ _
  obtain ⟨Φ, hΦk, hΦA⟩ :=
    exists_ringHom_kummerQuotient_tensorProduct (k := k) (fun l => ψ (X ⟨l⟩)) a (fun _ => rfl) hX
  obtain ⟨Ψ, hΨX, hΨC, hΨr⟩ :=
    exists_ringHom_tensorProduct_kummerQuotient (k := k) (fun l => ψ (X ⟨l⟩)) a
      (fun _ => rfl) hC hX
  have h1 : Φ.comp Ψ = RingHom.id _ := by
    refine Algebra.TensorProduct.ringHom_ext ?_ ?_
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, RingHom.id_apply,
          Algebra.TensorProduct.includeLeftRingHom_apply]
        rw [hΨC, hΦA]
        have e := Algebra.TensorProduct.tmul_one_eq_one_tmul
          (R := MvPolynomial (ULift.{u} (Fin r)) k) (A := MvPolynomial (Fin r) k) (B := A) (C c)
        rw [hC] at e
        exact e.symm
      · simp only [RingHom.comp_apply, RingHom.id_apply,
          Algebra.TensorProduct.includeLeftRingHom_apply]
        rw [hΨX, hΦk]
    · refine RingHom.ext fun y => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      rw [hΨr, hΦA]
  have h2 : Ψ.comp Φ = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_))
    · exact (congrArg Ψ (hΦA c)).trans (hΨr c)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hΦk, hΨX]
  exact ⟨(RingEquiv.ofRingHom Ψ Φ h2 h1).symm⟩

open TensorProduct in
/-- The Kummer ring of a smooth ring map `k[T] → A` is normal: it is the base change of `A` along
`T_l ↦ S_l^{a_l}`, hence smooth over the normal ring `k[S]`. -/
private theorem isNormalRing_kummer {k : Type u} [Field k] {A : Type u} [CommRing A] {r : ℕ}
    (ψ : MvPolynomial (ULift.{u} (Fin r)) k →+* A) (hψ : ψ.Smooth) (a : Fin r → ℕ) :
    IsNormalRing (MvPolynomial (Fin r) A ⧸ kummerIdeal (fun l => ψ (X ⟨l⟩)) a) := by
  let θ : MvPolynomial (ULift.{u} (Fin r)) k →+* MvPolynomial (Fin r) k :=
    MvPolynomial.eval₂Hom (C : k →+* MvPolynomial (Fin r) k) fun i => X i.down ^ a i.down
  letI : Algebra (MvPolynomial (ULift.{u} (Fin r)) k) A := ψ.toAlgebra
  letI : Algebra (MvPolynomial (ULift.{u} (Fin r)) k) (MvPolynomial (Fin r) k) := θ.toAlgebra
  haveI : Algebra.Smooth (MvPolynomial (ULift.{u} (Fin r)) k) A := hψ
  haveI : Algebra.Smooth (MvPolynomial (Fin r) k)
      ((MvPolynomial (Fin r) k) ⊗[MvPolynomial (ULift.{u} (Fin r)) k] A) :=
    Algebra.Smooth.baseChange (MvPolynomial (ULift.{u} (Fin r)) k) A (MvPolynomial (Fin r) k)
  have hN' : IsNormalRing (MvPolynomial (Fin r) k) := IsNormalRing.of_isIntegrallyClosed _
  have hT : IsNormalRing ((MvPolynomial (Fin r) k) ⊗[MvPolynomial (ULift.{u} (Fin r)) k] A) :=
    MMP.isNormalRing_of_smooth _ _ hN'
  obtain ⟨e⟩ := nonempty_ringEquiv_kummerQuotient_tensorProduct ψ a
  exact IsNormalRing.congr e.symm hT

/-- **The Kummer cover of a smooth chart is a normal domain.** Let `V₁` be an affine variety over
`k`, `v₁ ∈ V₁` and `ζ_1, …, ζ_r ∈ 𝒪(V₁)` vanishing at `v₁` such that `(ζ_1, …, ζ_r) : V₁ ⟶ 𝔸^r` is
smooth, and let `a_l ≥ 1`. Then `𝒪(V₁)[S_1, …, S_r] / (S_l^{a_l} - ζ_l)_l` is a domain which is
integrally closed in its fraction field. -/
@[mmp "lem_tsr_ak_kummer_local_model"]
public theorem isDomain_and_isIntegrallyClosed_mvPolynomial_quotient_X_pow_sub_C
    {k : Type u} [Field k] {V₁ : Scheme.{u}} (s : V₁ ⟶ Spec (.of k)) [IsAffine V₁]
    [AlgebraicGeometry.IsVariety k s] {v₁ : V₁} {r : ℕ} (ζ : Fin r → Γ(V₁, ⊤))
    (hζ : v₁ ∈ V₁.zeroLocus (Set.range ζ))
    (hsm : Smooth (AffineSpace.homOfVector s fun l : ULift.{u} (Fin r) ↦ ζ l.down))
    (a : Fin r → ℕ) (ha : ∀ l, 0 < a l) :
    IsDomain (MvPolynomial (Fin r) Γ(V₁, ⊤) ⧸
        Ideal.span (Set.range fun l ↦ X l ^ a l - C (ζ l))) ∧
      IsIntegrallyClosed (MvPolynomial (Fin r) Γ(V₁, ⊤) ⧸
        Ideal.span (Set.range fun l ↦ X l ^ a l - C (ζ l))) := by
  haveI : Smooth (AffineSpace.homOfVector s fun l : ULift.{u} (Fin r) ↦ ζ l.down) := hsm
  obtain ⟨ψ, hψ, hψX⟩ := exists_smooth_ringHom_of_smooth_affineSpace
    (AffineSpace.homOfVector s fun l : ULift.{u} (Fin r) ↦ ζ l.down)
  have hψζ : ∀ l, ψ (X ⟨l⟩) = ζ l := fun l => by
    rw [hψX]; exact AffineSpace.homOfVector_appTop_coord _ _ _
  have hζ' : (fun l => ψ (X ⟨l⟩)) = ζ := funext hψζ
  have hN := isNormalRing_kummer ψ hψ a
  rw [hζ'] at hN
  have hp : ∀ l, ζ l ∈ (V₁.toSpecΓ v₁).asIdeal := by
    have h1 : V₁.toSpecΓ v₁ ∈ PrimeSpectrum.zeroLocus (Set.range ζ) := by
      rwa [← Scheme.toSpecΓ_preimage_zeroLocus] at hζ
    exact fun l => (PrimeSpectrum.mem_zeroLocus _ _).1 h1 ⟨l, rfl⟩
  haveI : IsDomain Γ(V₁, ⊤) := inferInstance
  haveI : (V₁.toSpecΓ v₁).asIdeal.IsPrime := (V₁.toSpecΓ v₁).isPrime
  exact ⟨isDomain_quotient_kummerIdeal ζ a ha hp hN, hN.isIntegrallyClosed⟩

end MMP
