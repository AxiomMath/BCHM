module

public import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical

/-!
# Reflexive modules over a Noetherian normal domain

Let `R` be a Noetherian integrally closed domain and `M` a finite torsion-free `R`-module, and
let `f : M → V` be the localization of `M` at the nonzero elements of `R`, i.e. `V = M ⊗_R K`
with `K` the fraction field of `R`. For a prime `𝔭`, the localization `M_𝔭` sits inside `V` as the
set of `v` with `s • v ∈ f(M)` for some `s ∉ 𝔭`. Then `M` is reflexive if and only if
`f(M) = ⋂_{ht 𝔭 = 1} M_𝔭`.

## Main results

* `isReflexive_iff_range_eq_iInter_height_eq_one`: a finite torsion-free module `M` over a
  Noetherian normal domain is reflexive if and only if `M = ⋂_{ht 𝔭 = 1} M_𝔭` inside `M ⊗_R K`.

## Implementation notes

The ambient space `M ⊗_R K` is replaced by any `R`-linear map `f : M →ₗ[R] V` that is a
localization at `nonZeroDivisors R` (`IsLocalizedModule`). This covers `M ⊗_R K` and also the
inclusion of a nonzero fractional ideal into `K`. The localization `M_𝔭 ⊆ V` is written out as
`{v | ∃ s ∉ 𝔭, s • v ∈ LinearMap.range f}`. Since `f` is injective on the torsion-free module `M`,
the equality `M = ⋂ M_𝔭` is stated as an equality of subsets of `V` with `LinearMap.range f`.

## References

* [Stacks Project, Tag 0AVB](https://stacks.math.columbia.edu/tag/0AVB)
-/

namespace MMP

/-- If the localization of a finitely presented torsion-free module at a submonoid `S` of the
nonzero divisors is free, then the identity is, up to some `T ∈ S`, a composite through a free
module of finite rank. -/
public theorem exists_comp_eq_smul_id_of_free {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.FinitePresentation R M]
    [Module.IsTorsionFree R M] (S : Submonoid R) (hS : S ≤ nonZeroDivisors R)
    [Nontrivial (Localization S)] [Module.Free (Localization S) (LocalizedModule S M)] :
    ∃ T ∈ S, ∃ (n : ℕ) (H : M →ₗ[R] (Fin n → R)) (G : (Fin n → R) →ₗ[R] M),
      G ∘ₗ H = T • LinearMap.id := by
  set Rs := Localization S
  set Ms := LocalizedModule S M
  set n := Module.finrank Rs Ms
  let e : Ms ≃ₗ[Rs] (Fin n → Rs) := (Module.finBasis Rs Ms).equivFun
  let φ : M →ₗ[R] (Fin n → Rs) :=
    (e.toLinearMap.restrictScalars R) ∘ₗ LocalizedModule.mkLinearMap S M
  let ι : (Fin n → R) →ₗ[R] (Fin n → Rs) :=
    LinearMap.pi fun i => Algebra.linearMap R Rs ∘ₗ LinearMap.proj i
  obtain ⟨H, s, hH⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S ι φ
  let ψ : (Fin n → R) →ₗ[R] Ms := (e.symm.toLinearMap.restrictScalars R) ∘ₗ ι
  obtain ⟨G, u, hG⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S
    (LocalizedModule.mkLinearMap S M) ψ
  refine ⟨u * s, S.mul_mem u.2 s.2, n, H, G, ?_⟩
  ext x
  have h1 := LinearMap.congr_fun hG (H x)
  have h2 := LinearMap.congr_fun hH x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at h1 h2
  obtain ⟨c, hc⟩ : ∃ c : S, c • G (H x) = c • ((u * s : R) • x) := by
    apply IsLocalizedModule.exists_of_eq (S := S) (f := LocalizedModule.mkLinearMap S M)
    rw [h1, map_smul]
    simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars, h2]
    rw [Submonoid.smul_def, Submonoid.smul_def, LinearMap.map_smul_of_tower, mul_smul]
    simp [φ]
    rfl
  exact smul_right_injective M (nonZeroDivisors.ne_zero (hS c.2)) hc

/-- Over a Noetherian domain, the identity of a finite torsion-free module is, up to a nonzero
element, a composite through a free module of finite rank. -/
public theorem exists_comp_eq_smul_id {R M : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    ∃ T ∈ nonZeroDivisors R, ∃ (n : ℕ) (H : M →ₗ[R] (Fin n → R)) (G : (Fin n → R) →ₗ[R] M),
      G ∘ₗ H = T • LinearMap.id := by
  have := Module.finitePresentation_of_finite R M
  have : Module.Free (Localization (nonZeroDivisors R))
      (LocalizedModule (nonZeroDivisors R) M) := Module.Free.of_divisionRing _ _
  exact exists_comp_eq_smul_id_of_free (M := M) (nonZeroDivisors R) le_rfl

/-- If the identity factors up to `T` through a free module of finite rank, then every element of
the double dual is, up to `T`, evaluation at an element of `M`. -/
public theorem exists_apply_eq_of_comp_eq_smul_id {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {T : R} {n : ℕ} {H : M →ₗ[R] (Fin n → R)} {G : (Fin n → R) →ₗ[R] M}
    (hGH : G ∘ₗ H = T • LinearMap.id) (ψ : Module.Dual R (Module.Dual R M)) :
    ∃ m : M, ∀ φ : Module.Dual R M, T * ψ φ = φ m := by
  classical
  refine ⟨G fun i => ψ (LinearMap.proj i ∘ₗ H), fun φ => ?_⟩
  have key : T • φ =
      ∑ i, φ (G fun j => if i = j then 1 else 0) • (LinearMap.proj i ∘ₗ H) := by
    ext x
    have hx := LinearMap.congr_fun hGH x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx
    rw [LinearMap.smul_apply, ← map_smul, ← hx, LinearMap.pi_apply_eq_sum_univ G (H x)]
    simp [mul_comm]
  rw [← smul_eq_mul, ← map_smul, key, LinearMap.pi_apply_eq_sum_univ G]
  simp [mul_comm]

/-- The localization of a Noetherian normal domain at a height one prime is a discrete valuation
ring. -/
public theorem isDiscreteValuationRing_localizationAtPrime_of_height_eq_one {R : Type*}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (p : Ideal R)
    [p.IsPrime] (hp : p.height = 1) : IsDiscreteValuationRing (Localization.AtPrime p) := by
  have : IsIntegrallyClosed (Localization.AtPrime p) :=
    isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have hdim : ringKrullDim (Localization.AtPrime p) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact_mod_cast hp
  have hf : ¬ IsField (Localization.AtPrime p) := by
    intro h
    have := ringKrullDim_eq_zero_of_isField h
    rw [hdim] at this
    exact absurd this (by decide)
  have hle : ∀ P : Ideal (Localization.AtPrime p), P.IsPrime → P.height ≤ 1 := fun P _ => by
    have := Ideal.height_le_ringKrullDim_of_isPrime (I := P)
    rw [hdim] at this
    exact_mod_cast this
  have hu : ∃! P : Ideal (Localization.AtPrime p), P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨IsLocalRing.maximalIdeal _, ⟨?_, inferInstance⟩, ?_⟩
    · rwa [Ne, ← IsLocalRing.isField_iff_maximalIdeal_eq]
    · rintro P ⟨hP, hPp⟩
      by_contra hne
      have hlt : P < IsLocalRing.maximalIdeal _ :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hPp.ne_top) hne
      have : (IsLocalRing.maximalIdeal (Localization.AtPrime p)).FiniteHeight :=
        Ideal.finiteHeight_iff_lt.mpr (Or.inr ((hle _ inferInstance).trans_lt (by simp)))
      have h1 := (Ideal.height_strict_mono_of_isPrime_of_isPrime hlt).trans_le
        (hle _ inferInstance)
      rw [ENat.lt_one_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot] at h1
      exact hP h1
  have h := (IsDiscreteValuationRing.TFAE (Localization.AtPrime p) hf).out 1 4
  exact h.2 ⟨inferInstance, hu⟩

/-- In a Noetherian normal domain, a nonzero `d` divides `a` as soon as this holds locally at every
height one prime. -/
public theorem dvd_of_forall_height_eq_one_exists_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {a d : R} (hd : d ≠ 0)
    (h : ∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ s ∉ p, ∃ b, s * a = d * b) : d ∣ a := by
  let K := FractionRing R
  have hbot := Threefold.iInf_localization_height_eq_one_eq_bot (A := R) K
  have hd' : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hd)
  have hx : algebraMap R K a * (algebraMap R K d)⁻¹ ∈ (⊥ : Subalgebra R K) := by
    rw [← hbot]
    simp only [Algebra.mem_iInf]
    intro p hp
    obtain ⟨s, hs, b, hb⟩ := h p.asIdeal inferInstance hp
    have hs' : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ p.asIdeal.zero_mem))
    refine ⟨b, s, hs, ?_⟩
    have := congrArg (algebraMap R K) hb
    simp only [map_mul] at this
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hd' hs']
    linear_combination this
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hx
  refine ⟨c, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hc, mul_comm, inv_mul_cancel_right₀ hd']

/-- The localization of a torsion-free module at the nonzero elements is injective. -/
public theorem injective_of_isLocalizedModule_nonZeroDivisors {R M V : Type*} [CommRing R]
    [IsDomain R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] [AddCommGroup V]
    [Module R V] (f : M →ₗ[R] V) [IsLocalizedModule (nonZeroDivisors R) f] :
    Function.Injective f := fun x y h => by
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors R) h
  exact smul_right_injective M (nonZeroDivisors.ne_zero c.2) hc

/-- In a localization at the nonzero elements, scalar multiplication by a nonzero element is
injective. -/
public theorem eq_of_smul_eq_smul_of_isLocalizedModule {R M V : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] (f : M →ₗ[R] V)
    [IsLocalizedModule (nonZeroDivisors R) f] {d : R} (hd : d ≠ 0) {v w : V}
    (h : d • v = d • w) : v = w :=
  ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f
    ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩)).injective h

/-- An element of a finite torsion-free module over a Noetherian domain that is killed by every
linear form is zero. -/
public theorem eq_zero_of_forall_dual_apply_eq_zero {R M : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] (x : M) (hx : ∀ φ : Module.Dual R M, φ x = 0) : x = 0 := by
  obtain ⟨T, hT, n, H, G, hGH⟩ := exists_comp_eq_smul_id (R := R) (M := M)
  have hH : H x = 0 := funext fun i => hx (LinearMap.proj i ∘ₗ H)
  have h := LinearMap.congr_fun hGH x
  simp only [LinearMap.comp_apply, hH, map_zero, LinearMap.smul_apply,
    LinearMap.id_apply] at h
  exact smul_right_injective M (nonZeroDivisors.ne_zero hT)
    (h.symm.trans (smul_zero T).symm)

/-- The image of `M` in its localization lies in every localization `M_𝔭`. -/
public theorem range_subset_iInter_height_eq_one {R M V : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup V] [Module R V] (f : M →ₗ[R] V) :
    (LinearMap.range f : Set V) ⊆ ⋂ (p : Ideal R) (_ : p.IsPrime) (_ : p.height = 1),
      {v | ∃ s ∉ p, s • v ∈ LinearMap.range f} := by
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  exact fun p hp _ => ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

/-- A reflexive finite torsion-free module over a Noetherian normal domain is the intersection of
its localizations at height one primes. -/
public theorem range_eq_iInter_height_eq_one_of_isReflexive {R M V : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] [AddCommGroup V] [Module R V]
    (f : M →ₗ[R] V) [IsLocalizedModule (nonZeroDivisors R) f] (hr : Module.IsReflexive R M) :
    (LinearMap.range f : Set V) =
      ⋂ (p : Ideal R) (_ : p.IsPrime) (_ : p.height = 1),
        {v | ∃ s ∉ p, s • v ∈ LinearMap.range f} := by
  have hfinj := injective_of_isLocalizedModule_nonZeroDivisors f
  refine (range_subset_iInter_height_eq_one f).antisymm fun v hv => ?_
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hv
  obtain ⟨⟨m0, d⟩, hm0⟩ := IsLocalizedModule.surj (nonZeroDivisors R) f v
  rw [Submonoid.smul_def] at hm0
  have hd : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hdvd : ∀ φ : Module.Dual R M, (d : R) ∣ φ m0 := fun φ => by
    refine dvd_of_forall_height_eq_one_exists_mul_eq hd fun p hp hp1 => ?_
    obtain ⟨s, hs, ⟨m, hm⟩⟩ := hv p hp hp1
    refine ⟨s, hs, φ m, ?_⟩
    have h1 : s • m0 = (d : R) • m := hfinj (by
      rw [map_smul, map_smul, hm, ← hm0, smul_comm])
    simpa using congrArg φ h1
  choose c hc using hdvd
  let ψ : Module.Dual R (Module.Dual R M) :=
    { toFun := c
      map_add' := fun φ₁ φ₂ => mul_left_cancel₀ hd (by
        rw [mul_add, ← hc, ← hc, ← hc]; rfl)
      map_smul' := fun r φ => mul_left_cancel₀ hd (by
        rw [← hc]
        simp only [LinearMap.smul_apply, hc φ, smul_eq_mul, RingHom.id_apply]
        ring) }
  obtain ⟨m, hm⟩ := hr.bijective_dual_eval'.2 ψ
  have hdm : (d : R) • m = m0 := sub_eq_zero.mp
    (eq_zero_of_forall_dual_apply_eq_zero (R := R) (M := M) _ fun φ => by
      have h1 : φ m = c φ := LinearMap.congr_fun hm φ
      rw [map_sub, map_smul, smul_eq_mul, h1, ← hc, sub_self])
  refine ⟨m, eq_of_smul_eq_smul_of_isLocalizedModule f hd ?_⟩
  rw [← map_smul, hdm, hm0]

/-- A finite torsion-free module over a Noetherian normal domain that is the intersection of its
localizations at height one primes is reflexive. -/
public theorem isReflexive_of_range_eq_iInter_height_eq_one {R M V : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] [AddCommGroup V] [Module R V]
    (f : M →ₗ[R] V) [IsLocalizedModule (nonZeroDivisors R) f]
    (heq : (LinearMap.range f : Set V) =
      ⋂ (p : Ideal R) (_ : p.IsPrime) (_ : p.height = 1),
        {v | ∃ s ∉ p, s • v ∈ LinearMap.range f}) :
    Module.IsReflexive R M := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have hfinj := injective_of_isLocalizedModule_nonZeroDivisors f
  obtain ⟨T0, hT0, n0, H0, G0, hGH0⟩ := exists_comp_eq_smul_id (R := R) (M := M)
  have hT0' : T0 ≠ 0 := nonZeroDivisors.ne_zero hT0
  refine ⟨⟨fun x y hxy => sub_eq_zero.mp
    (eq_zero_of_forall_dual_apply_eq_zero (R := R) (M := M) _ fun φ => ?_), fun ψ => ?_⟩⟩
  · have h1 : φ x = φ y := LinearMap.congr_fun hxy φ
    rw [map_sub, h1, sub_self]
  · obtain ⟨m0, hm0⟩ := exists_apply_eq_of_comp_eq_smul_id hGH0 ψ
    let v := IsLocalizedModule.mk' f m0 (⟨T0, hT0⟩ : nonZeroDivisors R)
    have hv : T0 • v = f m0 := IsLocalizedModule.mk'_cancel' f m0 ⟨T0, hT0⟩
    have hvmem : v ∈ (LinearMap.range f : Set V) := by
      rw [heq]
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      intro p hp hp1
      have := isDiscreteValuationRing_localizationAtPrime_of_height_eq_one p hp1
      have : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
        Module.free_of_finite_type_torsion_free'
      obtain ⟨Tp, hTp, np, Hp, Gp, hGHp⟩ :=
        exists_comp_eq_smul_id_of_free (M := M) p.primeCompl p.primeCompl_le_nonZeroDivisors
      obtain ⟨mp, hmp⟩ := exists_apply_eq_of_comp_eq_smul_id hGHp ψ
      have h1 : Tp • m0 = T0 • mp := sub_eq_zero.mp
        (eq_zero_of_forall_dual_apply_eq_zero (R := R) (M := M) _ fun φ => by
          rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hm0, ← hmp]; ring)
      refine ⟨Tp, hTp, mp, ?_⟩
      apply eq_of_smul_eq_smul_of_isLocalizedModule f hT0'
      rw [← map_smul, ← h1, map_smul, ← hv, smul_comm]
    obtain ⟨m, hm⟩ := hvmem
    have h1 : T0 • m = m0 := hfinj (by rw [map_smul, hm, hv])
    refine ⟨m, LinearMap.ext fun φ => mul_left_cancel₀ hT0' ?_⟩
    rw [Module.Dual.eval_apply, hm0, ← h1, map_smul, smul_eq_mul]

/-- **Reflexive modules over a Noetherian normal domain.** Let `R` be a Noetherian integrally
closed domain, `M` a finite torsion-free `R`-module and `f : M → V` its localization at the
nonzero elements of `R` (for instance `V = M ⊗_R K`). Then `M` is reflexive if and only if
`f(M) = ⋂_{ht 𝔭 = 1} M_𝔭` inside `V`, where `M_𝔭 = {v | ∃ s ∉ 𝔭, s • v ∈ f(M)}`. -/
@[mmp "lem_tsr_lib_reflexive_normal"]
public theorem isReflexive_iff_range_eq_iInter_height_eq_one {R M V : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] [AddCommGroup V] [Module R V]
    (f : M →ₗ[R] V) [IsLocalizedModule (nonZeroDivisors R) f] :
    Module.IsReflexive R M ↔ (LinearMap.range f : Set V) =
      ⋂ (p : Ideal R) (_ : p.IsPrime) (_ : p.height = 1),
        {v | ∃ s ∉ p, s • v ∈ LinearMap.range f} :=
  ⟨range_eq_iInter_height_eq_one_of_isReflexive f,
    isReflexive_of_range_eq_iInter_height_eq_one f⟩

end MMP
