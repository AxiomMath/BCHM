module

public import Mathlib
public import MMP.Attr

/-!
# Étale morphisms and completions of local rings

Let `g : X ⟶ Y` be a morphism of schemes locally of finite type over an algebraically closed
field `k`, let `x ∈ X` be a closed point and `y = g x`. Then `g` is étale at `x` if and only if
the induced map `g^* : 𝒪̂_{Y,y} → 𝒪̂_{X,x}` of completed local rings is an isomorphism.

Both residue fields are `k`. A local, essentially finite type map of Noetherian local rings is
étale if and only if the map of completions is étale, and then `𝒪̂_{X,x}` is finite free over
`𝒪̂_{Y,y}` of rank `[κ(x) : κ(y)] = 1`, so étaleness at `x` amounts to `g^*` being an
isomorphism.

## Main results

* `exists_mem_etale_iff_exists_ringEquiv_adicCompletion`: `g` is étale at a closed point `x`
  if and only if `g^*` is an isomorphism of completed local rings.

## Implementation notes

* "Étale at `x`" is the existence of an open `U ∋ x` with `U.ι ≫ g` étale.
* The completion `𝒪̂_{X,x}` is `AdicCompletion (maximalIdeal 𝒪_{X,x}) 𝒪_{X,x}`.
* "`g^*` is an isomorphism" is stated as the existence of a ring isomorphism
  `e : 𝒪̂_{Y,y} ≃+* 𝒪̂_{X,x}` restricting to the stalk map `𝒪_{Y,y} → 𝒪_{X,x}` on `𝒪_{Y,y}`.
  Such an `e` maps the maximal ideal onto the maximal ideal, hence is continuous for the adic
  topologies, so it agrees with the canonical map `g^*` on the dense image of `𝒪_{Y,y}`, and
  is `g^*`.
* The statement holds over any algebraically closed field `k`, not only `ℂ`, and for schemes
  locally of finite type over `k`.
* The direction "étale implies isomorphism of completions" lifts, for every `n`, the residue
  field identification to `𝒪_{X,x} → 𝒪_{Y,y} ⧸ 𝔪_y ^ n` along the nilpotent thickenings, using
  that a formally étale map has unique lifts. The converse shows that the map of stalks is flat
  (descent along the faithfully flat completion), unramified (`𝔪_y 𝒪_{X,x} = 𝔪_x` by
  faithfully flat descent of ideals) and essentially of finite presentation, hence formally
  étale, and then spreads formal étaleness to a neighbourhood.

## References

* [Stacks Project, Tag 039M](https://stacks.math.columbia.edu/tag/039M)
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory AlgebraicGeometry IsLocalRing TensorProduct

universe u

namespace MMP

/-! ### Lifting along nilpotent thickenings -/

/-- Uniqueness of lifts along a nilpotent surjection for a formally unramified algebra. -/
private theorem algHom_eq_of_comp_eq {R A C D : Type*} [CommRing R] [CommRing A] [CommRing C]
    [CommRing D] [Algebra R A] [Algebra R C] [Algebra R D] [Algebra.FormallyUnramified R A]
    (q : C →ₐ[R] D) (hq : IsNilpotent (RingHom.ker (q : C →+* D))) {g₁ g₂ : A →ₐ[R] C}
    (h : q.comp g₁ = q.comp g₂) : g₁ = g₂ := by
  refine Algebra.FormallyUnramified.ext (RingHom.ker (q : C →+* D)) hq (fun x => ?_)
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub]
  have := congr($h x)
  simp only [AlgHom.comp_apply] at this
  simp [this]

/-- The zero algebra map into a trivial algebra. -/
private def algHomOfSubsingleton (A : Type*) (C : Type*) {D : Type*} [CommRing A] [CommRing C]
    [CommRing D] [Algebra A C] [Algebra A D] [Subsingleton D] : C →ₐ[A] D :=
  { toFun := (fun _ => 0)
    map_one' := Subsingleton.elim _ _
    map_mul' := (fun _ _ => Subsingleton.elim _ _)
    map_zero' := Subsingleton.elim _ _
    map_add' := (fun _ _ => Subsingleton.elim _ _)
    commutes' := (fun _ => Subsingleton.elim _ _) }

private theorem ker_factor_pow_eq_bot {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ}
    (hn : 0 < n) :
    RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : I ^ n ≤ I)) ^ n = ⊥ := by
  have h1 : RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : I ^ n ≤ I)) ≤
      Ideal.map (Ideal.Quotient.mk (I ^ n)) I := by
    intro x hx
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.mem_map_of_mem _ hx
  refine le_bot_iff.1 ((Ideal.pow_right_mono h1 n).trans ?_)
  rw [← Ideal.map_pow]
  refine le_bot_iff.2 ?_
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

/-- Two `A`-algebra maps out of a quotient of `A` coincide. -/
private theorem algHom_quotient_ext {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    (I : Ideal A) (f g : A ⧸ I →ₐ[A] C) : f = g :=
  Ideal.Quotient.algHom_ext A (Subsingleton.elim _ _)

private theorem adicCompletion_ext_evalₐ {R : Type*} [CommRing R] {I : Ideal R}
    {x y : AdicCompletion I R}
    (h : ∀ n, AdicCompletion.evalₐ I n x = AdicCompletion.evalₐ I n y) : x = y := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  obtain ⟨t, rfl⟩ := AdicCompletion.mk_surjective I R y
  apply AdicCompletion.ext
  intro n
  have := h n
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.eq] at this
  simp only [AdicCompletion.mk_apply_coe]
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  simpa using this

private theorem factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  have := s.property hle
  rw [Ideal.Quotient.eq]
  have h2 := (Submodule.Quotient.eq _).1 ((SModEq.symm this))
  simpa using h2

private theorem subsingleton_quotient_pow_zero {R : Type*} [CommRing R] (I : Ideal R) :
    Subsingleton (R ⧸ I ^ 0) :=
  Ideal.Quotient.subsingleton_iff.2 (by simp)

section Fwd

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)]

private theorem maximalIdeal_pow_le_comap (n : ℕ) :
    (maximalIdeal A) ^ n ≤ ((maximalIdeal B) ^ n).comap (algebraMap A B) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (map_maximalIdeal_le (algebraMap A B)) n

/-- The map of residue rings, as an `A`-algebra map. -/
private noncomputable def resMap : A ⧸ maximalIdeal A →ₐ[A] B ⧸ maximalIdeal B :=
  Ideal.quotientMapₐ (maximalIdeal B) (Algebra.ofId A B)
    (by
      have h := maximalIdeal_pow_le_comap (A := A) (B := B) 1
      rw [pow_one, pow_one] at h
      exact h)

private theorem resMap_mk (r : A) :
    resMap (A := A) (B := B) (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap A B r) :=
  rfl

private theorem resMap_bijective (hres : ∀ y : B, ∃ r : A, y - algebraMap A B r ∈ maximalIdeal B) :
    Function.Bijective (resMap (A := A) (B := B)) := by
  constructor
  · letI := Ideal.Quotient.field (maximalIdeal A)
    exact (resMap (A := A) (B := B) : A ⧸ maximalIdeal A →+* B ⧸ maximalIdeal B).injective
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := hres y
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [resMap_mk, Ideal.Quotient.eq]
    exact (sub_mem_comm_iff.1 hr)

/-- The `A`-algebra map `B → A ⧸ 𝔪_A` inverse to the residue field identification. -/
private noncomputable def residueSection
    (hres : ∀ y : B, ∃ r : A, y - algebraMap A B r ∈ maximalIdeal B) :
    B →ₐ[A] A ⧸ maximalIdeal A :=
  (AlgEquiv.ofBijective (resMap (A := A) (B := B)) (resMap_bijective hres)).symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ A (maximalIdeal B))

private theorem exists_psi [Algebra.FormallyEtale A B]
    (hres : ∀ y : B, ∃ r : A, y - algebraMap A B r ∈ maximalIdeal B) (n : ℕ) :
    ∃ ψ : B ⧸ maximalIdeal B ^ n →ₐ[A] A ⧸ maximalIdeal A ^ n,
      ∀ (hn : 0 < n) (y : B),
        Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : maximalIdeal A ^ n ≤ maximalIdeal A)
          (ψ (Ideal.Quotient.mk _ y)) = residueSection hres y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (A ⧸ maximalIdeal A ^ 0) :=
      Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact ⟨algHomOfSubsingleton _ _, fun h => absurd h (lt_irrefl 0)⟩
  · let q : A ⧸ maximalIdeal A ^ n →ₐ[A] A ⧸ maximalIdeal A :=
      Ideal.Quotient.factorₐ A (Ideal.pow_le_self hn.ne')
    have hq : Function.Surjective q := Ideal.Quotient.factor_surjective (Ideal.pow_le_self hn.ne')
    have hker : RingHom.ker (q : A ⧸ maximalIdeal A ^ n →+* A ⧸ maximalIdeal A) ^ n = ⊥ :=
      ker_factor_pow_eq_bot (maximalIdeal A) hn
    have hnil : IsNilpotent (RingHom.ker (q : A ⧸ maximalIdeal A ^ n →+* A ⧸ maximalIdeal A)) :=
      ⟨n, hker⟩
    let L := Algebra.FormallySmooth.liftOfSurjective (residueSection hres) q hq hnil
    have hL : q.comp L = residueSection hres :=
      Algebra.FormallySmooth.comp_liftOfSurjective _ _ hq hnil
    have hb : ∀ z ∈ maximalIdeal B,
        L z ∈ RingHom.ker (q : A ⧸ maximalIdeal A ^ n →+* A ⧸ maximalIdeal A) := by
      intro z hz
      rw [RingHom.mem_ker]
      have := congr($hL z)
      simp only [AlgHom.comp_apply] at this
      change q (L z) = 0
      rw [this]
      simp [residueSection, (Ideal.Quotient.eq_zero_iff_mem).2 hz]
    have hkill : ∀ z ∈ maximalIdeal B ^ n, L z = 0 := by
      intro z hz
      have h1 : L z ∈ Ideal.map (L : B →+* _) (maximalIdeal B ^ n) := Ideal.mem_map_of_mem _ hz
      rw [Ideal.map_pow] at h1
      have h2 : Ideal.map (L : B →+* _) (maximalIdeal B) ≤
          RingHom.ker (q : A ⧸ maximalIdeal A ^ n →+* A ⧸ maximalIdeal A) := by
        rw [Ideal.map_le_iff_le_comap]
        intro w hw
        exact hb w hw
      have h3 := Ideal.pow_right_mono h2 n h1
      rw [hker] at h3
      simpa using h3
    refine ⟨Ideal.Quotient.liftₐ _ L hkill, fun _ y => ?_⟩
    have := congr($hL y)
    simp only [AlgHom.comp_apply] at this
    exact this

/-- The map of truncations `A ⧸ 𝔪_A ^ n → B ⧸ 𝔪_B ^ n`. -/
private noncomputable def phi (n : ℕ) : A ⧸ maximalIdeal A ^ n →ₐ[A] B ⧸ maximalIdeal B ^ n :=
  Ideal.quotientMapₐ _ (Algebra.ofId A B) (maximalIdeal_pow_le_comap n)

private theorem phi_mk (n : ℕ) (r : A) :
    phi (A := A) (B := B) n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap A B r) :=
  rfl

private theorem factorPow_phi {m n : ℕ} (hle : m ≤ n) (x : A ⧸ maximalIdeal A ^ n) :
    Ideal.Quotient.factorPow (maximalIdeal B) hle (phi (A := A) (B := B) n x) =
      phi m (Ideal.Quotient.factorPow (maximalIdeal A) hle x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

section Psi

variable [Algebra.FormallyUnramified A B]
  {hres : ∀ y : B, ∃ r : A, y - algebraMap A B r ∈ maximalIdeal B}
  {ψ : ∀ n, B ⧸ maximalIdeal B ^ n →ₐ[A] A ⧸ maximalIdeal A ^ n}
  (hψ : ∀ n (hn : 0 < n) (y : B),
        Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : maximalIdeal A ^ n ≤ maximalIdeal A)
          (ψ n (Ideal.Quotient.mk _ y)) = residueSection hres y)

include hψ in
private theorem factorPow_psi {m n : ℕ} (hle : m ≤ n) (x : B ⧸ maximalIdeal B ^ n) :
    Ideal.Quotient.factorPow (maximalIdeal A) hle (ψ n x) =
      ψ m (Ideal.Quotient.factorPow (maximalIdeal B) hle x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · haveI := subsingleton_quotient_pow_zero (maximalIdeal A)
    exact Subsingleton.elim _ _
  · have hn : 0 < n := lt_of_lt_of_le hm hle
    let qm : A ⧸ maximalIdeal A ^ m →ₐ[A] A ⧸ maximalIdeal A :=
      Ideal.Quotient.factorₐ A (Ideal.pow_le_self hm.ne')
    have hker : RingHom.ker (qm : A ⧸ maximalIdeal A ^ m →+* A ⧸ maximalIdeal A) ^ m = ⊥ :=
      ker_factor_pow_eq_bot (maximalIdeal A) hm
    have hnil : IsNilpotent (RingHom.ker (qm : A ⧸ maximalIdeal A ^ m →+* A ⧸ maximalIdeal A)) :=
      ⟨m, hker⟩
    have key : ((Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hle :
        maximalIdeal A ^ n ≤ maximalIdeal A ^ m)).comp (ψ n)) =
        (ψ m).comp (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hle :
        maximalIdeal B ^ n ≤ maximalIdeal B ^ m)) := by
      apply Ideal.Quotient.algHom_ext A
      refine algHom_eq_of_comp_eq (A := B) qm hnil ?_
      refine AlgHom.ext fun y => ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factorₐ_apply]
      have h1 := hψ n hn y
      have h2 := hψ m hm y
      show Ideal.Quotient.factor (Ideal.pow_le_self hm.ne' : maximalIdeal A ^ m ≤ maximalIdeal A)
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right hle :
            maximalIdeal A ^ n ≤ maximalIdeal A ^ m) (ψ n (Ideal.Quotient.mk _ y))) =
        Ideal.Quotient.factor (Ideal.pow_le_self hm.ne' : maximalIdeal A ^ m ≤ maximalIdeal A)
          (ψ m (Ideal.Quotient.mk _ y))
      rw [Ideal.Quotient.factor_comp_apply]
      exact h1.trans h2.symm
    exact congr($key x)

private theorem psi_phi (n : ℕ) (x : A ⧸ maximalIdeal A ^ n) :
    ψ n (phi (A := A) (B := B) n x) = x :=
  congr($(algHom_quotient_ext _ ((ψ n).comp (phi n)) (AlgHom.id A _)) x)

include hψ in
private theorem phi_psi (n : ℕ) (x : B ⧸ maximalIdeal B ^ n) :
    phi (A := A) (B := B) n (ψ n x) = x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI := subsingleton_quotient_pow_zero (maximalIdeal B)
    exact Subsingleton.elim _ _
  · let qb : B ⧸ maximalIdeal B ^ n →ₐ[A] B ⧸ maximalIdeal B :=
      Ideal.Quotient.factorₐ A (Ideal.pow_le_self hn.ne')
    have hker : RingHom.ker (qb : B ⧸ maximalIdeal B ^ n →+* B ⧸ maximalIdeal B) ^ n = ⊥ :=
      ker_factor_pow_eq_bot (maximalIdeal B) hn
    have hnil : IsNilpotent (RingHom.ker (qb : B ⧸ maximalIdeal B ^ n →+* B ⧸ maximalIdeal B)) :=
      ⟨n, hker⟩
    have key : ((phi (A := A) (B := B) n).comp (ψ n)) = AlgHom.id A _ := by
      apply Ideal.Quotient.algHom_ext A
      refine algHom_eq_of_comp_eq (A := B) qb hnil ?_
      refine AlgHom.ext fun y => ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply,
        Ideal.Quotient.factorₐ_apply]
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (ψ n (Ideal.Quotient.mk _ y))
      have h1 := hψ n hn y
      rw [← hz, Ideal.Quotient.factor_mk] at h1
      have h2 : resMap (A := A) (B := B) (residueSection hres y) = Ideal.Quotient.mk _ y :=
        (AlgEquiv.ofBijective (resMap (A := A) (B := B)) (resMap_bijective hres)).apply_symm_apply
          (Ideal.Quotient.mk _ y)
      rw [← h1, resMap_mk] at h2
      rw [← hz]
      show Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : maximalIdeal B ^ n ≤ maximalIdeal B)
          (Ideal.Quotient.mk _ (algebraMap A B z)) =
        Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : maximalIdeal B ^ n ≤ maximalIdeal B)
          (Ideal.Quotient.mk _ y)
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
      exact h2
    exact congr($key x)

end Psi

/-- **Completions along a formally étale local map.** If `A → B` is a formally étale local ring
map inducing an isomorphism of residue fields, the induced map of adic completions is a ring
isomorphism. -/
private theorem exists_ringEquiv_adicCompletion_of_formallyEtale [Algebra.FormallyEtale A B]
    (hres : ∀ y : B, ∃ r : A, y - algebraMap A B r ∈ maximalIdeal B) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ r : A, e (algebraMap _ _ r) = algebraMap _ _ (algebraMap A B r) := by
  choose ψ hψ using exists_psi hres
  let F : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal B) B :=
    AdicCompletion.liftRingHom (maximalIdeal B)
      (fun n => (phi (A := A) (B := B) n).toRingHom.comp
        (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom)
      (fun {m n} hle => by
        refine RingHom.ext fun x => ?_
        show Ideal.Quotient.factorPow (maximalIdeal B) hle
          (phi n (AdicCompletion.evalₐ (maximalIdeal A) n x)) =
          phi m (AdicCompletion.evalₐ (maximalIdeal A) m x)
        rw [factorPow_phi, factorPow_evalₐ])
  let G : AdicCompletion (maximalIdeal B) B →+* AdicCompletion (maximalIdeal A) A :=
    AdicCompletion.liftRingHom (maximalIdeal A)
      (fun n => (ψ n).toRingHom.comp (AdicCompletion.evalₐ (maximalIdeal B) n).toRingHom)
      (fun {m n} hle => by
        refine RingHom.ext fun x => ?_
        show Ideal.Quotient.factorPow (maximalIdeal A) hle
          (ψ n (AdicCompletion.evalₐ (maximalIdeal B) n x)) =
          ψ m (AdicCompletion.evalₐ (maximalIdeal B) m x)
        rw [factorPow_psi hψ, factorPow_evalₐ])
  have hF : ∀ n x, AdicCompletion.evalₐ (maximalIdeal B) n (F x) =
      phi n (AdicCompletion.evalₐ (maximalIdeal A) n x) :=
    fun n x => AdicCompletion.evalₐ_liftRingHom _ _ _ n x
  have hG : ∀ n y, AdicCompletion.evalₐ (maximalIdeal A) n (G y) =
      ψ n (AdicCompletion.evalₐ (maximalIdeal B) n y) :=
    fun n y => AdicCompletion.evalₐ_liftRingHom _ _ _ n y
  refine ⟨RingEquiv.ofBijective F ⟨fun x y hxy => ?_, fun y => ⟨G y, ?_⟩⟩, fun r => ?_⟩
  · refine adicCompletion_ext_evalₐ fun n => ?_
    have := congr(AdicCompletion.evalₐ (maximalIdeal B) n $hxy)
    rw [hF, hF] at this
    simpa [psi_phi] using congr(ψ n $this)
  · refine adicCompletion_ext_evalₐ fun n => ?_
    rw [hF, hG, phi_psi hψ]
  · refine adicCompletion_ext_evalₐ fun n => ?_
    change AdicCompletion.evalₐ (maximalIdeal B) n (F _) = _
    rw [hF, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
      AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
    rfl

end Fwd

/-! ### Étaleness from an isomorphism of completions -/

/-- Flatness descends along a faithfully flat extension of the target. -/
private theorem flat_of_faithfullyFlat_of_flat {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.FaithfullyFlat B C] [Module.Flat A C] : Module.Flat A B := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  let f : B ⊗[A] I →ₗ[B] B ⊗[A] A :=
    TensorProduct.AlgebraTensorModule.lTensor B B I.subtype
  have hf : Function.Injective f := by
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective B C f]
    have h1 : Function.Injective (LinearMap.lTensor C I.subtype) :=
      Module.Flat.iff_lTensor_injective'.1 inferInstance I
    have h2 : (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C A :
        C ⊗[B] (B ⊗[A] A) ≃ₗ[C] C ⊗[A] A) ∘ (LinearMap.lTensor C f) =
        (LinearMap.lTensor C I.subtype) ∘
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C I :
          C ⊗[B] (B ⊗[A] I) ≃ₗ[C] C ⊗[A] I) := by
      funext u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [Function.comp_apply, map_add] at hx hy ⊢
        rw [hx, hy]
      | tmul c t =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
          simp only [tmul_add, Function.comp_apply, map_add] at hx hy ⊢
          rw [hx, hy]
        | tmul b i => simp [f]
    have h3 : Function.Injective ((LinearMap.lTensor C I.subtype) ∘
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C I :
          C ⊗[B] (B ⊗[A] I) ≃ₗ[C] C ⊗[A] I)) :=
      h1.comp (LinearEquiv.injective _)
    rw [← h2] at h3
    exact Function.Injective.of_comp h3
  exact hf

section Bwd

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)] [IsNoetherianRing A] [IsNoetherianRing B]

private theorem map_maximalIdeal_eq_of_ringEquiv_adicCompletion
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B)
    (he : ∀ r : A, e (algebraMap _ _ r) = algebraMap _ _ (algebraMap A B r)) :
    (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
  haveI : Module.FaithfullyFlat B (AdicCompletion (maximalIdeal B) B) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have h1 : Ideal.map e.toRingHom (maximalIdeal (AdicCompletion (maximalIdeal A) A)) =
      maximalIdeal (AdicCompletion (maximalIdeal B) B) := map_ringEquiv_maximalIdeal e
  rw [AdicCompletion.maximalIdeal_eq_map (R := A), Ideal.map_map] at h1
  have h2 : e.toRingHom.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
      (algebraMap B (AdicCompletion (maximalIdeal B) B)).comp (algebraMap A B) :=
    RingHom.ext he
  rw [h2, ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map (R := B)] at h1
  exact Ideal.map_injective_of_faithfullyFlat h1

private theorem flat_of_ringEquiv_adicCompletion
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B)
    (he : ∀ r : A, e (algebraMap _ _ r) = algebraMap _ _ (algebraMap A B r)) :
    Module.Flat A B := by
  haveI : Module.FaithfullyFlat B (AdicCompletion (maximalIdeal B) B) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI : Module.Flat A (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.flat_of_isNoetherian _
  let e' : AdicCompletion (maximalIdeal A) A ≃ₐ[A] AdicCompletion (maximalIdeal B) B :=
    AlgEquiv.ofRingEquiv (f := e) (fun r => by
      rw [IsScalarTower.algebraMap_apply A B (AdicCompletion (maximalIdeal B) B)]
      exact he r)
  haveI : Module.Flat A (AdicCompletion (maximalIdeal B) B) :=
    Module.Flat.of_linearEquiv e'.symm.toLinearEquiv
  exact flat_of_faithfullyFlat_of_flat (C := AdicCompletion (maximalIdeal B) B)

private theorem formallySmooth_of_flat_of_formallyUnramified [Algebra.EssFiniteType A B]
    [Algebra.FormallyUnramified A B] [Module.Flat A B] : Algebra.FormallySmooth A B := by
  obtain ⟨s, hs⟩ := Algebra.EssFiniteType.cond (R := A) (S := B)
  haveI : Algebra.FiniteType A (Algebra.adjoin A (s : Set B)) :=
    Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  haveI : Algebra.FinitePresentation A (Algebra.adjoin A (s : Set B)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.FormallyUnramified (ResidueField A) (ResidueField A ⊗[A] B) := inferInstance
  haveI : Algebra.EssFiniteType (ResidueField A) (ResidueField A ⊗[A] B) := inferInstance
  haveI : Algebra.FormallySmooth (ResidueField A) (ResidueField A ⊗[A] B) := by
    haveI := Algebra.FormallyEtale.of_formallyUnramified_of_field (K := ResidueField A)
      (A := ResidueField A ⊗[A] B)
    infer_instance
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (P := Algebra.adjoin A (s : Set B))
    (Submonoid.comap (algebraMap (Algebra.adjoin A (s : Set B)) B) (IsUnit.submonoid B))

/-- **Étaleness from completions.** A local essentially finite type map of Noetherian local
rings inducing an isomorphism of residue fields and of completions is formally étale. -/
private theorem formallyEtale_of_ringEquiv_adicCompletion [Algebra.EssFiniteType A B]
    (hres : ∀ y : B, ∃ r : A, y - algebraMap A B r ∈ maximalIdeal B)
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B)
    (he : ∀ r : A, e (algebraMap _ _ r) = algebraMap _ _ (algebraMap A B r)) :
    Algebra.FormallyEtale A B := by
  have hm := map_maximalIdeal_eq_of_ringEquiv_adicCompletion e he
  haveI hflat := flat_of_ringEquiv_adicCompletion e he
  have hsurj : Function.Surjective (algebraMap (ResidueField A) (ResidueField B)) := by
    intro y
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨r, hr⟩ := hres y
    refine ⟨residue A r, ?_⟩
    rw [IsLocalRing.ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    simpa using (Ideal.neg_mem_iff _).2 hr
  haveI : Algebra.IsSeparable (ResidueField A) (ResidueField B) :=
    ⟨fun x => by
      obtain ⟨k, rfl⟩ := hsurj x
      exact isSeparable_algebraMap k⟩
  haveI hunr : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.of_map_maximalIdeal hm
  haveI := formallySmooth_of_flat_of_formallyUnramified (A := A) (B := B)
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

end Bwd

/-! ### Geometric input -/

/-- Formal étaleness of ring homomorphisms is invariant under isomorphisms. -/
private theorem ringHom_formallyEtale_respectsIso :
    RingHom.RespectsIso @RingHom.FormallyEtale := by
  refine RingHom.StableUnderComposition.respectsIso
    (fun {R S T} _ _ _ f g hf hg => hf.comp hg) ?_
  intro R S _ _ e
  letI := e.toRingHom.toAlgebra
  have : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv (A := R)
    ({ e with commutes' := fun _ => rfl } : R ≃ₐ[R] S)
  exact this

private theorem etale_stableUnderCompositionWithLocalizationAwaySource :
    RingHom.StableUnderCompositionWithLocalizationAwaySource
      (fun {R S} [CommRing R] [CommRing S] (f : R →+* S) => RingHom.Etale f) :=
  (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
    (RingHom.Etale.propertyIsLocal.HoldsForLocalizationAway
      RingHom.Etale.containsIdentities)).1

/-- A morphism `f` over `g`, with `g` locally of finite type and `f ≫ g` locally of finite
presentation, whose stalk map at `x` is formally étale is étale on an open neighbourhood
of `x`. -/
private theorem exists_etale_of_formallyEtale_stalkMap {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) [LocallyOfFiniteType g] [LocallyOfFinitePresentation (f ≫ g)] (x : X)
    (H : (f.stalkMap x).hom.FormallyEtale) :
    ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f) := by
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW₀, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (f x))) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW₀⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show f x ∈ g ⁻¹ᵁ W₀ from hxW₀)
      (W₀.2.preimage g.continuous)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  replace hW₀ : IsAffineOpen W₀ := hW₀
  replace hU : IsAffineOpen U := hU
  replace hV : IsAffineOpen V := hV
  have hFP : (f.appLE U V hVU).hom.FinitePresentation := by
    have h1 := (f ≫ g).finitePresentation_appLE hW₀ hV
      (fun v hv => hUW₀ (hVU hv))
    have h2 : (g.appLE W₀ U hUW₀).hom.FiniteType := g.finiteType_appLE hW₀ hU hUW₀
    rw [← Scheme.Hom.appLE_comp_appLE f g W₀ U V hUW₀ hVU, CommRingCat.hom_comp] at h1
    exact RingHom.FinitePresentation.of_comp_finiteType _ h1 h2
  have := hFP
  algebraize [(f.appLE U V hVU).hom]
  let p := (hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).1).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have h1 : Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime q) := by
    rw [← RingHom.formallyEtale_algebraMap]
    exact (ringHom_formallyEtale_respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hxV)).1 H
  have h2 : Algebra.IsEtaleAt Γ(Y, U) q := Algebra.FormallyEtale.comp _ (Localization.AtPrime p) _
  obtain ⟨r, hrq, hr⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(Y, U)) q
  have hrx : x ∈ X.basicOpen r := by
    change r ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal at hrq
    rw [← PrimeSpectrum.mem_basicOpen, ← hV.fromSpec_preimage_basicOpen] at hrq
    have h4 : hV.fromSpec (hV.primeIdealOf ⟨x, hxV⟩) ∈ X.basicOpen r := hrq
    rwa [IsAffineOpen.fromSpec_primeIdealOf] at h4
  have hW : IsAffineOpen (X.basicOpen r) := hV.basicOpen r
  haveI : IsAffine (X.basicOpen r) := hW
  have he1 : X.basicOpen r ≤ f ⁻¹ᵁ U := (X.basicOpen_le r).trans hVU
  have hET : RingHom.Etale (f.appLE U (X.basicOpen r) he1).hom := by
    have := hV.isLocalization_basicOpen r
    rw [← RingHom.etale_algebraMap] at hr
    convert
      RingHom.Etale.respectsIso.1 _
        (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv hr
    ext y
    dsimp
    simp only [IsScalarTower.algebraMap_apply Γ(Y, U) Γ(X, V) (Localization _),
      IsLocalization.map_eq]
    erw [AlgEquiv.commutes]
    have := congr(($(Scheme.Hom.appLE_map f hVU (homOfLE (X.basicOpen_le r)).op)).hom y)
    exact this.symm
  refine ⟨X.basicOpen r, hrx, ?_⟩
  refine (HasRingHomProperty.iff_exists_appLE (P := @Etale) (Q := @RingHom.Etale)
    etale_stableUnderCompositionWithLocalizationAwaySource).2 ?_
  intro z
  have he : (⊤ : (X.basicOpen r).toScheme.Opens) ≤ ((X.basicOpen r).ι ≫ f) ⁻¹ᵁ U := by
    intro w _
    exact he1 w.2
  refine ⟨⟨U, hU⟩, ⟨⊤, isAffineOpen_top _⟩, trivial, he, ?_⟩
  have e2 : (⊤ : (X.basicOpen r).toScheme.Opens) ≤ (X.basicOpen r).ι ⁻¹ᵁ (X.basicOpen r) := by
    intro w _
    exact w.2
  have hcomp := Scheme.Hom.appLE_comp_appLE (X.basicOpen r).ι f U (X.basicOpen r) ⊤ he1 e2
  show RingHom.Etale ((Scheme.Hom.appLE ((X.basicOpen r).ι ≫ f) U ⊤ he).hom)
  rw [← hcomp, CommRingCat.hom_comp]
  have hiso : RingHom.Etale (Scheme.Hom.appLE (X.basicOpen r).ι (X.basicOpen r) ⊤ e2).hom :=
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.Hom.appLE (X.basicOpen r).ι (X.basicOpen r) ⊤ e2))
  exact RingHom.Etale.stableUnderComposition _ _ hET hiso

/-- The stalk map of an étale morphism is formally étale. -/
private theorem stalkMap_formallyEtale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x : X) :
    (f.stalkMap x).hom.FormallyEtale := by
  letI := (f.stalkMap x).hom.toAlgebra
  have h1 : (f.stalkMap x).hom.FormallyUnramified := FormallyUnramified.stalkMap f x
  have h2 : (f.stalkMap x).hom.FormallySmooth := by
    have : x ∈ f.smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    exact Scheme.Hom.mem_smoothLocus.1 this
  have h3 : Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := h1
  have h4 : Algebra.FormallySmooth (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := h2
  have h5 : Algebra.FormallyEtale (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  exact (RingHom.formallyEtale_algebraMap).2 h5

private theorem stalkMap_formallyEtale_of_etale_comp {X Y : Scheme.{u}} (g : X ⟶ Y)
    (U : X.Opens) (x : X) (hx : x ∈ U) [Etale (U.ι ≫ g)] :
    (g.stalkMap x).hom.FormallyEtale := by
  have h := stalkMap_formallyEtale (U.ι ≫ g) ⟨x, hx⟩
  rw [Scheme.Hom.stalkMap_comp U.ι g ⟨x, hx⟩] at h
  haveI : IsOpenImmersion U.ι := inferInstance
  have hiso : IsIso (U.ι.stalkMap ⟨x, hx⟩) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap U.ι ⟨x, hx⟩
  exact (@RingHom.RespectsIso.cancel_right_isIso _ ringHom_formallyEtale_respectsIso _ _ _
    (g.stalkMap x) (U.ι.stalkMap ⟨x, hx⟩) hiso).1 h

/-- At a closed point of a scheme over an algebraically closed field, the map of residue fields
induced by a morphism of schemes over the field is surjective. -/
private theorem residueFieldMap_surjective {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] (g : X ⟶ Y) (hg : g ≫ sY = sX) (x : X)
    (hx : IsClosed ({x} : Set X)) : Function.Surjective (Scheme.Hom.residueFieldMap g x).hom := by
  set ι := residueFieldIsoBase sX x hx with hι
  set χ : CommRingCat.of k ⟶ Y.residueField (g x) :=
    Spec.preimage (Y.fromSpecResidueField (g x) ≫ sY) with hχ
  have h1 : Spec.map ι.inv = Spec.map (χ ≫ g.residueFieldMap x) := by
    rw [SpecMap_residueFieldIsoBase_inv, Spec.map_comp, hχ, Spec.map_preimage, ← hg,
      ← Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g x,
      Category.assoc]
  have h2 : ι.inv = χ ≫ g.residueFieldMap x := Spec.map_injective h1
  intro z
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso ι.inv).2 z
  refine ⟨χ.hom w, ?_⟩
  rw [← hw, h2]
  rfl

/-- **Étale maps and completions.** Let `g : X ⟶ Y` be a morphism of schemes locally of finite
type over an algebraically closed field `k` and `x` a closed point of `X`. Then `g` is étale on
a neighbourhood of `x` if and only if the map of completed local rings
`𝒪̂_{Y,g x} → 𝒪̂_{X,x}` induced by the stalk map is an isomorphism. -/
@[mmp "lem_tzn1_qt_etale_completions"]
public theorem exists_mem_etale_iff_exists_ringEquiv_adicCompletion {k : Type u} [Field k]
    [IsAlgClosed k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] (g : X ⟶ Y) (hg : g ≫ sY = sX)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    (∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ g)) ↔
      ∃ e : AdicCompletion (maximalIdeal (Y.presheaf.stalk (g x))) (Y.presheaf.stalk (g x)) ≃+*
          AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x),
        ∀ r : Y.presheaf.stalk (g x),
          e (algebraMap _ _ r) = algebraMap _ _ (g.stalkMap x r) := by
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : Algebra (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  haveI : Algebra.EssFiniteType (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    haveI : LocallyOfFiniteType g := by
      subst hg
      exact locallyOfFiniteType_of_comp g sY
    LocallyOfFiniteType.stalkMap g x
  have hres : ∀ y : X.presheaf.stalk x, ∃ r : Y.presheaf.stalk (g x),
      y - algebraMap _ _ r ∈ maximalIdeal (X.presheaf.stalk x) := by
    intro y
    obtain ⟨w, hw⟩ := residueFieldMap_surjective sX sY g hg x hx (residue _ y)
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective w
    refine ⟨r, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hw.symm
  constructor
  · rintro ⟨U, hxU, hU⟩
    haveI : Algebra.FormallyEtale (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
      (RingHom.formallyEtale_algebraMap).1 (stalkMap_formallyEtale_of_etale_comp g U x hxU)
    exact exists_ringEquiv_adicCompletion_of_formallyEtale hres
  · rintro ⟨e, he⟩
    have hFE : Algebra.FormallyEtale (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
      formallyEtale_of_ringEquiv_adicCompletion hres e he
    have H : (g.stalkMap x).hom.FormallyEtale := (RingHom.formallyEtale_algebraMap).2 hFE
    haveI : LocallyOfFinitePresentation (g ≫ sY) := by
      rw [hg]
      infer_instance
    exact exists_etale_of_formallyEtale_stalkMap g sY x H

end MMP
