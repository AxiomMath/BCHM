module
public import Mathlib
public import MMP.Attr

/-!
# Completions along étale localizations with trivial residue extension

Let `(A, 𝔪, k) → (A', 𝔪', k')` be a local homomorphism of local rings such that `A'` is a
localization of an étale `A`-algebra `B`, and suppose that `k → k'` is surjective (hence an
isomorphism). Then the induced map of completions `Â → Â'` is an isomorphism.

A ring isomorphism `Â ≃+* Â'` is obtained from isomorphisms `A ⧸ 𝔪ⁿ ≃ A' ⧸ 𝔪'ⁿ` for all `n`.
Étale maps are flat and unramified, so `A'` is flat over `A`, hence faithfully flat since
`A → A'` is local, and `𝔪 A' = 𝔪'`. Faithful flatness gives `𝔪'ⁿ ∩ A = 𝔪ⁿ A' ∩ A = 𝔪ⁿ`, so
`A ⧸ 𝔪ⁿ → A' ⧸ 𝔪'ⁿ` is injective. Since `k → k'` is surjective, `A' = A + 𝔪'`, so every element
of `𝔪'ⁿ = 𝔪ⁿ A'` is congruent modulo `𝔪'ⁿ⁺¹` to the image of an element of `𝔪ⁿ`, and induction
on `n` shows that `A ⧸ 𝔪ⁿ → A' ⧸ 𝔪'ⁿ` is surjective. Passing to the limit over `n` gives a ring
isomorphism `Â ≃+* Â'`.

## Main results

* `exists_ringEquiv_adicCompletion_of_etale`: the completions `Â` and `Â'` are isomorphic,
  compatibly with `A → A'`.

## Implementation notes

* [StacksProject 08WD] assumes `A` and `A'` Noetherian; Noetherianity is not needed and is
  not assumed in `exists_ringEquiv_adicCompletion_of_etale`.
* "A localization of an étale ring map" is expressed by an étale `A`-algebra `B` and a
  submonoid `M ⊆ B` with `A'` a localization of `B` at `M` (compatibly with `A`), which
  covers the localization at a prime of `B`.
* That `k → k'` is an isomorphism is assumed only as surjectivity of
  `IsLocalRing.ResidueField.map (algebraMap A A')`, injectivity being automatic.
* The map `Â → Â'` induced by `A → A'` is the unique ring isomorphism `Â ≃+* Â'`
  extending `A → A'`; `exists_ringEquiv_adicCompletion_of_etale` asserts the existence of a ring
  isomorphism `Â ≃+* Â'` extending `A → A'`.

## References

* [StacksProject 08WD](https://stacks.math.columbia.edu/tag/08WD)
* [StacksProject 00U4](https://stacks.math.columbia.edu/tag/00U4)
-/

open IsLocalRing

namespace MMP

/-- The evaluation maps of an adic completion are compatible with the transition maps. -/
public theorem factorPow_evalₐ_adicCompletion {R : Type*} [CommRing R] (I : Ideal R) {k n : ℕ}
    (h : k ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I k x := by
  induction x using AdicCompletion.induction_on with
  | h x =>
    simp only [AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I h x

/-- Let `φ : A → A'` be a local homomorphism of local rings with `𝔪_A A' = 𝔪_{A'}` whose
residue map is surjective. Then every element of `A'` is congruent to the image of an element
of `A` modulo any power of `𝔪_{A'}`. -/
public theorem exists_sub_algebraMap_mem_pow_maximalIdeal {A A' : Type*} [CommRing A]
    [CommRing A'] [IsLocalRing A] [IsLocalRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    (hmax : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    (hk : Function.Surjective (ResidueField.map (algebraMap A A'))) (n : ℕ) (x : A') :
    ∃ a : A, x - algebraMap A A' a ∈ maximalIdeal A' ^ n := by
  set φ := algebraMap A A'
  set m := maximalIdeal A
  set m' := maximalIdeal A'
  have hpow : ∀ n, (m ^ n).map φ = m' ^ n := fun n => by rw [Ideal.map_pow, hmax]
  have hres : ∀ x : A', ∃ b : A, x - φ b ∈ m' := fun x => by
    obtain ⟨y, hy⟩ := hk (residue A' x)
    obtain ⟨b, rfl⟩ := residue_surjective y
    refine ⟨b, ?_⟩
    rw [ResidueField.map_residue] at hy
    exact (Submodule.Quotient.eq m').mp hy.symm
  have hstep : ∀ n, ∀ y ∈ m' ^ n, ∃ a ∈ m ^ n, y - φ a ∈ m' ^ (n + 1) := by
    intro n y hy
    rw [← hpow, Ideal.map] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨a, ha, by simp⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, hya⟩ := hy
      obtain ⟨b, hb, hzb⟩ := hz
      refine ⟨a + b, add_mem ha hb, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact add_mem hya hzb
    | smul x y hy₀ hy =>
      obtain ⟨a, ha, hya⟩ := hy
      obtain ⟨b, hb⟩ := hres x
      refine ⟨b * a, Ideal.mul_mem_left _ _ ha, ?_⟩
      have hy' : y ∈ m' ^ n := by
        rw [← hpow]
        exact hy₀
      have : x • y - φ (b * a) = φ b * (y - φ a) + (x - φ b) * y := by
        rw [smul_eq_mul, map_mul]; ring
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ _ hya) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb hy'
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih x
    obtain ⟨b, -, hb⟩ := hstep n _ ha
    exact ⟨a + b, by rwa [map_add, ← sub_sub]⟩

/-- A ring map `φ : R → R'` inducing bijections `R ⧸ Iⁿ → R' ⧸ I'ⁿ` for all `n` induces a ring
isomorphism of adic completions extending `φ`. -/
public theorem exists_ringEquiv_adicCompletion_of_bijective_quotientMap {R R' : Type*}
    [CommRing R] [CommRing R'] (I : Ideal R) (I' : Ideal R') (φ : R →+* R')
    (hle : ∀ n, I ^ n ≤ (I' ^ n).comap φ)
    (hbij : ∀ n, Function.Bijective (Ideal.quotientMap (I' ^ n) φ (hle n))) :
    ∃ e : AdicCompletion I R ≃+* AdicCompletion I' R',
      ∀ a : R, e (algebraMap R _ a) = algebraMap R' _ (φ a) := by
  let f : ∀ n, R ⧸ I ^ n →+* R' ⧸ I' ^ n := fun n => Ideal.quotientMap (I' ^ n) φ (hle n)
  have hf_mk : ∀ n (a : R), f n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (φ a) :=
    fun n a => Ideal.quotientMap_mk
  let e : ∀ n, R ⧸ I ^ n ≃+* R' ⧸ I' ^ n := fun n => RingEquiv.ofBijective (f n) (hbij n)
  have he_comm : ∀ {k n : ℕ} (h : k ≤ n) (x : R ⧸ I ^ n),
      Ideal.Quotient.factorPow I' h (e n x) = e k (Ideal.Quotient.factorPow I h x) := by
    intro k n h x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [e, hf_mk]
  have he_comm' : ∀ {k n : ℕ} (h : k ≤ n) (x : R' ⧸ I' ^ n),
      Ideal.Quotient.factorPow I h ((e n).symm x) =
        (e k).symm (Ideal.Quotient.factorPow I' h x) := by
    intro k n h x
    apply (e k).injective
    rw [← he_comm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let Φ : AdicCompletion I R →+* AdicCompletion I' R' :=
    AdicCompletion.liftRingHom I' (fun n => (e n : R ⧸ I ^ n →+* R' ⧸ I' ^ n).comp
      (AdicCompletion.evalₐ I n : AdicCompletion I R →+* R ⧸ I ^ n)) (fun h => by
        ext x; simp [he_comm, factorPow_evalₐ_adicCompletion])
  let Ψ : AdicCompletion I' R' →+* AdicCompletion I R :=
    AdicCompletion.liftRingHom I (fun n => ((e n).symm : R' ⧸ I' ^ n →+* R ⧸ I ^ n).comp
      (AdicCompletion.evalₐ I' n : AdicCompletion I' R' →+* R' ⧸ I' ^ n)) (fun h => by
        ext x; simp [he_comm', factorPow_evalₐ_adicCompletion])
  have hΦ : ∀ n x, AdicCompletion.evalₐ I' n (Φ x) = e n (AdicCompletion.evalₐ I n x) :=
    fun n x => by simp [Φ]
  have hΨ : ∀ n x, AdicCompletion.evalₐ I n (Ψ x) = (e n).symm (AdicCompletion.evalₐ I' n x) :=
    fun n x => by simp [Ψ]
  refine ⟨RingEquiv.ofRingHom Φ Ψ ?_ ?_, fun a => ?_⟩
  · refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
    simp [hΦ, hΨ]
  · refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
    simp [hΦ, hΨ]
  · refine AdicCompletion.ext_evalₐ fun n => ?_
    simp [RingEquiv.ofRingHom, hΦ, AdicCompletion.algebraMap_apply, e, hf_mk]

/-- Let `A → A'` be a local homomorphism of local rings, where `A'` is a localization of an
étale `A`-algebra `B`, such that the induced map of residue fields is surjective. Then the
`𝔪_A`-adic completion of `A` and the `𝔪_{A'}`-adic completion of `A'` are isomorphic by a ring
isomorphism extending `A → A'`. -/
@[mmp "lem_tzn1_or_lib_etale_completion"]
public theorem exists_ringEquiv_adicCompletion_of_etale {A A' : Type*} (B : Type*)
    [CommRing A] [CommRing A'] [CommRing B] [IsLocalRing A] [IsLocalRing A']
    [Algebra A B] [Algebra.Etale A B] [Algebra A A'] [Algebra B A'] [IsScalarTower A B A']
    (M : Submonoid B) [IsLocalization M A'] [IsLocalHom (algebraMap A A')]
    (hk : Function.Surjective (ResidueField.map (algebraMap A A'))) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A',
      ∀ a : A, e (algebraMap A _ a) = algebraMap A' _ (algebraMap A A' a) := by
  classical
  have : Module.Flat B A' := IsLocalization.flat A' M
  have : Module.Flat A A' := Module.Flat.trans A B A'
  have : Module.FaithfullyFlat A A' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Algebra.FormallyUnramified B A' := Algebra.FormallyUnramified.of_isLocalization M
  have : Algebra.FormallyUnramified A A' := Algebra.FormallyUnramified.comp A B A'
  have : Algebra.EssFiniteType B A' := Algebra.EssFiniteType.of_isLocalization A' M
  have : Algebra.EssFiniteType A A' := Algebra.EssFiniteType.comp A B A'
  have hmax : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A' :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hpow : ∀ n, ((maximalIdeal A) ^ n).map (algebraMap A A') = maximalIdeal A' ^ n :=
    fun n => by rw [Ideal.map_pow, hmax]
  have hle : ∀ n, maximalIdeal A ^ n ≤ (maximalIdeal A' ^ n).comap (algebraMap A A') :=
    fun n => by
      rw [← hpow]
      exact Ideal.le_comap_map
  refine exists_ringEquiv_adicCompletion_of_bijective_quotientMap (maximalIdeal A)
    (maximalIdeal A') (algebraMap A A') hle fun n => ⟨Ideal.quotientMap_injective' ?_, ?_⟩
  · rw [← hpow, Ideal.comap_map_eq_self_of_faithfullyFlat]
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem_pow_maximalIdeal hmax hk n x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    exact (Ideal.Quotient.eq.mpr ha).symm

end MMP
