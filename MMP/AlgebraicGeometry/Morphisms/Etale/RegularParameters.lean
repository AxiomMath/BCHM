module
public import MMP.RingTheory.RegularLocalRing.QuotientParameters

/-!
# Étale maps and regular parameters

Let `k` be an algebraically closed field, `Y` a scheme locally of finite type over `k`,
`g : Y' ⟶ Y` an étale morphism, `y'` a closed point of `Y'` and `y = g y'`. Write
`A = 𝒪_{Y,y}`, `B = 𝒪_{Y',y'}` and `φ : A → B` for the stalk map. Then `φ` is a flat local
homomorphism of Noetherian local rings with `𝔪_A B = 𝔪_B` and with bijective map on residue
fields (both residue fields are `k`). Consequently:

* `φ` induces isomorphisms `A ⧸ 𝔪_A ^ n ≃ B ⧸ 𝔪_B ^ n` for all `n`, hence an isomorphism of
  completions `Â ≃ B̂`;
* `dim A = dim B`;
* `A` is regular if and only if `B` is;
* a family `x₁, …, x_s` of `A` is part of a regular system of parameters if and only if its
  image in `B` is; in that case `A ⧸ (x₁, …, x_s)` is a regular local ring of dimension
  `dim A - s`, in particular a domain.

## Main results

* `Etale.exists_ringEquiv_adicCompletion_stalk_and_regular_parameters`: the stalk map of an étale
  morphism at a closed point induces an isomorphism of completions, preserves dimension and
  regularity, and identifies partial regular systems of parameters on both sides.

## Implementation notes

The completion of a local ring `R` is `AdicCompletion (maximalIdeal R) R`; the isomorphism of
completions is stated as a ring isomorphism compatible with the canonical maps from `A` and `B`.
A family `x : Fin s → R` is *part of a regular system of parameters* when it extends, by some
`z : Fin n → R`, to a regular system of parameters `Fin.append x z` in the sense of
`Mori.IsRegularSystemOfParameters`. The dimension statement for the quotient is
`dim (A ⧸ (x)) + s = dim A`, which avoids truncated subtraction in `WithBot ℕ∞`.

The base field `k` is an arbitrary algebraically closed field and `Y` is locally of finite type
over `k`; then so is `Y'`, as `g` is étale. The parameter clause assumes neither `xᵢ ∈ 𝔪_y` nor
regularity of `𝒪_{Y,y}`: both follow from either side of the equivalence.

## References

* [The Stacks Project, Tags 039M, 00NQ][stacks-project]
-/

open CategoryTheory AlgebraicGeometry IsLocalRing MMP.Mori

universe u

namespace MMP.Etale

/-- A local ring homomorphism with `𝔪_A B = 𝔪_B` maps `𝔪_A` into `𝔪_B`. -/
public theorem algebraMap_mem_maximalIdeal_of_map_eq {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) {a : A}
    (ha : a ∈ maximalIdeal A) : algebraMap A B a ∈ maximalIdeal B :=
  hm ▸ Ideal.mem_map_of_mem _ ha

/-- Nakayama: a family congruent modulo `𝔪 ^ 2` to a generating family of `𝔪` generates `𝔪`. -/
public theorem span_range_eq_maximalIdeal_of_sub_mem_sq {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ} {c d : Fin n → R}
    (hd : Ideal.span (Set.range d) = maximalIdeal R) (hc : ∀ i, c i ∈ maximalIdeal R)
    (hcd : ∀ i, c i - d i ∈ maximalIdeal R ^ 2) :
    Ideal.span (Set.range c) = maximalIdeal R := by
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 hc)) ?_
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
  rw [Ideal.smul_eq_mul, ← pow_two]
  conv_lhs => rw [← hd]
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have : d i = c i - (c i - d i) := by ring
  rw [SetLike.mem_coe, this]
  exact sub_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)) (Ideal.mem_sup_right (hcd i))

/-- Quotienting a Noetherian local ring by the first `s` elements of a regular system of
parameters gives a regular local domain of dimension `dim R - s`. -/
public theorem quotient_span_range_of_isRegularSystemOfParameters_append {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {s n : ℕ} {x : Fin s → R} {z : Fin n → R}
    (hz : IsRegularSystemOfParameters (Fin.append x z)) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range x)) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range x)) + s = ringKrullDim R ∧
      IsDomain (R ⧸ Ideal.span (Set.range x)) := by
  have himage : Fin.append x z '' (Finset.univ.map (Fin.castAddEmb n) :
      Finset (Fin (s + n))) = Set.range x := by
    ext r
    simp
  have hcard : (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (s + n))).card = s := by
    simp
  obtain ⟨h1, h2, h3⟩ := hz.isRegularLocalRing_quotient_span_image
    (Finset.univ.map (Fin.castAddEmb n))
  rw [himage] at h1 h2 h3
  refine ⟨h1, ?_, h3⟩
  rw [h2, hcard, hz.2, Nat.add_sub_cancel_left]
  push_cast
  rw [add_comm]

/-- Composition with a function commutes with `Fin.append`. -/
public theorem comp_fin_append {R S : Type*} (φ : R → S) {s n : ℕ} (x : Fin s → R)
    (z : Fin n → R) : φ ∘ Fin.append x z = Fin.append (φ ∘ x) (φ ∘ z) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

/-- The truncation maps of an adic completion are compatible with the projections. -/
public theorem factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | _ r =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, ← AdicCompletion.Ideal.mk_eq_mk I hle]
    rfl

/-- A compatible system of isomorphisms `A ⧸ 𝔪_A ^ n ≃ B ⧸ 𝔪_B ^ n` induced by `A → B` gives an
isomorphism of completions compatible with the canonical maps. -/
public theorem exists_ringEquiv_adicCompletion_of_quotientEquiv {A B : Type*} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (ψ : ∀ n : ℕ, A ⧸ maximalIdeal A ^ n ≃+* B ⧸ maximalIdeal B ^ n)
    (hψ : ∀ (n : ℕ) (a : A), ψ n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (algebraMap A B a))
    (hψfactor : ∀ {m n : ℕ} (hle : m ≤ n) (z : A ⧸ maximalIdeal A ^ n),
      ψ m (Ideal.Quotient.factorPow _ hle z) = Ideal.Quotient.factorPow _ hle (ψ n z)) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ a, e (AdicCompletion.of _ _ a) = AdicCompletion.of _ _ (algebraMap A B a) := by
  let F := AdicCompletion.liftRingHom (maximalIdeal B)
    (fun n => (ψ n).toRingHom.comp (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom)
    (fun hle => by
      ext x
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
      rw [← hψfactor, factorPow_evalₐ])
  let G := AdicCompletion.liftRingHom (maximalIdeal A)
    (fun n => (ψ n).symm.toRingHom.comp (AdicCompletion.evalₐ (maximalIdeal B) n).toRingHom)
    (fun hle => by
      ext y
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
      apply (ψ _).injective
      rw [RingEquiv.apply_symm_apply]
      erw [hψfactor hle]
      rw [RingEquiv.apply_symm_apply, factorPow_evalₐ])
  have hF : ∀ n x, AdicCompletion.evalₐ _ n (F x) = ψ n (AdicCompletion.evalₐ _ n x) :=
    fun n x => AdicCompletion.evalₐ_liftRingHom _ _ _ n x
  have hG : ∀ n y,
      AdicCompletion.evalₐ _ n (G y) = (ψ n).symm (AdicCompletion.evalₐ _ n y) :=
    fun n y => AdicCompletion.evalₐ_liftRingHom _ _ _ n y
  refine ⟨RingEquiv.ofRingHom F G ?_ ?_, fun a => ?_⟩
  · refine RingHom.ext fun y => AdicCompletion.ext_evalₐ fun n => ?_
    simp [hF, hG]
  · refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
    simp [hF, hG]
  · refine AdicCompletion.ext_evalₐ fun n => ?_
    change AdicCompletion.evalₐ _ n (F _) = _
    rw [hF, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
    exact hψ n a

/-- If `𝔪_A B = 𝔪_B`, every element of `B` is congruent to an element of `A` modulo `𝔪_B`, then
every element of `𝔪_B ^ n` is congruent modulo `𝔪_B ^ (n + 1)` to an element of `𝔪_A ^ n`. -/
public theorem exists_mem_pow_sub_mem_pow_succ {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) (n : ℕ) {d : B}
    (hd : d ∈ maximalIdeal B ^ n) :
    ∃ a ∈ maximalIdeal A ^ n, d - algebraMap A B a ∈ maximalIdeal B ^ (n + 1) := by
  have hpow : maximalIdeal B ^ n = (maximalIdeal A ^ n).map (algebraMap A B) := by
    rw [Ideal.map_pow, hm]
  rw [hpow] at hd
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, by simp⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a + b, add_mem ha hb, ?_⟩
    rw [map_add]
    convert add_mem hxa hyb using 1
    ring
  | smul c x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨c₀, hc₀⟩ := hres c
    refine ⟨c₀ * a, Ideal.mul_mem_left _ _ ha, ?_⟩
    have h1 : algebraMap A B a ∈ maximalIdeal B ^ n := hpow ▸ Ideal.mem_map_of_mem _ ha
    have h2 : (c - algebraMap A B c₀) * algebraMap A B a ∈ maximalIdeal B ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hc₀ h1
    have h3 : c * (x - algebraMap A B a) ∈ maximalIdeal B ^ (n + 1) :=
      Ideal.mul_mem_left _ _ hxa
    rw [smul_eq_mul, map_mul]
    convert add_mem h3 h2 using 1
    ring

/-- Under the hypotheses of `exists_mem_pow_sub_mem_pow_succ`, every element of `B` is congruent
modulo `𝔪_B ^ n` to an element of `A`. -/
public theorem exists_sub_mem_maximalIdeal_pow {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) (n : ℕ) (b : B) :
    ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨a', -, ha'⟩ := exists_mem_pow_sub_mem_pow_succ hm hres n ha
    refine ⟨a + a', ?_⟩
    rw [map_add]
    convert ha' using 1
    ring

/-- Under the hypotheses of `exists_mem_pow_sub_mem_pow_succ`, elements of `𝔪_B` lift to elements
of `𝔪_A` modulo `𝔪_B ^ 2`. -/
public theorem exists_sub_mem_maximalIdeal_sq {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) {n : ℕ} (w : Fin n → B)
    (hw : ∀ i, w i ∈ maximalIdeal B) :
    ∃ z : Fin n → A, ∀ i, z i ∈ maximalIdeal A ∧
      algebraMap A B (z i) - w i ∈ maximalIdeal B ^ 2 := by
  have h i := exists_mem_pow_sub_mem_pow_succ hm hres 1 (by rw [pow_one]; exact hw i)
  choose z hz using h
  exact ⟨z, fun i => ⟨by simpa using (hz i).1, sub_mem_comm_iff.mp (hz i).2⟩⟩

/-- For a faithfully flat `A → B` with `𝔪_A B = 𝔪_B`, the contraction of `𝔪_B ^ n` is `𝔪_A ^ n`. -/
public theorem comap_maximalIdeal_pow {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) (n : ℕ) :
    (maximalIdeal B ^ n).comap (algebraMap A B) = maximalIdeal A ^ n := by
  rw [← hm, ← Ideal.map_pow, Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- The isomorphism `A ⧸ 𝔪_A ^ n ≃+* B ⧸ 𝔪_B ^ n` induced by a faithfully flat `A → B` with
`𝔪_A B = 𝔪_B` and `B = A + 𝔪_B`. -/
@[expose] public noncomputable def quotientMaximalIdealPowEquiv {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) (n : ℕ) :
    A ⧸ maximalIdeal A ^ n ≃+* B ⧸ maximalIdeal B ^ n :=
  RingEquiv.ofBijective
    (Ideal.quotientMap _ (algebraMap A B) (comap_maximalIdeal_pow hm n).ge)
    ⟨Ideal.quotientMap_injective' (comap_maximalIdeal_pow hm n).le, by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := exists_sub_mem_maximalIdeal_pow hm hres n b
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
      exact sub_mem_comm_iff.mp ha⟩

/-- `quotientMaximalIdealPowEquiv` is induced by `algebraMap A B`. -/
@[simp]
public theorem quotientMaximalIdealPowEquiv_mk {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) (n : ℕ) (a : A) :
    quotientMaximalIdealPowEquiv hm hres n (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (algebraMap A B a) :=
  rfl

/-- `quotientMaximalIdealPowEquiv` is compatible with the transition maps. -/
public theorem quotientMaximalIdealPowEquiv_factorPow {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) {m n : ℕ} (hle : m ≤ n)
    (z : A ⧸ maximalIdeal A ^ n) :
    quotientMaximalIdealPowEquiv hm hres m (Ideal.Quotient.factorPow _ hle z) =
      Ideal.Quotient.factorPow _ hle (quotientMaximalIdealPowEquiv hm hres n z) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [quotientMaximalIdealPowEquiv_mk]
  rfl

/-- A flat local homomorphism of Noetherian local rings with `𝔪_A B = 𝔪_B` preserves the Krull
dimension. -/
public theorem ringKrullDim_eq_of_map_maximalIdeal_eq {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    ringKrullDim A = ringKrullDim B := by
  rw [ringKrullDim_eq_add_ringKrullDim_closedFibre A B inferInstance]
  have : IsField (ClosedFibre A B) := by
    unfold ClosedFibre
    rw [hm]
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal B)
  rw [ringKrullDim_eq_zero_of_isField this, add_zero]

/-- For a faithfully flat `A → B` with `𝔪_A B = 𝔪_B`, a family of `A` generates `𝔪_A` if and only
if its image generates `𝔪_B`. -/
public theorem span_range_comp_algebraMap_eq_iff {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) {n : ℕ} (a : Fin n → A) :
    Ideal.span (Set.range (algebraMap A B ∘ a)) = maximalIdeal B ↔
      Ideal.span (Set.range a) = maximalIdeal A := by
  rw [Set.range_comp, ← Ideal.map_span, ← hm]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span (Set.range a)), h,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- Under the hypotheses of `span_range_comp_algebraMap_eq_iff` and equality of dimensions, a
family of `A` is a regular system of parameters if and only if its image in `B` is. -/
public theorem isRegularSystemOfParameters_algebraMap_comp_iff {A B : Type*} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hdim : ringKrullDim A = ringKrullDim B) {n : ℕ} (z : Fin n → A) :
    IsRegularSystemOfParameters (algebraMap A B ∘ z) ↔ IsRegularSystemOfParameters z := by
  simp only [isRegularSystemOfParameters_iff, span_range_comp_algebraMap_eq_iff hm, hdim]

/-- Under the hypotheses of `exists_mem_pow_sub_mem_pow_succ`, `A` is regular if and only if `B`
is. -/
public theorem isRegularLocalRing_iff_of_map_maximalIdeal_eq {A B : Type*} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] [Module.FaithfullyFlat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B)
    (hdim : ringKrullDim A = ringKrullDim B) :
    IsRegularLocalRing A ↔ IsRegularLocalRing B := by
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · obtain ⟨n, z, hz⟩ := exists_isRegularSystemOfParameters A
    exact isRegularLocalRing_of_isRegularSystemOfParameters
      ((isRegularSystemOfParameters_algebraMap_comp_iff hm hdim z).2 hz)
  · obtain ⟨n, d, hd⟩ := exists_isRegularSystemOfParameters B
    have hdm : ∀ i, d i ∈ maximalIdeal B := fun i => hd.1 ▸ Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨z, hz⟩ := exists_sub_mem_maximalIdeal_sq hm hres d hdm
    refine isRegularLocalRing_of_isRegularSystemOfParameters (z := z) ?_
    rw [← isRegularSystemOfParameters_algebraMap_comp_iff hm hdim]
    exact ⟨span_range_eq_maximalIdeal_of_sub_mem_sq hd.1
      (fun i => algebraMap_mem_maximalIdeal_of_map_eq hm (hz i).1) (fun i => (hz i).2), hd.2⟩

/-- Under the hypotheses of `exists_mem_pow_sub_mem_pow_succ`, a family of `A` is part of a
regular system of parameters if and only if its image in `B` is. -/
public theorem exists_isRegularSystemOfParameters_append_iff_of_map_maximalIdeal_eq {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B)
    (hdim : ringKrullDim A = ringKrullDim B) {s : ℕ} (x : Fin s → A) :
    (∃ (n : ℕ) (z : Fin n → A), IsRegularSystemOfParameters (Fin.append x z)) ↔
      ∃ (n : ℕ) (w : Fin n → B),
        IsRegularSystemOfParameters (Fin.append (algebraMap A B ∘ x) w) := by
  constructor
  · rintro ⟨n, z, hz⟩
    refine ⟨n, algebraMap A B ∘ z, ?_⟩
    rw [← comp_fin_append]
    exact (isRegularSystemOfParameters_algebraMap_comp_iff hm hdim _).2 hz
  · rintro ⟨n, w, hw⟩
    have hmem : ∀ i, Fin.append (algebraMap A B ∘ x) w i ∈ maximalIdeal B :=
      fun i => hw.1 ▸ Ideal.subset_span ⟨i, rfl⟩
    have hwm : ∀ j, w j ∈ maximalIdeal B := fun j => by
      simpa using hmem (Fin.natAdd s j)
    obtain ⟨z, hz⟩ := exists_sub_mem_maximalIdeal_sq hm hres w hwm
    refine ⟨n, z, (isRegularSystemOfParameters_algebraMap_comp_iff hm hdim _).1 ⟨?_, hw.2⟩⟩
    rw [comp_fin_append]
    refine span_range_eq_maximalIdeal_of_sub_mem_sq hw.1 (fun i => ?_) (fun i => ?_)
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa using hmem (Fin.castAdd n i)
      · simpa using algebraMap_mem_maximalIdeal_of_map_eq hm (hz j).1
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp
      · simpa using (hz j).2

/-- **Local parameters along a flat local homomorphism.** Let `A → B` be a flat local
homomorphism of Noetherian local rings with `𝔪_A B = 𝔪_B` and `B = A + 𝔪_B`. Then `A` and `B`
have isomorphic completions and equal dimension, `A` is regular if and only if `B` is, and
partial regular systems of parameters correspond. -/
public theorem exists_ringEquiv_adicCompletion_and_regular_parameters_of_flat {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) :
    (∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ a, e (AdicCompletion.of _ _ a) = AdicCompletion.of _ _ (algebraMap A B a)) ∧
    ringKrullDim A = ringKrullDim B ∧ (IsRegularLocalRing A ↔ IsRegularLocalRing B) ∧
    ∀ {s : ℕ} (x : Fin s → A),
      ((∃ (n : ℕ) (z : Fin n → A), IsRegularSystemOfParameters (Fin.append x z)) ↔
        ∃ (n : ℕ) (w : Fin n → B),
          IsRegularSystemOfParameters (Fin.append (algebraMap A B ∘ x) w)) ∧
      ((∃ (n : ℕ) (z : Fin n → A), IsRegularSystemOfParameters (Fin.append x z)) →
        IsRegularLocalRing (A ⧸ Ideal.span (Set.range x)) ∧
        ringKrullDim (A ⧸ Ideal.span (Set.range x)) + s = ringKrullDim A ∧
        IsDomain (A ⧸ Ideal.span (Set.range x))) := by
  have hff := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := A) (B := B)
  have hdim := ringKrullDim_eq_of_map_maximalIdeal_eq hm
  exact ⟨exists_ringEquiv_adicCompletion_of_quotientEquiv (quotientMaximalIdealPowEquiv hm hres)
      (quotientMaximalIdealPowEquiv_mk hm hres) (quotientMaximalIdealPowEquiv_factorPow hm hres),
    hdim, isRegularLocalRing_iff_of_map_maximalIdeal_eq hm hres hdim, fun {s} x =>
      ⟨exists_isRegularSystemOfParameters_append_iff_of_map_maximalIdeal_eq hm hres hdim x,
        fun ⟨_, _, hz⟩ => quotient_span_range_of_isRegularSystemOfParameters_append hz⟩⟩

/-- For an étale morphism `g` and a closed point `y'` with algebraically closed residue field,
every element of `𝒪_{Y',y'}` is congruent modulo `𝔪_{y'}` to the image of an element of
`𝒪_{Y,g y'}`. -/
public theorem exists_sub_mem_maximalIdeal_stalkMap {k : Type u} [Field k] [IsAlgClosed k]
    {Y Y' : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] (g : Y' ⟶ Y) [Etale g]
    (y' : Y') (hy' : IsClosed {y'}) (b : Y'.presheaf.stalk y') :
    ∃ a : Y.presheaf.stalk (g y'),
      b - (g.stalkMap y').hom a ∈ maximalIdeal (Y'.presheaf.stalk y') := by
  have hbij : Function.Bijective
      (Spec.preimage (Y'.fromSpecResidueField y' ≫ g ≫ f)).hom :=
    ConcreteCategory.bijective_of_isIso (residueFieldIsoBase (g ≫ f) y' hy').inv
  have hfac : Spec.preimage (Y'.fromSpecResidueField y' ≫ g ≫ f) =
      Spec.preimage (Y.fromSpecResidueField (g y') ≫ f) ≫ g.residueFieldMap y' := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage,
      ← Category.assoc (Spec.map _), Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc]
  have hsurj : Function.Surjective (g.residueFieldMap y').hom := by
    rw [hfac] at hbij
    exact Function.Surjective.of_comp hbij.2
  obtain ⟨t, ht⟩ := hsurj ((Y'.residue y').hom b)
  obtain ⟨a, rfl⟩ := Y.residue_surjective (g y') t
  refine ⟨a, ?_⟩
  have h := congr($(Scheme.residue_residueFieldMap g y').hom a)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  rw [ht] at h
  have h' : IsLocalRing.residue _ b = IsLocalRing.residue _ ((g.stalkMap y').hom a) := h
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  exact h'

/-- **Étale maps and regular parameters.** Let `k` be an algebraically closed field, `Y` a scheme
locally of finite type over `k`, `g : Y' ⟶ Y` étale, `y'` a closed point of `Y'` and `y = g y'`.
Then the stalk map `𝒪_{Y,y} → 𝒪_{Y',y'}` induces an isomorphism of completions, so
`dim 𝒪_{Y,y} = dim 𝒪_{Y',y'}`, `𝒪_{Y,y}` is regular if and only if `𝒪_{Y',y'}` is, and a family
`x₁, …, x_s` of `𝒪_{Y,y}` is part of a regular system of parameters if and only if its image in
`𝒪_{Y',y'}` is; in that case `𝒪_{Y,y} ⧸ (x₁, …, x_s)` is a regular local ring of dimension
`dim 𝒪_{Y,y} - s`, in particular a domain. -/
@[mmp "lem_tsr_lib_etale_local_parameters"]
public theorem exists_ringEquiv_adicCompletion_stalk_and_regular_parameters {k : Type u}
    [Field k] [IsAlgClosed k] {Y Y' : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (g : Y' ⟶ Y) [Etale g] (y' : Y') (hy' : IsClosed {y'}) :
    (∃ e : AdicCompletion (maximalIdeal (Y.presheaf.stalk (g y'))) (Y.presheaf.stalk (g y')) ≃+*
        AdicCompletion (maximalIdeal (Y'.presheaf.stalk y')) (Y'.presheaf.stalk y'),
      ∀ a, e (AdicCompletion.of _ _ a) = AdicCompletion.of _ _ ((g.stalkMap y').hom a)) ∧
    ringKrullDim (Y.presheaf.stalk (g y')) = ringKrullDim (Y'.presheaf.stalk y') ∧
    (IsRegularLocalRing (Y.presheaf.stalk (g y')) ↔ IsRegularLocalRing (Y'.presheaf.stalk y')) ∧
    ∀ {s : ℕ} (x : Fin s → Y.presheaf.stalk (g y')),
      ((∃ (n : ℕ) (z : Fin n → Y.presheaf.stalk (g y')),
          IsRegularSystemOfParameters (Fin.append x z)) ↔
        ∃ (n : ℕ) (w : Fin n → Y'.presheaf.stalk y'),
          IsRegularSystemOfParameters (Fin.append ((g.stalkMap y').hom ∘ x) w)) ∧
      ((∃ (n : ℕ) (z : Fin n → Y.presheaf.stalk (g y')),
          IsRegularSystemOfParameters (Fin.append x z)) →
        IsRegularLocalRing (Y.presheaf.stalk (g y') ⧸ Ideal.span (Set.range x)) ∧
        ringKrullDim (Y.presheaf.stalk (g y') ⧸ Ideal.span (Set.range x)) + s =
          ringKrullDim (Y.presheaf.stalk (g y')) ∧
        IsDomain (Y.presheaf.stalk (g y') ⧸ Ideal.span (Set.range x))) := by
  letI : Algebra (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') :=
    (g.stalkMap y').hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y')) :=
    (inferInstance : IsLocalHom (g.stalkMap y').hom)
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (g ≫ f)
  haveI : Module.Flat (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') := Flat.stalkMap g y'
  haveI : Algebra.FormallyUnramified (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') :=
    FormallyUnramified.stalkMap g y'
  haveI : Algebra.EssFiniteType (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') :=
    LocallyOfFiniteType.stalkMap g y'
  have hm := Algebra.FormallyUnramified.map_maximalIdeal
    (R := Y.presheaf.stalk (g y')) (S := Y'.presheaf.stalk y')
  exact exists_ringEquiv_adicCompletion_and_regular_parameters_of_flat hm
    (exists_sub_mem_maximalIdeal_stalkMap f g y' hy')

end MMP.Etale
