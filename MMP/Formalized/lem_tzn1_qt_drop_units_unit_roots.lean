module
public import MMP.Formalized.def_tzn1_toric_monoid
public import MMP.Formalized.lem_tzn1_qt_monoid_algebra_pushout
public import MMP.RingTheory.Etale.AddMonoidAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.GroupTheory.MonoidLocalization.Finite
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Adjoining roots of units of a toric monoid is étale

Let `P` be a toric monoid (`IsToricAddMonoid`), viewed inside the `ℚ`-vector space `Pᵍᵖ ⊗ ℚ`, let
`Θ` be a subgroup of `Pᵍᵖ ⊗ ℚ` consisting of units of `P`, let `N ≥ 1`, let
`(1/N)Θ = {x ∈ Pᵍᵖ ⊗ ℚ : N x ∈ Θ}` and let `P' = P + (1/N)Θ`. Then the morphism
`Spec k[P'] → 𝔸_P = Spec k[P]` induced by the inclusion `k[P] ⊆ k[P']` is étale, provided `N` is
invertible in `k`.

Let `U` be the group of units of `P` whose image in `Pᵍᵖ ⊗ ℚ` lies in `(1/N)Θ`. Since `P` is
saturated, `P'` is the pushout `P ⊕_U (1/N)Θ`, so `k[P']` is the base change
`k[P] ⊗_{k[U]} k[(1/N)Θ]`. The map `U → (1/N)Θ` is injective with finite cokernel killed by `N`;
hence `k[U] → k[(1/N)Θ]` is étale, and étaleness is stable under base change.

## Main results

* `IsToricAddMonoid.etale_spec_map_mapDomainRingHom_sup_comap_nsmul`: the morphism
  `Spec k[P + (1/N)Θ] → Spec k[P]` is étale.

## Implementation notes

* `Pᵍᵖ ⊗ ℚ` is `ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P`, and `P` maps to it by `p ↦ 1 ⊗ₜ of p`;
  this map is injective since `P` is cancellative with torsion-free group completion, so `P ⊆ P'`.
* Abramovich and Temkin take `Θ` to be the image of an injective homomorphism `ϑ : ℤ^J → Pˣ` with
  `J` finite. Neither the parametrization nor its injectivity enters the statement, which depends
  only on the subgroup `Θ`; here `Θ` is any subgroup of `Pᵍᵖ ⊗ ℚ` contained in the image of the
  units `Pˣ` (`AddUnits P`). Such a `Θ` is free of finite rank, being a subgroup of the finitely
  generated torsion-free group `Pᵍᵖ`, so this is no more general than their statement.
* `(1/N)Θ` is the preimage `Θ.comap (nsmulAddMonoidHom N)`, and `P' = P + (1/N)Θ` is the supremum
  of the two submonoids (in a commutative monoid, the supremum of two submonoids is the set of
  sums).
* Abramovich and Temkin work over `ℂ` with `N ≥ 1`. Here `k` is any commutative ring in which `N`
  is a unit; for a nontrivial `k` this forces `N ≥ 1`, and over the zero ring both spectra are
  empty.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open AlgebraicGeometry TensorProduct

namespace MMP

universe u v

section PushoutAux

variable {k : Type u} [CommRing k] {R P Q S : Type v} [AddCommMonoid R] [AddCommMonoid P]
  [AddCommMonoid Q] [AddCommMonoid S]

/-- If `S` is the pushout of `P ← R → Q` (in the elementary sense that `P × Q → S` is onto and
identifies exactly the pairs related by `R`) and `k[R] → k[Q]` is étale, then `k[P] → k[S]` is
étale, being the base change of `k[R] → k[Q]`. -/
private lemma mapDomainRingHom_etale_of_pushout (a : R →+ P) (c : R →+ Q) (f : P →+ S)
    (g : Q →+ S) (h : ∀ r, f (a r) = g (c r))
    (hsurj : ∀ s, ∃ p q, f p + g q = s)
    (hinj : ∀ p q p' q', f p + g q = f p' + g q' → ∃ r, p' = p + a r ∧ q = q' + c r)
    (hc : (AddMonoidAlgebra.mapDomainRingHom k c).Etale) :
    (AddMonoidAlgebra.mapDomainRingHom k f).Etale := by
  letI algP : Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k P) :=
    (AddMonoidAlgebra.mapDomainRingHom k a).toAlgebra
  letI algQ : Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q) :=
    (AddMonoidAlgebra.mapDomainRingHom k c).toAlgebra
  haveI : IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k P) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show _ = AddMonoidAlgebra.mapDomainRingHom k a (algebraMap k _ x)
      simp [AddMonoidAlgebra.mapDomainRingHom_apply]
  haveI : IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show _ = AddMonoidAlgebra.mapDomainRingHom k c (algebraMap k _ x)
      simp [AddMonoidAlgebra.mapDomainRingHom_apply]
  haveI : Algebra.Etale (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q) := hc
  obtain ⟨e, he⟩ := AddCommMonoid.Pushout.exists_addMonoidAlgebra_tensorProduct_algEquiv
    (k := k) a c
    (fun r => by
      show AddMonoidAlgebra.mapDomainRingHom k a _ = _
      simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single])
    (fun r => by
      show AddMonoidAlgebra.mapDomainRingHom k c _ = _
      simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single])
  have hker : (addConGen fun x y : P × Q => ∃ r p q, x = (a r + p, q) ∧ y = (p, c r + q)) ≤
      AddCon.ker (f.coprod g) := by
    refine AddCon.addConGen_le.2 ?_
    rintro x y ⟨r, p, q, rfl, rfl⟩
    show (f.coprod g) _ = (f.coprod g) _
    simp only [AddMonoidHom.coprod_apply, map_add, h]
    abel
  let Φ : AddCommMonoid.Pushout a c →+ S := AddCon.lift _ (f.coprod g) hker
  have hΦ : ∀ p q, Φ (((p, q) : P × Q) : AddCommMonoid.Pushout a c) = f p + g q := fun p q => rfl
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · intro x y
      refine AddCon.induction_on₂ x y fun ⟨p, q⟩ ⟨p', q'⟩ hxy => ?_
      rw [hΦ, hΦ] at hxy
      obtain ⟨r, h1, h2⟩ := hinj p' q' p q hxy.symm
      subst h1 h2
      rw [add_comm p' (a r), add_comm q (c r)]
      rw [AddCon.eq]
      exact AddConGen.Rel.of _ _ ⟨r, p', q, rfl, rfl⟩
    · intro s
      obtain ⟨p, q, hpq⟩ := hsurj s
      exact ⟨_, (hΦ p q).trans hpq⟩
  let ψ : AddCommMonoid.Pushout a c ≃+ S := AddEquiv.ofBijective Φ hbij
  let Ee : AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q ≃ₐ[k]
      AddMonoidAlgebra k S := e.trans (AddMonoidAlgebra.domCongr k k ψ)
  have key : ∀ x : AddMonoidAlgebra k P,
      Ee (x ⊗ₜ[AddMonoidAlgebra k R] (1 : AddMonoidAlgebra k Q)) =
        AddMonoidAlgebra.mapDomainRingHom k f x := by
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | single p r =>
      have h1 : (AddMonoidAlgebra.single p r : AddMonoidAlgebra k P) =
          r • AddMonoidAlgebra.single p 1 := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      conv_lhs => rw [h1, ← TensorProduct.smul_tmul', map_smul, AddMonoidAlgebra.one_def]
      simp only [Ee, AlgEquiv.trans_apply, he, AddMonoidAlgebra.domCongr_single,
        AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.smul_single]
      have h2 : ψ (((p, (0 : Q)) : P × Q) : AddCommMonoid.Pushout a c) = f p :=
        (hΦ p 0).trans (by rw [map_zero, add_zero])
      rw [h2, smul_eq_mul, mul_one]
  have hEt : (algebraMap (AddMonoidAlgebra k P)
      (AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q)).Etale :=
    RingHom.etale_algebraMap.2 (Algebra.Etale.baseChange (AddMonoidAlgebra k R)
      (AddMonoidAlgebra k Q) (AddMonoidAlgebra k P))
  have := RingHom.Etale.respectsIso.1 _ Ee.toRingEquiv hEt
  have heq : AddMonoidAlgebra.mapDomainRingHom k f = Ee.toRingEquiv.toRingHom.comp
      (algebraMap (AddMonoidAlgebra k P)
        (AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q)) :=
    RingHom.ext fun x => by
      rw [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      exact (key x).symm
  rwa [heq]

end PushoutAux

private lemma one_tmul_injective (G : Type*) [AddCommGroup G] [Module.IsTorsionFree ℤ G] :
    Function.Injective (fun x : G => (1 : ℚ) ⊗ₜ[ℤ] x) := by
  have h : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2
      (TensorProduct.isBaseChange ℤ G ℚ)
  intro x y hxy
  have h0 : TensorProduct.mk ℤ ℚ G 1 (x - y) = 0 := by
    simpa [TensorProduct.tmul_sub, sub_eq_zero] using hxy
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1)).1 h0
  have hs0 : (s : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have : (s : ℤ) • (x - y) = 0 := hs
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hs0)

/-- The map `P → Pᵍᵖ ⊗ ℚ`, `p ↦ 1 ⊗ p`. -/
private noncomputable abbrev iotaHom (P : Type v) [AddCommMonoid P] :
    P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom.comp
    Algebra.GrothendieckAddGroup.of

private lemma iotaHom_injective {P : Type v} [AddCommMonoid P] [IsToricAddMonoid P] :
    Function.Injective (iotaHom P) := fun p q h =>
  Algebra.GrothendieckAddGroup.of_injective (one_tmul_injective _ h)

/-- If `Θ` consists of units of the toric monoid `P` and `N ≠ 0`, then an element `x` of the group
completion of `P` with `1 ⊗ x ∈ (1/N)Θ` is the image of a unit of `P`. -/
private lemma exists_addUnit_of_mem {P : Type v} [AddCommMonoid P] [IsToricAddMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))
    (hΘ : ∀ x ∈ Θ, ∃ w : AddUnits P,
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x)
    {N : ℕ} (hN : N ≠ 0) (x : Algebra.GrothendieckAddGroup P)
    (hx : (1 : ℚ) ⊗ₜ[ℤ] x ∈ Θ.comap (nsmulAddMonoidHom N)) :
    ∃ w : AddUnits P, Algebra.GrothendieckAddGroup.of (w : P) = x := by
  have key : ∀ y : Algebra.GrothendieckAddGroup P,
      (1 : ℚ) ⊗ₜ[ℤ] y ∈ Θ.comap (nsmulAddMonoidHom N) →
      ∃ q : P, Algebra.GrothendieckAddGroup.of q = y := by
    intro y hy
    obtain ⟨w, hw⟩ := hΘ _ hy
    have h1 : Algebra.GrothendieckAddGroup.of (w : P) = N • y := by
      apply one_tmul_injective
      simp only [nsmulAddMonoidHom_apply] at hw
      show (1 : ℚ) ⊗ₜ[ℤ] _ = (1 : ℚ) ⊗ₜ[ℤ] _
      rw [hw, TensorProduct.tmul_smul]
    exact IsToricAddMonoid.mem_range_of_nsmul_mem_range y hN ⟨(w : P), h1⟩
  obtain ⟨q, hq⟩ := key x hx
  obtain ⟨q', hq'⟩ := key (-x) (by
    have := (Θ.comap (nsmulAddMonoidHom N)).neg_mem hx
    simpa [TensorProduct.tmul_neg] using this)
  have hsum : q + q' = 0 := by
    apply Algebra.GrothendieckAddGroup.of_injective
    rw [map_add, map_zero, hq, hq', add_neg_cancel]
  exact ⟨⟨q, q', hsum, (add_comm _ _).trans hsum⟩, hq⟩

/-- If `Θ` consists of units of the toric monoid `P`, `N ≠ 0` and the range of `c : R →+ (1/N)Θ`
contains `N • (1/N)Θ`, then the quotient of `(1/N)Θ` by that range is finite. -/
private lemma finite_quotient_range {P : Type v} [AddCommMonoid P] [IsToricAddMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))
    (hΘ : ∀ x ∈ Θ, ∃ w : AddUnits P,
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x)
    {N : ℕ} (hN : N ≠ 0) {R : Type*} [AddCommGroup R]
    (c : R →+ ↥(Θ.comap (nsmulAddMonoidHom N)))
    (hc : ∀ b, N • b ∈ c.range) :
    Finite (↥(Θ.comap (nsmulAddMonoidHom N)) ⧸ c.range) := by
  let Θ' := Θ.comap (nsmulAddMonoidHom N)
  let ιG : Algebra.GrothendieckAddGroup P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
    (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom
  let Θ₀ : AddSubgroup (Algebra.GrothendieckAddGroup P) := Θ.comap ιG
  haveI : Module.Finite ℤ ↥Θ₀ :=
    Module.Finite.of_injective (Θ₀.subtype.toIntLinearMap) Subtype.val_injective
  let m₀ : ↥Θ₀ →+ ↥Θ := (ιG.comp Θ₀.subtype).codRestrict Θ fun x => x.2
  haveI : Module.Finite ℤ ↥Θ := by
    refine Module.Finite.of_surjective m₀.toIntLinearMap ?_
    intro y
    obtain ⟨w, hw⟩ := hΘ y y.2
    exact ⟨⟨Algebra.GrothendieckAddGroup.of (w : P), by
      show ιG _ ∈ Θ
      have h1 : ιG (Algebra.GrothendieckAddGroup.of (w : P)) = (y : ℚ ⊗[ℤ] _) := hw
      rw [h1]
      exact y.2⟩, Subtype.ext hw⟩
  let m : ↥Θ' →+ ↥Θ := (nsmulAddMonoidHom N : _ →+ _).comp Θ'.subtype |>.codRestrict Θ
    fun b => b.2
  haveI : Module.Finite ℤ ↥Θ' := by
    refine Module.Finite.of_injective m.toIntLinearMap ?_
    intro b b' hbb
    have h1 : N • (b : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) =
        N • (b' : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := congrArg Subtype.val hbb
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h1
    exact Subtype.ext (smul_right_injective _ (Nat.cast_ne_zero.2 hN) h1)
  haveI : Module.Finite ℤ (↥Θ' ⧸ c.range) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' c.range).toIntLinearMap
      QuotientAddGroup.mk_surjective
  have hfg : AddGroup.FG (↥Θ' ⧸ c.range) := Module.Finite.iff_addGroup_fg.1 inferInstance
  refine @AddCommGroup.finite_of_fg_torsion _ _ hfg fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H b =>
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨N, Nat.pos_of_ne_zero hN, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hc b

/-- **Adjoining roots of units of a toric monoid is étale.** Let `P` be a toric monoid, `Θ` a
subgroup of `Pᵍᵖ ⊗ ℚ` contained in the image of the units of `P`, and `N` a natural number
invertible in `k`. Put `(1/N)Θ = {x : N • x ∈ Θ}` and `P' = P + (1/N)Θ ⊆ Pᵍᵖ ⊗ ℚ`. Then the
morphism `Spec k[P'] ⟶ Spec k[P]` induced by the inclusion `P ⊆ P'` is étale. -/
@[mmp "lem_tzn1_qt_drop_units_unit_roots"]
public theorem IsToricAddMonoid.etale_spec_map_mapDomainRingHom_sup_comap_nsmul
    (k : Type u) [CommRing k] {P : Type v} [AddCommMonoid P] [IsToricAddMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))
    (hΘ : ∀ x ∈ Θ, ∃ w : AddUnits P,
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x)
    (N : ℕ) (hN : IsUnit (N : k)) :
    -- the map `P → Pᵍᵖ ⊗ ℚ`, `p ↦ 1 ⊗ p`
    let ι : P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
      (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom.comp
        Algebra.GrothendieckAddGroup.of
    -- the monoid `P' = P + (1/N)Θ`
    let P' : AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      AddMonoidHom.mrange ι ⊔ (Θ.comap (nsmulAddMonoidHom N)).toAddSubmonoid
    Etale (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (ι.codRestrict P' fun p ↦
        AddSubmonoid.mem_sup_left (AddMonoidHom.mem_mrange.2 ⟨p, rfl⟩))))) := by
  intro ι P'
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  by_cases hk : Subsingleton k
  · haveI := hk
    haveI : Subsingleton (AddMonoidAlgebra k P) := Module.subsingleton k _
    haveI : Subsingleton (AddMonoidAlgebra k P') := Module.subsingleton k _
    exact RingHom.Etale.of_bijective
      ⟨fun x y _ => Subsingleton.elim _ _, fun s => ⟨0, Subsingleton.elim _ _⟩⟩
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hN
    exact hk (subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hN))
  let Θ' := Θ.comap (nsmulAddMonoidHom N)
  let u : AddUnits P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
    (iotaHom P).comp (AddUnits.coeHom P)
  let Rg : AddSubgroup (AddUnits P) := Θ'.comap u
  let a : Rg →+ P := (AddUnits.coeHom P).comp Rg.subtype
  let c : Rg →+ Θ' := (u.comp Rg.subtype).codRestrict Θ' fun r => r.2
  let g : Θ' →+ P' := Θ'.subtype.codRestrict P' fun x => AddSubmonoid.mem_sup_right x.2
  have hdB : ∀ b : Θ', N • b ∈ c.range := by
    intro b
    have hb : N • (b : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ∈ Θ := b.2
    obtain ⟨w, hw⟩ := hΘ _ hb
    have hmem : u w ∈ Θ' := by
      show N • u w ∈ Θ
      have : u w = N • (b : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := hw
      rw [this]
      exact nsmul_mem hb N
    exact ⟨⟨w, hmem⟩, Subtype.ext hw⟩
  have hcinj : Function.Injective c := by
    intro r r' h
    have h1 : u r = u r' := congrArg Subtype.val h
    exact Subtype.ext (AddUnits.ext (iotaHom_injective h1))
  have hc : (AddMonoidAlgebra.mapDomainRingHom k c).Etale :=
    (AddMonoidAlgebra.finite_and_etale_mapDomain (k := k) c N hN hdB
      (Or.inl ⟨hcinj, finite_quotient_range Θ hΘ hN0 c hdB⟩)).2
  refine mapDomainRingHom_etale_of_pushout (R := Rg) a c _ g ?_ ?_ ?_ hc
  · intro r
    exact Subtype.ext rfl
  · intro s
    obtain ⟨y, hy, z, hz, hyz⟩ := AddSubmonoid.mem_sup.1 s.2
    obtain ⟨p, hp⟩ := AddMonoidHom.mem_mrange.1 hy
    exact ⟨p, ⟨z, hz⟩, Subtype.ext (by simp [g, hp, hyz])⟩
  · intro p q p' q' h
    have hV : ι p + (q : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) =
        ι p' + (q' : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := congrArg Subtype.val h
    have hxeq : (1 : ℚ) ⊗ₜ[ℤ] (Algebra.GrothendieckAddGroup.of p' -
        Algebra.GrothendieckAddGroup.of p) =
        (q : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) - q' := by
      rw [TensorProduct.tmul_sub]
      change ι p' - ι p = _
      rw [sub_eq_sub_iff_add_eq_add, add_comm (q : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P), hV]
    have hx : (1 : ℚ) ⊗ₜ[ℤ] (Algebra.GrothendieckAddGroup.of p' -
        Algebra.GrothendieckAddGroup.of p) ∈ Θ' := by
      rw [hxeq]
      exact Θ'.sub_mem q.2 q'.2
    obtain ⟨w, hw⟩ := exists_addUnit_of_mem Θ hΘ hN0 _ hx
    have hu : u w = (q : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) - q' := by
      rw [← hxeq, ← hw]
      rfl
    refine ⟨⟨w, ?_⟩, ?_, ?_⟩
    · show u w ∈ Θ'
      rw [hu]
      exact Θ'.sub_mem q.2 q'.2
    · apply Algebra.GrothendieckAddGroup.of_injective
      show Algebra.GrothendieckAddGroup.of p' = Algebra.GrothendieckAddGroup.of (p + (w : P))
      rw [map_add, hw]
      abel
    · refine Subtype.ext ?_
      show (q : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) = q' + u w
      rw [hu]
      abel

end MMP
