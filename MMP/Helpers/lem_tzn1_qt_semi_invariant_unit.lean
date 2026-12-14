module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_semi_invariant_unit`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_semi_invariant_unit` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_semi_invariant_unit

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Hom.group


attribute [local instance] Hom.group



noncomputable abbrev Tor (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

lemma presheaf_map_top_injective' {W : Scheme.{u}} (O : W.Opens) (hO : O = ⊤) :
    Function.Injective (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by
  subst hO
  have : (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this]
  intro x y h
  rw [op_id, W.presheaf.map_id] at h
  exact h



section orbit

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {R : Type u} [CommRing R] [Algebra k R] [ModObj (Tor k M) ((Spec (.of R)).asOver (Spec (.of k)))]

/-- The orbit morphism of a `k`-point. -/
noncomputable abbrev orbitMap
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of R)).asOver (Spec (.of k))) :
    Tor k M ⟶ (Spec (.of R)).asOver (Spec (.of k)) :=
  lift (𝟙 (Tor k M)) (toUnit (Tor k M) ≫ x) ≫
    ModObj.smul (M := Tor k M) (X := (Spec (.of R)).asOver (Spec (.of k)))

/-- The comorphism of the orbit morphism. -/
noncomputable def orbitComap
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of R)).asOver (Spec (.of k))) :
    R →+* AddMonoidAlgebra k M :=
  (Spec.preimage (orbitMap x).left : CommRingCat.of R ⟶ CommRingCat.of (AddMonoidAlgebra k M)).hom

lemma orbitMap_left_eq
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of R)).asOver (Spec (.of k))) :
    (orbitMap (M := M) x).left = Spec.map (CommRingCat.ofHom (orbitComap (M := M) x)) :=
  (Spec.map_preimage (orbitMap (M := M) x).left).symm


end orbit

section points

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The `k`-point of `Spec k[M]` given by a `k`-algebra map `k[M] → k`. -/
noncomputable def pointOfAlgHom (g : AddMonoidAlgebra k M →ₐ[k] k) :
    𝟙_ (Over (Spec (.of k))) ⟶ Tor k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) = 𝟙 (Spec (.of k))
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => g.commutes c))

lemma pointOfAlgHom_char (g : AddMonoidAlgebra k M →ₐ[k] k) (χ : M) :
    (pointOfAlgHom g).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M χ)) =
      (Scheme.ΓSpecIso (.of k)).inv (g (AddMonoidAlgebra.of' k M χ)) := by
  have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom))
    (AddMonoidAlgebra.of' k M χ))
  exact this.symm

/-- The `k`-algebra map `k[M] → k` sending the monomial `χ` to `u ^ l χ`. -/
noncomputable def charAlgHom (l : M →+ ℤ) (u : kˣ) : AddMonoidAlgebra k M →ₐ[k] k :=
  AddMonoidAlgebra.lift k k M
    ((Units.coeHom k).comp ((zpowersHom kˣ u).comp (AddMonoidHom.toMultiplicative l)))

lemma charAlgHom_of' (l : M →+ ℤ) (u : kˣ) (χ : M) :
    charAlgHom l u (AddMonoidAlgebra.of' k M χ) = ((u ^ l χ : kˣ) : k) := by
  simp [charAlgHom, AddMonoidAlgebra.of'_apply]

end points

section algebra

/-- The subring of `k[M]` of the elements supported in the submonoid `Γ`. -/
def suppSubring (k : Type*) [CommRing k] {M : Type*} [AddCommMonoid M]
    (Γ : AddSubmonoid M) : Subring (AddMonoidAlgebra k M) where
  carrier := {f | ∀ m ∈ f.coeff.support, m ∈ Γ}
  zero_mem' := by simp [AddMonoidAlgebra.coeff_zero]
  one_mem' := by
    classical
    intro m hm
    have : m = 0 := by
      have h1 : (1 : AddMonoidAlgebra k M) = AddMonoidAlgebra.single 0 1 := rfl
      rw [h1] at hm
      simpa using (Finsupp.support_single_subset (by simpa using hm))
    rw [this]; exact Γ.zero_mem
  add_mem' := by
    classical
    intro f g hf hg m hm
    rw [AddMonoidAlgebra.coeff_add] at hm
    rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
    · exact hf m h
    · exact hg m h
  neg_mem' := by
    intro f hf m hm
    refine hf m ?_
    simpa using hm
  mul_mem' := by
    classical
    intro f g hf hg m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hm)
    exact Γ.add_mem (hf a ha) (hg b hb)

lemma single_mem_suppSubring {k : Type*} [CommRing k] {M : Type*} [AddCommMonoid M]
    {Γ : AddSubmonoid M} {χ : M} (hχ : χ ∈ Γ) (c : k) :
    AddMonoidAlgebra.single χ c ∈ suppSubring k Γ := by
  classical
  intro m hm
  have := Finsupp.support_single_subset (by simpa using hm)
  rw [Finset.mem_singleton.1 this]
  exact hχ

/-- If a ring map `ψ : R → k[M]` lands in the elements supported on a submonoid `Γ`, has closed
image on spectra and takes a value `c e^χ` with `χ ∈ Γ` and `c ≠ 0`, then `-χ ∈ Γ`. -/
lemma neg_mem_of_isClosed_range {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
    {R : Type*} [CommRing R] (ψ : R →+* AddMonoidAlgebra k M) (Γ : AddSubmonoid M)
    (hψ : ∀ r, ψ r ∈ suppSubring k Γ)
    (hcl : IsClosed (Set.range (PrimeSpectrum.comap ψ)))
    {χ : M} (hχ : χ ∈ Γ) {r : R} {c : k} (hc : c ≠ 0)
    (hr : ψ r = AddMonoidAlgebra.single χ c) : -χ ∈ Γ := by
  classical
  by_contra hneg
  let S := suppSubring k Γ
  let ψ' : R →+* S := ψ.codRestrict S hψ
  let e : S := ⟨AddMonoidAlgebra.single χ 1, single_mem_suppSubring hχ 1⟩
  have hnu : ¬ IsUnit e := by
    rintro ⟨⟨a, b, hab, hba⟩, hae⟩
    have hae' : a = e := hae
    rw [hae'] at hab
    have h1 : AddMonoidAlgebra.single χ (1 : k) * (b : AddMonoidAlgebra k M) = 1 :=
      congrArg Subtype.val hab
    have h2 := AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (x := (b : AddMonoidAlgebra k M))
      (r := (1 : k)) (m := χ) (m₁ := 0) (-χ) (by
        intro m' _
        constructor
        · intro h; exact eq_neg_of_add_eq_zero_right h
        · intro h; rw [h]; simp)
    rw [h1] at h2
    have h3 : (1 : AddMonoidAlgebra k M).coeff 0 = 1 := by
      have : (1 : AddMonoidAlgebra k M) = AddMonoidAlgebra.single 0 1 := rfl
      rw [this]; simp
    rw [h3, one_mul] at h2
    apply hneg
    apply b.2
    rw [Finsupp.mem_support_iff, ← h2]
    exact one_ne_zero
  have hspan : Ideal.span {e} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact hnu
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hspan
  have he : e ∈ 𝔪 := hle (Ideal.subset_span rfl)
  haveI : 𝔪.IsPrime := h𝔪.isPrime
  let p : PrimeSpectrum R := ⟨𝔪.comap ψ', inferInstance⟩
  have hp : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
    rw [← hcl.closure_eq, PrimeSpectrum.closure_range_comap]
    intro a ha
    have : ψ' a = 0 := Subtype.ext (RingHom.mem_ker.1 ha)
    show ψ' a ∈ 𝔪
    rw [this]; exact 𝔪.zero_mem
  obtain ⟨q, hq⟩ := hp
  have hrp : r ∈ p.asIdeal := by
    show ψ' r ∈ 𝔪
    have : ψ' r = ⟨AddMonoidAlgebra.single 0 c, single_mem_suppSubring Γ.zero_mem c⟩ * e := by
      apply Subtype.ext
      show ψ r = _
      rw [hr]
      show _ = AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single χ 1
      rw [AddMonoidAlgebra.single_mul_single]; simp
    rw [this]
    exact 𝔪.mul_mem_left _ he
  rw [← hq] at hrp
  have hmem : ψ r ∈ q.asIdeal := hrp
  rw [hr] at hmem
  apply q.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have : (1 : AddMonoidAlgebra k M) = AddMonoidAlgebra.single (-χ) c⁻¹ *
      AddMonoidAlgebra.single χ c := by
    rw [AddMonoidAlgebra.single_mul_single]; simp [hc]; rfl
  rw [this]
  exact q.asIdeal.mul_mem_left _ hmem

/-- A subgroup of a free abelian group of finite rank which is killed by no nonzero functional
has finite index; otherwise some functional `M → ℤ` of value `1` vanishes on it. -/
lemma exists_hom_eq_one_of_not_finiteIndex {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (Γ : AddSubgroup M) (h : ¬ Γ.FiniteIndex) :
    ∃ l : M →+ ℤ, (∀ g ∈ Γ, l g = 0) ∧ ∃ m, l m = 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm b Γ.toIntSubmodule
  have hfin : ¬ Finite (M ⧸ Γ.toIntSubmodule) := by
    intro hf
    haveI : Finite (M ⧸ Γ) := hf
    exact h AddSubgroup.finiteIndex_of_finite_quotient
  have hrank : Module.finrank ℤ Γ.toIntSubmodule ≠ Module.finrank ℤ M := fun h' =>
    hfin (Submodule.finiteQuotientOfFreeOfRankEq _ h')
  have h1 : Module.finrank ℤ Γ.toIntSubmodule = n := by
    rw [Module.finrank_eq_card_basis snf.bN]; simp
  have h2 : Module.finrank ℤ M = Fintype.card (Module.Free.ChooseBasisIndex ℤ M) :=
    Module.finrank_eq_card_basis b
  have h3 : n < Fintype.card (Module.Free.ChooseBasisIndex ℤ M) := by
    have : n ≤ Fintype.card (Module.Free.ChooseBasisIndex ℤ M) := by
      simpa using Fintype.card_le_of_embedding snf.f
    rw [h1, h2] at hrank
    omega
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range snf.f := by
    by_contra hcon
    have hsurj : Function.Surjective snf.f := fun j => by
      by_contra hj
      exact hcon ⟨j, fun ⟨i, hi⟩ => hj ⟨i, hi⟩⟩
    have := Fintype.card_le_of_surjective _ hsurj
    simp at this
    omega
  refine ⟨(snf.bM.coord j).toAddMonoidHom, ?_, snf.bM j, ?_⟩
  · intro g hg
    have hg' : g ∈ Γ.toIntSubmodule := hg
    have e : g = ((∑ i, (snf.bN.repr ⟨g, hg'⟩) i • snf.bN i : Γ.toIntSubmodule) : M) :=
      (congrArg Subtype.val (snf.bN.sum_repr ⟨g, hg'⟩)).symm
    rw [e]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [snf.snf i]
    simp only [LinearMap.toAddMonoidHom_coe, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    rw [if_neg (fun h => hj ⟨i, h⟩)]
    simp
  · simp

end algebra

section finiteIndex

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- A subgroup of a free abelian group of finite rank whose group of characters-trivial points of
the torus is finite has finite index, over an infinite field. -/
lemma finiteIndex_of_finite_kernel [Infinite k] [Module.Free ℤ M] [Module.Finite ℤ M]
    (Γ : AddSubgroup M)
    (hfin : {t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M | ∀ χ ∈ Γ,
      t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M χ)) = 1}.Finite) :
    Γ.FiniteIndex := by
  by_contra h
  obtain ⟨l, hl, m0, hm0⟩ := exists_hom_eq_one_of_not_finiteIndex Γ h
  let F : {u : k // u ≠ 0} → (𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) :=
    fun u => pointOfAlgHom (charAlgHom l (Units.mk0 u.1 u.2))
  haveI : Infinite {u : k // u ≠ 0} :=
    ((Set.finite_singleton (0 : k)).infinite_compl).to_subtype
  have hval : ∀ (u : {u : k // u ≠ 0}) (χ : M),
      (pointOfAlgHom (charAlgHom l (Units.mk0 u.1 u.2))).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) =
      (Scheme.ΓSpecIso (.of k)).inv (((Units.mk0 u.1 u.2 ^ l χ : kˣ) : k)) := by
    intro u χ
    rw [pointOfAlgHom_char, charAlgHom_of']
  have hinj : Function.Injective F := by
    intro u u' huu
    have h1 := hval u m0
    have h2 := hval u' m0
    have h3 : (pointOfAlgHom (charAlgHom l (Units.mk0 u.1 u.2))).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M m0)) =
        (pointOfAlgHom (charAlgHom l (Units.mk0 u'.1 u'.2))).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M m0)) := by
      have : F u = F u' := huu
      exact congrArg (fun t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M =>
        t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M m0))) this
    rw [h1, h2, hm0] at h3
    have h4 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).1 h3
    apply Subtype.ext
    simpa using h4
  have hmem : ∀ u, F u ∈ {t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M | ∀ χ ∈ Γ,
      t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M χ)) = 1} := by
    intro u χ hχ
    show (pointOfAlgHom (charAlgHom l (Units.mk0 u.1 u.2))).left.appTop _ = 1
    rw [hval, hl χ hχ]
    simp
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

end finiteIndex

section assembly

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {R : Type u} [CommRing R] [Algebra k R] [ModObj (Tor k M) ((Spec (.of R)).asOver (Spec (.of k)))]

lemma algebraMap_mul_of' {k : Type*} [Field k] {M : Type*} [AddCommMonoid M]
    (c : k) (χ : M) :
    algebraMap k (AddMonoidAlgebra k M) c * AddMonoidAlgebra.of' k M χ =
      AddMonoidAlgebra.single χ c := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.smul_single]
  simp

lemma isDomain_Γ_unit' : IsDomain Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv


end assembly

end Helpers_lem_tzn1_qt_semi_invariant_unit
