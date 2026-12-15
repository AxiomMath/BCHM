module
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.SmoothBaseChange
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheafChart

/-!
# Normalized blow-ups of snc monomial ideals in an snc chart

Let `k` be a field, `B` a smooth `k`-variety, and `D_B = ∑_{s ∈ I} D_s` a reduced snc divisor on
`B`, where `I` is the set of prime components `D_s` of `D_B`. Let `A ⊆ ℕ^I` be finite, and let
`π_B : B_A → B` be the normalized blow-up of the monomial ideal sheaf
`𝓘_A = ∑_{a ∈ A} ∏_{s ∈ I} 𝓘_{D_s}^{a_s}`, where `𝓘_{D_s}` is the ideal sheaf of `D_s`. Let
`(q, b', z, i)` be an snc chart of `(B, D_B)` at `b ∈ B` in the sense of `IsSNCChart`: `q : V → B`
is étale, `b' ∈ V` is a point with `q(b') = b`, the functions `z_1, …, z_n` on `V` vanish at `b'`
and define a smooth morphism `z : V → 𝔸^n`, and `q⁻¹D_{i(j)}` is the zero locus of `z_j` for an
injection `i : {1, …, n} → I` with `b ∈ D_{i(j)}` for every `j`.

For a scheme `X` and an ideal sheaf `𝓙` on `X`, write `X_𝓙` for the normalized blow-up of `X` along
`𝓙`. Let `e_1*, …, e_n*` be the basis of `(ℤ^n)^*` dual to the standard basis of `ℤ^n`, let
`i^*A = {∑_j a_{i(j)} e_j* : a ∈ A}` be the pullback of `A` along `i`, let `I_{i^*A}` be the
monomial ideal of `i^*A` on `𝔸^n`, and let `(𝔸^n)_{I_{i^*A}} → 𝔸^n` be its normalized blow-up. Then
there is an étale morphism `Q : (𝔸^n)_{I_{i^*A}} ×_{𝔸^n} V → B_A` whose image is `π_B⁻¹(q(V))` and
with `π_B ∘ Q = q ∘ pr_V`, where `pr_V` is the projection to `V`.

The morphism `Q` is built from `exists_isPullback_normalizedBlowUp_comap_of_smooth`, which says
that normalized blow-ups commute with smooth base change. Since `q⁻¹𝓘_A · 𝒪_V = z⁻¹I_{i^*A} · 𝒪_V`,
applying it to `q` and to `z` gives isomorphisms
`B_A ×_B V ≅ V_{q⁻¹𝓘_A} = V_{z⁻¹I_{i^*A}} ≅ (𝔸^n)_{I_{i^*A}} ×_{𝔸^n} V` over `V`, and `Q` is their
composite followed by the projection `B_A ×_B V → B_A`.

## Main results

* `IsSNCChart.exists_etale_pullback_normalizedBlowUp_monomialIdeal`: there is an étale
  `Q : (𝔸^n)_{I_{i^*A}} ×_{𝔸^n} V → B_A` with `π_B ∘ Q = q ∘ pr_V` and image `π_B⁻¹(q(V))`.

## Implementation notes

* `𝔸^n` is the affine toric variety `X_{ℝ^n_{≥0}} = Spec k[P]` of the orthant
  `ℝ^n_{≥0} = {u | 0 ≤ ⟨u, e_j*⟩ for all j}`, where `P ⊆ (ℤ^n)^*` is the monoid `toricMonoid` of
  lattice points of its dual cone, so that `I_{i^*A}` is the monomial ideal `monomialIdeal` of
  `i^*A ⊆ P` and `(𝔸^n)_{I_{i^*A}}` is its normalized blow-up. The fibre product over `𝔸^n` is
  taken over Mathlib's `𝔸(ULift (Fin n); Spec k)`: the normalized blow-up is followed by the
  isomorphism `X_{ℝ^n_{≥0}} → 𝔸^n` given by the monomials `χ^{e_j*} ∈ k[P]`, and `z : V → 𝔸^n` is
  `AlgebraicGeometry.AffineSpace.homOfVector` of the functions `z_1, …, z_n`.
* The divisor `D_B` is a `Mori.Divisor B`, the index set `I` is its support, and `i` takes values
  in the prime divisors of that support containing `b`. The normalized blow-ups `π_B : B_A → B` and
  `(𝔸^n)_{I_{i^*A}} → X_{ℝ^n_{≥0}}` are `normalizedBlowUp`, which is formed under the assumption
  that every quasi-compact open of the blow-up has finitely many irreducible components;
  `IsSNCChart.exists_etale_pullback_normalizedBlowUp_monomialIdeal` assumes this for both
  blow-ups.
* `IsSNCChart.exists_etale_pullback_normalizedBlowUp_monomialIdeal` does not assume that `B` is
  smooth or that `D_B` is snc: since normalized blow-ups commute with smooth base change for every
  ideal sheaf, only that `q` is étale and `z` smooth is needed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section Orthant

/-- The orthant `ℝ^κ_{≥0}`. -/
private abbrev orthantSet (κ : Type) [Fintype κ] : Set (ℝ ⊗[ℤ] (κ → ℤ)) :=
  {u | ∀ l : κ, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj l)}

private theorem mem_toricMonoid_iff' {N : Type} [AddCommGroup N] {M : Type*} [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (ℝ ⊗[ℤ] N)) (m : M) :
    m ∈ toricMonoid ℝ p σ ↔ ∀ u ∈ σ, 0 ≤ pairingBaseChange ℝ p.flip u (1 ⊗ₜ m) := Iff.rfl

private theorem mem_orthantMonoid_iff' {κ : Type} [Fintype κ] [DecidableEq κ]
    (m : Module.Dual ℤ (κ → ℤ)) :
    m ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
      (orthantSet κ) ↔ ∀ l, 0 ≤ m (Pi.single l 1) := by
  rw [mem_toricMonoid_iff']
  refine ⟨fun H l => ?_, fun H u hu => ?_⟩
  · have := H (1 ⊗ₜ Pi.single l 1) (by
      intro l'
      by_cases h : l' = l <;> simp [Pi.single_apply, h])
    simpa using this
  · have hm : m = ∑ l, (m (Pi.single l 1)) • (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) := by
      apply (Pi.basisFun ℤ κ).ext
      intro i
      simp [Pi.single_apply]
    rw [hm, tmul_sum, map_sum]
    refine Finset.sum_nonneg fun l _ => ?_
    rw [TensorProduct.tmul_smul, map_zsmul]
    exact zsmul_nonneg (hu l) (H l)

private theorem of'_mem_supportedSubalgebra' {k : Type*} [CommSemiring k] {M : Type*}
    [AddCommMonoid M] (P : AddSubmonoid M) {q : M} (hq : q ∈ P) :
    AddMonoidAlgebra.of' k M q ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.coeff_single]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

private theorem single_mem_supportedSubalgebra' {k : Type*} [CommSemiring k] {M : Type*}
    [AddCommMonoid M] (P : AddSubmonoid M) {q : M} (hq : q ∈ P) :
    (AddMonoidAlgebra.single q 1 : AddMonoidAlgebra k M) ∈ supportedSubalgebra k P :=
  of'_mem_supportedSubalgebra' P hq

/-- The monomial map `c ↦ ∑ c_l e_l^*`. -/
private noncomputable def orthantGen' (κ : Type) [Fintype κ] :
    (κ →₀ ℕ) →+ Module.Dual ℤ (κ → ℤ) :=
  AddMonoidHom.mk' (fun c => ∑ l, ((c l : ℕ) : ℤ) • (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)))
    (fun c c' => by simp [add_smul, Finset.sum_add_distrib])

private theorem orthantGen_apply' (κ : Type) [Fintype κ] [DecidableEq κ] (c : κ →₀ ℕ) (l : κ) :
    orthantGen' κ c (Pi.single l 1) = (c l : ℤ) := by
  simp [orthantGen', Pi.single_apply]

private theorem orthantGen_injective' (κ : Type) [Fintype κ] [DecidableEq κ] :
    Function.Injective (orthantGen' κ) := by
  intro c c' h
  ext l
  have := congrArg (fun m : Module.Dual ℤ (κ → ℤ) => m (Pi.single l 1)) h
  simp only [orthantGen_apply'] at this
  exact_mod_cast this

private theorem orthantGen_surj' (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : Module.Dual ℤ (κ → ℤ))
    (hm : m ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ)) :
    ∃ c, orthantGen' κ c = m := by
  rw [mem_orthantMonoid_iff'] at hm
  refine ⟨Finsupp.equivFunOnFinite.symm fun l => (m (Pi.single l 1)).toNat, ?_⟩
  apply (Pi.basisFun ℤ κ).ext
  intro i
  simp only [Pi.basisFun_apply]
  rw [orthantGen_apply']
  simp [Int.toNat_of_nonneg (hm i)]

private theorem proj_mem_orthantMonoid' (κ : Type) [Fintype κ] [DecidableEq κ] (l : κ) :
    (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ) := by
  rw [mem_orthantMonoid_iff']
  intro l'
  by_cases h : l = l' <;> simp [Pi.single_apply, h]

/-- `k[t_l] → k[P_{ℝ^κ_{≥0}}]`, `t_l ↦ χ^{e_l^*}`. -/
private noncomputable def orthantAlgHom' (k : Type*) [CommRing k] (κ : Type) [Fintype κ]
    [DecidableEq κ] :
    MvPolynomial κ k →ₐ[k] supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ)) :=
  MvPolynomial.aeval fun l =>
    ⟨AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)),
      of'_mem_supportedSubalgebra' _ (proj_mem_orthantMonoid' κ l)⟩

private theorem orthantAlgHom_X' (k : Type*) [CommRing k] (κ : Type) [Fintype κ]
    [DecidableEq κ] (l : κ) :
    (orthantAlgHom' k κ (MvPolynomial.X l) : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
      AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) := by
  simp [orthantAlgHom']

private theorem orthantAlgHom_val' (k : Type*) [CommRing k] (κ : Type) [Fintype κ]
    [DecidableEq κ] (x : MvPolynomial κ k) :
    (orthantAlgHom' k κ x : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
      AddMonoidAlgebra.mapDomain (orthantGen' κ) x := by
  let g : MvPolynomial κ k →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ)) :=
    AddMonoidAlgebra.mapDomainAlgHom k k (orthantGen' κ)
  have := MvPolynomial.algHom_ext (f := (Subalgebra.val _).comp (orthantAlgHom' k κ)) (g := g)
    (fun l => by
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, orthantAlgHom_X']
      show _ = AddMonoidAlgebra.mapDomain (orthantGen' κ) (AddMonoidAlgebra.single _ _)
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.of'_apply]
      congr 1
      have : orthantGen' κ (Finsupp.single l 1) = LinearMap.proj l := by
        apply (Pi.basisFun ℤ κ).ext
        intro i
        simp only [Pi.basisFun_apply]
        rw [orthantGen_apply']
        by_cases h : l = i <;> simp [Pi.single_apply, h, Finsupp.single_apply]
      exact this.symm)
  exact AlgHom.congr_fun this x

private theorem orthantAlgHom_bijective' (k : Type*) [CommRing k] (κ : Type) [Fintype κ]
    [DecidableEq κ] : Function.Bijective (orthantAlgHom' k κ) := by
  classical
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have := congrArg Subtype.val hxy
    rw [orthantAlgHom_val', orthantAlgHom_val'] at this
    exact AddMonoidAlgebra.mapDomain_injective (orthantGen_injective' κ) this
  · rintro ⟨y, hy⟩
    have hy' : y ∈ AddMonoidAlgebra.supported k k
        ((toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
          (orthantSet κ) : AddSubmonoid _) : Set _) := hy
    let g : MvPolynomial κ k →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ)) :=
      AddMonoidAlgebra.mapDomainAlgHom k k (orthantGen' κ)
    have hle : AddMonoidAlgebra.supported k k
        ((toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
          (orthantSet κ) : AddSubmonoid _) : Set _) ≤ LinearMap.range g.toLinearMap := by
      rw [AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨c, rfl⟩ := orthantGen_surj' κ t ht
      refine ⟨AddMonoidAlgebra.single c 1, ?_⟩
      show AddMonoidAlgebra.mapDomain (orthantGen' κ) (AddMonoidAlgebra.single c 1) = _
      rw [AddMonoidAlgebra.mapDomain_single]
    obtain ⟨x, hx⟩ := hle hy'
    refine ⟨x, Subtype.ext ?_⟩
    rw [orthantAlgHom_val']
    exact hx

/-- The identification `X_{ℝ^κ_{≥0}} → 𝔸^κ` through the coordinates `χ^{e_l^*}`. -/
private noncomputable abbrev thetaOrth (k : Type u) [Field k] (κ : Type) [Fintype κ]
    [DecidableEq κ] :
    affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ) ⟶
      𝔸(ULift.{u} κ; Spec (.of k)) :=
  AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
    (fun j : ULift.{u} κ => (Scheme.ΓSpecIso _).inv
      ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1,
        single_mem_supportedSubalgebra' _ (proj_mem_orthantMonoid' κ j.down)⟩)

private lemma thetaOrth_eq (k : Type u) [Field k] (κ : Type) [Fintype κ] [DecidableEq κ] :
    thetaOrth k κ = Spec.map (CommRingCat.ofHom
      (((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)).toRingHom)) ≫
      (AffineSpace.SpecIso (ULift.{u} κ) (.of k)).inv := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact (AlgHom.commutes ((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)) x).symm
  · intro i
    rw [AffineSpace.homOfVector_appTop_coord]
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [AffineSpace.SpecIso_inv_appTop_coord]
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)).toRingHom))
    have h2 := congrArg (fun F => F.hom (MvPolynomial.X i)) this
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    erw [← h2]
    congr 1
    apply Subtype.ext
    simp [orthantAlgHom_X']

private lemma isIso_thetaOrth (k : Type u) [Field k] (κ : Type) [Fintype κ] [DecidableEq κ] :
    IsIso (thetaOrth k κ) := by
  rw [thetaOrth_eq]
  have hb : Function.Bijective
      (((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)).toRingHom) :=
    (orthantAlgHom_bijective' k κ).comp (MvPolynomial.renameEquiv k Equiv.ulift).bijective
  haveI : IsIso (Spec.map (CommRingCat.ofHom
      (((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)).toRingHom))) :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
      (RingEquiv.ofBijective _ hb)).hom))
  infer_instance

end Orthant

/-- The inverse image of an ideal of global sections of an affine scheme. -/
private theorem comap_ofIdealTop_aux {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).comap f =
      Scheme.IdealSheafData.ofIdealTop (I.map f.appTop.hom) := by
  have map_ideal_top : ∀ K : X.IdealSheafData,
      Scheme.IdealSheafData.equivOfIsAffine (K.map f) =
        (Scheme.IdealSheafData.equivOfIsAffine K).comap f.appTop.hom := by
    intro K
    rw [Scheme.IdealSheafData.equivOfIsAffine_apply, Scheme.IdealSheafData.equivOfIsAffine_apply,
      Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    rfl
  apply le_antisymm
  · rw [(Scheme.IdealSheafData.map_gc f).le_iff_le]
    rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := Y)), map_ideal_top]
    simp only [OrderRingIso.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact Ideal.le_comap_map
  · rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := X))]
    simp only [OrderRingIso.apply_symm_apply, RingEquiv.apply_symm_apply]
    rw [Ideal.map_le_iff_le_comap]
    have h := Scheme.IdealSheafData.le_map_comap (J := Scheme.IdealSheafData.ofIdealTop I) (f := f)
    have h2 := (map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := Y))).2 h
    rw [map_ideal_top, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h2
    simpa using h2

private theorem range_comp_iso_aux {X Y Z : Scheme.{u}} (g : X ⟶ Y) [IsIso g] (h : Y ⟶ Z) :
    Set.range (g ≫ h).base = Set.range h.base := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have : Function.Surjective g.base := (inferInstance : Surjective g).surj
  rw [Set.range_eq_univ.2 this, Set.image_univ]

/-- For `e : Fin n → ι` and finite `A ⊆ ℕ^ι`, the image of the monomial ideal of
`e^*A = {∑_j a_{e(j)} e_j* : a ∈ A} ⊆ (ℤ^n)^*` under a ring map sending each character `χ^{e_j*}`
to `z_j` is generated by the monomials `∏_j z_j^{a_{e(j)}}` for `a ∈ A`. -/
private theorem map_monomialIdeal_aux {k : Type u} [Field k] {n : ℕ} {ι : Type*} {R : Type*}
    [CommRing R] (e : Fin n → ι) (z : Fin n → R)
    (Fh : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (orthantSet (Fin n))) →+* R)
    (hcoord : ∀ (j : Fin n) h, Fh ⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, h⟩ = z j)
    (A : Finset (ι → ℕ)) :
    Ideal.map Fh (monomialIdeal k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (orthantSet (Fin n)))
      ((fun a : ι → ℕ ↦ ∑ j : Fin n, (a (e j) : ℤ) •
        (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ)) '' (A : Set (ι → ℕ)))) =
    Ideal.span ((fun a : ι → ℕ ↦ ∏ j, z j ^ a (e j)) '' (A : Set (ι → ℕ))) := by
  classical
  have hmem : ∀ a : ι → ℕ, (∑ j : Fin n, (a (e j) : ℤ) •
      (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ)) ∈ toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (orthantSet (Fin n)) := by
    intro a
    rw [mem_orthantMonoid_iff']
    intro l
    simp [Pi.single_apply]
  have core : ∀ a : ι → ℕ, Fh ⟨AddMonoidAlgebra.of' k _ (∑ j : Fin n,
      (a (e j) : ℤ) • (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ)),
      of'_mem_supportedSubalgebra' _ (hmem a)⟩ = ∏ j, z j ^ a (e j) := by
    intro a
    have hprod : (⟨AddMonoidAlgebra.of' k _ (∑ j : Fin n,
      (a (e j) : ℤ) • (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ)),
      of'_mem_supportedSubalgebra' _ (hmem a)⟩ : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (orthantSet (Fin n)))) = ∏ j : Fin n, (⟨AddMonoidAlgebra.single
          (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)) 1,
          single_mem_supportedSubalgebra' _ (proj_mem_orthantMonoid' (Fin n) j)⟩ :
          supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (orthantSet (Fin n)))) ^ a (e j) := by
      apply Subtype.ext
      push_cast
      simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.prod_single, one_pow, Finset.prod_const_one]
      congr 1
    rw [hprod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, hcoord]
  rw [monomialIdeal, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨m, ⟨a, ha, rfl⟩, hm⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    show ∏ j, z j ^ a (e j) = Fh y
    rw [← core a]
    congr 1
    exact Subtype.ext hm
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨AddMonoidAlgebra.of' k _ (∑ j : Fin n,
      (a (e j) : ℤ) • (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ)),
      of'_mem_supportedSubalgebra' _ (hmem a)⟩, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, core a⟩

/-- For an étale `q : V ⟶ B`, a smooth `z' : V ⟶ T`, an isomorphism `θ : T ⟶ W` and ideal sheaves
`I` on `B` and `J` on `T` with `q⁻¹I = z'⁻¹J`, there is an étale morphism `Q` from the pullback of
the normalized blow-up of `T` along `J` by `z' ≫ θ` to the normalized blow-up of `B` along `I`,
lying over `q`, whose image is the preimage of the range of `q`. -/
private theorem exists_etale_aux {B V T W : Scheme.{u}} (θ : T ⟶ W) [IsIso θ] (zW : V ⟶ W)
    (z' : V ⟶ T) [Smooth z'] (hz : z' ≫ θ = zW) (q : V ⟶ B) [Etale q]
    (I : B.IdealSheafData) (J : T.IdealSheafData) (hIJ : I.comap q = J.comap z')
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    (hJ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) :
    ∃ Q : pullback (normalizedBlowUp J hJ ≫ θ) zW ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI,
      Etale Q ∧ Q ≫ normalizedBlowUp I hI = pullback.snd _ _ ≫ q ∧
        Set.range Q.base = (normalizedBlowUp I hI).base ⁻¹' Set.range q.base := by
  subst hz
  have hflat := MMP.Resolution.isPullback_canonicalLift_blowUpToBase_of_flat I q
  haveI : Smooth (MMP.Resolution.canonicalLift q I) :=
    MorphismProperty.of_isPullback (P := @Smooth) hflat.flip inferInstance
  have hIq := finite_irreducibleComponents_of_smooth (MMP.Resolution.canonicalLift q I) hI
  obtain ⟨φ₁, h₁⟩ := exists_isPullback_normalizedBlowUp_comap_of_smooth I q hI hIq
  have h₂' : ∃ φ₂ : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (I.comap q)) hIq ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ,
      IsPullback φ₂ (normalizedBlowUp (I.comap q) hIq) (normalizedBlowUp J hJ) z' := by
    have : ∀ (K : V.IdealSheafData)
        (hK : ∀ U : (blowUp K).Opens, IsCompact (U : Set (blowUp K)) →
          (irreducibleComponents U).Finite), K = J.comap z' →
        ∃ φ₂ : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp K) hK ⟶
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ,
        IsPullback φ₂ (normalizedBlowUp K hK) (normalizedBlowUp J hJ) z' := by
      intro K hK hKJ
      subst hKJ
      exact exists_isPullback_normalizedBlowUp_comap_of_smooth J z' hJ hK
    exact this _ hIq hIJ
  obtain ⟨φ₂, h₂⟩ := h₂'
  have h₃ : IsPullback φ₂ (normalizedBlowUp (I.comap q) hIq) (normalizedBlowUp J hJ ≫ θ)
      (z' ≫ θ) :=
    (IsPullback.of_isLimit (pullbackIsPullbackOfCompMono _ _ θ)).of_iso h₂.isoPullback.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  let e := h₃.isoPullback
  refine ⟨e.inv ≫ φ₁, ?_, ?_, ?_⟩
  · haveI : Etale φ₁ := MorphismProperty.of_isPullback (P := @Etale) h₁.flip inferInstance
    infer_instance
  · rw [Category.assoc, h₁.w, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq]
    exact (h₃.isoPullback_hom_snd).symm
  · have hr : Set.range φ₁.base = (normalizedBlowUp I hI).base ⁻¹' Set.range q.base := by
      have h4 : h₁.isoPullback.hom ≫ pullback.fst (normalizedBlowUp I hI) q = φ₁ :=
        h₁.isoPullback_hom_fst
      rw [← h4, range_comp_iso_aux, Scheme.Pullback.range_fst]
    rw [range_comp_iso_aux, hr]

/-- Let `(q, b', z, i)` be an snc chart of `(B, D)` at `b` with `n` coordinates,
`A ⊆ ℕ^{D.support}` finite, and `π_B : B_A ⟶ B` the normalized blow-up of
`𝓘_A = ∑_{a ∈ A} ∏_{E ∈ D.support} 𝓘_E^{a_E}`, where `𝓘_E` is the ideal sheaf of `E`. Let
`e_1*, …, e_n*` be the coordinate functionals on `ℤ^n`, and `(𝔸^n)_{I_{i^*A}} ⟶ 𝔸^n` the normalized
blow-up of the monomial ideal `I_{i^*A}` of `i^*A = {∑_j a_{i(j)} e_j* : a ∈ A}` on the affine
toric variety `𝔸^n = X_{ℝ^n_{≥0}}` of the orthant `ℝ^n_{≥0}`. Then there is an étale morphism
`Q : (𝔸^n)_{I_{i^*A}} ×_{𝔸^n} V ⟶ B_A` with image `π_B⁻¹(q(V))` and `π_B ∘ Q = q ∘ pr_V`, where
`pr_V` is the projection to `V`. -/
@[mmp "lem_tsr_ak_base_chart"]
public theorem IsSNCChart.exists_etale_pullback_normalizedBlowUp_monomialIdeal
    {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {D : Divisor B} {b : B}
    {V : Scheme.{u}} {q : V ⟶ B} {b' : V} {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hc : IsSNCChart sB D b q b' z i) (A : Finset (D.support → ℕ))
    (hI : ∀ U : (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A)).Opens,
      IsCompact (U : Set (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A))) →
      (irreducibleComponents U).Finite)
    (hI' : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
          {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
            (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
            (1 ⊗ₜ LinearMap.proj j)})))).inv.hom
          (monomialIdeal k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
            {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
              (1 ⊗ₜ LinearMap.proj j)})
            ((fun a : D.support → ℕ ↦ ∑ j : Fin n, (a ⟨(i j).1, (i j).2.1⟩ : ℤ) •
              (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ)) '' (A : Set (D.support → ℕ))))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite) :
    ∃ Q : pullback
        (normalizedBlowUp _ hI' ≫
          AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
            (fun j : ULift.{u} (Fin n) =>
              (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
                classical
                rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
                rw [AddMonoidAlgebra.coeff_single]
                refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
                simp only [Finset.coe_singleton, Set.singleton_subset_iff]
                exact fun _ hu => hu j.down⟩))
        (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down) ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI,
      Etale Q ∧ Q ≫ normalizedBlowUp _ hI = pullback.snd _ _ ≫ q ∧
        Set.range Q.base = (normalizedBlowUp _ hI).base ⁻¹' Set.range q.base := by
  classical
  haveI := hc.isAffine
  haveI := hc.etale
  haveI : IsIso (thetaOrth k (Fin n)) := isIso_thetaOrth k (Fin n)
  haveI : Smooth (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down) :=
    hc.smooth
  let z' : V ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (orthantSet (Fin n)) :=
    AffineSpace.homOfVector (q ≫ sB) (fun j : ULift.{u} (Fin n) ↦ z j.down) ≫
      inv (thetaOrth k (Fin n))
  haveI : Smooth z' := inferInstance
  have hz : z' ≫ thetaOrth k (Fin n) =
      AffineSpace.homOfVector (q ≫ sB) (fun j : ULift.{u} (Fin n) ↦ z j.down) := by
    simp [z']
  have hcoord : ∀ (j : Fin n) h, z'.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
      (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (orthantSet (Fin n)))))).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, h⟩) = z j := by
    intro j h
    have h1 := congrArg (fun F => F.appTop.hom (AffineSpace.coord (Spec (.of k)) (ULift.up j))) hz
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, thetaOrth,
      AffineSpace.homOfVector_appTop_coord] at h1
    exact h1
  refine exists_etale_aux (thetaOrth k (Fin n)) _ z' hz q _ _ ?_ hI hI'
  rw [hc.comap_monomialIdealSheaf A, comap_ofIdealTop_aux, Ideal.map_map]
  exact congrArg Scheme.IdealSheafData.ofIdealTop
    (map_monomialIdeal_aux (fun j : Fin n => (⟨(i j).1, (i j).2.1⟩ : D.support)) z _ hcoord A).symm

end MMP
