module
public import MMP.Formalized.def_tzn1_toroidal_chart
public import MMP.Formalized.lem_tzn1_cb_monomial_center_derivations_twisted_uniqueness

/-!
# Chart derivations of a chart with an extra monoid direction

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of a `B`-scheme
`(W, D_W, f)` over a field `k`, with `φ : U ⟶ W` and `ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Let
`Γ ⊆ Qᵍᵖ × ℤ` be a submonoid with `Γᵍᵖ = Qᵍᵖ × ℤ` and `Q × {0} ⊆ Γ`, and `θ' : ℕ^r → Γ` with
`θ'(e_i) = (θ(e_i), 0)`. Write `G = Qᵍᵖ / θᵍᵖ(ℤ^r)` and `G' = Γᵍᵖ / θ'ᵍᵖ(ℤ^r)`.

(a) If `ℓ_1, …, ℓ_d` is a basis of `Hom_ℤ(G, k)`, then `ℓ'_0 = pr_2` and `ℓ'_i = ℓ_i ∘ pr_1`
descend to `G'` and form a basis of `Hom_ℤ(G', k)`.

(b) Let `ψ' : U' ⟶ M' = V ×_{𝔸^r} 𝔸_Γ × 𝔸^m` and `h : U' ⟶ U` be morphisms with
`h^* χ^q = χ^{(q,0)}` and `h^* z_j = z_j`, and give `U'` the structure morphism `f ∘ φ ∘ h`.
If `∂_j, δ_i` are derivations of `𝒪_U` relative to `B` with `∂_j(z_k) = δ_{jk}`, `∂_j(χ^q) = 0`,
`δ_i(χ^q) = ℓ_i(q) χ^q`, `δ_i(z_k) = 0`, and `∂'_j, δ'_0, …, δ'_d` are derivations of `𝒪_{U'}`
relative to `B` with `∂'_j(z_k) = δ_{jk}`, `∂'_j(χ^γ) = 0`, `δ'_i(χ^γ) = ℓ'_i(γ) χ^γ`,
`δ'_i(z_k) = 0`, then `∂'_j ∘ h^* = h^* ∘ ∂_j`, `δ'_i ∘ h^* = h^* ∘ δ_i` for `i ≥ 1` and
`δ'_0 ∘ h^* = 0` on all local sections of `𝒪_U`.

## Main results

* `ToroidalChartOverBase.d_app_eq_app_d_of_extraDirection`: parts (a) and (b), as a conjunction.

## Implementation notes

* `Γ` is an `AddSubmonoid` of `Qᵍᵖ × ℤ`, as `modelMonoid` is; `Γᵍᵖ = Qᵍᵖ × ℤ` is the bijectivity
  of `Algebra.GrothendieckAddGroup.lift Γ.subtype`, the form given by
  `isToricAddMonoid_modelMonoid`.
* Part (a) is stated as the existence of a basis `ℓ'` of `G' →+ k`, indexed by `Option ι`, with
  `ℓ' none (γ) = γ.2` and `ℓ' (some i) (γ) = ℓ_i(γ.1)` for `γ ∈ Γ`; since the classes of
  elements of `Γ` generate `G'`, these values determine `ℓ'`.
* In part (b) the eigenvalues of the `δ'_i` are written out through `ℓ`, so (b) does not refer to
  the basis `ℓ'` of (a).
* Of the second chart `(V, u, Γ, θ', m, φ', ψ')` of `(W', D_{W'}, f')` only the morphism `ψ'` to
  the model and the structure morphism `f' ∘ φ'` of `U'` enter. The latter is any `g' : U' ⟶ B`
  with `f ∘ φ ∘ h = g'`, and the toric and étaleness conditions on the second chart are not
  needed.
* A derivation of `𝒪_U` relative to `B` is a `PresheafOfModulesOfCommRing.Derivation` relative to
  `(φ ≫ f).c`, as in `ToroidalChartOverBase.exists_derivation_eq_sum_coord_add_sum`; it kills the
  pullbacks of sections of `𝒪_B`, hence is `k`-linear. The functions `χ^q`, `z_j` and the
  constants are spelled as in `ToroidalChartOverBase.exists_derivation_eq_sum_coord_add_sum`. The
  base field `k` is arbitrary, not only `ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

noncomputable section

namespace ChartLiftAux

open Algebra in
private theorem lift_of_apply' {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (x : M →+ G)
    (m : M) : GrothendieckAddGroup.lift x (GrothendieckAddGroup.of m) = x m := by
  have := Equiv.symm_apply_apply (GrothendieckAddGroup.lift (M := M) (G := G)) x
  rw [GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

/-- Homomorphisms from a quotient `A' / H'` with `A' ≅ A × ℤ`, `H' ≅ H × 0`. -/
private theorem exists_linearEquiv_hom_quotient_prod {k : Type*} [Field k]
    {A' A : Type*} [AddCommGroup A'] [AddCommGroup A] (H' : AddSubgroup A') (H : AddSubgroup A)
    (σ : A' ≃+ A × ℤ) (h1 : ∀ x ∈ H, σ.symm (x, 0) ∈ H')
    (h2 : ∀ y ∈ H', (σ y).1 ∈ H ∧ (σ y).2 = 0) :
    ∃ e : ((A' ⧸ H') →+ k) ≃ₗ[k] ((A ⧸ H) →+ k) × k,
      (∀ (p : ((A ⧸ H) →+ k) × k) (x : A'), e.symm p (QuotientAddGroup.mk x) =
        p.1 (QuotientAddGroup.mk (σ x).1) + p.2 * (((σ x).2 : ℤ) : k)) := by
  let Φ1 : ((A' ⧸ H') →+ k) → ((A ⧸ H) →+ k) :=
    fun φ => QuotientAddGroup.lift H (((φ.comp (QuotientAddGroup.mk' H')).comp
      σ.symm.toAddMonoidHom).comp (AddMonoidHom.inl _ ℤ)) (by
        intro x hx
        rw [AddMonoidHom.mem_ker]
        simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe, QuotientAddGroup.mk'_apply, AddMonoidHom.inl_apply]
        rw [(QuotientAddGroup.eq_zero_iff _).2 (h1 x hx), map_zero])
  let Ψ : ((A ⧸ H) →+ k) × k → ((A' ⧸ H') →+ k) :=
    fun p => QuotientAddGroup.lift H'
      ((p.1.comp (QuotientAddGroup.mk' H)).comp
        ((AddMonoidHom.fst _ ℤ).comp σ.toAddMonoidHom) +
        p.2 • (Int.castAddHom k).comp ((AddMonoidHom.snd _ ℤ).comp σ.toAddMonoidHom)) (by
        intro y hy
        rw [AddMonoidHom.mem_ker]
        obtain ⟨a, b⟩ := h2 y hy
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
          QuotientAddGroup.mk'_apply, AddMonoidHom.smul_apply, b]
        rw [(QuotientAddGroup.eq_zero_iff _).2 a, map_zero]
        simp)
  have hΨ : ∀ p x, Ψ p (QuotientAddGroup.mk x) =
      p.1 (QuotientAddGroup.mk (σ x).1) + p.2 * (((σ x).2 : ℤ) : k) := by
    intro p x
    change p.1 (QuotientAddGroup.mk (σ x).1) + p.2 • ((Int.castAddHom k) (σ x).2) = _
    rw [smul_eq_mul]; simp
  have hΦ1 : ∀ φ q, Φ1 φ (QuotientAddGroup.mk q) =
      φ (QuotientAddGroup.mk (σ.symm (q, 0))) := fun _ _ => rfl
  have extQ : ∀ (f g : (A ⧸ H) →+ k),
      (∀ q, f (QuotientAddGroup.mk q) = g (QuotientAddGroup.mk q)) → f = g :=
    fun f g h => AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x h
  have extΓ : ∀ (f g : (A' ⧸ H') →+ k),
      (∀ q, f (QuotientAddGroup.mk q) = g (QuotientAddGroup.mk q)) → f = g :=
    fun f g h => AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x h
  have hdec : ∀ p : A × ℤ,
      σ.symm p = σ.symm (p.1, 0) + p.2 • σ.symm (0, 1) := by
    intro p
    rw [← map_zsmul, ← map_add]
    congr 1
    ext <;> simp
  let e : ((A' ⧸ H') →+ k) ≃ₗ[k] ((A ⧸ H) →+ k) × k :=
    { toFun := fun φ => (Φ1 φ, φ (QuotientAddGroup.mk (σ.symm (0, 1))))
      map_add' := fun φ ψ => by
        refine Prod.ext (extQ _ _ fun q => ?_) rfl
        simp [hΦ1]
      map_smul' := fun c φ => by
        refine Prod.ext (extQ _ _ fun q => ?_) rfl
        simp [hΦ1]
      invFun := Ψ
      left_inv := fun φ => by
        refine extΓ _ _ fun x => ?_
        rw [hΨ]
        simp only [hΦ1]
        conv_rhs => rw [← σ.symm_apply_apply x, hdec (σ x)]
        simp [map_add, zsmul_eq_mul, mul_comm]
      right_inv := fun p => by
        refine Prod.ext (extQ _ _ fun q => ?_) ?_
        · simp [hΦ1, hΨ]
        · simp [hΨ] }
  exact ⟨e, hΨ⟩

open Algebra in
private theorem exists_basis_extraDirection {k : Type*} [Field k] {Λ Q : Type*} [AddCommMonoid Λ]
    [AddCommMonoid Q] (θ : Λ →+ Q) (Γ : AddSubmonoid (GrothendieckAddGroup Q × ℤ))
    (hΓ : Function.Bijective (GrothendieckAddGroup.lift Γ.subtype))
    (θ' : Λ →+ Γ)
    (hθ' : ∀ l, (θ' l : GrothendieckAddGroup Q × ℤ) = (GrothendieckAddGroup.of (θ l), 0))
    {ι : Type*}
    (ℓ : Module.Basis ι k ((GrothendieckAddGroup Q ⧸
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)).range) →+ k)) :
    ∃ ℓ' : Module.Basis (Option ι) k ((GrothendieckAddGroup Γ ⧸
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Γ)).comp θ')).range) →+ k),
      (∀ γ : Γ, ℓ' none (QuotientAddGroup.mk (GrothendieckAddGroup.of γ)) =
        (((γ : GrothendieckAddGroup Q × ℤ).2 : ℤ) : k)) ∧
      ∀ (i : ι) (γ : Γ), ℓ' (some i) (QuotientAddGroup.mk (GrothendieckAddGroup.of γ)) =
        ℓ i (QuotientAddGroup.mk (γ : GrothendieckAddGroup Q × ℤ).1) := by
  let σ : GrothendieckAddGroup Γ ≃+ GrothendieckAddGroup Q × ℤ :=
    AddEquiv.ofBijective (GrothendieckAddGroup.lift Γ.subtype) hΓ
  have hσof : ∀ γ : Γ, σ (GrothendieckAddGroup.of γ) = (γ : GrothendieckAddGroup Q × ℤ) :=
    fun γ => lift_of_apply' Γ.subtype γ
  have F : ∀ g, σ (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Γ)).comp θ') g) =
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ) g, 0) := by
    intro g
    have : (σ : GrothendieckAddGroup Γ →+ _).comp
        (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Γ)).comp θ')) =
        (AddMonoidHom.inl _ ℤ).comp
        (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) := by
      refine GrothendieckAddGroup.lift.symm.injective ?_
      simp only [GrothendieckAddGroup.lift_symm_apply]
      refine AddMonoidHom.ext fun l => ?_
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_coe]
      rw [lift_of_apply', lift_of_apply']
      simp only [AddMonoidHom.comp_apply]
      rw [hσof, hθ']
      rfl
    exact DFunLike.congr_fun this g
  obtain ⟨e, he⟩ := exists_linearEquiv_hom_quotient_prod (k := k)
    (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Γ)).comp θ')).range
    (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)).range σ
    (by
      rintro _ ⟨g, rfl⟩
      exact ⟨g, σ.eq_symm_apply.2 (F g)⟩)
    (by
      rintro _ ⟨g, rfl⟩
      rw [F g]
      exact ⟨⟨g, rfl⟩, rfl⟩)
  let b : Module.Basis (Option ι) k (((GrothendieckAddGroup Q ⧸
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)).range) →+ k) × k) :=
    (ℓ.prod (Module.Basis.singleton PUnit.{1} k)).reindex (Equiv.optionEquivSumPUnit ι).symm
  refine ⟨b.map e.symm, ?_, ?_⟩
  · intro γ
    rw [Module.Basis.map_apply, he, hσof]
    simp [b]
  · intro i γ
    rw [Module.Basis.map_apply, he, hσof]
    simp [b]

/-- The projection `M → V` of the model `M = 𝔸^n_{V ×_{𝔸^r} 𝔸_Q}` to the base chart. -/
private abbrev prV {A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}} (a : Vs ⟶ Spec A0)
    (n : Type u) : 𝔸(n; pullback a (Spec.map β)) ⟶ Vs :=
  (𝔸(n; pullback a (Spec.map β)) ↘ _) ≫ pullback.fst a (Spec.map β)

/-- The projection `M → 𝔸_Q` of the model `M = 𝔸^n_{V ×_{𝔸^r} 𝔸_Q}`. -/
private abbrev prQ {A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}} (a : Vs ⟶ Spec A0)
    (n : Type u) : 𝔸(n; pullback a (Spec.map β)) ⟶ Spec AQ :=
  (𝔸(n; pullback a (Spec.map β)) ↘ _) ≫ pullback.snd a (Spec.map β)

private theorem eq_of_comp_spec_map_injective {R S T : CommRingCat.{u}} (ι : S ⟶ T)
    (hι : Function.Injective ι) {f g : Spec S ⟶ Spec R}
    (h : Spec.map ι ≫ f = Spec.map ι ≫ g) : f = g := by
  obtain ⟨p, rfl⟩ : ∃ p, f = Spec.map p := ⟨Spec.preimage f, (Spec.map_preimage f).symm⟩
  obtain ⟨q, rfl⟩ : ∃ q, g = Spec.map q := ⟨Spec.preimage g, (Spec.map_preimage g).symm⟩
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have h' := Spec.map_inj.1 h
  congr 1
  ext x
  exact hι (by simpa using congrArg (fun φ => φ x) (congrArg CommRingCat.Hom.hom h'))

private theorem isAffineHom_prV {A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) : IsAffineHom (prV β a n) := by
  have h1 : IsAffineHom (pullback.fst a (Spec.map β)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback a (Spec.map β)).flip inferInstance
  infer_instance

private theorem fromSpec_appTop' {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) :
    hU.fromSpec.appTop =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ (Scheme.ΓSpecIso Γ(X, U)).inv := by
  have := hU.fromSpec_app_of_le ⊤ le_top
  refine this.trans ?_
  have h : (Spec Γ(X, U)).presheaf.map
      (homOfLE (show (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ ⊤ from le_top)).op = 𝟙 _ := by
    have e : homOfLE (show (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ ⊤ from le_top) = 𝟙 _ :=
      rfl
    rw [e]; simp
  erw [h, Category.comp_id]
  rfl

/-- Generation: over an affine open `Y` of `V`, a subring of the sections of
`M = 𝔸^n_{V ×_{𝔸^r} 𝔸_Q}` over the preimage of `Y` which contains the pullbacks of sections of `Y`
and of `k[Q]` and the coordinates is everything. -/
private theorem subring_eq_top {A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (Y : Vs.Opens) (hY : IsAffineOpen Y)
    (T : Subring Γ(𝔸(n; pullback a (Spec.map β)), prV β a n ⁻¹ᵁ Y))
    (h1 : ∀ r : Γ(Vs, Y), (prV β a n).app Y r ∈ T)
    (h2 : ∀ x : AQ, (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op
      ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x)) ∈ T)
    (h3 : ∀ i : n, (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op
      (AffineSpace.coord _ i) ∈ T) : T = ⊤ := by
  haveI := isAffineHom_prV β a n
  have hY' : IsAffineOpen (prV β a n ⁻¹ᵁ Y) := IsAffineHom.isAffine_preimage _ hY
  let Inc : CommRingCat.of T ⟶ Γ(𝔸(n; pullback a (Spec.map β)), prV β a n ⁻¹ᵁ Y) :=
    CommRingCat.ofHom T.subtype
  have hInc : Function.Injective Inc := Subtype.val_injective
  let rV : Γ(Vs, Y) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (((prV β a n).app Y).hom.codRestrict T h1)
  let fQ : AQ ⟶ Γ(𝔸(n; pullback a (Spec.map β)), prV β a n ⁻¹ᵁ Y) :=
    (Scheme.ΓSpecIso AQ).inv ≫ (prQ β a n).appTop ≫
      (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op
  let rQ : AQ ⟶ CommRingCat.of T := CommRingCat.ofHom (fQ.hom.codRestrict T h2)
  have hrV : rV ≫ Inc = (prV β a n).app Y := rfl
  have hrQ : rQ ≫ Inc = fQ := rfl
  let j := hY'.fromSpec
  have hj1 : Spec.map ((prV β a n).app Y) ≫ hY.fromSpec = j ≫ prV β a n := by
    rw [Scheme.Hom.app_eq_appLE]
    exact IsAffineOpen.SpecMap_appLE_fromSpec _ hY hY' le_rfl
  let g1 : Spec (CommRingCat.of T) ⟶ Vs := Spec.map rV ≫ hY.fromSpec
  let g2 : Spec (CommRingCat.of T) ⟶ Spec AQ := Spec.map rQ
  have n1 := Scheme.ΓSpecIso_inv_naturality rQ
  have n2 := Scheme.ΓSpecIso_inv_naturality Inc
  have e1 : Spec.map Inc ≫ g1 = j ≫ prV β a n := by
    simp only [g1, ← Category.assoc, ← Spec.map_comp, hrV]
    exact hj1
  have e2 : Spec.map Inc ≫ g2 = j ≫ prQ β a n := by
    apply ext_to_Spec (R := AQ)
    show (Scheme.ΓSpecIso AQ).inv ≫ (Spec.map Inc ≫ g2).appTop =
      (Scheme.ΓSpecIso AQ).inv ≫ (j ≫ prQ β a n).appTop
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    show (Scheme.ΓSpecIso AQ).inv ≫ (Spec.map rQ).appTop ≫ (Spec.map Inc).appTop =
      (Scheme.ΓSpecIso AQ).inv ≫ (prQ β a n).appTop ≫ hY'.fromSpec.appTop
    rw [fromSpec_appTop', ← Category.assoc, ← n1, Category.assoc, ← n2, ← Category.assoc, hrQ]
    simp only [fQ, Category.assoc]
  have comp : g1 ≫ a = g2 ≫ Spec.map β := by
    apply eq_of_comp_spec_map_injective Inc hInc
    calc Spec.map Inc ≫ g1 ≫ a = (Spec.map Inc ≫ g1) ≫ a := (Category.assoc _ _ _).symm
      _ = (j ≫ prV β a n) ≫ a := by rw [e1]
      _ = (j ≫ prQ β a n) ≫ Spec.map β := by
        simp only [prV, prQ, Category.assoc, pullback.condition]
      _ = (Spec.map Inc ≫ g2) ≫ Spec.map β := by rw [e2]
      _ = _ := Category.assoc _ _ _
  let v : n → Γ(Spec (CommRingCat.of T), ⊤) := fun i =>
    (Scheme.ΓSpecIso (CommRingCat.of T)).inv
      ⟨(𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op (AffineSpace.coord _ i),
        h3 i⟩
  let ν : Spec (CommRingCat.of T) ⟶ 𝔸(n; pullback a (Spec.map β)) :=
    AffineSpace.homOfVector (pullback.lift g1 g2 comp) v
  have hν1 : ν ≫ (𝔸(n; pullback a (Spec.map β)) ↘ _) = pullback.lift g1 g2 comp :=
    AffineSpace.homOfVector_over _ _
  have eν : Spec.map Inc ≫ ν = j := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, hν1]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, e1]; exact (Category.assoc _ _ _).symm
      · rw [Category.assoc, pullback.lift_snd, e2]; exact (Category.assoc _ _ _).symm
    · intro i
      rw [Scheme.Hom.comp_appTop]
      show (Spec.map Inc).appTop (ν.appTop (AffineSpace.coord _ i)) = hY'.fromSpec.appTop _
      rw [AffineSpace.homOfVector_appTop_coord, fromSpec_appTop']
      exact (ConcreteCategory.congr_hom n2 (⟨_, h3 i⟩ : T)).symm
  have hνV : ν ≫ prV β a n = g1 := by
    show ν ≫ ((𝔸(n; pullback a (Spec.map β)) ↘ _) ≫ pullback.fst a (Spec.map β)) = g1
    rw [← Category.assoc, hν1, pullback.lift_fst]
  have hrange : Set.range ν ⊆ Set.range j := by
    rintro _ ⟨q, rfl⟩
    rw [hY'.range_fromSpec]
    show (prV β a n) (ν q) ∈ Y
    have : (prV β a n) (ν q) = g1 q := by
      rw [← hνV]; rfl
    rw [this]
    have : g1 q ∈ Set.range hY.fromSpec := ⟨(Spec.map rV) q, rfl⟩
    rwa [hY.range_fromSpec] at this
  let ν' := IsOpenImmersion.lift j ν hrange
  have hν' : ν' ≫ j = ν := IsOpenImmersion.lift_fac _ _ _
  have e3 : Spec.map Inc ≫ ν' = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, hν', eν, Category.id_comp]
  obtain ⟨σ, hσ⟩ : ∃ σ, ν' = Spec.map σ := ⟨Spec.preimage ν', (Spec.map_preimage ν').symm⟩
  rw [hσ, ← Spec.map_comp, ← Spec.map_id] at e3
  have e4 := Spec.map_inj.1 e3
  rw [eq_top_iff]
  intro s _
  have := congrArg (fun φ => φ.hom s) e4
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] at this
  rw [← this]
  exact (σ s).2

/-- A derivation of `𝒪_M` along `h ≫ ψ : U' ⟶ M` with values in `(h ≫ ψ)_* 𝒪_{U'}`. -/
private structure TwDer {U' U M : Scheme.{u}} (h : U' ⟶ U) (ψ : U ⟶ M) where
  E : ∀ W : M.Opens, Γ(M, W) →+ Γ(U', h ⁻¹ᵁ (ψ ⁻¹ᵁ W))
  mul : ∀ (W : M.Opens) (a b : Γ(M, W)), E W (a * b) =
    h.app (ψ ⁻¹ᵁ W) (ψ.app W a) * E W b + h.app (ψ ⁻¹ᵁ W) (ψ.app W b) * E W a
  nat : ∀ (W W' : M.Opens) (hle : W' ≤ W) (b : Γ(M, W)),
    E W' (M.presheaf.map (homOfLE hle).op b) =
      U'.presheaf.map (homOfLE (h.preimage_mono (ψ.preimage_mono hle))).op (E W b)

section Kill

variable {U' U M : Scheme.{u}} {h : U' ⟶ U} {ψ : U ⟶ M}

private theorem twDer_one (T : TwDer h ψ) (W : M.Opens) : T.E W 1 = 0 := by
  have h1 := T.mul W 1 1
  simp only [mul_one, map_one, one_mul] at h1
  have h' : T.E W 1 + T.E W 1 = T.E W 1 + 0 := by rw [add_zero]; exact h1.symm
  exact add_left_cancel h'

/-- The subring of sections of `𝒪_M` over `W` killed by `T`. -/
private def killSubring (T : TwDer h ψ) (W : M.Opens) : Subring Γ(M, W) where
  carrier := {b | T.E W b = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [T.mul, ha, hb]; simp
  one_mem' := twDer_one T W
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero (T.E W)
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [map_neg, ha, neg_zero]

private theorem kill_res (T : TwDer h ψ) {W W' : M.Opens} (hle : W' ≤ W) {b : Γ(M, W)}
    (hb : b ∈ killSubring T W) : M.presheaf.map (homOfLE hle).op b ∈ killSubring T W' := by
  show T.E W' _ = 0
  rw [T.nat]
  have : T.E W b = 0 := hb
  rw [this, map_zero]

private theorem kill_basicOpen (T : TwDer h ψ) {W : M.Opens} (hW : IsAffineOpen W)
    (hall : killSubring T W = ⊤) (s : Γ(M, W)) :
    killSubring T (M.basicOpen s) = ⊤ := by
  rw [eq_top_iff]
  intro b' _
  haveI := hW.isLocalization_basicOpen s
  obtain ⟨⟨x, ⟨y, hy⟩⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers s) b'
  have hle : M.basicOpen s ≤ W := M.basicOpen_le s
  have hrx : algebraMap Γ(M, W) Γ(M, M.basicOpen s) x ∈ killSubring T (M.basicOpen s) :=
    kill_res T hle (hall ▸ Subring.mem_top x)
  have hry : algebraMap Γ(M, W) Γ(M, M.basicOpen s) y ∈ killSubring T (M.basicOpen s) :=
    kill_res T hle (hall ▸ Subring.mem_top y)
  have hu : IsUnit (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(M, M.basicOpen s) ⟨y, hy⟩
  have hu' : IsUnit (h.app (ψ ⁻¹ᵁ M.basicOpen s)
      (ψ.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y))) :=
    (hu.map (ψ.app (M.basicOpen s)).hom).map (h.app (ψ ⁻¹ᵁ M.basicOpen s)).hom
  show T.E (M.basicOpen s) b' = 0
  have hmul := T.mul (M.basicOpen s) b' (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y)
  rw [hxy] at hmul
  have h1 : T.E (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y) = 0 := hry
  have h2 : T.E (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) x) = 0 := hrx
  rw [h1, h2, mul_zero, zero_add] at hmul
  exact (hu'.mul_right_eq_zero.1 hmul.symm)

end Kill

private theorem kill_all {A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) {U' U : Scheme.{u}} {h : U' ⟶ U}
    {ψ : U ⟶ 𝔸(n; pullback a (Spec.map β))} (T : TwDer h ψ)
    (hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)),
      (prV β a n).app Y r ∈ killSubring T (prV β a n ⁻¹ᵁ Y))
    (hQ : ∀ x : AQ, (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x) ∈ killSubring T ⊤)
    (hz : ∀ i : n, AffineSpace.coord _ i ∈ killSubring T ⊤)
    (W : (𝔸(n; pullback a (Spec.map β))).Opens) : killSubring T W = ⊤ := by
  haveI := isAffineHom_prV β a n
  rw [eq_top_iff]
  intro b _
  show T.E W b = 0
  refine TopCat.Presheaf.IsSheaf.section_ext (F := U'.presheaf) U'.sheaf.property
    (U := op (h ⁻¹ᵁ (ψ ⁻¹ᵁ W))) (s := T.E W b) (t := 0) ?_
  intro x hx
  have hp : ψ (h x) ∈ W := hx
  obtain ⟨Y, hY, hqY⟩ : ∃ Y : Vs.Opens, IsAffineOpen Y ∧ prV β a n (ψ (h x)) ∈ Y :=
    ⟨(Vs.affineCover.f (Vs.affineCover.idx (prV β a n (ψ (h x))))).opensRange,
      isAffineOpen_opensRange _, Vs.affineCover.covers _⟩
  have hY' : IsAffineOpen (prV β a n ⁻¹ᵁ Y) := IsAffineHom.isAffine_preimage _ hY
  obtain ⟨s, hsW, hxs⟩ := hY'.exists_basicOpen_le (V := W) ⟨ψ (h x), hp⟩ hqY
  have hall : killSubring T (prV β a n ⁻¹ᵁ Y) = ⊤ :=
    subring_eq_top β a n Y hY _ (hV Y) (fun x => kill_res T le_top (hQ x))
      (fun i => kill_res T le_top (hz i))
  have hbs := kill_basicOpen T hY' hall s
  refine ⟨h ⁻¹ᵁ (ψ ⁻¹ᵁ (𝔸(n; pullback a (Spec.map β))).basicOpen s),
    h.preimage_mono (ψ.preimage_mono hsW), hxs, ?_⟩
  have h0 : (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hsW).op b ∈
      killSubring T ((𝔸(n; pullback a (Spec.map β))).basicOpen s) := hbs ▸ Subring.mem_top _
  have h1 := T.nat W _ hsW b
  have h0' : T.E _ ((𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hsW).op b) = 0 := h0
  rw [h0'] at h1
  exact h1.symm.trans (map_zero _).symm

private theorem twisted_kill_pullback {U U' M Vs B : Scheme.{u}} (ψ : U ⟶ M) (p : M ⟶ Vs)
    (e : Vs ⟶ B) [IsOpenImmersion e] (t : U ⟶ B) (E : ψ ≫ p ≫ e = t) (h : U' ⟶ U)
    (D : ∀ V : U.Opens, Γ(U, V) →+ Γ(U', h ⁻¹ᵁ V))
    (hD : ∀ (Z : B.Opens) (r : Γ(B, Z)), D (t ⁻¹ᵁ Z) (t.app Z r) = 0)
    (Y : Vs.Opens) (r : Γ(Vs, Y)) :
    D (ψ ⁻¹ᵁ (p ⁻¹ᵁ Y)) (ψ.app (p ⁻¹ᵁ Y) (p.app Y r)) = 0 := by
  subst E
  have aux : ∀ (Z : B.Opens) (Y : Vs.Opens) (hZ : e ⁻¹ᵁ Z = Y) (r₀ : Γ(B, Z)),
      D (ψ ⁻¹ᵁ (p ⁻¹ᵁ Y)) (ψ.app (p ⁻¹ᵁ Y)
        (p.app Y (Vs.presheaf.map (eqToHom hZ.symm).op (e.app Z r₀)))) = 0 := by
    intro Z Y hZ r₀
    subst hZ
    have := hD Z r₀
    have hid : Vs.presheaf.map (eqToHom (rfl : e ⁻¹ᵁ Z = e ⁻¹ᵁ Z).symm).op = 𝟙 _ := by
      simp
    rw [hid]
    exact this
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, (e.appIso Y).hom r₀ = r :=
    ⟨(e.appIso Y).inv r, ConcreteCategory.congr_hom (e.appIso Y).inv_hom_id r⟩
  subst hr₀
  rw [Scheme.Hom.appIso_hom]
  exact aux (e ''ᵁ Y) Y (e.preimage_image_eq Y) r₀

private theorem twisted_ext_aux {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs B : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K)
    (κ : K ⟶ AQ) (hk : prQ β a n ≫ Spec.map κ = prV β a n ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    {U U' : Scheme.{u}} (ψ : U ⟶ 𝔸(n; pullback a (Spec.map β))) (t : U ⟶ B)
    (E : ψ ≫ prV β a n ≫ e = t) (h : U' ⟶ U)
    (D₁ D₂ : ∀ V : U.Opens, Γ(U, V) →+ Γ(U', h ⁻¹ᵁ V))
    (l₁ : ∀ V a b, D₁ V (a * b) = h.app V a * D₁ V b + h.app V b * D₁ V a)
    (l₂ : ∀ V a b, D₂ V (a * b) = h.app V a * D₂ V b + h.app V b * D₂ V a)
    (n₁ : ∀ (V W : U.Opens) (hWV : W ≤ V) a, D₁ W (U.presheaf.map (homOfLE hWV).op a) =
      U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (D₁ V a))
    (n₂ : ∀ (V W : U.Opens) (hWV : W ≤ V) a, D₂ W (U.presheaf.map (homOfLE hWV).op a) =
      U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (D₂ V a))
    (hB₁ : ∀ (Z : B.Opens) (r : Γ(B, Z)), D₁ (t ⁻¹ᵁ Z) (t.app Z r) = 0)
    (hB₂ : ∀ (Z : B.Opens) (r : Γ(B, Z)), D₂ (t ⁻¹ᵁ Z) (t.app Z r) = 0)
    (hz : ∀ i : n, D₁ ⊤ (ψ.appTop (AffineSpace.coord _ i)) =
      D₂ ⊤ (ψ.appTop (AffineSpace.coord _ i)))
    (hQ : ∀ x ∈ G, D₁ ⊤ (ψ.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x))) =
      D₂ ⊤ (ψ.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x))))
    (V : (𝔸(n; pullback a (Spec.map β))).Opens) (b : Γ(𝔸(n; pullback a (Spec.map β)), V)) :
    D₁ (ψ ⁻¹ᵁ V) (ψ.app V b) = D₂ (ψ ⁻¹ᵁ V) (ψ.app V b) := by
  let T : TwDer h ψ :=
    { E := fun W => AddMonoidHom.mk'
        (fun x => D₁ (ψ ⁻¹ᵁ W) (ψ.app W x) - D₂ (ψ ⁻¹ᵁ W) (ψ.app W x)) (fun x y => by
          simp only [map_add]; abel)
      mul := fun W x y => by
        show D₁ _ (ψ.app W (x * y)) - D₂ _ (ψ.app W (x * y)) =
          h.app (ψ ⁻¹ᵁ W) (ψ.app W x) * (D₁ _ (ψ.app W y) - D₂ _ (ψ.app W y)) +
            h.app (ψ ⁻¹ᵁ W) (ψ.app W y) * (D₁ _ (ψ.app W x) - D₂ _ (ψ.app W x))
        rw [map_mul, l₁, l₂]
        ring
      nat := fun W W' hle x => by
        have h1 : ψ.app W' (𝔸(n; pullback a (Spec.map β)).presheaf.map (homOfLE hle).op x) =
            U.presheaf.map (homOfLE (ψ.preimage_mono hle)).op (ψ.app W x) :=
          ConcreteCategory.congr_hom (Scheme.Hom.naturality ψ (homOfLE hle).op) x
        show D₁ _ (ψ.app W' ((𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hle).op x)) -
          D₂ _ (ψ.app W' ((𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hle).op x)) =
          U'.presheaf.map (homOfLE (h.preimage_mono (ψ.preimage_mono hle))).op
            (D₁ _ (ψ.app W x) - D₂ _ (ψ.app W x))
        rw [h1, n₁, n₂, map_sub] }
  have hE : ∀ W x, T.E W x = D₁ (ψ ⁻¹ᵁ W) (ψ.app W x) - D₂ (ψ ⁻¹ᵁ W) (ψ.app W x) :=
    fun W x => rfl
  have hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)),
      (prV β a n).app Y r ∈ killSubring T (prV β a n ⁻¹ᵁ Y) := by
    intro Y r
    show T.E _ _ = 0
    rw [hE, twisted_kill_pullback ψ (prV β a n) e t E h D₁ hB₁ Y r,
      twisted_kill_pullback ψ (prV β a n) e t E h D₂ hB₂ Y r, sub_zero]
  have hz' : ∀ i : n, AffineSpace.coord _ i ∈ killSubring T ⊤ := fun i => by
    show T.E _ _ = 0
    rw [hE]
    exact sub_eq_zero.2 (hz i)
  have hQ' : ∀ x : AQ, (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x) ∈ killSubring T ⊤ := by
    let ρ : AQ →+* Γ(𝔸(n; pullback a (Spec.map β)), ⊤) :=
      ((Scheme.ΓSpecIso AQ).inv ≫ (prQ β a n).appTop).hom
    have hsub : Subring.closure (G ∪ Set.range κ) ≤ (killSubring T ⊤).comap ρ := by
      rw [Subring.closure_le]
      rintro x (hx | ⟨c, rfl⟩)
      · show T.E _ _ = 0
        rw [hE]
        exact sub_eq_zero.2 (hQ x hx)
      · show T.E _ _ = 0
        rw [hE]
        have h1 : (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv (κ c)) =
            (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := by
          rw [← hk]
          exact congrArg (prQ β a n).appTop
            (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c)
        have h1' : ρ (κ c) = (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := h1
        rw [h1']
        subst E
        have e1 := hB₁ ⊤ (sB.appTop ((Scheme.ΓSpecIso K).inv c))
        have e2 := hB₂ ⊤ (sB.appTop ((Scheme.ΓSpecIso K).inv c))
        exact sub_eq_zero.2 (e1.trans e2.symm)
    rw [hG] at hsub
    exact fun x => hsub (Subring.mem_top x)
  have := kill_all β a n T hV hQ' hz' V
  have hb : b ∈ killSubring T V := this ▸ Subring.mem_top b
  have hb' : T.E V b = 0 := hb
  rw [hE] at hb'
  exact sub_eq_zero.1 hb'

private theorem hk_aux {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}}
    (φu : A0 ⟶ Γ(Vs, ⊤)) (n : Type u) (κ₀ : K ⟶ A0) (κ : K ⟶ AQ) (hκ : κ₀ ≫ β = κ)
    (g : Vs ⟶ Spec K) (hφ : κ₀ ≫ φu = (Scheme.ΓSpecIso K).inv ≫ g.appTop) :
    prQ β (Vs.toSpecΓ ≫ Spec.map φu) n ≫ Spec.map κ =
      prV β (Vs.toSpecΓ ≫ Spec.map φu) n ≫ g := by
  have hg : g = Vs.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso K).inv ≫ g.appTop) := by
    have := Scheme.toSpecΓ_naturality g
    rw [← SpecMap_ΓSpecIso_hom] at this
    calc g = (g ≫ Spec.map (Scheme.ΓSpecIso K).hom) ≫ Spec.map (Scheme.ΓSpecIso K).inv := by
          rw [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
      _ = _ := by rw [this, Category.assoc, ← Spec.map_comp]
  have hcond : prV β (Vs.toSpecΓ ≫ Spec.map φu) n ≫ (Vs.toSpecΓ ≫ Spec.map φu) =
      prQ β (Vs.toSpecΓ ≫ Spec.map φu) n ≫ Spec.map β := by
    simp only [prV, prQ, Category.assoc, pullback.condition]
  calc prQ β (Vs.toSpecΓ ≫ Spec.map φu) n ≫ Spec.map κ
      = (prQ β (Vs.toSpecΓ ≫ Spec.map φu) n ≫ Spec.map β) ≫ Spec.map κ₀ := by
        rw [← hκ, Spec.map_comp]; simp only [Category.assoc]
    _ = prV β (Vs.toSpecΓ ≫ Spec.map φu) n ≫ (Vs.toSpecΓ ≫ Spec.map (κ₀ ≫ φu)) := by
        rw [← hcond, Spec.map_comp]; simp only [Category.assoc]
    _ = _ := by rw [hφ, ← hg]

private theorem closure_of'_union_range (k Q : Type u) [Field k] [AddCommMonoid Q] :
    Subring.closure (Set.range (AddMonoidAlgebra.of' k Q) ∪
      Set.range (algebraMap k (AddMonoidAlgebra k Q))) = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x using AddMonoidAlgebra.induction_on with
  | of g => exact Subring.subset_closure (Or.inl ⟨g, rfl⟩)
  | add f g hf hg => exact Subring.add_mem _ hf hg
  | smul r f hf =>
    have : r • f = algebraMap k (AddMonoidAlgebra k Q) r * f := by
      rw [Algebra.smul_def]
    rw [this]
    exact Subring.mul_mem _ (Subring.subset_closure (Or.inr ⟨r, rfl⟩)) hf

private theorem algebraMap_comp_mapDomain (k Λ Q : Type u) [Field k] [AddCommMonoid Λ]
    [AddCommMonoid Q] (θ : Λ →+ Q) :
    CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ)) ≫
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ) =
        CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q)) := by
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coe_algebraMap]

/-- Two derivations of `𝒪_U` along `h` into `h_* 𝒪_{U'}` which agree on the coordinates `z_j`, on
the monomials `χ^q` and vanish on the pullbacks of `𝒪_B` agree. -/
private theorem chart_twisted_ext {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) {U' : Scheme.{u}} (h : U' ⟶ c.U)
    (D₁ D₂ : ∀ V : c.U.Opens, Γ(c.U, V) →+ Γ(U', h ⁻¹ᵁ V))
    (l₁ : ∀ V a b, D₁ V (a * b) = h.app V a * D₁ V b + h.app V b * D₁ V a)
    (l₂ : ∀ V a b, D₂ V (a * b) = h.app V a * D₂ V b + h.app V b * D₂ V a)
    (n₁ : ∀ (V W : c.U.Opens) (hWV : W ≤ V) a,
      D₁ W (c.U.presheaf.map (homOfLE hWV).op a) =
        U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (D₁ V a))
    (n₂ : ∀ (V W : c.U.Opens) (hWV : W ≤ V) a,
      D₂ W (c.U.presheaf.map (homOfLE hWV).op a) =
        U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (D₂ V a))
    (hB₁ : ∀ (Z : B.Opens) (r : Γ(B, Z)), D₁ ((c.φ ≫ f) ⁻¹ᵁ Z) ((c.φ ≫ f).app Z r) = 0)
    (hB₂ : ∀ (Z : B.Opens) (r : Γ(B, Z)), D₂ ((c.φ ≫ f) ⁻¹ᵁ Z) ((c.φ ≫ f).app Z r) = 0)
    (hz : ∀ j : Fin c.m, D₁ ⊤ (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) =
      D₂ ⊤ (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)))
    (hχ : ∀ q : c.Q,
      D₁ ⊤ ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) =
      D₂ ⊤ ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))) :
    D₁ = D₂ := by
  haveI := c.etale_ψ
  let φu : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
      Γ(c.V.toScheme, ⊤) := CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down))
  let β : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
      CommRingCat.of (AddMonoidAlgebra k c.Q) :=
    CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)
  let κ₀ : CommRingCat.of k ⟶ CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) :=
    CommRingCat.ofHom (algebraMap k _)
  let κ : CommRingCat.of k ⟶ CommRingCat.of (AddMonoidAlgebra k c.Q) :=
    CommRingCat.ofHom (algebraMap k _)
  have hκ : κ₀ ≫ β = κ := algebraMap_comp_mapDomain k _ _ c.θ
  have hφ : κ₀ ≫ φu = (Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact MvPolynomial.eval₂Hom_C _ _ x
  have hk := hk_aux β φu (ULift.{u} (Fin c.m)) κ₀ κ hκ (c.V.ι ≫ sB) hφ
  have hE : c.ψ ≫ prV β (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m)) ≫
      c.V.ι = c.φ ≫ f := c.pr_comp_ψ
  have key := twisted_ext_aux β (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m))
    c.V.ι sB κ hk (Set.range (AddMonoidAlgebra.of' k c.Q)) (closure_of'_union_range k c.Q)
    c.ψ (c.φ ≫ f) hE h D₁ D₂ l₁ l₂ n₁ n₂ hB₁ hB₂ (fun i => hz i.down)
    (by rintro x ⟨q, rfl⟩; exact hχ q)
  exact (twistedDerivation_eq_of_formallyUnramified.{u, 0, 0, 0}.2) c.ψ h D₁ D₂ l₁ l₂ n₁ n₂ key

/-- The additive map on sections given by a derivation. -/
private def dd {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (V : X.Opens) :
    Γ(X, V) →+ Γ(X, V) :=
  D.d (X := op V)

/-- The pullback along `h` of a derivation of `𝒪_{U'}`, as a family `Γ(U, V) → Γ(U', h⁻¹ V)`. -/
private def pullD {U' U B : Scheme.{u}} (h : U' ⟶ U) {g' : U' ⟶ B}
    (D' : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation g'.c) (V : U.Opens) :
    Γ(U, V) →+ Γ(U', h ⁻¹ᵁ V) :=
  AddMonoidHom.mk' (fun x => dd D' (h ⁻¹ᵁ V) (h.app V x)) (fun x y => by
    rw [map_add, map_add])

private theorem pullD_mul {U' U B : Scheme.{u}} (h : U' ⟶ U) {g' : U' ⟶ B}
    (D' : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation g'.c) (V : U.Opens)
    (a b : Γ(U, V)) : pullD h D' V (a * b) =
      h.app V a * pullD h D' V b + h.app V b * pullD h D' V a := by
  show D'.d (X := op (h ⁻¹ᵁ V)) (h.app V (a * b)) = _
  rw [map_mul]
  exact D'.d_mul _ _

private theorem pullD_nat {U' U B : Scheme.{u}} (h : U' ⟶ U) {g' : U' ⟶ B}
    (D' : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation g'.c)
    (V W : U.Opens) (hWV : W ≤ V) (a : Γ(U, V)) :
    pullD h D' W (U.presheaf.map (homOfLE hWV).op a) =
      U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (pullD h D' V a) := by
  show D'.d (X := op (h ⁻¹ᵁ W)) (h.app W (U.presheaf.map (homOfLE hWV).op a)) = _
  have h1 : h.app W (U.presheaf.map (homOfLE hWV).op a) =
      U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (h.app V a) :=
    ConcreteCategory.congr_hom (Scheme.Hom.naturality h (homOfLE hWV).op) a
  rw [h1]
  exact D'.d_map _ _

/-- The pushforward along `h` of a derivation of `𝒪_U`. -/
private def pushD {U' U B : Scheme.{u}} (h : U' ⟶ U) {g : U ⟶ B}
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c) (V : U.Opens) :
    Γ(U, V) →+ Γ(U', h ⁻¹ᵁ V) :=
  AddMonoidHom.mk' (fun x => h.app V (dd D V x)) (fun x y => by
    rw [map_add, map_add])

private theorem pushD_mul {U' U B : Scheme.{u}} (h : U' ⟶ U) {g : U ⟶ B}
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c) (V : U.Opens)
    (a b : Γ(U, V)) : pushD h D V (a * b) =
      h.app V a * pushD h D V b + h.app V b * pushD h D V a := by
  show h.app V (dd D V (a * b)) = _
  have e : dd D V (a * b) = a * dd D V b + b * dd D V a := D.d_mul _ _
  rw [e, map_add, map_mul, map_mul]
  rfl

private theorem pushD_nat {U' U B : Scheme.{u}} (h : U' ⟶ U) {g : U ⟶ B}
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c)
    (V W : U.Opens) (hWV : W ≤ V) (a : Γ(U, V)) :
    pushD h D W (U.presheaf.map (homOfLE hWV).op a) =
      U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (pushD h D V a) := by
  show h.app W (dd D W (U.presheaf.map (homOfLE hWV).op a)) = _
  have e : dd D W (U.presheaf.map (homOfLE hWV).op a) =
      U.presheaf.map (homOfLE hWV).op (dd D V a) := D.d_map _ _
  rw [e]
  exact ConcreteCategory.congr_hom (Scheme.Hom.naturality h (homOfLE hWV).op) _

/-- The zero family. -/
private def zeroD {U' U : Scheme.{u}} (h : U' ⟶ U) (V : U.Opens) : Γ(U, V) →+ Γ(U', h ⁻¹ᵁ V) :=
  0

private theorem zeroD_mul {U' U : Scheme.{u}} (h : U' ⟶ U) (V : U.Opens) (a b : Γ(U, V)) :
    zeroD h V (a * b) = h.app V a * zeroD h V b + h.app V b * zeroD h V a := by
  simp [zeroD]

private theorem zeroD_nat {U' U : Scheme.{u}} (h : U' ⟶ U) (V W : U.Opens) (hWV : W ≤ V)
    (a : Γ(U, V)) : zeroD h W (U.presheaf.map (homOfLE hWV).op a) =
      U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (zeroD h V a) := by
  simp [zeroD]

/-- Core of the chart lift: a derivation `D'` of `𝒪_{U'}` agrees with a twisted derivation `D₂`
once they agree on the coordinates and the monomials. -/
private theorem lift_one {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) {U' : Scheme.{u}} (h : U' ⟶ c.U) {g' : U' ⟶ B}
    (hg' : h ≫ c.φ ≫ f = g')
    (D' : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation g'.c)
    (D₂ : ∀ V : c.U.Opens, Γ(c.U, V) →+ Γ(U', h ⁻¹ᵁ V))
    (l₂ : ∀ V a b, D₂ V (a * b) = h.app V a * D₂ V b + h.app V b * D₂ V a)
    (n₂ : ∀ (V W : c.U.Opens) (hWV : W ≤ V) a,
      D₂ W (c.U.presheaf.map (homOfLE hWV).op a) =
        U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (D₂ V a))
    (hB₂ : ∀ (Z : B.Opens) (r : Γ(B, Z)), D₂ ((c.φ ≫ f) ⁻¹ᵁ Z) ((c.φ ≫ f).app Z r) = 0)
    (hz : ∀ j : Fin c.m, D'.d (X := op ⊤) (h.appTop (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩))) =
      D₂ ⊤ (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)))
    (hχ : ∀ q : c.Q,
      D'.d (X := op ⊤) (h.appTop ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))) =
      D₂ ⊤ ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))))
    (V : c.U.Opens) (y : Γ(c.U, V)) :
    D'.d (X := op (h ⁻¹ᵁ V)) (h.app V y) = D₂ V y := by
  have hB₁ : ∀ (Z : B.Opens) (r : Γ(B, Z)),
      pullD h D' ((c.φ ≫ f) ⁻¹ᵁ Z) ((c.φ ≫ f).app Z r) = 0 := by
    intro Z r
    subst hg'
    exact D'.d_app (X := op Z) r
  have := chart_twisted_ext c h (pullD h D') D₂ (pullD_mul h D') l₂ (pullD_nat h D') n₂ hB₁ hB₂
    hz hχ
  exact DFunLike.congr_fun (congrFun this V) y

end ChartLiftAux

end

/-- **Chart derivations of a chart with an extra monoid direction.** Let `c` be a toroidal chart
of `(W, D_W, f)`, `Γ ⊆ Qᵍᵖ × ℤ` a submonoid with `Γᵍᵖ = Qᵍᵖ × ℤ` and `Q × {0} ⊆ Γ`, and
`θ' : ℕ^r → Γ` with `θ'(e_i) = (θ(e_i), 0)`. Let `ℓ` be a basis of `Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), k)`.
(a) The maps `pr_2` and `ℓ_i ∘ pr_1` form a basis of `Hom_ℤ(Γᵍᵖ / θ'ᵍᵖ(ℤ^r), k)`.
(b) If `ψ' : U' ⟶ V ×_{𝔸^r} 𝔸_Γ × 𝔸^m` and `h : U' ⟶ U` satisfy `h^* χ^q = χ^{(q,0)}` and
`h^* z_j = z_j`, `U'` lies over `B` through `f ∘ φ ∘ h`, and `∂_j, δ_i` on `U` and
`∂'_j, δ'_0, δ'_i` on `U'` are chart derivations relative to `B` with the standard values
(the eigenvalues of `δ'_0`, `δ'_i` on `χ^γ` being `γ.2` and `ℓ_i(γ.1)`), then
`∂'_j(h^* y) = h^*(∂_j y)`, `δ'_i(h^* y) = h^*(δ_i y)` and `δ'_0(h^* y) = 0` for every local
section `y` of `𝒪_U`. -/
@[mmp "lem_tzn1_cb_monomial_center_derivations_chart_lift"]
public theorem ToroidalChartOverBase.d_app_eq_app_d_of_extraDirection
    {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (Γ : AddSubmonoid (Algebra.GrothendieckAddGroup c.Q × ℤ))
    (hΓ : Function.Bijective (Algebra.GrothendieckAddGroup.lift Γ.subtype))
    (hQΓ : ∀ p : c.Q, (Algebra.GrothendieckAddGroup.of p, (0 : ℤ)) ∈ Γ)
    (θ' : (ULift.{u} (Fin c.r) →₀ ℕ) →+ Γ)
    (hθ' : ∀ i, (θ' (Finsupp.single i 1) : Algebra.GrothendieckAddGroup c.Q × ℤ) =
      (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single i 1)), 0))
    {ι : Type*} :
    let uV : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)))
    let θA := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    let θA' := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ'))
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ _) ≫ pullback.snd uV θA).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    let z : Fin c.m → Γ(c.U, ⊤) := fun j ↦ c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
    let const : k → Γ(c.U, ⊤) := fun a ↦ (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
    let G := Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range
    let G' := Algebra.GrothendieckAddGroup Γ ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Γ)).comp θ')).range
    ∀ ℓ : Module.Basis ι k (G →+ k),
      -- (a) `pr_2` and the `ℓ_i ∘ pr_1` form a basis of `Hom_ℤ(G', k)`
      (∃ ℓ' : Module.Basis (Option ι) k (G' →+ k),
        (∀ γ : Γ, ℓ' none (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of γ)) =
          (((γ : Algebra.GrothendieckAddGroup c.Q × ℤ).2 : ℤ) : k)) ∧
        ∀ (i : ι) (γ : Γ), ℓ' (some i) (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of γ)) =
          ℓ i (QuotientAddGroup.mk (γ : Algebra.GrothendieckAddGroup c.Q × ℤ).1)) ∧
      -- (b) the chart derivations of `U'` lift those of `U`
      ∀ {U' : Scheme.{u}} {g' : U' ⟶ B}
        (ψ' : U' ⟶ 𝔸(ULift.{u} (Fin c.m); pullback uV θA')) (h : U' ⟶ c.U),
        h ≫ c.φ ≫ f = g' →
        let χ' : Γ → Γ(U', ⊤) := fun γ ↦
          (ψ' ≫ (𝔸(ULift.{u} (Fin c.m); pullback uV θA') ↘ _) ≫ pullback.snd uV θA').appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Γ))).inv (AddMonoidAlgebra.of' k Γ γ))
        let z' : Fin c.m → Γ(U', ⊤) := fun j ↦ ψ'.appTop (AffineSpace.coord _ ⟨j⟩)
        let const' : k → Γ(U', ⊤) := fun a ↦ (g' ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
        (∀ (p : c.Q) (γ : Γ),
          (γ : Algebra.GrothendieckAddGroup c.Q × ℤ) = (Algebra.GrothendieckAddGroup.of p, 0) →
          h.appTop (χ p) = χ' γ) →
        (∀ j, h.appTop (z j) = z' j) →
        ∀ (dz : Fin c.m → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
          (dℓ : ι → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
          (dz' : Fin c.m → (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation g'.c)
          (dℓ' : Option ι → (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation g'.c),
          (∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) →
          (∀ j q, (dz j).d (X := op ⊤) (χ q) = 0) →
          (∀ i q, (dℓ i).d (X := op ⊤) (χ q) =
            const (ℓ i (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * χ q) →
          (∀ i j, (dℓ i).d (X := op ⊤) (z j) = 0) →
          (∀ j l, (dz' j).d (X := op ⊤) (z' l) = if j = l then (1 : Γ(U', ⊤)) else 0) →
          (∀ j γ, (dz' j).d (X := op ⊤) (χ' γ) = 0) →
          (∀ γ : Γ, (dℓ' none).d (X := op ⊤) (χ' γ) =
            const' (((γ : Algebra.GrothendieckAddGroup c.Q × ℤ).2 : ℤ) : k) * χ' γ) →
          (∀ (i : ι) (γ : Γ), (dℓ' (some i)).d (X := op ⊤) (χ' γ) =
            const' (ℓ i (QuotientAddGroup.mk (γ : Algebra.GrothendieckAddGroup c.Q × ℤ).1)) *
              χ' γ) →
          (∀ i j, (dℓ' i).d (X := op ⊤) (z' j) = 0) →
          ∀ (V : c.U.Opens) (y : Γ(c.U, V)),
            (∀ j, (dz' j).d (X := op (h ⁻¹ᵁ V)) (h.app V y) =
              h.app V ((dz j).d (X := op V) y : Γ(c.U, V))) ∧
            (∀ i, (dℓ' (some i)).d (X := op (h ⁻¹ᵁ V)) (h.app V y) =
              h.app V ((dℓ i).d (X := op V) y : Γ(c.U, V))) ∧
            (dℓ' none).d (X := op (h ⁻¹ᵁ V)) (h.app V y) = 0 := by
  intro uV θA θA' χ z const G G' ℓ
  refine ⟨?_, ?_⟩
  · refine ChartLiftAux.exists_basis_extraDirection c.θ Γ hΓ θ' ?_ ℓ
    intro l
    induction l using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero, ZeroMemClass.coe_zero]
      rfl
    | add f g hf hg => simp [hf, hg, map_add]
    | single i n =>
      induction n with
      | zero =>
        simp only [Finsupp.single_zero, map_zero, ZeroMemClass.coe_zero]
        rfl
      | succ n ih =>
        rw [Finsupp.single_add, map_add, map_add, map_add, AddSubmonoid.coe_add, ih, hθ' i]
        simp
  · intro U' g' ψ' h hg' χ' z' const' hχ hz dz dℓ dz' dℓ' hdz1 hdz2 hdℓ1 hdℓ2 hdz1' hdz2' hdℓ0
      hdℓ1' hdℓ2' V y
    have hconst : ∀ a, h.appTop (const a) = const' a := by
      intro a
      subst hg'
      rfl
    have hBpush : ∀ (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
        (Z : B.Opens) (r : Γ(B, Z)),
        ChartLiftAux.pushD h D ((c.φ ≫ f) ⁻¹ᵁ Z) ((c.φ ≫ f).app Z r) = 0 := by
      intro D Z r
      show h.app _ (ChartLiftAux.dd D _ ((c.φ ≫ f).app Z r)) = 0
      have : ChartLiftAux.dd D _ ((c.φ ≫ f).app Z r) = 0 := D.d_app (X := op Z) r
      rw [this, map_zero]
    have hBzero : ∀ (Z : B.Opens) (r : Γ(B, Z)),
        ChartLiftAux.zeroD h ((c.φ ≫ f) ⁻¹ᵁ Z) ((c.φ ≫ f).app Z r) = 0 := fun _ _ => rfl
    let γ : c.Q → Γ := fun q => ⟨(Algebra.GrothendieckAddGroup.of q, 0), hQΓ q⟩
    have hχγ : ∀ q, h.appTop (χ q) = χ' (γ q) := fun q => hχ q (γ q) rfl
    refine ⟨fun j => ?_, fun i => ?_, ?_⟩
    · refine ChartLiftAux.lift_one c h hg' (dz' j) (ChartLiftAux.pushD h (dz j))
        (ChartLiftAux.pushD_mul h _) (ChartLiftAux.pushD_nat h _) (hBpush _) (fun j' => ?_)
        (fun q => ?_) V y
      · have e2 : (dz' j).d (X := op ⊤) (h.appTop (z j')) = if j = j' then (1 : Γ(U', ⊤)) else 0 := by
          rw [hz j']; exact hdz1' j j'
        refine e2.trans ?_
        show _ = h.appTop ((dz j).d (X := op ⊤) (z j'))
        rw [hdz1 j j']
        split_ifs <;> simp
      · refine ((congrArg (fun x => (dz' j).d (X := op ⊤) x) (hχγ q)).trans (hdz2' j (γ q))).trans ?_
        show _ = h.appTop ((dz j).d (X := op ⊤) (χ q))
        rw [hdz2 j q]
        exact (map_zero (ConcreteCategory.hom h.appTop)).symm
    · refine ChartLiftAux.lift_one c h hg' (dℓ' (some i)) (ChartLiftAux.pushD h (dℓ i))
        (ChartLiftAux.pushD_mul h _) (ChartLiftAux.pushD_nat h _) (hBpush _) (fun j' => ?_)
        (fun q => ?_) V y
      · have e2 : (dℓ' (some i)).d (X := op ⊤) (h.appTop (z j')) = 0 := by
          rw [hz j']; exact hdℓ2' _ _
        refine e2.trans ?_
        show _ = h.appTop ((dℓ i).d (X := op ⊤) (z j'))
        rw [hdℓ2 i j']
        exact (map_zero (ConcreteCategory.hom h.appTop)).symm
      · refine ((congrArg (fun x => (dℓ' (some i)).d (X := op ⊤) x) (hχγ q)).trans
          (hdℓ1' i (γ q))).trans ?_
        show _ = h.appTop ((dℓ i).d (X := op ⊤) (χ q))
        rw [hdℓ1 i q, map_mul, hconst, hχγ q]
    · refine ChartLiftAux.lift_one c h hg' (dℓ' none) (ChartLiftAux.zeroD h)
        (ChartLiftAux.zeroD_mul h) (ChartLiftAux.zeroD_nat h) hBzero (fun j' => ?_)
        (fun q => ?_) V y
      · have e2 : (dℓ' none).d (X := op ⊤) (h.appTop (z j')) = 0 := by
          rw [hz j']; exact hdℓ2' _ _
        exact e2
      · refine ((congrArg (fun x => (dℓ' none).d (X := op ⊤) x) (hχγ q)).trans
          (hdℓ0 (γ q))).trans ?_
        have : (((γ q : Algebra.GrothendieckAddGroup c.Q × ℤ).2 : ℤ) : k) = 0 := by simp [γ]
        rw [this]
        have h0 : const' 0 = 0 := by
          show (g' ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv 0) = 0
          rw [map_zero, map_zero]
        rw [h0, zero_mul]
        rfl

end MMP

end
