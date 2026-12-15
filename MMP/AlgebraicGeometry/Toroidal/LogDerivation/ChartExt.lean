module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension

/-!
# Derivations in a toroidal chart are determined by coordinates and monomials

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of `(W, D_W, f)` over a
base `(B, D_B)` over a field `k`, with étale maps `φ : U ⟶ W` and
`ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Write `z_1, …, z_m` and `χ^q` (`q ∈ Q`) for the pullbacks
to `U` along `ψ` of the coordinates of `𝔸^m` and of the monomials of `k[Q]`. For an open
`U₁ ⊆ U`, a derivation of `𝒪_{U₁}` which kills `(f ∘ φ)⁻¹ 𝒪_B` is determined by its values on
the restrictions of the `z_j` and the `χ^q` to `U₁`.

Indeed, the coordinate ring of the preimage in `M` of an affine open `Spec R ⊆ V` is generated
by `R`, the `χ^q` and the `z_j`, so the difference of two such derivations kills all pullbacks
of local sections of `𝒪_M`; as `ψ` is étale it vanishes.

## Main results

* `ToroidalChartOverBase.derivation_ext`: two derivations of `𝒪_{U₁}` relative to `B` which
  agree on the `z_j` and on the `χ^q` are equal.

## Implementation notes

* Derivations of `𝒪_{U₁}` killing `(f ∘ φ)⁻¹ 𝒪_B` are
  `(PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ c.φ ≫ f).c`, as in
  `Etale.existsUnique_derivation_extension`.
* The functions `z_j` and `χ^q` are global sections of `𝒪_U`, restricted to `U₁` by
  `U₁.ι.appTop`, and the derivations are evaluated on global sections of `U₁`.
* No hypothesis on the characteristic of `k` is needed, whereas [ATW20] work over `k = ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

noncomputable section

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

/-- A subring `T` of a ring `R` is everything if the inclusion `Spec R → Spec T` has a section. -/
private theorem eq_top_of_spec_retraction {R : CommRingCat.{u}} (T : Subring R)
    (ν' : Spec (CommRingCat.of T) ⟶ Spec R)
    (e3 : Spec.map (CommRingCat.ofHom T.subtype) ≫ ν' = 𝟙 _) : T = ⊤ := by
  obtain ⟨σ, hσ⟩ : ∃ σ, ν' = Spec.map σ := ⟨Spec.preimage ν', (Spec.map_preimage ν').symm⟩
  rw [hσ, ← Spec.map_comp, ← Spec.map_id] at e3
  have e4 := Spec.map_inj.1 e3
  rw [eq_top_iff]
  intro s _
  have : (σ s).1 = s := ConcreteCategory.congr_hom e4 s
  rw [← this]
  exact (σ s).2

/-- The maps `Spec T → V` and `Spec T → 𝔸_Q` induced by a subring `T` of the sections of `M`
over the preimage of an affine open `Y` of `V` which contains the pullbacks of sections of `Y`
and of `k[Q]`. -/
private theorem exists_spec_maps_of_subring {A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ)
    {Vs : Scheme.{u}} (a : Vs ⟶ Spec A0) (n : Type u) (Y : Vs.Opens) (hY : IsAffineOpen Y)
    (hY' : IsAffineOpen (prV β a n ⁻¹ᵁ Y))
    (T : Subring Γ(𝔸(n; pullback a (Spec.map β)), prV β a n ⁻¹ᵁ Y))
    (h1 : ∀ r : Γ(Vs, Y), (prV β a n).app Y r ∈ T)
    (h2 : ∀ x : AQ, (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op
      ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x)) ∈ T) :
    ∃ (g1 : Spec (CommRingCat.of T) ⟶ Vs) (g2 : Spec (CommRingCat.of T) ⟶ Spec AQ),
      g1 ≫ a = g2 ≫ Spec.map β ∧ (∀ q : Spec (CommRingCat.of T), g1 q ∈ Y) ∧
      Spec.map (CommRingCat.ofHom T.subtype) ≫ g1 = hY'.fromSpec ≫ prV β a n ∧
      Spec.map (CommRingCat.ofHom T.subtype) ≫ g2 = hY'.fromSpec ≫ prQ β a n := by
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
  refine ⟨g1, g2, comp, fun q => ?_, e1, e2⟩
  have : g1 q ∈ Set.range hY.fromSpec := ⟨(Spec.map rV) q, rfl⟩
  rwa [hY.range_fromSpec] at this

/-- For an affine open `Y` of `V`, a subring of the sections of `M = 𝔸^n_{V ×_{𝔸^r} 𝔸_Q}` over
the preimage of `Y` which contains the pullbacks of sections of `Y` and of `k[Q]` and the
coordinates is everything. -/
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
  obtain ⟨g1, g2, comp, hg1, e1, e2⟩ := exists_spec_maps_of_subring β a n Y hY hY' T h1 h2
  let Inc : CommRingCat.of T ⟶ Γ(𝔸(n; pullback a (Spec.map β)), prV β a n ⁻¹ᵁ Y) :=
    CommRingCat.ofHom T.subtype
  let j := hY'.fromSpec
  replace e1 : Spec.map Inc ≫ g1 = j ≫ prV β a n := e1
  replace e2 : Spec.map Inc ≫ g2 = j ≫ prQ β a n := e2
  have n2 := Scheme.ΓSpecIso_inv_naturality Inc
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
    exact hg1 q
  let ν' := IsOpenImmersion.lift j ν hrange
  have hν' : ν' ≫ j = ν := IsOpenImmersion.lift_fac _ _ _
  have e3 : Spec.map Inc ≫ ν' = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, hν', eν, Category.id_comp]
  exact eq_top_of_spec_retraction T ν' e3

section Kill

variable {U' M S : Scheme.{u}} (φ' : U' ⟶ M) {t : U' ⟶ S}
  (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)

include D in
private theorem der_one (Y : (TopologicalSpace.Opens U')ᵒᵖ) : D.d (X := Y) 1 = 0 := by
  have h := D.d_mul (X := Y) 1 1
  rw [one_mul] at h
  simp only [one_smul] at h
  have h' : D.d (X := Y) 1 = D.d (X := Y) 1 + D.d (X := Y) 1 := h
  simpa using h'

/-- The subring of sections of `𝒪_M` over `W` whose pullback is killed by `D`. -/
private def killSubring (W : M.Opens) : Subring Γ(M, W) where
  carrier := {b | D.d (X := op (φ' ⁻¹ᵁ W)) (φ'.app W b) = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, D.d_mul, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by
    simp only [Set.mem_setOf_eq, map_one]
    exact der_one D _
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, map_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [map_neg, map_neg, ha, neg_zero]

private theorem d_res {W W' : M.Opens} (h : W' ≤ W) (b : Γ(M, W)) :
    D.d (X := op (φ' ⁻¹ᵁ W')) (φ'.app W' (M.presheaf.map (homOfLE h).op b)) =
      (PresheafOfModulesOfCommRing.unit U'.presheaf).map (homOfLE (φ'.preimage_mono h)).op
        (D.d (X := op (φ' ⁻¹ᵁ W)) (φ'.app W b)) := by
  have h1 : φ'.app W' (M.presheaf.map (homOfLE h).op b) =
      U'.presheaf.map (homOfLE (φ'.preimage_mono h)).op (φ'.app W b) :=
    ConcreteCategory.congr_hom (Scheme.Hom.naturality φ' (homOfLE h).op) b
  rw [h1, D.d_map]

private theorem kill_res {W W' : M.Opens} (h : W' ≤ W) {b : Γ(M, W)}
    (hb : b ∈ killSubring φ' D W) : M.presheaf.map (homOfLE h).op b ∈ killSubring φ' D W' := by
  show D.d (X := op (φ' ⁻¹ᵁ W')) (φ'.app W' _) = 0
  rw [d_res]
  have : D.d (X := op (φ' ⁻¹ᵁ W)) (φ'.app W b) = 0 := hb
  rw [this, map_zero]
  rfl

private theorem kill_basicOpen {W : M.Opens} (hW : IsAffineOpen W)
    (hall : killSubring φ' D W = ⊤) (s : Γ(M, W)) :
    killSubring φ' D (M.basicOpen s) = ⊤ := by
  rw [eq_top_iff]
  intro b' _
  haveI := hW.isLocalization_basicOpen s
  obtain ⟨⟨x, ⟨y, hy⟩⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers s) b'
  have hle : M.basicOpen s ≤ W := M.basicOpen_le s
  have hrx : algebraMap Γ(M, W) Γ(M, M.basicOpen s) x ∈ killSubring φ' D (M.basicOpen s) :=
    kill_res φ' D hle (hall ▸ Subring.mem_top x)
  have hry : algebraMap Γ(M, W) Γ(M, M.basicOpen s) y ∈ killSubring φ' D (M.basicOpen s) :=
    kill_res φ' D hle (hall ▸ Subring.mem_top y)
  have hu : IsUnit (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(M, M.basicOpen s) ⟨y, hy⟩
  have hu' : IsUnit (φ'.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y)) :=
    hu.map (φ'.app (M.basicOpen s)).hom
  show D.d (X := op (φ' ⁻¹ᵁ M.basicOpen s)) (φ'.app (M.basicOpen s) b') = 0
  have hmul := D.d_mul (X := op (φ' ⁻¹ᵁ M.basicOpen s)) (φ'.app (M.basicOpen s) b')
    (φ'.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y))
  rw [← map_mul, hxy] at hmul
  have h1 : D.d (X := op (φ' ⁻¹ᵁ M.basicOpen s))
      (φ'.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y)) = 0 := hry
  have h2 : D.d (X := op (φ' ⁻¹ᵁ M.basicOpen s))
      (φ'.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) x)) = 0 := hrx
  rw [h1, h2, smul_zero, zero_add] at hmul
  obtain ⟨w, hw⟩ := hu'
  rw [← hw] at hmul
  have := congrArg (fun z => ((w⁻¹ : _ˣ) : Γ(U', φ' ⁻¹ᵁ M.basicOpen s)) • z) hmul
  simpa [smul_smul] using this.symm

private theorem kill_all {A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u)
    (φ' : U' ⟶ 𝔸(n; pullback a (Spec.map β)))
    (hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)),
      (prV β a n).app Y r ∈ killSubring φ' D (prV β a n ⁻¹ᵁ Y))
    (hQ : ∀ x : AQ, (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x) ∈ killSubring φ' D ⊤)
    (hz : ∀ i : n, AffineSpace.coord _ i ∈ killSubring φ' D ⊤)
    (W : (𝔸(n; pullback a (Spec.map β))).Opens) : killSubring φ' D W = ⊤ := by
  haveI := isAffineHom_prV β a n
  rw [eq_top_iff]
  intro b _
  show D.d (X := op (φ' ⁻¹ᵁ W)) (φ'.app W b) = 0
  refine TopCat.Presheaf.IsSheaf.section_ext (F := U'.presheaf) U'.sheaf.property
    (U := op (φ' ⁻¹ᵁ W)) (s := D.d (X := op (φ' ⁻¹ᵁ W)) (φ'.app W b)) (t := 0) ?_
  intro x hx
  have hp : φ' x ∈ W := hx
  obtain ⟨Y, hY, hqY⟩ : ∃ Y : Vs.Opens, IsAffineOpen Y ∧ prV β a n (φ' x) ∈ Y :=
    ⟨(Vs.affineCover.f (Vs.affineCover.idx (prV β a n (φ' x)))).opensRange,
      isAffineOpen_opensRange _, Vs.affineCover.covers _⟩
  have hY' : IsAffineOpen (prV β a n ⁻¹ᵁ Y) := IsAffineHom.isAffine_preimage _ hY
  obtain ⟨s, hsW, hxs⟩ := hY'.exists_basicOpen_le (V := W) ⟨φ' x, hp⟩ hqY
  have hall : killSubring φ' D (prV β a n ⁻¹ᵁ Y) = ⊤ :=
    subring_eq_top β a n Y hY _ (hV Y) (fun x => kill_res φ' D le_top (hQ x))
      (fun i => kill_res φ' D le_top (hz i))
  have hbs := kill_basicOpen φ' D hY' hall s
  refine ⟨φ' ⁻¹ᵁ (𝔸(n; pullback a (Spec.map β))).basicOpen s, φ'.preimage_mono hsW, hxs, ?_⟩
  have h0 : (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hsW).op b ∈
      killSubring φ' D ((𝔸(n; pullback a (Spec.map β))).basicOpen s) := hbs ▸ Subring.mem_top _
  have h1 := d_res φ' D hsW b
  have h0' : D.d (X := op (φ' ⁻¹ᵁ (𝔸(n; pullback a (Spec.map β))).basicOpen s))
      (φ'.app _ ((𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hsW).op b)) = 0 := h0
  rw [h0'] at h1
  exact h1.symm.trans (map_zero _).symm

end Kill

/-- Difference of two derivations. -/
private def subDer {X S : Scheme.{u}} {t : X ⟶ S}
    (D₁ D₂ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation t.c) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation t.c where
  d := fun {Y} => D₁.d (X := Y) - D₂.d (X := Y)
  d_mul := fun {Y} a b => by
    simp only [AddMonoidHom.sub_apply, D₁.d_mul, D₂.d_mul, smul_sub]
    abel
  d_map := fun {Y Z} g x => by
    simp only [AddMonoidHom.sub_apply, map_sub, D₁.d_map, D₂.d_map]
    rfl
  d_app := fun {Y} a => by
    simp only [AddMonoidHom.sub_apply, D₁.d_app, D₂.d_app, sub_zero]

/-- The zero derivation. -/
private def zeroDer {X S : Scheme.{u}} (t : X ⟶ S) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation t.c where
  d := 0
  d_mul := fun {Y} a b => by simp
  d_map := fun {Y Z} g x => by simp; rfl
  d_app := fun {Y} a => by simp

private theorem derivation_eq_of_etale {U' M S : Scheme.{u}} (φ' : U' ⟶ M) [Etale φ']
    (N : M ⟶ S) (t : U' ⟶ S) (h : φ' ≫ N = t)
    (D₁ D₂ : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (H : ∀ (V : M.Opens) (a : Γ(M, V)),
      D₁.d (X := op (φ' ⁻¹ᵁ V)) (φ'.app V a) = D₂.d (X := op (φ' ⁻¹ᵁ V)) (φ'.app V a)) :
    D₁ = D₂ := by
  subst h
  obtain ⟨δU, -, huniq⟩ := MMP.Etale.existsUnique_derivation_extension φ' N (zeroDer N)
  have h1 : subDer D₁ D₂ = δU := huniq _ (fun V a => by
    show D₁.d _ - D₂.d _ = _
    rw [H V a, sub_self]; exact (map_zero _).symm)
  have h2 : zeroDer (φ' ≫ N) = δU := huniq _ (fun V a => (map_zero _).symm)
  have h3 : subDer D₁ D₂ = zeroDer (φ' ≫ N) := h1.trans h2.symm
  apply PresheafOfModulesOfCommRing.Derivation.ext
  ext Y x
  have := congrArg (fun D => D.d (X := Y) x) h3
  simpa [subDer, zeroDer, sub_eq_zero] using this

private theorem kill_pullback {U' M Vs B : Scheme.{u}} (φ' : U' ⟶ M) (p : M ⟶ Vs) (e : Vs ⟶ B)
    [IsOpenImmersion e] (t : U' ⟶ B) (E : φ' ≫ p ≫ e = t)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (Y : Vs.Opens) (r : Γ(Vs, Y)) :
    D.d (X := op (φ' ⁻¹ᵁ (p ⁻¹ᵁ Y))) (φ'.app (p ⁻¹ᵁ Y) (p.app Y r)) = 0 := by
  subst E
  have aux : ∀ (Z : B.Opens) (Y : Vs.Opens) (hZ : e ⁻¹ᵁ Z = Y) (r₀ : Γ(B, Z)),
      D.d (X := op (φ' ⁻¹ᵁ (p ⁻¹ᵁ Y))) (φ'.app (p ⁻¹ᵁ Y)
        (p.app Y (Vs.presheaf.map (eqToHom hZ.symm).op (e.app Z r₀)))) = 0 := by
    intro Z Y hZ r₀
    subst hZ
    have := D.d_app (X := op Z) r₀
    have hid : Vs.presheaf.map (eqToHom (rfl : e ⁻¹ᵁ Z = e ⁻¹ᵁ Z).symm).op = 𝟙 _ := by
      simp
    rw [hid]
    exact this
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, (e.appIso Y).hom r₀ = r :=
    ⟨(e.appIso Y).inv r, ConcreteCategory.congr_hom (e.appIso Y).inv_hom_id r⟩
  subst hr₀
  rw [Scheme.Hom.appIso_hom]
  exact aux (e ''ᵁ Y) Y (e.preimage_image_eq Y) r₀

/-- A derivation killing the pullbacks of a set `G` generating `k[Q]` together with the constants
`κ K` kills the pullbacks of all of `k[Q]`. -/
private theorem kill_prQ_of_closure {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs B : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (e : Vs ⟶ B) (sB : B ⟶ Spec K)
    (κ : K ⟶ AQ) (hk : prQ β a n ≫ Spec.map κ = prV β a n ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    {U' : Scheme.{u}} (φ' : U' ⟶ 𝔸(n; pullback a (Spec.map β)))
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation
      (φ' ≫ prV β a n ≫ e).c)
    (hG' : ∀ x ∈ G, (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x) ∈ killSubring φ' D ⊤) :
    ∀ x : AQ, (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x) ∈ killSubring φ' D ⊤ := by
  let ρ : AQ →+* Γ(𝔸(n; pullback a (Spec.map β)), ⊤) :=
    ((Scheme.ΓSpecIso AQ).inv ≫ (prQ β a n).appTop).hom
  have hsub : Subring.closure (G ∪ Set.range κ) ≤ (killSubring φ' D ⊤).comap ρ := by
    rw [Subring.closure_le]
    rintro x (hx | ⟨c, rfl⟩)
    · exact hG' x hx
    · show D.d (X := op (φ' ⁻¹ᵁ ⊤)) (φ'.app ⊤ _) = 0
      have h1 : (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv (κ c)) =
          (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := by
        rw [← hk]
        exact congrArg (prQ β a n).appTop
          (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c)
      have h1' : ρ (κ c) = (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := h1
      rw [h1']
      exact D.d_app (X := op ⊤) (sB.appTop ((Scheme.ΓSpecIso K).inv c))
  rw [hG] at hsub
  exact fun x => hsub (Subring.mem_top x)

/-- Two derivations of `𝒪_{U'}` relative to `B`, for `U' ⟶ M` étale, which agree on the pullbacks
of the coordinates of `M = 𝔸^n_{V ×_{𝔸^r} 𝔸_Q}` and of a set `G` generating `k[Q]` together with
the constants `κ K`, are equal. -/
private theorem derivation_ext_aux {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs B : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K)
    (κ : K ⟶ AQ) (hk : prQ β a n ≫ Spec.map κ = prV β a n ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    {U' : Scheme.{u}} (φ' : U' ⟶ 𝔸(n; pullback a (Spec.map β))) [Etale φ'] (t : U' ⟶ B)
    (E : φ' ≫ prV β a n ≫ e = t)
    (D₁ D₂ : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (hz : ∀ i : n, D₁.d (X := op ⊤) (φ'.appTop (AffineSpace.coord _ i)) =
      D₂.d (X := op ⊤) (φ'.appTop (AffineSpace.coord _ i)))
    (hQ : ∀ x ∈ G,
      D₁.d (X := op ⊤) (φ'.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x))) =
      D₂.d (X := op ⊤) (φ'.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x)))) :
    D₁ = D₂ := by
  subst E
  refine derivation_eq_of_etale φ' (prV β a n ≫ e) _ rfl D₁ D₂ ?_
  intro V b
  let D := subDer D₁ D₂
  have hDd : ∀ (W : U'.Opens) (x : Γ(U', W)),
      D.d (X := op W) x = D₁.d (X := op W) x - D₂.d (X := op W) x := fun W x => rfl
  have hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)),
      (prV β a n).app Y r ∈ killSubring φ' D (prV β a n ⁻¹ᵁ Y) :=
    fun Y r => kill_pullback φ' (prV β a n) e _ rfl D Y r
  have hz' : ∀ i : n, AffineSpace.coord _ i ∈ killSubring φ' D ⊤ := fun i => by
    show D.d (X := op (φ' ⁻¹ᵁ ⊤)) (φ'.app ⊤ _) = 0
    rw [hDd]
    exact sub_eq_zero.2 (hz i)
  have hQ' := kill_prQ_of_closure β a n e sB κ hk G hG φ' D fun x hx => by
    show D.d (X := op (φ' ⁻¹ᵁ ⊤)) (φ'.app ⊤ _) = 0
    rw [hDd]
    exact sub_eq_zero.2 (hQ x hx)
  have := kill_all (D := D) β a n φ' hV hQ' hz' V
  have hb : b ∈ killSubring φ' D V := this ▸ Subring.mem_top b
  have hb' : D.d (X := op (φ' ⁻¹ᵁ V)) (φ'.app V b) = 0 := hb
  rw [hDd] at hb'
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

end

/-- **Derivations in a toroidal chart are determined by coordinates and monomials.** Let `c` be a
toroidal chart of `(W, D_W, f)` and `U₁ ⊆ U` open. Two derivations of `𝒪_{U₁}` killing
`(f ∘ φ)⁻¹ 𝒪_B` which agree on the coordinates `z_j` and on the monomials `χ^q` (`q ∈ Q`) are
equal. -/
@[mmp "lem_tzn1_log_derivations_chart_uniqueness"]
public theorem ToroidalChartOverBase.derivation_ext {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (D₁ D₂ : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation
      (U₁.ι ≫ c.φ ≫ f).c)
    (hz : ∀ j : Fin c.m,
      D₁.d (X := op ⊤) (U₁.ι.appTop (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩))) =
        D₂.d (X := op ⊤) (U₁.ι.appTop (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩))))
    (hχ : ∀ q : c.Q,
      D₁.d (X := op ⊤) (U₁.ι.appTop
        ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))) =
      D₂.d (X := op ⊤) (U₁.ι.appTop
        ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.of' k c.Q q))))) :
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
  have hφ : κ₀ ≫ φu = (Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop :=
    CommRingCat.hom_ext (RingHom.ext fun x => MvPolynomial.eval₂Hom_C _ _ x)
  have hk := hk_aux β φu (ULift.{u} (Fin c.m)) κ₀ κ hκ (c.V.ι ≫ sB) hφ
  have hE : (U₁.ι ≫ c.ψ) ≫ prV β (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m)) ≫
      c.V.ι = U₁.ι ≫ c.φ ≫ f := by
    have := congrArg (U₁.ι ≫ ·) c.pr_comp_ψ
    simpa only [Category.assoc] using this
  exact derivation_ext_aux β (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m)) c.V.ι sB κ
    hk (Set.range (AddMonoidAlgebra.of' k c.Q)) (closure_of'_union_range k c.Q)
    (U₁.ι ≫ c.ψ) (U₁.ι ≫ c.φ ≫ f) hE D₁ D₂ (fun i => hz i.down)
    (by rintro x ⟨q, rfl⟩; exact hχ q)

end MMP
