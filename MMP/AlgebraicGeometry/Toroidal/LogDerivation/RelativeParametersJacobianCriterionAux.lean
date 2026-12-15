module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartExtAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.ParametersAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.CoordinatesIndependentAux

/-!
Helpers of card `lem_tzn1_parameters_criterion_several`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_parameters_criterion_several` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_parameters_criterion_several

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KaehlerDifferential




/-! ### Jacobian criterion for étaleness -/

theorem formallyEtale_of_bijective_mapBaseChange
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
    [Algebra R B] [IsScalarTower R A B] [Algebra.FormallySmooth R B]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R A B)) :
    Algebra.FormallyEtale A B := by
  have hsurj := h.2
  have hinj := h.1
  have hΩ : Subsingleton Ω[B⁄A] := by
    refine ⟨fun a b => ?_⟩
    have : ∀ a : Ω[B⁄A], a = 0 := by
      intro a
      obtain ⟨a', rfl⟩ := KaehlerDifferential.map_surjective R A B a
      obtain ⟨p, rfl⟩ := hsurj a'
      exact (KaehlerDifferential.exact_mapBaseChange_map R A B _).2 ⟨p, rfl⟩
    rw [this a, this b]
  have hH : Subsingleton (Algebra.H1Cotangent A B) := by
    haveI : Subsingleton (Algebra.H1Cotangent R B) :=
      ((Algebra.formallySmooth_iff R B).1 inferInstance).2
    refine ⟨fun a b => ?_⟩
    have key : ∀ y : Algebra.H1Cotangent A B, y = 0 := by
      intro y
      have h0 : Algebra.H1Cotangent.δ R A B y = 0 := by
        apply hinj
        have := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B
          (Algebra.H1Cotangent.δ R A B y)).2 ⟨y, rfl⟩
        simpa using this
      obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R A B y).1 h0
      rw [Subsingleton.elim z 0]; simp
    rw [key a, key b]
  exact (Algebra.formallyEtale_iff A B).2 ⟨hΩ, hH⟩

/-- **Jacobian criterion.** Let `ζ : R₀[X_ι] → B` be formally étale, `D_l` derivations of `B` over
`R₀` dual to the coordinates `ζ X_k`, and `ζ'` another `R₀`-algebra map. If the matrix
`(D_l (ζ' X_i))` is invertible, then `ζ'` is formally étale. -/
theorem formallyEtale_of_derivation_matrix {R0 B : Type*} [CommRing R0] [CommRing B]
    [Algebra R0 B] {ι : Type*} [Fintype ι] [DecidableEq ι] [Algebra.FormallySmooth R0 B]
    (ζ ζ' : MvPolynomial ι R0 →ₐ[R0] B) (hζ : ζ.toRingHom.FormallyEtale)
    (D : ι → Derivation R0 B B)
    (hD : ∀ l k, D l (ζ (MvPolynomial.X k)) = if l = k then 1 else 0)
    (hC : IsUnit (Matrix.of fun i l => D l (ζ' (MvPolynomial.X i))).det) :
    ζ'.toRingHom.FormallyEtale := by
  classical
  letI : Algebra (MvPolynomial ι R0) B := ζ.toRingHom.toAlgebra
  haveI : IsScalarTower R0 (MvPolynomial ι R0) B :=
    IsScalarTower.of_algebraMap_eq fun r => (ζ.commutes r).symm
  haveI : Algebra.FormallyEtale (MvPolynomial ι R0) B := hζ
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale R0 (MvPolynomial ι R0) B
  let bζ : Module.Basis ι B Ω[B⁄R0] := hbc.basis (mvPolynomialBasis R0 ι)
  have hbζ : ∀ k, bζ k = KaehlerDifferential.D R0 B (ζ (MvPolynomial.X k)) := by
    intro k
    rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, KaehlerDifferential.map_D]
    rfl
  have hrepr : ∀ (ω : Ω[B⁄R0]) (l : ι), bζ.repr ω l = (D l).liftKaehlerDifferential ω := by
    intro ω l
    conv_rhs => rw [← bζ.sum_repr ω]
    rw [map_sum]
    simp only [map_smul, hbζ, Derivation.liftKaehlerDifferential_comp_D, hD, smul_eq_mul]
    simp
  let w : ι → Ω[B⁄R0] := fun i => KaehlerDifferential.D R0 B (ζ' (MvPolynomial.X i))
  have hw : IsUnit (bζ.det w) := by
    rw [Module.Basis.det_apply]
    have : bζ.toMatrix w = (Matrix.of fun i l => D l (ζ' (MvPolynomial.X i))).transpose := by
      ext i j
      rw [Module.Basis.toMatrix_apply, hrepr]
      simp [w, Derivation.liftKaehlerDifferential_comp_D]
    rw [this, Matrix.det_transpose]
    exact hC
  obtain ⟨hli, hspan⟩ := (bζ.is_basis_iff_det).2 hw
  let bw : Module.Basis ι B Ω[B⁄R0] := Module.Basis.mk hli hspan.ge
  letI : Algebra (MvPolynomial ι R0) B := ζ'.toRingHom.toAlgebra
  haveI : IsScalarTower R0 (MvPolynomial ι R0) B :=
    IsScalarTower.of_algebraMap_eq fun r => (ζ'.commutes r).symm
  show Algebra.FormallyEtale (MvPolynomial ι R0) B
  refine formallyEtale_of_bijective_mapBaseChange (R := R0) ?_
  let bdom := (mvPolynomialBasis R0 ι).baseChange B
  have key : KaehlerDifferential.mapBaseChange R0 (MvPolynomial ι R0) B =
      (bdom.equiv bw (Equiv.refl ι) : _ →ₗ[B] _) := by
    apply bdom.ext
    intro i
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]
    simp only [bdom, Module.Basis.baseChange_apply, mapBaseChange_tmul, one_smul,
      KaehlerDifferential.map_D, mvPolynomialBasis_apply, w]
    rfl
  rw [key]
  exact (bdom.equiv bw (Equiv.refl ι)).bijective

/-- The component of a derivation of `𝒪_X` at an open `U`, as an additive endomorphism of
`Γ(X, U)`. -/
def dd {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (U : X.Opens) :
    Γ(X, U) →+ Γ(X, U) := D.d (X := op U)

theorem dd_mul {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (U : X.Opens)
    (a b : Γ(X, U)) : dd D U (a * b) = a * dd D U b + b * dd D U a :=
  D.d_mul (X := op U) a b


open Helpers_lem_tzn1_log_derivations_chart_uniqueness in
theorem kill_M0 {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs B : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K) (κ : K ⟶ AQ)
    (hk : prQ β a PEmpty.{u+1} ≫ Spec.map κ = prV β a PEmpty.{u+1} ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    {U' : Scheme.{u}} (φ' : U' ⟶ pullback a (Spec.map β)) (t : U' ⟶ B)
    (E : φ' ≫ pullback.fst a (Spec.map β) ≫ e = t)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (hQ : ∀ x ∈ G, D.d (X := op ⊤)
      (φ'.appTop ((pullback.snd a (Spec.map β)).appTop ((Scheme.ΓSpecIso AQ).inv x))) = 0)
    (Y : (pullback a (Spec.map β)).Opens) (s : Γ(pullback a (Spec.map β), Y)) :
    D.d (X := op (φ' ⁻¹ᵁ Y)) (φ'.app Y s) = 0 := by
  obtain ⟨φ'', hφ''⟩ : ∃ φ'' : U' ⟶ 𝔸(PEmpty.{u+1}; pullback a (Spec.map β)),
      φ'' ≫ (𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) = φ' :=
    ⟨AffineSpace.homOfVector φ' PEmpty.elim, AffineSpace.homOfVector_over _ _⟩
  subst hφ''
  have hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)),
      (prV β a PEmpty.{u+1}).app Y r ∈ killSubring φ'' D (prV β a PEmpty.{u+1} ⁻¹ᵁ Y) :=
    fun Y r => kill_pullback φ'' (prV β a PEmpty.{u+1}) e t
      (by simpa [prV, Category.assoc] using E) D Y r
  have hQ' : ∀ x : AQ, (prQ β a PEmpty.{u+1}).appTop ((Scheme.ΓSpecIso AQ).inv x) ∈
      killSubring φ'' D ⊤ := by
    let ρ : AQ →+* Γ(𝔸(PEmpty.{u+1}; pullback a (Spec.map β)), ⊤) :=
      ((Scheme.ΓSpecIso AQ).inv ≫ (prQ β a PEmpty.{u+1}).appTop).hom
    have hsub : Subring.closure (G ∪ Set.range κ) ≤ (killSubring φ'' D ⊤).comap ρ := by
      rw [Subring.closure_le]
      rintro x (hx | ⟨c, rfl⟩)
      · exact hQ x hx
      · show D.d (X := op (φ'' ⁻¹ᵁ ⊤)) (φ''.app ⊤ _) = 0
        have h1 : (prQ β a PEmpty.{u+1}).appTop ((Scheme.ΓSpecIso AQ).inv (κ c)) =
            (prV β a PEmpty.{u+1} ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := by
          rw [← hk]
          exact congrArg (prQ β a PEmpty.{u+1}).appTop
            (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c)
        have h1' : ρ (κ c) =
            (prV β a PEmpty.{u+1} ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := h1
        rw [h1']
        subst E
        exact D.d_app (X := op ⊤) (sB.appTop ((Scheme.ΓSpecIso K).inv c))
    rw [hG] at hsub
    exact fun x => hsub (Subring.mem_top x)
  have := kill_all D β a PEmpty.{u+1} φ'' hV hQ' (fun i => i.elim)
    ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) ⁻¹ᵁ Y)
  have hb : (𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _).app Y s ∈
      killSubring φ'' D ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) ⁻¹ᵁ Y) :=
    this ▸ Subring.mem_top _
  exact hb

/-! ### Linear algebra over a field -/

/-- If `A * J` is invertible, then `J` has `n` rows forming an invertible matrix. -/
theorem exists_rows_det_ne_zero {F : Type*} [Field F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (J : Matrix (Fin m) (Fin n) F) (h : (A * J).det ≠ 0) :
    ∃ σ : Fin n → Fin m, Function.Injective σ ∧ (J.submatrix σ id).det ≠ 0 := by
  classical
  have hrank : (A * J).rank = n := by
    have : IsUnit (A * J) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    simpa using Matrix.rank_of_isUnit _ this
  have h1 : n ≤ J.rank := by
    have h0 := Matrix.rank_mul_le_right A J
    rwa [hrank] at h0
  rw [Matrix.rank_eq_finrank_span_row] at h1
  have htop : Submodule.span F (Set.range J.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm
    · have := Submodule.finrank_le (Submodule.span F (Set.range J.row))
      simpa using this
    · simpa using h1
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent F (Set.range J.row)
  rw [htop] at hbspan
  haveI : Finite b := (Set.finite_range J.row).subset hbs
  haveI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by
    have h2 := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hbspan] at h2
    simpa using h2.symm
  let e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ p : Fin n, ∃ l : Fin m, J.row l = (e p).1 := fun p => hbs (e p).2
  choose σ hσ using hex
  have hrows : (J.submatrix σ id).row = fun p => (e p).1 := by
    funext p; funext j
    exact congrFun (hσ p) j
  have hli : LinearIndependent F (J.submatrix σ id).row := by
    rw [hrows]
    exact hbli.comp e e.injective
  refine ⟨σ, ?_, ?_⟩
  · intro p q hpq
    apply e.injective
    apply Subtype.ext
    rw [← hσ p, ← hσ q, hpq]
  · have : IsUnit (J.submatrix σ id) := (Matrix.linearIndependent_rows_iff_isUnit).1 hli
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero

/-- Completing the `n` rows of an invertible `n × n` minor of `J` by unit vectors gives an
invertible square matrix. -/
theorem exists_perm_det_ne_zero {F : Type*} [Field F] {n m : ℕ} (hn : n ≤ m)
    (σ : Fin n → Fin m) (hσ : Function.Injective σ) (J : Matrix (Fin m) (Fin n) F)
    (hJ : (J.submatrix σ id).det ≠ 0) :
    ∃ π : Equiv.Perm (Fin m), (∀ p, π (Fin.castLE hn p) = σ p) ∧
      ∀ C : Matrix (Fin m) (Fin m) F, (∀ (i : Fin m) (h : i.val < n) l, C i l = J l ⟨i, h⟩) →
        (∀ i : Fin m, ¬ i.val < n → ∀ l, C i l = if l = π i then 1 else 0) → C.det ≠ 0 := by
  classical
  let e : Set.range (Fin.castLE hn) ≃ Set.range σ :=
    (Equiv.ofInjective _ (Fin.castLE_injective hn)).symm.trans (Equiv.ofInjective σ hσ)
  have hπ : ∀ p, e.extendSubtype (Fin.castLE hn p) = σ p := by
    intro p
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨p, rfl⟩]
    have : (⟨Fin.castLE hn p, ⟨p, rfl⟩⟩ : Set.range (Fin.castLE hn)) =
        Equiv.ofInjective _ (Fin.castLE_injective hn) p := rfl
    simp only [e, Equiv.trans_apply]
    rw [this, Equiv.symm_apply_apply]
    rfl
  refine ⟨e.extendSubtype, hπ, ?_⟩
  intro C hC1 hC2
  set π := e.extendSubtype with hπdef
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
  have hzero : ∀ v : Fin m → F, Matrix.vecMul v C = 0 → v = 0 := by
    intro v hv
    have hl : ∀ l, ∑ i, v i * C i l = 0 := fun l => by
      simpa [Matrix.vecMul, dotProduct] using congrFun hv l
    have h1 : ∀ p : Fin n, ∑ q : Fin n, J (σ p) q * v (Fin.castLE hn q) = 0 := by
      intro p
      have hp := hl (σ p)
      have hsum : ∑ q : Fin n, J (σ p) q * v (Fin.castLE hn q) = ∑ i, v i * C i (σ p) := by
        refine Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ ?_ ?_
        · intro i hi
          have hin : ¬ i.val < n := fun h => hi ⟨⟨i, h⟩, rfl⟩
          rw [hC2 i hin, if_neg, mul_zero]
          intro h
          apply hi
          refine ⟨p, ?_⟩
          apply π.injective
          rw [hπ p, ← h]
        · intro q
          rw [hC1 (Fin.castLE hn q) q.2 (σ p)]
          rw [mul_comm]
          rfl
      rw [hsum, hp]
    have h2 : ∀ q : Fin n, v (Fin.castLE hn q) = 0 := by
      have := Matrix.eq_zero_of_mulVec_eq_zero hJ (v := fun q => v (Fin.castLE hn q)) (by
        funext p
        simpa [Matrix.mulVec, dotProduct] using h1 p)
      exact fun q => congrFun this q
    funext i
    by_cases hi : i.val < n
    · have := h2 ⟨i, hi⟩
      simpa using this
    · have hli := hl (π i)
      rw [Finset.sum_eq_single i] at hli
      · rw [hC2 i hi, if_pos rfl, mul_one] at hli
        simpa using hli
      · intro i' _ hi'
        by_cases hi'n : i'.val < n
        · have := h2 ⟨i', hi'n⟩
          have e' : Fin.castLE hn ⟨i', hi'n⟩ = i' := rfl
          rw [e'] at this
          rw [this, zero_mul]
        · rw [hC2 i' hi'n, if_neg, mul_zero]
          intro h
          exact hi' (π.injective h).symm
      · simp
  intro v w hvw
  have := hzero (v - w) (by rw [Matrix.sub_vecMul]; simp only at hvw; rw [hvw, sub_self])
  exact sub_eq_zero.1 this

/-- The inverse of `appIso` on the top section of an open subscheme is a restriction of
`topIso`. -/
theorem appIso_inv_eq (W : Scheme.{u}) (W₀ : W.Opens) (y : Γ(W₀.toScheme, ⊤)) :
    (W₀.ι.appIso ⊤).inv y =
      W.presheaf.map (homOfLE (W₀.ι_image_le ⊤)).op (W₀.topIso.hom y) := by
  have key : ∀ {A : (W.Opens)ᵒᵖ} (g : A ⟶ A) (z : W.presheaf.obj A),
      (W.presheaf.map g) z = z := fun {A} g z => by
    rw [Subsingleton.elim g (𝟙 A)]
    exact ConcreteCategory.congr_hom (W.presheaf.map_id A) z
  have h1 : (W₀.ι.appIso ⊤).hom
      (W.presheaf.map (homOfLE (W₀.ι_image_le ⊤)).op (W₀.topIso.hom y)) = y := by
    rw [Scheme.Hom.appIso_hom]
    simp only [Scheme.Opens.topIso_hom, Scheme.Opens.ι_app]
    erw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    erw [← Functor.map_comp]
    exact key _ y
  have := congrArg (W₀.ι.appIso ⊤).inv h1
  have h2 := Iso.hom_inv_id_apply (W₀.ι.appIso ⊤)
    (W.presheaf.map (homOfLE (W₀.ι_image_le ⊤)).op (W₀.topIso.hom y))
  exact (h2.symm.trans this).symm

/-! ### Auxiliary facts on sections, evaluations and derivations -/

theorem exists_cast {X S : Scheme.{u}} {g g' : X ⟶ S} (h : g = g')
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) :
    ∃ D' : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g'.c,
      ∀ (Y : X.Opens) (s : Γ(X, Y)), D'.d (X := op Y) s = D.d (X := op Y) s := by
  subst h
  exact ⟨D, fun _ _ => rfl⟩

theorem germ_app_eq_rho {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X) {w : Y}
    (hx : g.base x = w) (O : Y.Opens) (hO : w ∈ O) (hxO : x ∈ g ⁻¹ᵁ O) (t : Γ(Y, O)) :
    X.presheaf.germ (g ⁻¹ᵁ O) x hxO (g.app O t) =
      (g.stalkMap x).hom
        ((Y.presheaf.stalkCongr (.of_eq hx)).inv.hom (Y.presheaf.germ O w hO t)) := by
  subst hx
  have := Scheme.Hom.germ_stalkMap g O x hO
  simp [← this]

theorem app_res {X W : Scheme.{u}} (g : X ⟶ W) {V V' : W.Opens} (hle : V' ≤ V)
    (s : Γ(W, V)) :
    g.app V' (W.presheaf.map (homOfLE hle).op s) =
      X.presheaf.map (homOfLE (g.preimage_mono hle)).op (g.app V s) :=
  congrArg (fun F => F.hom s) (Scheme.Hom.naturality g (homOfLE hle).op)

/-- Evaluation of a section at two equal points. -/
theorem evaluation_eq_zero_congr {X : Scheme.{u}} {V : X.Opens} (s : Γ(X, V)) {x y : X}
    (h : x = y) (hx : x ∈ V) (hy : y ∈ V) :
    X.evaluation V x hx s = 0 ↔ X.evaluation V y hy s = 0 := by
  subst h
  rfl

/-- Evaluation of a pulled-back section vanishes iff the evaluation of the section does. -/
theorem evaluation_app_eq_zero_iff {U W : Scheme.{u}} (φ : U ⟶ W) {V : W.Opens}
    (s : Γ(W, V)) (x : U) (hx : φ x ∈ V) :
    U.evaluation (φ ⁻¹ᵁ V) x hx (φ.app V s) = 0 ↔ W.evaluation V (φ x) hx s = 0 := by
  have h1 := Scheme.evaluation_eq_zero_iff_notMem_basicOpen U x (show x ∈ φ ⁻¹ᵁ V from hx)
    (φ.app V s)
  have h2 := Scheme.evaluation_eq_zero_iff_notMem_basicOpen W (φ x) hx s
  rw [h1, h2, ← Scheme.preimage_basicOpen]
  rfl

/-- Evaluation commutes with restriction. -/
theorem evaluation_res {U : Scheme.{u}} {V V' : U.Opens} (h : V' ≤ V) (x : U)
    (hx : x ∈ V') (a : Γ(U, V)) :
    U.evaluation V' x hx (U.presheaf.map (homOfLE h).op a) = U.evaluation V x (h hx) a := by
  simp only [Scheme.evaluation]
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply]
  congr 1
  exact U.presheaf.germ_res_apply (homOfLE h) x hx a

/-! ### Replacing coordinates of an étale chart -/

/-- Around a point of `U` there are an affine open `N0` and an affine open `T` of the base such that
the étale map `ψ` restricted to `N0` factors through `𝔸^m_T`. -/
theorem exists_affine_chart_data {U S : Scheme.{u}} {m : ℕ}
    (ψ : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ] (x : U) (U₁ : U.Opens) (hxU₁ : x ∈ U₁) :
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (fT : T ⟶ S) (_ : IsOpenImmersion fT)
      (N0 : U.Opens) (_ : IsAffineOpen N0) (_ : x ∈ N0) (_ : N0 ≤ U₁)
      (ψt : N0.toScheme ⟶ 𝔸(ULift.{u} (Fin m); T)) (_ : Etale ψt),
      ψt ≫ AffineSpace.map _ fT = N0.ι ≫ ψ := by
  obtain ⟨i0, s0, hs0⟩ := S.affineCover.exists_eq ((𝔸(ULift.{u} (Fin m); S) ↘ S) (ψ.base x))
  let T : Scheme.{u} := S.affineCover.X i0
  let fT : T ⟶ S := S.affineCover.f i0
  haveI : IsAffine T := inferInstance
  haveI : IsOpenImmersion fT := inferInstance
  let g : 𝔸(ULift.{u} (Fin m); T) ⟶ 𝔸(ULift.{u} (Fin m); S) := AffineSpace.map _ fT
  haveI : IsOpenImmersion g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) fT).flip
      (inferInstance : IsOpenImmersion fT)
  have hpt : ψ.base x ∈ Set.range g.base := by
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := 𝔸(ULift.{u} (Fin m); S) ↘ S) (g := fT) (ψ.base x) s0 hs0.symm
    refine ⟨(AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) fT).isoPullback.inv z, ?_⟩
    have := (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) fT).isoPullback_inv_fst
    rw [← hz1, ← this]
    rfl
  obtain ⟨N0, hN0, hxN0, hN0le⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := x)
    (U := ψ ⁻¹ᵁ g.opensRange ⊓ U₁) ⟨hpt, hxU₁⟩
  have hN0ψ : N0 ≤ ψ ⁻¹ᵁ g.opensRange := fun z hz => (hN0le hz).1
  have hN0U : N0 ≤ U₁ := fun z hz => (hN0le hz).2
  have hrange : Set.range (N0.ι ≫ ψ).base ⊆ Set.range g.base := by
    rintro _ ⟨z, rfl⟩
    exact hN0ψ z.2
  let ψt : N0.toScheme ⟶ 𝔸(ULift.{u} (Fin m); T) := IsOpenImmersion.lift g (N0.ι ≫ ψ) hrange
  have hψt : ψt ≫ g = N0.ι ≫ ψ := IsOpenImmersion.lift_fac g (N0.ι ≫ ψ) hrange
  haveI : Etale (N0.ι ≫ ψ) := inferInstance
  haveI : Etale ψt := MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) ψt g
    inferInstance (by rw [hψt]; infer_instance)
  exact ⟨T, inferInstance, fT, inferInstance, N0, hN0, hxN0, hN0U, ψt, inferInstance, hψt⟩




open Helpers_lem_tzn1_log_derivations_chart_uniqueness in

theorem finite_addMonoidHom {k G : Type*} [Field k] [AddCommGroup G] [AddGroup.FG G] :
    Module.Finite k (G →+ k) := by
  haveI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨s, hs⟩ := Module.finite_def.1 (inferInstance : Module.Finite ℤ G)
  let L : (G →+ k) →ₗ[k] (s → k) :=
    { toFun := fun φ i => φ i
      map_add' := fun φ ψ => rfl
      map_smul' := fun c φ => rfl }
  have hinj : Function.Injective L := by
    intro φ ψ h
    have h1 : ∀ i : s, φ i = ψ i := fun i => congrFun h i
    ext x
    have hx : x ∈ Submodule.span ℤ (s : Set G) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem a ha => exact h1 ⟨a, ha⟩
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul n a _ ha => simp [ha]
  exact Module.Finite.of_injective L hinj


end Helpers_lem_tzn1_parameters_criterion_several
