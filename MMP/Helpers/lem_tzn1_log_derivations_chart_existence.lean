module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_log_derivations_chart_existence`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_derivations_chart_existence` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_derivations_chart_existence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite





/-! ### Weight derivations of `k[Q][z]` -/

section Wt

variable {k B N : Type*} [CommRing k] [CommRing B] [Algebra k B] [AddCommMonoid N]

/-- The linear map `∑ bₙ xⁿ ↦ ∑ (d bₙ + c n • bₙ) xⁿ` of `B[N]`. -/
noncomputable def wtLin (d : Derivation k B B) (c : N →+ k) :
    AddMonoidAlgebra B N →ₗ[k] AddMonoidAlgebra B N :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    (Finsupp.lsum k fun n => (Finsupp.lsingle n).comp
      (d.toLinearMap + c n • LinearMap.id)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem wtLin_single (d : Derivation k B B) (c : N →+ k) (n : N) (b : B) :
    wtLin d c (AddMonoidAlgebra.single n b) = AddMonoidAlgebra.single n (d b + c n • b) := by
  simp only [wtLin, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeffLinearEquiv_symm_apply, Finsupp.lsum_single, LinearMap.coe_comp,
    LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.lsingle_apply]
  rfl

theorem wtLin_mul (d : Derivation k B B) (c : N →+ k) (f g : AddMonoidAlgebra B N) :
    wtLin d c (f * g) = f * wtLin d c g + g * wtLin d c f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add]; ring
  | single a x =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add]; ring
    | single b y =>
      rw [AddMonoidAlgebra.single_mul_single, wtLin_single, wtLin_single, wtLin_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_comm b a,
        ← AddMonoidAlgebra.single_add]
      congr 1
      simp only [Derivation.leibniz, smul_eq_mul, map_add, add_smul, smul_eq_mul]
      simp only [mul_add, mul_smul_comm, mul_comm y x]
      abel

/-- The weight derivation attached to a derivation `d` of `B` and an additive map `c : N →+ k`
on the monoid algebra `B[N]`. -/
noncomputable def wtDer (d : Derivation k B B) (c : N →+ k) :
    Derivation k (AddMonoidAlgebra B N) (AddMonoidAlgebra B N) where
  toLinearMap := wtLin d c
  map_one_eq_zero' := by
    have := wtLin_single d c 0 1
    simpa [map_zero, ← AddMonoidAlgebra.one_def] using this
  leibniz' f g := by
    simpa only [smul_eq_mul] using wtLin_mul d c f g

theorem wtDer_single (d : Derivation k B B) (c : N →+ k) (n : N) (b : B) :
    wtDer d c (AddMonoidAlgebra.single n b) = AddMonoidAlgebra.single n (d b + c n • b) :=
  wtLin_single d c n b

end Wt

section Weight

variable {k Q σ : Type*} [Field k] [AddCommMonoid Q]

/-- The weight derivation `χ^q ↦ ℓ(q) χ^q` of `k[Q]`. -/
noncomputable def wQ (ℓ : Q →+ k) :
    Derivation k (AddMonoidAlgebra k Q) (AddMonoidAlgebra k Q) :=
  wtDer (0 : Derivation k k k) ℓ

theorem wQ_single (ℓ : Q →+ k) (q : Q) (c : k) :
    wQ ℓ (AddMonoidAlgebra.single q c) = AddMonoidAlgebra.single q (ℓ q • c) := by
  simp [wQ, wtDer_single]

theorem wQ_of' (ℓ : Q →+ k) (q : Q) :
    wQ ℓ (AddMonoidAlgebra.of' k Q q) = ℓ q • AddMonoidAlgebra.of' k Q q := by
  unfold AddMonoidAlgebra.of'
  rw [wQ_single]
  simp

/-- The weight derivation `χ^q x^α ↦ ℓ(q) χ^q x^α` of `k[Q][x_i]`. -/
noncomputable def wP (σ : Type*) (ℓ : Q →+ k) :
    Derivation k (MvPolynomial σ (AddMonoidAlgebra k Q))
      (MvPolynomial σ (AddMonoidAlgebra k Q)) :=
  wtDer (wQ ℓ) (0 : (σ →₀ ℕ) →+ k)

theorem wP_C (ℓ : Q →+ k) (x : AddMonoidAlgebra k Q) :
    wP σ ℓ (MvPolynomial.C x) = MvPolynomial.C (wQ ℓ x) := by
  show wtDer _ (0 : (σ →₀ ℕ) →+ k) (AddMonoidAlgebra.single 0 x) = AddMonoidAlgebra.single 0 _
  rw [wtDer_single]
  simp

theorem wP_X (ℓ : Q →+ k) (j : σ) : wP σ ℓ (MvPolynomial.X j) = 0 := by
  show wtDer _ (0 : (σ →₀ ℕ) →+ k) (AddMonoidAlgebra.single (Finsupp.single j 1) 1) = 0
  rw [wtDer_single]
  have : wQ ℓ (1 : AddMonoidAlgebra k Q) = 0 := Derivation.map_one_eq_zero _
  rw [this]
  simp

theorem wP_C_of' (ℓ : Q →+ k) (q : Q) :
    wP σ ℓ (MvPolynomial.C (AddMonoidAlgebra.of' k Q q)) =
      ℓ q • MvPolynomial.C (AddMonoidAlgebra.of' k Q q) := by
  classical
  rw [wP_C, wQ_of']
  ext1 s
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_smul, MvPolynomial.coeff_C]
  split_ifs <;> simp

theorem wQ_mapDomain {N : Type*} [AddCommMonoid N] (θ : N →+ Q) (ℓ : Q →+ k)
    (hℓ : ∀ n, ℓ (θ n) = 0) (a : AddMonoidAlgebra k N) :
    wQ ℓ (AddMonoidAlgebra.mapDomainRingHom k θ a) = 0 := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single n c =>
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, wQ_single,
      hℓ, zero_smul]
    simp

theorem wP_algebraMap {N : Type*} [AddCommMonoid N] (θ : N →+ Q) (ℓ : Q →+ k)
    (hℓ : ∀ n, ℓ (θ n) = 0) (a : AddMonoidAlgebra k N) :
    wP σ ℓ (MvPolynomial.C (AddMonoidAlgebra.mapDomainRingHom k θ a)) = 0 := by
  rw [wP_C, wQ_mapDomain θ ℓ hℓ, map_zero]

/-- An additive Leibniz map killing the image of `A` is an `A`-derivation. -/
theorem exists_derivation_of_leibniz {A P : Type*} [CommRing A] [CommRing P] [Algebra A P]
    (D : P →+ P) (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (hker : ∀ a, D (algebraMap A P a) = 0) :
    ∃ d : Derivation A P P, ∀ x, d x = D x := by
  refine ⟨Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun a x => by
        rw [Algebra.smul_def, hmul, hker, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def] }
    (fun x y => by
      show D (x * y) = x • D y + y • D x
      rw [hmul, smul_eq_mul, smul_eq_mul]), fun x => rfl⟩

section Derivs

variable {N : Type*} [AddCommMonoid N] (θ : N →+ Q) [Algebra (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q))] (hA : ∀ a : AddMonoidAlgebra k N, algebraMap (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q)) a = MvPolynomial.C (AddMonoidAlgebra.mapDomainRingHom k θ a))

include hA in
/-- The coordinate derivations `∂/∂z_j` of `k[Q][z]`, as derivations over `k[N]`. -/
theorem exists_pderiv [DecidableEq σ] (j : σ) :
    ∃ d : Derivation (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q))
        (MvPolynomial σ (AddMonoidAlgebra k Q)),
      (∀ l, d (MvPolynomial.X l) = if j = l then 1 else 0) ∧
      (∀ x, d (MvPolynomial.C x) = 0) ∧
      (∀ x, d x = MvPolynomial.pderiv j x) := by
  obtain ⟨d, hd⟩ := exists_derivation_of_leibniz (A := AddMonoidAlgebra k N)
    (MvPolynomial.pderiv (R := AddMonoidAlgebra k Q) j).toLinearMap.toAddMonoidHom
    (fun x y => by
      have := (MvPolynomial.pderiv (R := AddMonoidAlgebra k Q) j).leibniz x y
      simpa [smul_eq_mul, mul_comm] using this)
    (fun a => by
      rw [hA]
      simp)
  refine ⟨d, fun l => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hd]
    simp [MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  · rw [hd]; simp
  · rw [hd]; rfl

include hA in
/-- The weight derivations `χ^q z^α ↦ ℓ(q) χ^q z^α` as derivations over `k[N]`. -/
theorem exists_weight (ℓ : Q →+ k) (hℓ : ∀ n, ℓ (θ n) = 0) :
    ∃ d : Derivation (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q))
        (MvPolynomial σ (AddMonoidAlgebra k Q)),
      (∀ l, d (MvPolynomial.X l) = 0) ∧
      (∀ q, d (MvPolynomial.C (AddMonoidAlgebra.of' k Q q)) =
        ℓ q • MvPolynomial.C (AddMonoidAlgebra.of' k Q q)) ∧
      (∀ x, d (MvPolynomial.C x) = MvPolynomial.C (wQ ℓ x)) ∧
      (∀ x, d x = wP σ ℓ x) := by
  classical
  obtain ⟨d, hd⟩ := exists_derivation_of_leibniz (A := AddMonoidAlgebra k N)
    (wP σ ℓ).toLinearMap.toAddMonoidHom
    (fun x y => by
      have := (wP σ ℓ).leibniz x y
      simpa [smul_eq_mul, mul_comm] using this)
    (fun a => by
      rw [hA]
      exact wP_algebraMap θ ℓ hℓ a)
  refine ⟨d, fun l => ?_, fun q => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hd]; exact wP_X ℓ l
  · rw [hd]; exact wP_C_of' ℓ q
  · rw [hd]; exact wP_C ℓ x
  · rw [hd]; rfl

end Derivs

end Weight

/-! ### Preservation of the ideal of the toric boundary -/


theorem vanishing_top {R : Type u} [CommRing R]
    (Z : TopologicalSpace.Closeds (Spec (CommRingCat.of R))) (x₀ : R)
    (hZ : (Z : Set (Spec (CommRingCat.of R))) = (PrimeSpectrum.zeroLocus {x₀} :
      Set (PrimeSpectrum R))) (a : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a ∈
      (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨⊤, isAffineOpen_top _⟩ ↔
        a ∈ (Ideal.span {x₀}).radical := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec, PrimeSpectrum.mem_vanishingIdeal]
  have hrad : (Ideal.span {x₀}).radical =
      PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus {x₀}) := by
    rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  rw [hrad, PrimeSpectrum.mem_vanishingIdeal]
  set e := Scheme.ΓSpecIso (CommRingCat.of R) with he
  have hinv : ∀ x : PrimeSpectrum Γ(Spec (CommRingCat.of R), ⊤),
      (Scheme.Spec.mapIso e.op).inv x = PrimeSpectrum.comap e.inv.hom x := fun x => rfl
  have hid : ∀ p : PrimeSpectrum R,
      PrimeSpectrum.comap e.inv.hom (PrimeSpectrum.comap e.hom.hom p) = p := by
    intro p
    ext r
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  constructor
  · intro H p hp
    have := H (PrimeSpectrum.comap e.hom.hom p) (by
      show (Scheme.Spec.mapIso e.op).inv (PrimeSpectrum.comap e.hom.hom p) ∈
        (Z : Set (Spec (CommRingCat.of R)))
      rw [hinv, hid, hZ]
      exact hp)
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this
  · intro H x hx
    have hx' : PrimeSpectrum.comap e.inv.hom x ∈ PrimeSpectrum.zeroLocus {x₀} := by
      have : (Scheme.Spec.mapIso e.op).inv x ∈ (Z : Set (Spec (CommRingCat.of R))) := hx
      rw [hinv, hZ] at this
      exact this
    have := H _ hx'
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this



/-- Sections of the morphism `X.toSpecΓ ≫ Spec.map f`. -/
theorem toSpecΓ_map_appTop {X : Scheme.{u}} {P : Type u} [CommRing P]
    (f : P →+* Γ(X, ⊤)) (p : P) :
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of P)).inv p) =
      f p := by
  rw [Scheme.Hom.comp_appTop]
  simp

theorem specMap_appTop_inv {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (a : A) :
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of B)).inv (f a) := by
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  exact (congrArg (fun φ => φ.hom a) this).symm

theorem toSpecΓ_comp_map' {X : Scheme.{u}} {R : CommRingCat.{u}} (g : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = g := by
  have h := Scheme.toSpecΓ_naturality g
  rw [Spec.map_comp, ← Category.assoc, ← h, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

section Iso

variable {R K : Type u} [CommRing R] [CommRing K] (α : R →+* K) (σ : Type u) {S : Scheme.{u}} (g : S ⟶ Spec (.of R))

/-- The ring map `R → K[σ]` of the algebra structure used for the model. -/
noncomputable abbrev rhoMap : R →+* MvPolynomial σ K :=
  (MvPolynomial.C : K →+* MvPolynomial σ K).comp α

theorem exists_iso_affineSpace_pullback :
    ∃ e : 𝔸(σ; pullback g (Spec.map (CommRingCat.ofHom α))) ≅
        pullback g (Spec.map (CommRingCat.ofHom (rhoMap α σ))),
      e.hom ≫ pullback.fst g (Spec.map (CommRingCat.ofHom (rhoMap α σ))) =
        (𝔸(σ; pullback g (Spec.map (CommRingCat.ofHom α))) ↘ _) ≫
          pullback.fst g (Spec.map (CommRingCat.ofHom α)) ∧
      (∀ x : K, (e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (rhoMap α σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ K))).inv (MvPolynomial.C x)) =
        ((𝔸(σ; pullback g (Spec.map (CommRingCat.ofHom α))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom α))).appTop
          ((Scheme.ΓSpecIso (.of K)).inv x)) ∧
      (∀ j, (e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (rhoMap α σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ K))).inv (MvPolynomial.X j)) =
        AffineSpace.coord _ j) := by
  set X0 := pullback g (Spec.map (CommRingCat.ofHom α)) with hX0
  set P := MvPolynomial σ K with hP
  let ρ : R →+* P := (MvPolynomial.C : K →+* P).comp α
  let T : Spec (.of P) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* P))
  have hρ : Spec.map (CommRingCat.ofHom ρ) = T ≫ Spec.map (CommRingCat.ofHom α) := by
    rw [← Spec.map_comp]; rfl
  let π : 𝔸(σ; X0) ⟶ X0 := 𝔸(σ; X0) ↘ X0
  let Y := pullback g (Spec.map (CommRingCat.ofHom ρ))
  -- the map `Y ⟶ X0`
  let y0 : Y ⟶ X0 := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ T) (by
    rw [Category.assoc, ← hρ]; exact pullback.condition)
  let v : σ → Γ(Y, ⊤) := fun j =>
    (pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop
      ((Scheme.ΓSpecIso (.of P)).inv (MvPolynomial.X j))
  let e' : Y ⟶ 𝔸(σ; X0) := AffineSpace.homOfVector y0 v
  -- the ring map `P → Γ(𝔸(σ; X0), ⊤)`
  let r : K →+* Γ(𝔸(σ; X0), ⊤) :=
    ((π ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α))).appTop.hom).comp
      (Scheme.ΓSpecIso (.of K)).inv.hom
  let hom : P →+* Γ(𝔸(σ; X0), ⊤) := MvPolynomial.eval₂Hom r (fun j => AffineSpace.coord X0 j)
  let σ' : 𝔸(σ; X0) ⟶ Spec (.of P) :=
    (𝔸(σ; X0)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom hom)
  have hσ'app : ∀ p : P, σ'.appTop ((Scheme.ΓSpecIso (.of P)).inv p) = hom p :=
    fun p => toSpecΓ_map_appTop hom p
  have hom_C : ∀ x : K, hom (MvPolynomial.C x) = r x := fun x => MvPolynomial.eval₂_C _ _ x
  have hom_X : ∀ j, hom (MvPolynomial.X j) = AffineSpace.coord X0 j :=
    fun j => MvPolynomial.eval₂_X _ _ j
  have hσ'T : σ' ≫ T = π ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α)) := by
    have h1 : CommRingCat.ofHom (MvPolynomial.C : K →+* P) ≫ CommRingCat.ofHom hom =
        (Scheme.ΓSpecIso (.of K)).inv ≫
          (π ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α))).appTop := by
      ext x
      exact hom_C x
    show (𝔸(σ; X0)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom hom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* P)) = _
    rw [← Spec.map_comp, h1, toSpecΓ_comp_map']
  have hσ'ρ : σ' ≫ Spec.map (CommRingCat.ofHom ρ) =
      (π ≫ pullback.fst g (Spec.map (CommRingCat.ofHom α))) ≫ g := by
    rw [hρ, ← Category.assoc, hσ'T, Category.assoc, Category.assoc, ← pullback.condition]
  let e : 𝔸(σ; X0) ⟶ Y := pullback.lift (π ≫ pullback.fst _ _) σ' hσ'ρ.symm
  have he_fst : e ≫ pullback.fst g (Spec.map (CommRingCat.ofHom ρ)) =
      π ≫ pullback.fst g (Spec.map (CommRingCat.ofHom α)) := pullback.lift_fst _ _ _
  have he_snd : e ≫ pullback.snd g (Spec.map (CommRingCat.ofHom ρ)) = σ' :=
    pullback.lift_snd _ _ _
  have hy0_fst : y0 ≫ pullback.fst g (Spec.map (CommRingCat.ofHom α)) =
      pullback.fst g (Spec.map (CommRingCat.ofHom ρ)) := pullback.lift_fst _ _ _
  have hy0_snd : y0 ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α)) =
      pullback.snd g (Spec.map (CommRingCat.ofHom ρ)) ≫ T := pullback.lift_snd _ _ _
  have hey : e ≫ y0 = π := by
    apply pullback.hom_ext
    · rw [Category.assoc, hy0_fst, he_fst]
    · rw [Category.assoc, hy0_snd, ← Category.assoc, he_snd, hσ'T]
  have hee' : e ≫ e' = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.homOfVector_over, hey, Category.id_comp]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      show e.appTop (e'.appTop (AffineSpace.coord X0 j)) = _
      rw [AffineSpace.homOfVector_appTop_coord]
      show e.appTop ((pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop
        ((Scheme.ΓSpecIso (.of P)).inv (MvPolynomial.X j))) = _
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, he_snd, hσ'app, hom_X]
      simp
  have he'e : e' ≫ e = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, he_fst, ← Category.assoc, AffineSpace.homOfVector_over, hy0_fst,
        Category.id_comp]
    · rw [Category.assoc, he_snd, Category.id_comp]
      apply ext_of_isAffine
      rw [← cancel_epi (Scheme.ΓSpecIso (.of P)).inv]
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro x
        rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, hσ'app, hom_C]
        show e'.appTop ((π ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α))).appTop
          ((Scheme.ΓSpecIso (.of K)).inv x)) = _
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Category.assoc,
          AffineSpace.homOfVector_over, hy0_snd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        show _ = (pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop
          ((Scheme.ΓSpecIso (.of P)).inv (MvPolynomial.C x))
        rw [← specMap_appTop_inv (MvPolynomial.C : K →+* P) x]
      · intro j
        rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, hσ'app, hom_X]
        exact AffineSpace.homOfVector_appTop_coord _ _ _
  refine ⟨⟨e, e', hee', he'e⟩, he_fst, ?_, ?_⟩
  · intro x
    show (e ≫ pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop _ = _
    rw [he_snd, hσ'app, hom_C]
    rfl
  · intro j
    show (e ≫ pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop _ = _
    rw [he_snd, hσ'app, hom_X]

end Iso

/-- A derivation relative to `p` is a derivation relative to `p ≫ ι`, with the same values. -/
theorem exists_derivation_comp {U S T : Scheme.{u}} (p : U ⟶ S) (ι : S ⟶ T) (f' : U ⟶ T)
    (h : p ≫ ι = f') (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation p.c) :
    ∃ D' : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c,
      ∀ (W : U.Opens) (a : Γ(U, W)), D'.d (X := op W) a = D.d (X := op W) a := by
  subst h
  exact ⟨PresheafOfModulesOfCommRing.Derivation.mk D.d D.d_mul D.d_map
    (fun {X} a => D.d_app (X := op (ι ⁻¹ᵁ X.unop)) (ι.app X.unop a)), fun _ _ => rfl⟩

section Gen

variable {k : Type u} [Field k] [CharZero k] {Q : Type u} [AddCommMonoid Q] [AddMonoid.FG Q] {N : Type u} [AddCommMonoid N] (θ : N →+ Q) {σ : Type u} [DecidableEq σ]



end Gen

theorem uV_comp {k : Type u} [Field k] {r : ℕ} {Vs : Scheme.{u}}
    (g : Vs ⟶ Spec (CommRingCat.of k)) (vals : ULift.{u} (Fin r) → Γ(Vs, ⊤)) :
    (Vs.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom vals) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(Vs, ⊤))) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) = g := by
  rw [Category.assoc, ← Spec.map_comp]
  have : CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ≫
      (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom vals) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(Vs, ⊤)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop := by
    ext a
    simp
  rw [this]
  exact toSpecΓ_comp_map' g

end Helpers_lem_tzn1_log_derivations_chart_existence
