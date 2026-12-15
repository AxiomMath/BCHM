module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealQuasiCoherent

/-!
# The cobordant blow-up is trivial off the centre

Let `W` be a scheme over a field `k` with an ideal sheaf `D_W` (the boundary), let `(K, d)` be a
toroidal centre on `W` (`IsToroidalCentre`), so that `K` is an ideal sheaf with centre `V(K)` and
`d > 0`, and let `σ : W' → W` be a cobordant blow-up of `W` along `J = K^{1/d}`
(`IsCobordantBlowup`), with exceptional coordinate `s`. Write `J_e` for the degree-`e` piece of `J`
and `W° = W ∖ V(K)`. On `W°` the ideal `K` is the unit ideal, so every `J_e` is `𝒪_{W°}`, the Rees
algebra of `J` is `𝒪_{W°}[s, s⁻¹]`, and its vertex is empty since `s⁻¹` is a unit of degree `1`.
Hence `σ⁻¹(W°) = W° × 𝔾ₘ` over `W°`, compatibly with the action of `𝔾ₘ`, where `s` is the inverse
of the coordinate `t` of `𝔾ₘ`, and the boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` of `W'` restricted
to `σ⁻¹(W°)` is the reduced preimage of `D_W`.

## Main results

* `IsCobordantBlowup.exists_iso_pullback_off_support`: `σ⁻¹(W ∖ V(K)) ≅ (W ∖ V(K)) ×_k 𝔾ₘ` over
  `W ∖ V(K)`, `𝔾ₘ`-equivariantly, with `s` the inverse of the coordinate of `𝔾ₘ`, and
  `D_{W'} ∩ σ⁻¹(W ∖ V(K))` the reduced preimage of `D_W`.

## Implementation notes

* `W° = W ∖ V(K)` is the open `K.support.compl`, and `W° × 𝔾ₘ` is the fibre product over
  `Spec k` of `W° → W → Spec k` with `𝔾ₘ = Spec k[T, T⁻¹] → Spec k`; the coordinate of `𝔾ₘ` is
  `t = T`.
* `𝔾ₘ` acts on `W° × 𝔾ₘ` by `λ · (w, t) = (w, λ t)`. A morphism into `W° × 𝔾ₘ` is determined by its
  two components, and `σ ∘ a = σ ∘ pr` holds for the action `a` on `W'`
  (`IsCobordantBlowup.smul_comp`); so the isomorphism is equivariant exactly when the pullback `t'`
  of `t` to `σ⁻¹(W°)` satisfies `a^*(t') = λ · pr^*(t')`, which is how equivariance is stated.
* The boundary `D_{W'}` is the formula `(D_W.comap σ ⊓ (s)).radical` of `IsCobordantBlowup`, and
  the preimage of `D_W` on `σ⁻¹(W°)` is its reduced scheme-theoretic preimage, as in
  `IsLogSmoothOver.comp_of_smooth`.
* Of the hypothesis that `(K, d)` is a centre only `0 < d` (`IsToroidalCentre.pos`) is used: it
  makes `J_e = 𝒪` on `W°` for `e > 0`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  LaurentPolynomial

universe u

namespace MMP

section Local

private theorem ideal_eq_top_of_le_compl {Z : Scheme.{u}} (K : Z.IdealSheafData)
    (U : Z.affineOpens) (hU : (U : Z.Opens) ≤ K.support.compl) : K.ideal U = ⊤ := by
  have h1 := Scheme.IdealSheafData.coe_support_inter K U
  have h2 : (K.support : Set Z) ∩ (U : Set Z) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    exact hU hx2 hx1
  have h3 : Z.zeroLocus (U := U.1) (K.ideal U : Set Γ(Z, U.1)) ∩ (U : Set Z) = ∅ := by
    rw [← h1, h2]
  have h4 := U.2.fromSpec_image_zeroLocus (K.ideal U : Set Γ(Z, U.1))
  rw [h3] at h4
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.1 (Set.image_eq_empty.1 h4)

private theorem weightedSectionIdeal_ideal_eq_top {Z : Scheme.{u}} (K : Z.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (Y : Z.affineOpens) (hY : K.ideal Y = ⊤) (e : ℤ) :
    (weightedSectionIdeal K d e).ideal Y = ⊤ := by
  obtain ⟨hid, -⟩ := coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hd
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : Γ(Z, Y)) ∈ ((weightedSectionIdeal K d e).ideal Y : Set Γ(Z, Y)) := by
    rw [hid e Y]
    refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, by simp, fun i => ?_⟩
    have : (K ^ e.toNat).ideal Y = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show K.ideal Y ^ e.toNat = ⊤
      rw [hY, Ideal.top_pow]
    rw [this, Ideal.top_pow]
    trivial
  exact h1

private theorem weightedReesAlgebra_eq_top {Z : Scheme.{u}} (K : Z.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (Y : Z.affineOpens) (hY : K.ideal Y = ⊤) :
    weightedReesAlgebra K d Y = ⊤ := by
  rw [eq_top_iff]
  intro f _ e
  rw [weightedSectionIdeal_ideal_eq_top K hd Y hY e]
  trivial

private theorem adjoin_weightedReesAlgebra_eq_top {Z : Scheme.{u}} (K : Z.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (Y : Z.affineOpens) (hY : K.ideal Y = ⊤) :
    Algebra.adjoin Γ(Z, Y) (weightedReesAlgebra K d Y : Set Γ(Z, Y)[T;T⁻¹]) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  apply Algebra.subset_adjoin
  rw [weightedReesAlgebra_eq_top K hd Y hY]
  trivial

private theorem one_mem_weightedReesVertexIdeal {Z : Scheme.{u}} (K : Z.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (Y : Z.affineOpens) (hY : K.ideal Y = ⊤) :
    (1 : Γ(Z, Y)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d Y := by
  have h1 : (T (-1) : Γ(Z, Y)[T;T⁻¹]) ∈
      weightedReesAlgebra K d Y ⊓ Submodule.span Γ(Z, Y) (T '' Set.Iio (0 : ℤ)) := by
    refine ⟨?_, Submodule.subset_span ⟨-1, by simp, rfl⟩⟩
    rw [weightedReesAlgebra_eq_top K hd Y hY]
    trivial
  have h2 : (T 1 : Γ(Z, Y)[T;T⁻¹]) ∈ weightedReesAlgebra K d Y := by
    rw [weightedReesAlgebra_eq_top K hd Y hY]
    trivial
  have := Submodule.mul_mem_mul h1 h2
  rwa [← T_add, show (-1 : ℤ) + 1 = 0 by norm_num, T_zero] at this

private lemma appTop_specMap_inv {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B) (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

private lemma appTop_comp_specMap_inv {A B : Type u} [CommRing A] [CommRing B] (Φ : B →+* A)
    {Y : Scheme.{u}} (j : Y ⟶ Spec (.of A)) (r : B) :
    (j ≫ Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of B)).inv r) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv (Φ r)) := by
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, appTop_specMap_inv]

private lemma hom_ext_spec_appTop {A : Type u} [CommRing A] {P : Scheme.{u}}
    {f g : P ⟶ Spec (.of A)}
    (h : ∀ a : A, f.appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      g.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) : f = g := by
  apply ext_to_Spec
  ext a
  exact h a

/-- The `k`-algebra map `k[T;T⁻¹] → B` sending `T` to a unit `b`. -/
private noncomputable def laurentLift {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    (b : Bˣ) : k[T;T⁻¹] →ₐ[k] B :=
  AddMonoidAlgebra.lift k B ℤ ((Units.coeHom B).comp (zpowersHom Bˣ b))

private lemma laurentLift_T {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] (b : Bˣ)
    (n : ℤ) : laurentLift (k := k) b (T n) = ((b ^ n : Bˣ) : B) := by
  have : (T n : k[T;T⁻¹]) = AddMonoidAlgebra.single n 1 := rfl
  rw [this, laurentLift, AddMonoidAlgebra.lift_single]
  simp

private lemma laurentLift_C {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] (b : Bˣ)
    (a : k) : laurentLift (k := k) b (C a) = algebraMap k B a := by
  have : (C a : k[T;T⁻¹]) = AddMonoidAlgebra.single 0 a := rfl
  rw [this, laurentLift, AddMonoidAlgebra.lift_single]
  simp [Algebra.smul_def]

private lemma laurent_ringHom_ext {k B : Type*} [CommRing k] [CommRing B]
    (f g : k[T;T⁻¹] →+* B) (h1 : ∀ a, f (C a) = g (C a)) (h2 : f (T 1) = g (T 1)) : f = g := by
  have hinv : f (T (-1)) = g (T (-1)) := by
    have e1 : f (T (-1)) * f (T 1) = 1 := by
      rw [← map_mul, ← T_add]
      simp
    have e2 : g (T (-1)) * g (T 1) = 1 := by
      rw [← map_mul, ← T_add]
      simp
    exact left_inv_eq_right_inv e1 (by rw [h2, mul_comm]; exact e2)
  have hT : ∀ n : ℤ, f (T n) = g (T n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i hi =>
      have : (T ((i : ℤ) + 1) : k[T;T⁻¹]) = T i * T 1 := by rw [T_add]
      rw [this, map_mul, map_mul, hi, h2]
    | pred i hi =>
      have : (T (-(i : ℤ) - 1) : k[T;T⁻¹]) = T (-i) * T (-1) := by
        rw [← T_add]; congr 1
      rw [this, map_mul, map_mul, hi, hinv]
  exact AddMonoidAlgebra.ringHom_ext h1 hT

/-- Morphisms to `𝔾ₘ` over `Spec k` are determined by the pullback of `T`. -/
private lemma spec_laurent_ext {k : Type u} [CommRing k] {X : Scheme.{u}}
    (f g : X ⟶ Spec (.of k[T;T⁻¹]))
    (h1 : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
    (h2 : f.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) =
      g.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) : f = g := by
  apply hom_ext_spec_appTop
  intro a
  have := laurent_ringHom_ext (k := k)
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom)
    (g.appTop.hom.comp (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom) ?_ h2
  · exact RingHom.congr_fun this a
  · intro a
    have h3 := congrArg (fun F : X ⟶ Spec (.of k) => F.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) h1
    simp only at h3
    rw [appTop_comp_specMap_inv, appTop_comp_specMap_inv] at h3
    exact h3

/-- Existence of the morphism to `𝔾ₘ` over `Spec k` with prescribed pullback of `T`. -/
private lemma exists_spec_laurent {k : Type u} [CommRing k] {X : Scheme.{u}}
    (ψ : X ⟶ Spec (.of k)) (v : Γ(X, ⊤)ˣ) :
    ∃ f : X ⟶ Spec (.of k[T;T⁻¹]),
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = ψ ∧
      f.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = v := by
  letI : Algebra k Γ(X, ⊤) := (ψ.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
  let Φ : k[T;T⁻¹] →ₐ[k] Γ(X, ⊤) := laurentLift v
  have key : ∀ r : k[T;T⁻¹], (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom Φ.toRingHom)).appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv r) = Φ r := by
    intro r
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, appTop_specMap_inv,
      Scheme.toSpecΓ_appTop]
    simp
  refine ⟨X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom Φ.toRingHom), ?_, ?_⟩
  · refine hom_ext_spec_appTop fun a => ?_
    rw [appTop_comp_specMap_inv, key]
    exact Φ.commutes a
  · rw [key]
    show laurentLift (k := k) v (T 1) = _
    rw [laurentLift_T, zpow_one]

private lemma coeff_C_mul_T_eq {A : Type*} [CommRing A] (a : A) (n m : ℤ) :
    (C a * T n).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

private lemma mapRingHom_C_mul_T {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R)
    (n : ℤ) : AddMonoidAlgebra.mapRingHom ℤ φ (C a * T n) = C (φ a) * T n := by
  apply LaurentPolynomial.ext
  intro m
  have : ∀ p : R[T;T⁻¹], (AddMonoidAlgebra.mapRingHom ℤ φ p).coeff m = φ (p.coeff m) := by
    intro p; simp [AddMonoidAlgebra.mapRingHom]
  rw [this, coeff_C_mul_T_eq, coeff_C_mul_T_eq]
  split_ifs <;> simp

private lemma mapRingHom_C {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    AddMonoidAlgebra.mapRingHom ℤ φ (C a) = C (φ a) := by
  simpa using mapRingHom_C_mul_T φ a 0

private lemma mapRingHom_T {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (T n) = T n := by
  simpa using mapRingHom_C_mul_T φ 1 n

/-- The square exhibiting `R[T;T⁻¹]` as `R ⊗_k k[T;T⁻¹]`. -/
private lemma isPullback_laurent {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  letI : Algebra k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.algebraAddMonoidAlgebra
  haveI : IsScalarTower k k[T;T⁻¹] R[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun x => by
    apply LaurentPolynomial.ext
    intro n
    simp [AddMonoidAlgebra.algebraAddMonoidAlgebra]
    split_ifs <;> simp
  haveI : IsScalarTower k R R[T;T⁻¹] := inferInstance
  haveI : Algebra.IsPushout k R k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.instIsPushout
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k R k[T;T⁻¹] R[T;T⁻¹])

/-- The unit `T⁻¹` of `R[T;T⁻¹]`. -/
private noncomputable def laurentInvUnit (R : Type*) [CommRing R] : R[T;T⁻¹]ˣ where
  val := T (-1)
  inv := T 1
  val_inv := by rw [← T_add]; simp
  inv_val := by rw [← T_add]; simp

/-- The inversion `T ↦ T⁻¹` of `k[T;T⁻¹]`. -/
private noncomputable def laurentInv (k : Type*) [CommRing k] : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹] :=
  laurentLift (laurentInvUnit k)

private lemma laurentInv_C {k : Type*} [CommRing k] (a : k) : laurentInv k (C a) = C a := by
  rw [laurentInv, laurentLift_C]; rfl

private lemma laurentInv_T_one {k : Type*} [CommRing k] : laurentInv k (T 1) = T (-1) := by
  rw [laurentInv, laurentLift_T, zpow_one]; rfl

private lemma laurentInv_T_neg_one {k : Type*} [CommRing k] : laurentInv k (T (-1)) = T 1 := by
  rw [laurentInv, laurentLift_T, zpow_neg_one]; rfl

private lemma laurentInv_laurentInv {k : Type*} [CommRing k] (x : k[T;T⁻¹]) :
    laurentInv k (laurentInv k x) = x := by
  have : (laurentInv k).toRingHom.comp (laurentInv k).toRingHom = RingHom.id _ := by
    apply laurent_ringHom_ext
    · intro a; simp [laurentInv_C]
    · simp [laurentInv_T_one, laurentInv_T_neg_one]
  exact RingHom.congr_fun this x

private noncomputable def laurentInvEquiv (k : Type*) [CommRing k] : k[T;T⁻¹] ≃ₐ[k] k[T;T⁻¹] :=
  AlgEquiv.ofAlgHom (laurentInv k) (laurentInv k)
    (AlgHom.ext laurentInv_laurentInv) (AlgHom.ext laurentInv_laurentInv)

/-- A chart `Y' ≅ Spec R[T;T⁻¹]` over `X' ≅ Spec R` with `T ↦ T⁻¹` exhibits `Y'` as the product
`X' ×_k 𝔾ₘ`. -/
private lemma isPullback_of_laurent_chart {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {Y' X' : Scheme.{u}} (σ' : Y' ⟶ X') (v : Y' ⟶ Spec (.of k[T;T⁻¹])) (q : X' ⟶ Spec (.of k))
    (iX : X' ≅ Spec (.of R)) (jj : Y' ≅ Spec (.of R[T;T⁻¹]))
    (hσ : σ' ≫ iX.hom = jj.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
    (hq : Spec.map (CommRingCat.ofHom (algebraMap k R)) = iX.inv ≫ q)
    (hv : v = jj.hom ≫ Spec.map (CommRingCat.ofHom
        (laurentLift (k := k) (B := R[T;T⁻¹]) (laurentInvUnit R)).toRingHom)) :
    IsPullback σ' v q (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  haveI : IsIso (CommRingCat.ofHom (laurentInv k).toRingHom) :=
    ((laurentInvEquiv k).toRingEquiv.toCommRingCatIso).isIso_hom
  let invIso : Spec (.of k[T;T⁻¹]) ≅ Spec (.of k[T;T⁻¹]) :=
    asIso (Spec.map (CommRingCat.ofHom (laurentInv k).toRingHom))
  refine (isPullback_laurent (k := k) (R := R)).of_iso jj.symm iX.symm invIso (Iso.refl _)
    ?_ ?_ ?_ ?_
  · show _ ≫ iX.inv = jj.inv ≫ σ'
    rw [eq_comm, Iso.inv_comp_eq, ← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · show _ ≫ Spec.map (CommRingCat.ofHom (laurentInv k).toRingHom) = jj.inv ≫ v
    have hρ : (laurentLift (k := k) (B := R[T;T⁻¹]) (laurentInvUnit R)).toRingHom =
        (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R)).comp (laurentInv k).toRingHom := by
      apply laurent_ringHom_ext
      · intro a
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, laurentLift_C, RingHom.coe_comp,
          Function.comp_apply, laurentInv_C, mapRingHom_C]
        rfl
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, laurentLift_T, RingHom.coe_comp,
          Function.comp_apply, laurentInv_T_one, zpow_one, mapRingHom_T]
        rfl
    rw [hv, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, ← Spec.map_comp, hρ]
    rfl
  · simpa using hq
  · show _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (laurentInv k).toRingHom) ≫ _
    have h : CommRingCat.ofHom (algebraMap k k[T;T⁻¹]) ≫
        CommRingCat.ofHom (laurentInv k).toRingHom = CommRingCat.ofHom (algebraMap k k[T;T⁻¹]) := by
      refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
      exact (laurentInv k).commutes a
    rw [Category.comp_id, ← Spec.map_comp, h]

private theorem comap_radical_isRadical {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] : (I.radical.comap f).radical = I.radical.comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  have h : ((I.radical.comap f).ideal U).IsRadical := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    apply Ideal.IsRadical.comap
    rw [Scheme.IdealSheafData.radical_ideal]
    exact Ideal.radical_isRadical _
  rw [Scheme.IdealSheafData.radical_ideal]
  exact h.radical

/-- The support of an intersection of ideal sheaves is the union of the supports. -/
private theorem mem_support_inf_iff {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

/-- Off the centre, where `s` is a unit, the boundary of the blow-up is the reduced preimage of
the boundary. -/
private theorem boundary_off {W W' : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (DW : W.IdealSheafData) (Wo : W.Opens) (hs : IsUnit ((σ ⁻¹ᵁ Wo).ι.appTop s)) :
    ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap
        (σ ⁻¹ᵁ Wo).ι = (DW.comap ((σ ⁻¹ᵁ Wo).ι ≫ σ)).radical := by
  rw [← comap_radical_isRadical _ (σ ⁻¹ᵁ Wo).ι, ← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := DW.comap ((σ ⁻¹ᵁ Wo).ι ≫ σ))]
  congr 1
  apply TopologicalSpace.Closeds.ext
  ext x
  have mem_comap : ∀ {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) (x : X),
      x ∈ (I.comap f).support ↔ f x ∈ I.support := by
    intro X Y I f x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have hz : (σ ⁻¹ᵁ Wo).ι x ∉ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support := by
    intro hx
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop,
      Scheme.zeroLocus_span] at hx
    have hx' : x ∈ (σ ⁻¹ᵁ Wo).ι ⁻¹' W'.zeroLocus {s} := hx
    rw [Scheme.preimage_zeroLocus, Set.image_singleton, Scheme.mem_zeroLocus_iff] at hx'
    have := hx' ((σ ⁻¹ᵁ Wo).ι.appTop s) rfl
    have hb : (σ ⁻¹ᵁ Wo).toScheme.basicOpen ((σ ⁻¹ᵁ Wo).ι.appTop s) = ⊤ :=
      Scheme.basicOpen_of_isUnit _ hs
    apply this
    have h3 : x ∈ (σ ⁻¹ᵁ Wo).toScheme.basicOpen ((σ ⁻¹ᵁ Wo).ι.appTop s) := by
      rw [hb]; trivial
    exact h3
  rw [SetLike.mem_coe, SetLike.mem_coe]
  simp only [mem_comap, Scheme.IdealSheafData.support_radical, mem_support_inf_iff]
  exact ⟨fun h => h.resolve_right hz, Or.inl⟩

private lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  unfold Scheme.Hom.appLE
  have : (homOfLE e).op = 𝟙 (Opposite.op ⊤) := rfl
  rw [this]
  simp
  rfl

private lemma ι_appTop_eq {Z : Scheme.{u}} (O : Z.Opens) (v : Γ(Z, ⊤)) :
    O.ι.appTop v = O.topIso.inv (Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op v) := by
  have h1 := Scheme.Hom.map_appLE O.ι (U := O) (U' := ⊤) (V := ⊤) (by simp)
    (homOfLE (le_top : O ≤ ⊤)).op
  have e2 : Scheme.Hom.appLE O.ι O ⊤ (by simp) = O.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  rw [e2] at h1
  have e4 := appLE_top_top O.ι (by simp)
  erw [e4] at h1
  have h2 := congrArg (fun F : Γ(Z, ⊤) ⟶ Γ(↑O, ⊤) => ConcreteCategory.hom F v) h1
  simp only [ConcreteCategory.comp_apply] at h2
  exact h2.symm

private lemma topIso_hom_ι_appTop {Z : Scheme.{u}} (O : Z.Opens) (v : Γ(Z, ⊤)) :
    O.topIso.hom (O.ι.appTop v) = Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op v := by
  rw [ι_appTop_eq]
  exact O.topIso.inv_hom_id_apply _

/-- Two inverses of the restrictions of `s` to `V ⊆ Y` agree. -/
private lemma restrict_inverse_eq {Z : Scheme.{u}} (V Y : Z.Opens) (hVY : V ≤ Y) (s : Γ(Z, ⊤))
    (v : Γ(Y.toScheme, ⊤)) (hv : Y.ι.appTop s * v = 1) (w : Γ(V.toScheme, ⊤))
    (hw : V.ι.appTop s * w = 1) :
    Z.presheaf.map (homOfLE hVY).op (Y.topIso.hom v) = V.topIso.hom w := by
  set r : Γ(Z, V) := Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s with hr
  have h1 : V.topIso.hom w * r = 1 := by
    rw [hr, ← topIso_hom_ι_appTop, ← map_mul, mul_comm, hw, map_one]
  have hr' : r = Z.presheaf.map (homOfLE hVY).op (Y.topIso.hom (Y.ι.appTop s)) := by
    rw [topIso_hom_ι_appTop, hr, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have h2 : Z.presheaf.map (homOfLE hVY).op (Y.topIso.hom v) * r = 1 := by
    rw [hr', ← map_mul, ← map_mul, mul_comm v, hv, map_one, map_one]
  exact left_inv_eq_right_inv h2 (by rw [mul_comm]; exact h1)

/-- Restricting a section of `Z` over `V'` along `g` to `O'` factors through its restriction to
`V ⊆ V'`. -/
private lemma restrict_app_restrict {X Z : Scheme.{u}} (g : X ⟶ Z) {V V' : Z.Opens}
    (hVV : V ≤ V') (y : Γ(Z, V')) (O' : X.Opens) (hV : O' ≤ g ⁻¹ᵁ V) (hV' : O' ≤ g ⁻¹ᵁ V') :
    X.presheaf.map (homOfLE hV').op (g.app V' y) =
      X.presheaf.map (homOfLE hV).op (g.app V (Z.presheaf.map (homOfLE hVV).op y)) := by
  have h1 : g.appLE V' O' hV' y = X.presheaf.map (homOfLE hV').op (g.app V' y) := rfl
  have h2 : g.appLE V O' hV (Z.presheaf.map (homOfLE hVV).op y) =
      X.presheaf.map (homOfLE hV).op (g.app V (Z.presheaf.map (homOfLE hVV).op y)) := rfl
  rw [← h1, ← h2]
  have := Scheme.Hom.map_appLE g (U := V) (U' := V') (V := O') hV (homOfLE hVV).op
  have h3 := congrArg (fun F : Γ(Z, V') ⟶ Γ(X, O') => F y) this
  simp only [ConcreteCategory.comp_apply] at h3
  exact h3.symm

/-- Restricting a section twice is restricting it along the composite inclusion. -/
private lemma presheaf_map_homOfLE_comp {P' : Scheme.{u}} {V O₁ O₂ : P'.Opens} (x : Γ(P', V))
    (h₁ : O₁ ≤ V) (h₂ : O₂ ≤ O₁) :
    P'.presheaf.map (homOfLE h₂).op (P'.presheaf.map (homOfLE h₁).op x) =
      P'.presheaf.map (homOfLE (h₂.trans h₁)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- If `1` lies in the vertex ideal, the open immersion `j` into `Spec A` is surjective. -/
private theorem opensRange_eq_top_of_one_mem_vertex {Z X : Scheme.{u}} (K : Z.IdealSheafData)
    {d : ℕ} (U : Z.affineOpens) (A : Subalgebra Γ(Z, U) Γ(Z, U)[T;T⁻¹]) (j : X ⟶ Spec (.of A))
    [IsOpenImmersion j] (hv : (1 : Γ(Z, U)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U)
    (hrange : (j.opensRange : Set (Spec (.of A))) = ((Spec (.of A)).zeroLocus (U := ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv '' {x : A | (x : Γ(Z, U)[T;T⁻¹]) ∈
        weightedReesVertexIdeal K d U}))ᶜ) :
    j.opensRange = ⊤ := by
  apply TopologicalSpace.Opens.ext
  rw [hrange]
  have h1 : (Spec (.of A)).zeroLocus (U := ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv '' {x : A | (x : Γ(Z, U)[T;T⁻¹]) ∈
        weightedReesVertexIdeal K d U}) = ∅ := by
    have := Spec_zeroLocus_eq_zeroLocus (R := .of A)
      {x : A | (x : Γ(Z, U)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U}
    rw [this]
    have h1A : (1 : A) ∈ {x : A | (x : Γ(Z, U)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U} := hv
    have h2 : PrimeSpectrum.zeroLocus {x : A | (x : Γ(Z, U)[T;T⁻¹]) ∈
        weightedReesVertexIdeal K d U} = (∅ : Set (PrimeSpectrum A)) := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      exact z.2.ne_top ((Ideal.eq_top_iff_one _).2 (hz h1A))
    exact h2
  rw [h1]
  simp

/-- The cover of `σ⁻¹(W°)` by the `σ⁻¹(U)`, `U ⊆ W°` affine. -/
private noncomputable def srcCover {W W' : Scheme.{u}} (σ : W' ⟶ W) (Wo : W.Opens) :
    (σ ⁻¹ᵁ Wo).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers {U : W.affineOpens // (U : W.Opens) ≤ Wo}
    (fun i => (σ ⁻¹ᵁ (i.1 : W.Opens)).toScheme)
    (fun i => W'.homOfLE (σ.preimage_mono i.2))
    (by
      intro x
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUo⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
        (show σ ((σ ⁻¹ᵁ Wo).ι x) ∈ (Wo : Set W) from x.2) Wo.isOpen
      refine ⟨⟨⟨U, hU⟩, hUo⟩, ⟨(σ ⁻¹ᵁ Wo).ι x, hxU⟩, ?_⟩
      apply Subtype.ext
      rw [Scheme.homOfLE_apply]
      rfl)

/-- The cover of `W°` by the affine opens `U ⊆ W°`. -/
private noncomputable def baseCover {W : Scheme.{u}} (Wo : W.Opens) :
    Wo.toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers {U : W.affineOpens // (U : W.Opens) ≤ Wo}
    (fun i => (i.1 : W.Opens).toScheme)
    (fun i => W.homOfLE i.2)
    (by
      intro x
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUo⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
        (show Wo.ι x ∈ (Wo : Set W) from x.2) Wo.isOpen
      refine ⟨⟨⟨U, hU⟩, hUo⟩, ⟨Wo.ι x, hxU⟩, ?_⟩
      apply Subtype.ext
      rw [Scheme.homOfLE_apply]
      rfl)

private lemma isUnit_of_basicOpen_eq_top {X : Scheme.{u}} (f : Γ(X, ⊤))
    (h : X.basicOpen f = ⊤) : IsUnit f := by
  have := RingedSpace.isUnit_res_basicOpen (X := X.toRingedSpace) (U := ⊤) f
  have key : ∀ (V : X.Opens) (hV : V = ⊤) (hle : V ≤ ⊤),
      IsUnit (X.presheaf.map (homOfLE hle).op f) → IsUnit f := by
    intro V hV hle
    subst hV
    intro h
    simpa using h
  exact key _ h (X.basicOpen_le f) this

/-- A global section which is a unit on every member of an open cover is a unit. -/
private lemma isUnit_of_openCover {Z : Scheme.{u}} (𝒰 : Z.OpenCover) (f : Γ(Z, ⊤))
    (h : ∀ i, IsUnit ((𝒰.f i).appTop f)) : IsUnit f := by
  apply isUnit_of_basicOpen_eq_top
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy⟩ := 𝒰.covers x
  have h1 : y ∈ (𝒰.f (𝒰.idx x)) ⁻¹ᵁ Z.basicOpen f := by
    rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit (hf := h (𝒰.idx x))]
    trivial
  rw [← hy]
  exact h1

section Chart

variable {k : Type u} [Field k] {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)}
  {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
  [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]

/-- Over an affine open on which `K` is trivial, the chart of the cobordant blow-up is an
isomorphism onto `Spec Γ(U)[T;T⁻¹]`. -/
private theorem exists_local_chart (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d)
    (U : W.affineOpens) (hU : K.ideal U = ⊤) :
    ∃ jj : (σ ⁻¹ᵁ U).toScheme ≅ Spec (.of Γ(W, U)[T;T⁻¹]),
      σ ∣_ U ≫ U.2.isoSpec.hom =
        jj.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) Γ(W, U)[T;T⁻¹])) ∧
      (σ ⁻¹ᵁ U).ι.appTop s = jj.hom.appTop ((Scheme.ΓSpecIso (.of Γ(W, U)[T;T⁻¹])).inv (T 1)) ∧
      (let a := (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ p))).left
        let pr := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left
        let χ := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))
        let y := (σ ⁻¹ᵁ U).topIso.hom
          (jj.hom.appTop ((Scheme.ΓSpecIso (.of Γ(W, U)[T;T⁻¹])).inv (T (-1))))
        let O := a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U)
        (a.app _ y |_ O) = (χ |_ O) * (pr.app _ y |_ O)) := by
  have hA := adjoin_weightedReesAlgebra_eq_top K hd U hU
  have hv := one_mem_weightedReesVertexIdeal K hd U hU
  have hch := hσ.exists_chart U
  generalize Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]) = A at hA hch
  obtain ⟨j, hjimm, hrange, hcomp, ⟨x₀, hx₀, hxs⟩, hequiv⟩ := hch
  let ν : A ≃ₐ[Γ(W, U)] Γ(W, U)[T;T⁻¹] :=
    (Subalgebra.equivOfEq A ⊤ hA).trans Subalgebra.topEquiv
  have hν : ∀ x : A, ν x = x.1 := fun x => rfl
  haveI : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j
    (opensRange_eq_top_of_one_mem_vertex K U A j hv hrange)
  haveI : IsIso (Spec.map (CommRingCat.ofHom ν.symm.toRingEquiv.toRingHom)) := by
    have : IsIso (CommRingCat.ofHom ν.symm.toRingEquiv.toRingHom) :=
      (ν.symm.toRingEquiv.toCommRingCatIso).isIso_hom
    infer_instance
  obtain ⟨jj, hjj⟩ : ∃ jj : (σ ⁻¹ᵁ U).toScheme ≅ Spec (.of Γ(W, U)[T;T⁻¹]),
      jj.hom = j ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingEquiv.toRingHom) :=
    ⟨asIso (j ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingEquiv.toRingHom)), rfl⟩
  have hspec : ∀ r : Γ(W, U)[T;T⁻¹], jj.hom.appTop ((Scheme.ΓSpecIso (.of Γ(W, U)[T;T⁻¹])).inv r) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv (ν.symm r)) := by
    intro r
    rw [hjj]
    exact appTop_comp_specMap_inv ν.symm.toRingEquiv.toRingHom j r
  refine ⟨jj, ?_, ?_, ?_⟩
  · rw [hjj, Category.assoc, ← Spec.map_comp, hcomp]
    congr 2
  · have h1 : ν.symm (T 1) = x₀ := by
      apply ν.injective
      rw [AlgEquiv.apply_symm_apply, hν, hx₀]
    exact hxs.symm.trans ((congrArg (fun z => j.appTop ((Scheme.ΓSpecIso (.of A)).inv z))
      h1.symm).trans (hspec (T 1)).symm)
  · intro a pr χ y O
    have hx1 : ((ν.symm (T (-1)) : A) : Γ(W, U)[T;T⁻¹]) = C 1 * T (-(1 : ℤ)) := by
      have := hν (ν.symm (T (-1)))
      rw [AlgEquiv.apply_symm_apply] at this
      rw [← this]
      simp
    have key := hequiv 1 1 (ν.symm (T (-1))) hx1
    have hy : y = (σ ⁻¹ᵁ U).topIso.hom
        (j.appTop ((Scheme.ΓSpecIso (.of A)).inv (ν.symm (T (-1))))) :=
      congrArg (fun z => (σ ⁻¹ᵁ U).topIso.hom z) (hspec (T (-1)))
    rw [hy]
    exact key

private lemma isUnit_laurent_T {R : Type*} [CommRing R] : IsUnit (T 1 : R[T;T⁻¹]) :=
  ⟨(laurentInvUnit R)⁻¹, rfl⟩

/-- The local square: over an affine `U ⊆ W°`, `σ⁻¹(U)` is `U ×_k 𝔾ₘ`. -/
private theorem local_isPullback (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d)
    (Wo : W.Opens) (hWo : ∀ U : W.affineOpens, (U : W.Opens) ≤ Wo → K.ideal U = ⊤)
    (u : (σ ⁻¹ᵁ Wo).toScheme ⟶ Spec (.of k[T;T⁻¹]))
    (hu1 : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) =
      σ ∣_ Wo ≫ Wo.ι ≫ p)
    (hu2 : (σ ⁻¹ᵁ Wo).ι.appTop s *
      u.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1)
    (U : W.affineOpens) (hU : (U : W.Opens) ≤ Wo) :
    IsPullback (σ ∣_ U) (W'.homOfLE (σ.preimage_mono hU) ≫ u) (U.1.ι ≫ p)
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  obtain ⟨jj, hjjσ, hjjs, -⟩ := exists_local_chart hσ hd U (hWo U hU)
  obtain ⟨θ, hθ⟩ := Spec.map_surjective (U.2.isoSpec.inv ≫ U.1.ι ≫ p)
  letI : Algebra k Γ(W, U) := θ.hom.toAlgebra
  set ι' := W'.homOfLE (σ.preimage_mono hU) with hι'
  have hι'Y : ι' ≫ (σ ⁻¹ᵁ Wo).ι = (σ ⁻¹ᵁ U).ι := W'.homOfLE_ι _
  have hσU : (σ ⁻¹ᵁ U).ι ≫ σ = σ ∣_ U ≫ U.1.ι := (morphismRestrict_ι σ U).symm
  apply isPullback_of_laurent_chart (σ ∣_ U) _ (U.1.ι ≫ p) U.2.isoSpec jj hjjσ hθ
  apply spec_laurent_ext
  · have hρ : CommRingCat.ofHom (algebraMap k k[T;T⁻¹]) ≫
        CommRingCat.ofHom (laurentLift (k := k) (B := Γ(W, U)[T;T⁻¹])
          (laurentInvUnit Γ(W, U))).toRingHom =
        θ ≫ CommRingCat.ofHom (algebraMap Γ(W, U) Γ(W, U)[T;T⁻¹]) := by
      refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
      exact (laurentLift (k := k) (B := Γ(W, U)[T;T⁻¹]) (laurentInvUnit Γ(W, U))).commutes a
    have e1 : ι' ≫ σ ∣_ Wo ≫ Wo.ι ≫ p = σ ∣_ U ≫ U.1.ι ≫ p := by
      rw [← Category.assoc (σ ∣_ Wo), morphismRestrict_ι, ← Category.assoc ι',
        ← Category.assoc ι', hι'Y, Category.assoc, ← Category.assoc (σ ⁻¹ᵁ U).ι, hσU,
        Category.assoc]
    rw [Category.assoc, hu1, Category.assoc, ← Spec.map_comp, hρ, Spec.map_comp,
      ← Category.assoc jj.hom, ← hjjσ, Category.assoc, hθ, Iso.hom_inv_id_assoc, e1]
  · have hAs : ι'.appTop ((σ ⁻¹ᵁ Wo).ι.appTop s) = (σ ⁻¹ᵁ U).ι.appTop s := by
      have h := congrArg (fun F : (σ ⁻¹ᵁ U).toScheme ⟶ W' => F.appTop s) hι'Y
      simp only at h
      rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at h
      exact h
    have hX : (σ ⁻¹ᵁ U).ι.appTop s *
        (ι' ≫ u).appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1 := by
      rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, ← hAs, ← map_mul, hu2, map_one]
    have hZ : (σ ⁻¹ᵁ U).ι.appTop s *
        (jj.hom ≫ Spec.map (CommRingCat.ofHom (laurentLift (k := k) (B := Γ(W, U)[T;T⁻¹])
          (laurentInvUnit Γ(W, U))).toRingHom)).appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1 := by
      rw [appTop_comp_specMap_inv, hjjs]
      have : (laurentLift (k := k) (B := Γ(W, U)[T;T⁻¹]) (laurentInvUnit Γ(W, U))).toRingHom
          (T 1) = T (-1) := by
        show laurentLift (k := k) (B := Γ(W, U)[T;T⁻¹]) (laurentInvUnit Γ(W, U)) (T 1) = _
        rw [laurentLift_T, zpow_one]
        rfl
      rw [this, ← map_mul, ← map_mul, ← T_add]
      simp
    exact left_inv_eq_right_inv (by rw [mul_comm]; exact hX) hZ

/-- `s` is a unit on `σ⁻¹(W°)`. -/
private theorem isUnit_appTop_s (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d)
    (Wo : W.Opens) (hWo : ∀ U : W.affineOpens, (U : W.Opens) ≤ Wo → K.ideal U = ⊤) :
    IsUnit ((σ ⁻¹ᵁ Wo).ι.appTop s) := by
  apply isUnit_of_openCover (srcCover σ Wo)
  intro i
  obtain ⟨jj, -, hjjs, -⟩ := exists_local_chart hσ hd i.1 (hWo i.1 i.2)
  have h1 : ((srcCover σ Wo).f i).appTop ((σ ⁻¹ᵁ Wo).ι.appTop s) = (σ ⁻¹ᵁ i.1.1).ι.appTop s := by
    have h := congrArg (fun F : (σ ⁻¹ᵁ i.1.1).toScheme ⟶ W' => F.appTop s)
      (W'.homOfLE_ι (σ.preimage_mono i.2))
    simp only at h
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at h
    exact h
  rw [h1, hjjs]
  exact (isUnit_laurent_T (R := Γ(W, i.1.1))).map _ |>.map _

/-- The global square: `σ⁻¹(W°) = W° ×_k 𝔾ₘ`. -/
private theorem exists_isPullback_off (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d)
    (Wo : W.Opens) (hWo : ∀ U : W.affineOpens, (U : W.Opens) ≤ Wo → K.ideal U = ⊤) :
    ∃ u : (σ ⁻¹ᵁ Wo).toScheme ⟶ Spec (.of k[T;T⁻¹]),
      IsPullback (σ ∣_ Wo) u (Wo.ι ≫ p) (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) ∧
      (σ ⁻¹ᵁ Wo).ι.appTop s * u.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1 := by
  obtain ⟨v, hv⟩ := isUnit_appTop_s hσ hd Wo hWo
  obtain ⟨u, hu1, hu2⟩ := exists_spec_laurent (σ ∣_ Wo ≫ Wo.ι ≫ p) v⁻¹
  have hu2' : (σ ⁻¹ᵁ Wo).ι.appTop s * u.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1 := by
    rw [hu2, ← hv]
    simp
  refine ⟨u, ?_, hu2'⟩
  refine Scheme.isPullback_of_openCover _ _ _ _ (baseCover Wo) fun i => ?_
  obtain ⟨U, hU⟩ := i
  have hL := local_isPullback hσ hd Wo hWo u hu1 hu2' U hU
  have hι'Y : W'.homOfLE (σ.preimage_mono hU) ≫ (σ ⁻¹ᵁ Wo).ι = (σ ⁻¹ᵁ U).ι := W'.homOfLE_ι _
  have hUo : W.homOfLE hU ≫ Wo.ι = U.1.ι := W.homOfLE_ι _
  have hw : W'.homOfLE (σ.preimage_mono hU) ≫ σ ∣_ Wo = σ ∣_ U ≫ W.homOfLE hU := by
    rw [← cancel_mono Wo.ι, Category.assoc, Category.assoc, hUo, morphismRestrict_ι,
      ← Category.assoc, hι'Y, morphismRestrict_ι]
  have hPb : IsPullback (W'.homOfLE (σ.preimage_mono hU)) (σ ∣_ U) (σ ∣_ Wo)
      (W.homOfLE hU) := by
    refine IsPullback.of_right (h₁₂ := (σ ⁻¹ᵁ Wo).ι) (h₂₂ := Wo.ι) ?_ hw
      (isPullback_morphismRestrict σ Wo).flip
    rw [hι'Y, hUo]
    exact (isPullback_morphismRestrict σ U).flip
  refine hL.of_iso hPb.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    exact hPb.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← Category.assoc]
    exact congrArg (· ≫ u) hPb.isoPullback_hom_fst.symm
  · show (U.1.ι ≫ p) ≫ 𝟙 _ = 𝟙 _ ≫ (W.homOfLE hU ≫ Wo.ι ≫ p)
    rw [Category.comp_id, Category.id_comp, ← Category.assoc (W.homOfLE hU), hUo]
  · simp

/-- The equivariance of the coordinate `t'` on `σ⁻¹(W°)`. -/
private theorem equivariance (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d)
    (Wo : W.Opens) (hWo : ∀ U : W.affineOpens, (U : W.Opens) ≤ Wo → K.ideal U = ⊤)
    (v : Γ((σ ⁻¹ᵁ Wo).toScheme, ⊤)) (hv : (σ ⁻¹ᵁ Wo).ι.appTop s * v = 1) :
    (let a := (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ p))).left
        let pr := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left
        let χ := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))
        let y := (σ ⁻¹ᵁ Wo).topIso.hom v
        let O := a ⁻¹ᵁ (σ ⁻¹ᵁ Wo) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ Wo)
        (a.app _ y |_ O) = (χ |_ O) * (pr.app _ y |_ O)) := by
  intro a pr χ y O
  have hcomp : a ≫ σ = pr ≫ σ := hσ.smul_comp
  refine TopCat.Presheaf.section_ext (Scheme.sheaf _) O _ _ fun z hz => ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUo⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (show σ (a z) ∈ (Wo : Set W) from hz.1) Wo.isOpen
  have hUo' : (U : W.Opens) ≤ Wo := hUo
  obtain ⟨jj, -, hjjs, hchart⟩ := exists_local_chart hσ hd ⟨U, hU⟩ (hWo ⟨U, hU⟩ hUo')
  have hzσ : σ (pr z) = σ (a z) := by
    have := congrArg (fun f : _ ⟶ W => f.base z) hcomp
    exact this.symm
  have hzU : z ∈ a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U) := ⟨hxU, by
    show σ (pr z) ∈ U
    rw [hzσ]; exact hxU⟩
  have hle : a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U) ≤ O :=
    inf_le_inf (a.preimage_mono (σ.preimage_mono hUo')) (pr.preimage_mono (σ.preimage_mono hUo'))
  erw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hle) z hzU,
    ← TopCat.Presheaf.germ_res_apply _ (homOfLE hle) z hzU]
  congr 1
  have hjjs' : (σ ⁻¹ᵁ U).ι.appTop s =
      jj.hom.appTop ((Scheme.ΓSpecIso (.of Γ(W, U)[T;T⁻¹])).inv (T 1)) := hjjs
  have hw : (σ ⁻¹ᵁ U).ι.appTop s *
      jj.hom.appTop ((Scheme.ΓSpecIso (.of Γ(W, U)[T;T⁻¹])).inv (T (-1))) = 1 := by
    rw [hjjs', ← map_mul, ← map_mul, ← T_add]
    simp
  have hyU := restrict_inverse_eq (σ ⁻¹ᵁ U) (σ ⁻¹ᵁ Wo) (σ.preimage_mono hUo') s v hv _ hw
  have hOUa : a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U) ≤ a ⁻¹ᵁ (σ ⁻¹ᵁ U) := inf_le_left
  have hOUpr : a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U) ≤ pr ⁻¹ᵁ (σ ⁻¹ᵁ U) := inf_le_right
  have hOUa' : a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U) ≤ a ⁻¹ᵁ (σ ⁻¹ᵁ Wo) :=
    hOUa.trans (a.preimage_mono (σ.preimage_mono hUo'))
  have hOUpr' : a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U) ≤ pr ⁻¹ᵁ (σ ⁻¹ᵁ Wo) :=
    hOUpr.trans (pr.preimage_mono (σ.preimage_mono hUo'))
  have e1 := restrict_app_restrict a (σ.preimage_mono hUo') y
    (a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U)) hOUa hOUa'
  have e2 := restrict_app_restrict pr (σ.preimage_mono hUo') y
    (a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U)) hOUpr hOUpr'
  have hyU' : W'.presheaf.map (homOfLE (σ.preimage_mono hUo')).op y =
      (σ ⁻¹ᵁ U).topIso.hom (jj.hom.appTop
        ((Scheme.ΓSpecIso (.of Γ(W, U)[T;T⁻¹])).inv (T (-1)))) := hyU
  erw [hyU'] at e1 e2
  erw [map_mul, presheaf_map_homOfLE_comp, presheaf_map_homOfLE_comp, presheaf_map_homOfLE_comp]
  erw [e1, e2]
  exact hchart

end Chart

end Local

/-- **The cobordant blow-up is trivial off the centre.** Let `σ : W' ⟶ W` be the cobordant
blow-up of `W` along `K^{1/d}`, `d > 0`, with exceptional coordinate `s`, and let
`W° = W ∖ V(K)`. Then there is an isomorphism `e : σ⁻¹(W°) ≅ W° ×_k 𝔾ₘ` over `W°`, such that `s`
is the inverse of the pullback `t'` of the coordinate `t = T` of `𝔾ₘ`, which is equivariant for
the action of `𝔾ₘ` (`a^*(t') = λ · pr^*(t')`, the action on `W° × 𝔾ₘ` being by multiplication on
`t`), and such that the boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` restricts on `σ⁻¹(W°)` to the
reduced preimage of `D_W`. -/
@[mmp "lem_tzn1_cb_iso_off_center"]
public theorem IsCobordantBlowup.exists_iso_pullback_off_support {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d) (DW : W.IdealSheafData) :
    let Wo : W.Opens := K.support.compl
    ∃ e : (σ ⁻¹ᵁ Wo).toScheme ≅
        pullback (Wo.ι ≫ p) (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))),
      let t := (e.hom ≫ pullback.snd _ _).appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))
      e.hom ≫ pullback.fst _ _ = σ ∣_ Wo ∧
      (σ ⁻¹ᵁ Wo).ι.appTop s * t = 1 ∧
      (let a := (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ p))).left
        let pr := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left
        let χ := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))
        let y := (σ ⁻¹ᵁ Wo).topIso.hom t
        let O := a ⁻¹ᵁ (σ ⁻¹ᵁ Wo) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ Wo)
        (a.app _ y |_ O) = (χ |_ O) * (pr.app _ y |_ O)) ∧
      ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap
          (σ ⁻¹ᵁ Wo).ι = (DW.comap ((σ ⁻¹ᵁ Wo).ι ≫ σ)).radical := by
  intro Wo
  have hWo : ∀ U : W.affineOpens, (U : W.Opens) ≤ Wo → K.ideal U = ⊤ :=
    fun U hU => ideal_eq_top_of_le_compl K U hU
  obtain ⟨u, hpb, hu2⟩ := exists_isPullback_off hσ hd Wo hWo
  refine ⟨hpb.isoPullback, ?_⟩
  intro t
  have ht : t = u.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) := by
    show (hpb.isoPullback.hom ≫ pullback.snd _ _).appTop _ = _
    rw [hpb.isoPullback_hom_snd]
  refine ⟨hpb.isoPullback_hom_fst, ?_, ?_, ?_⟩
  · rw [ht]; exact hu2
  · rw [ht]; exact equivariance hσ hd Wo hWo _ hu2
  · exact boundary_off σ s DW Wo (isUnit_appTop_s hσ hd Wo hWo)

end MMP

end
