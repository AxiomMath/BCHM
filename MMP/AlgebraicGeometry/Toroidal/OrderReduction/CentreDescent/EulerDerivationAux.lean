module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.DerivationBaseChangeAux

/-!
Helpers of card `lem_tzn1_al_centre_descends_euler`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_al_centre_descends_euler` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_al_centre_descends_euler

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry Opposite LaurentPolynomial




/-- The monoid homomorphism `n ↦ Tⁿ + n Tⁿ ε` into the dual numbers over `k[T, T⁻¹]`. -/
noncomputable def dualMon (k : Type u) [Field k] :
    Multiplicative ℤ →* TrivSqZeroExt k[T;T⁻¹] k[T;T⁻¹] where
  toFun n := TrivSqZeroExt.inl (T (Multiplicative.toAdd n)) +
    TrivSqZeroExt.inr ((Multiplicative.toAdd n : ℤ) • T (Multiplicative.toAdd n))
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [toAdd_one, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, TrivSqZeroExt.fst_one]
      exact T_zero
    · simp
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [toAdd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
      exact T_add _ _
    · simp only [toAdd_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, smul_eq_mul, zero_add, add_zero, T_add, add_smul]
      simp only [MulOpposite.op_zero, smul_zero, zero_add, add_zero,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [mul_smul_comm, smul_mul_assoc, add_comm]

noncomputable def dualAlg (k : Type u) [Field k] :
    k[T;T⁻¹] →ₐ[k] TrivSqZeroExt k[T;T⁻¹] k[T;T⁻¹] :=
  AddMonoidAlgebra.lift k _ ℤ (dualMon k)

theorem dualAlg_single (k : Type u) [Field k] (n : ℤ) (a : k) :
    dualAlg k (AddMonoidAlgebra.single n a) = a • dualMon k (Multiplicative.ofAdd n) := by
  simp only [dualAlg]
  exact AddMonoidAlgebra.lift_single _ _ _

theorem dualAlg_T (k : Type u) [Field k] (n : ℤ) :
    dualAlg k (T n) = TrivSqZeroExt.inl (T n) + TrivSqZeroExt.inr (n • T n) := by
  have := dualAlg_single k n 1
  rw [one_smul] at this
  exact this

theorem fst_dualAlg (k : Type u) [Field k] (f : k[T;T⁻¹]) : (dualAlg k f).fst = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single n a =>
    rw [dualAlg_single]
    simp only [TrivSqZeroExt.fst_smul, dualMon, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    show a • AddMonoidAlgebra.single n 1 = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The Euler derivation `T d/dT` of `k[T, T⁻¹]`. -/
noncomputable def eulerDer (k : Type u) [Field k] : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  Derivation.mk' { toFun := fun f => (dualAlg k f).snd
                   map_add' := fun a b => by simp
                   map_smul' := fun c a => by simp } (fun a b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, fst_dualAlg]
    simp [mul_comm, add_comm])

theorem eulerDer_algebraMap (k : Type u) [Field k] (a : k) :
    eulerDer k (algebraMap k k[T;T⁻¹] a) = 0 :=
  (eulerDer k).map_algebraMap a

theorem eulerDer_T (k : Type u) [Field k] (n : ℤ) : eulerDer k (T n) = n • T n := by
  show (dualAlg k (T n)).snd = _
  rw [dualAlg_T]; simp

/-- Transport of an additive Leibniz map along a ring isomorphism, as a `ℤ`-derivation. -/
noncomputable def transportDer {R A : Type*} [CommRing R] [CommRing A] (e : R ≃+* A)
    (D : A → A) (hadd : ∀ a b, D (a + b) = D a + D b) (h0 : D 0 = 0)
    (hmul : ∀ a b, D (a * b) = a * D b + b * D a) : Derivation ℤ R R :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => e.symm (D (e x))
      map_zero' := by simp [h0]
      map_add' := fun a b => by simp [hadd] }) (fun a b => by
    show e.symm (D (e (a * b))) = a * e.symm (D (e b)) + b * e.symm (D (e a))
    rw [map_mul, hmul, map_add, map_mul, map_mul]
    simp)

theorem transportDer_apply {R A : Type*} [CommRing R] [CommRing A] (e : R ≃+* A)
    (D : A → A) (hadd : ∀ a b, D (a + b) = D a + D b) (h0 : D 0 = 0)
    (hmul : ∀ a b, D (a * b) = a * D b + b * D a) (x : R) :
    transportDer e D hadd h0 hmul x = e.symm (D (e x)) := rfl

/-- The Euler derivation transported to the global sections of `𝔾ₘ`. -/
noncomputable def eulerDerTop (k : Type u) [Field k] :
    Derivation ℤ Γ(Spec (.of k[T;T⁻¹]), ⊤) Γ(Spec (.of k[T;T⁻¹]), ⊤) :=
  transportDer (Scheme.ΓSpecIso (.of k[T;T⁻¹])).commRingCatIsoToRingEquiv (eulerDer k)
    (map_add _) (map_zero _) (fun a b => by simpa using (eulerDer k).leibniz a b)

theorem eulerDerTop_apply (k : Type u) [Field k] (x : Γ(Spec (.of k[T;T⁻¹]), ⊤)) :
    eulerDerTop k x = (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv
      (eulerDer k ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).hom x)) := rfl

theorem eulerDerTop_T (k : Type u) [Field k] :
    eulerDerTop k ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) =
      (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1) := by
  rw [eulerDerTop_apply]
  have h1 : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).hom ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))
      = T 1 := by
    rw [← CommRingCat.comp_apply]; simp
  rw [h1, eulerDer_T]
  simp

theorem eulerDerTop_kill (k : Type u) [Field k] (z : Γ(Spec (.of k), ⊤)) :
    eulerDerTop k ((Spec (.of k[T;T⁻¹]) ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp) z) = 0 := by
  rw [eulerDerTop_apply]
  have h1 : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).hom
      ((Spec (.of k[T;T⁻¹]) ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp) z) =
      algebraMap k k[T;T⁻¹] ((Scheme.ΓSpecIso (.of k)).hom z) := by
    have e1 : (Spec (.of k[T;T⁻¹]) ↘ Spec (.of k)) =
        Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) := rfl
    rw [e1]
    have e2 : (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))).appLE ⊤ ⊤ (by simp) =
        (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))).appTop := by
      simp [Scheme.Hom.appLE]; rfl
    rw [e2]
    have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))
    have h := congrArg (fun f => f.hom z) this
    simp only [CommRingCat.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom] at h
    exact h
  rw [h1, eulerDer_algebraMap]
  simp

theorem euler_exists_aux {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) :
    ∃ D : (PresheafOfModulesOfCommRing.unit
        ((((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ Over.mk g).left).presheaf).Derivation
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left.c,
      D.d (X := op ⊤) ((fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) =
      (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) := by
  have H : IsPullback (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left
      (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left
      ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom g := by
    rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  haveI : IsAffine ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of k[T;T⁻¹])))
  have hL := Helpers_lem_tzn1_log_derivations_chart_base_change.localData H
    (eulerDerTop k : Derivation ℤ Γ(((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left, ⊤)
      Γ(((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left, ⊤))
    (fun z => eulerDerTop_kill k z)
  obtain ⟨D, hD⟩ :=
    Helpers_lem_tzn1_log_derivations_chart_base_change.exists_derivation_of_localData hL
  refine ⟨D, ?_⟩
  exact (hD _).trans (congrArg _ (eulerDerTop_T k))


/-- The rings of sections of a scheme over a field of characteristic zero are `ℚ`-algebras. -/
theorem nonempty_ratAlgebra {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (h : W ⟶ Spec (.of k)) (V : W.Opens) : Nonempty (Algebra ℚ Γ(W, V)) :=
  ⟨RingHom.toAlgebra
    ((h.appLE ⊤ V (by simp)).hom.comp ((Scheme.ΓSpecIso (.of k)).inv.hom.comp (Rat.castHom k)))⟩

theorem smooth_laurent (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

theorem smooth_spec_laurent (k : Type u) [Field k] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  haveI := smooth_laurent k
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

theorem smooth_snd {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) :
    Smooth (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left := by
  rw [Over.snd_left]
  haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := smooth_spec_laurent k
  infer_instance


/-- The linear combination `∑ a_κ D_κ` of derivations of `𝒪_X` with coefficients global sections
of `𝒪_X`. -/
noncomputable def lincomb {X S : Scheme.{u}} (g : X ⟶ S) {κ : Type*} [Fintype κ] (a : κ → Γ(X, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c where
  d {Y} := AddMonoidHom.mk' (fun s => ∑ k, (X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a k)) •
      (D k).d (X := Y) s) (fun s t => by
    simp [smul_add, Finset.sum_add_distrib])
  d_mul {Y} s t := by
    simp only [AddMonoidHom.mk'_apply]
    simp only [PresheafOfModulesOfCommRing.Derivation.d_mul, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  d_map {Y Y'} h s := by
    simp only [AddMonoidHom.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : X.presheaf.map h (X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a k)) =
       X.presheaf.map (homOfLE le_top : Y'.unop ⟶ ⊤).op (a k) := by
      rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl
    rw [(D k).d_map h s]
    erw [PresheafOfModules.map_smul (PresheafOfModulesOfCommRing.unit X.presheaf)]
    exact congrArg (fun r => r • _) h3.symm
  d_app {Y} t := by
    simp only [AddMonoidHom.mk'_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(D k).d_app t, smul_zero]

theorem lincomb_d {X S : Scheme.{u}} (g : X ⟶ S) {κ : Type*} [Fintype κ]
    (a : κ → Γ(X, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (Y : X.Opens) (s : Γ(X, Y)) :
    (lincomb g a D).d (X := op Y) s =
      ∑ k, X.presheaf.map (homOfLE le_top : Y ⟶ ⊤).op (a k) • (D k).d (X := op Y) s := rfl

theorem res_top {X : Scheme.{u}} (a : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op a = a := by
  have : (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op = 𝟙 _ := rfl
  rw [this]
  erw [X.presheaf.map_id]
  rfl

theorem lincomb_top_eval {X S : Scheme.{u}} (g : X ⟶ S) {m : ℕ} {ι : Type*} [Fintype ι]
    (ca : Fin m → Γ(X, ⊤)) (ce : ι → Γ(X, ⊤))
    (dz : Fin m → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (dℓ : ι → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (z : Fin m → Γ(X, ⊤))
    (h1 : ∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(X, ⊤)) else 0)
    (h4 : ∀ i j, (dℓ i).d (X := op ⊤) (z j) = 0) (j : Fin m) :
    (lincomb g (Sum.elim ca ce) (Sum.elim dz dℓ)).d (X := op ⊤) (z j) = ca j := by
  rw [lincomb_d, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, res_top, h1, h4, smul_ite, smul_zero, smul_eq_mul,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
    show ca j * (1 : Γ(X, ⊤)) = ca j
    exact mul_one _
  · intro x _ hx
    simp only [hx, if_false]
    show ca x * (0 : Γ(X, ⊤)) = 0
    exact mul_zero _
  · simp


end Helpers_lem_tzn1_al_centre_descends_euler
