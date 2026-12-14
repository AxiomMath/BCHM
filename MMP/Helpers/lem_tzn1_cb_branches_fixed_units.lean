module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_branches_fixed_units`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_branches_fixed_units` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_branches_fixed_units

universe u v₁ v₂

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




section KrullAux

/-- In a domain, a nonzero prime contained in a prime of height one is equal to it. -/
lemma eq_of_le_of_height_eq_one_fu {A : Type*} [CommRing A] [IsDomain A] {I q : Ideal A}
    [I.IsPrime] [q.IsPrime] (hI : I ≠ ⊥) (hle : I ≤ q) (hq : q.height = 1) : I = q := by
  by_contra hne
  have : q.FiniteHeight := Ideal.finiteHeight_iff_lt.mpr (Or.inr (by rw [hq]; simp))
  have h1 := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hle hne)
  rw [hq, ENat.lt_one_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot] at h1
  exact hI h1

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]



theorem iterate_dvd_fu (e : R ≃+* R) (n : ℕ) {x y : R} (h : x ∣ y) :
    e^[n] x ∣ e^[n] y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact map_dvd e ih

/-- In a noetherian ring, `a ∣ ϑ a` implies that `a` and `ϑ a` are associated. -/
theorem associated_apply_of_dvd_fu (ϑ : R ≃+* R) {a : R} (h : a ∣ ϑ a) :
    Associated a (ϑ a) := by
  refine associated_of_dvd_dvd h ?_
  have hS : ϑ.symm a ∣ a := by
    have := map_dvd ϑ.symm h
    simpa using this
  let f : ℕ →o Ideal R :=
    ⟨fun n => Ideal.span {ϑ.symm^[n] a}, monotone_nat_of_le_succ fun n => by
      rw [Ideal.span_singleton_le_span_singleton, Function.iterate_succ_apply]
      exact iterate_dvd_fu ϑ.symm n hS⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R)) f
  have h1 := hN (N + 1) (Nat.le_succ N)
  have h2 : ϑ.symm^[N] a ∣ ϑ.symm^[N + 1] a := by
    have : f (N + 1) ≤ f N := h1.symm.le
    exact Ideal.span_singleton_le_span_singleton.1 this
  have h3 := iterate_dvd_fu ϑ N h2
  have e1 : ∀ n x, ϑ^[n] (ϑ.symm^[n] x) = x := fun n x =>
    (ϑ.right_inv.iterate n) x
  rw [Function.iterate_succ_apply, e1, e1] at h3
  have := map_dvd ϑ h3
  simpa using this

end KrullAux

section BoundaryAux

theorem fromSpec_mem_basicOpen_iff_fu {R : Type u} [CommRing R]
    (x : Spec Γ(Spec (CommRingCat.of R), ⊤)) (s : Γ(Spec (CommRingCat.of R), ⊤)) :
    (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x ∈
      (Spec (CommRingCat.of R)).basicOpen s ↔ s ∉ x.asIdeal := by
  have h := (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec_preimage_basicOpen s
  have h2 : (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x ∈
      (Spec (CommRingCat.of R)).basicOpen s ↔
      x ∈ (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec ⁻¹ᵁ
        (Spec (CommRingCat.of R)).basicOpen s := Iff.rfl
  rw [h2, h]
  exact PrimeSpectrum.mem_basicOpen _ _

theorem eval_ne_zero_iff_notMem_fu {R : Type u} [CommRing R]
    (x : Spec Γ(Spec (CommRingCat.of R), ⊤)) (s : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Spec (CommRingCat.of R)).evaluation ⊤
      ((isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x) trivial s ≠ 0 ↔
      s ∉ x.asIdeal :=
  (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ _ _ s).trans (fromSpec_mem_basicOpen_iff_fu x s)


theorem isUnit_mapDomain_of'_fu {k Q : Type u} [Field k] [AddCommMonoid Q] (q : Q) :
    IsUnit ((AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))) (AddMonoidAlgebra.of' k Q q)) := by
  refine IsUnit.of_mul_eq_one
    (AddMonoidAlgebra.single (-(Algebra.GrothendieckAddGroup.of (M := Q) q)) 1) ?_
  simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
    AddMonoidAlgebra.one_def]
  congr 1
  exact add_neg_cancel _

theorem isUnit_appTop_torus_fu {k Q : Type u} [Field k] [AddCommMonoid Q] (q : Q) :
    IsUnit ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) := by
  have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))
  have h3 := congrArg (fun φ => φ.hom (AddMonoidAlgebra.of' k Q q)) hn
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  rw [← h3]
  exact (isUnit_mapDomain_of'_fu (k := k) q).map _


/-- In a finitely generated monoid there is an element outside every proper saturated face. -/
theorem exists_notMem_of_addSaturated_fu (Q : Type*) [AddCommMonoid Q] [AddMonoid.FG Q] :
    ∃ s : Q, ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ → s ∉ F := by
  classical
  obtain ⟨S₀, hS₀, hfin⟩ := AddMonoid.fg_iff.1 ‹AddMonoid.FG Q›
  let S : Finset Q := hfin.toFinset
  have hS : AddSubmonoid.closure (S : Set Q) = ⊤ := by simpa [S] using hS₀
  refine ⟨∑ i ∈ S, i, fun F hF hne hs => hne ?_⟩
  have key : ∀ T : Finset Q, (∑ i ∈ T, i) ∈ F → ∀ i ∈ T, i ∈ F := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      intro h i hi
      rw [Finset.sum_insert ha] at h
      obtain ⟨h1, h2⟩ := hF h
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h1
      · exact ih h2 i hi
  rw [eq_top_iff, ← hS, AddSubmonoid.closure_le]
  exact fun i hi => key S hs i hi

end BoundaryAux

section StalkAux

noncomputable def baseChartMap_fu {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

noncomputable abbrev affineSpaceToBase_fu {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

theorem baseChartMap_comp_fu {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_fu sB V u ≫ affineSpaceToBase_fu r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_fu, affineSpaceToBase_fu]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

theorem locallyOfFiniteType_affineSpaceToBase_fu {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_fu.{u} (k := k) r) := by
  rw [affineSpaceToBase_fu, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance





end StalkAux

end Helpers_lem_tzn1_cb_branches_fixed_units
