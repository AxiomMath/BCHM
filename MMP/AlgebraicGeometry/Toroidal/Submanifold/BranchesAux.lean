module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationBijectiveAux

/-!
Helpers of card `lem_tzn1_qt_submanifold_branches`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_submanifold_branches` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_submanifold_branches

universe u v₁ v₂

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open IsLocalRing




section HenselizationAux


variable {R : Type*} [CommRing R] [IsLocalRing R] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh] [IsHenselization R (ResidueField R) Rh]

/-- A local homomorphism from a local ring to a henselian local ring extends along a
henselization. -/
theorem exists_hom_of_isHenselization {T : Type*} [CommRing T] [IsLocalRing T]
    [HenselianLocalRing T] (f : R →+* T) [IsLocalHom f] :
    ∃ g : Rh →+* T, g.comp (algebraMap R Rh) = f ∧ IsLocalHom g := by
  letI : Algebra R T := f.toAlgebra
  haveI : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom f)
  have hind := IsHenselization.ind_etale (R := R) (ResidueField R) (Rh := Rh)
  have hres := (IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let g : Rh →ₐ[R] T := HenselianLocalRing.indEtaleAlgHom hind hres
  have hg : IsLocalHom g := HenselianLocalRing.isLocalHom_indEtaleAlgHom hind hres
  refine ⟨g.toRingHom, ?_, ?_⟩
  · ext r
    exact g.commutes r
  · exact (Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_algHom_iff g).1 hg

/-- Two local homomorphisms out of a henselization that agree on the base agree. -/
theorem hom_ext_of_isHenselization {T : Type*} [CommRing T] [IsLocalRing T]
    [HenselianLocalRing T] (f : R →+* T) [IsLocalHom f] (g g' : Rh →+* T) [IsLocalHom g]
    [IsLocalHom g'] (hg : g.comp (algebraMap R Rh) = f) (hg' : g'.comp (algebraMap R Rh) = f) :
    g = g' := by
  letI : Algebra R T := f.toAlgebra
  haveI : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom f)
  have hind := IsHenselization.ind_etale (R := R) (ResidueField R) (Rh := Rh)
  have hres := (IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let G : Rh →ₐ[R] T := { g with commutes' := fun r => RingHom.congr_fun hg r }
  let G' : Rh →ₐ[R] T := { g' with commutes' := fun r => RingHom.congr_fun hg' r }
  have h1 := HenselianLocalRing.indEtaleAlgHom_unique hind hres G
    ((Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_algHom_iff G).2
      (by exact ‹IsLocalHom g›))
  have h2 := HenselianLocalRing.indEtaleAlgHom_unique hind hres G'
    ((Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_algHom_iff G').2
      (by exact ‹IsLocalHom g'›))
  ext x
  exact congrArg (fun φ : Rh →ₐ[R] T => φ x) (h1.trans h2.symm)

end HenselizationAux

/-- A ring isomorphism carries the minimal primes of an ideal to those of its image. -/
theorem minimalPrimes_map_of_bijective {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Bijective g) (I : Ideal A) :
    (Ideal.map g I).minimalPrimes = Ideal.map g '' I.minimalPrimes := by
  ext q
  constructor
  · intro hq
    let e : A ≃+* B := RingEquiv.ofBijective g hg
    have h1 := Helpers_lem_tzn1_cb_branches_monomial.map_mem_minimalPrimes_of_bijective_aux
      (e.symm : B →+* A) e.symm.bijective _ hq
    have h2 : Ideal.map (e.symm : B →+* A) (Ideal.map g I) = I := by
      rw [Ideal.map_map]
      have : (e.symm : B →+* A).comp g = RingHom.id A := by
        ext a; exact e.symm_apply_apply a
      rw [this, Ideal.map_id]
    rw [h2] at h1
    refine ⟨_, h1, ?_⟩
    rw [Ideal.map_map]
    have : g.comp (e.symm : B →+* A) = RingHom.id B := by
      ext b; exact e.apply_symm_apply b
    rw [this, Ideal.map_id]
  · rintro ⟨p, hp, rfl⟩
    exact Helpers_lem_tzn1_cb_branches_monomial.map_mem_minimalPrimes_of_bijective_aux g hg I hp


/-- The morphism `u : V ⟶ 𝔸^r` of a base chart. -/
noncomputable abbrev uMapA {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`. -/
noncomputable abbrev θMapA (k : Type u) [Field k] {r : ℕ} {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) :
    Spec (CommRingCat.of (AddMonoidAlgebra k Q)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))

/-- The model `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of a toroidal chart. -/
noncomputable abbrev ModelA {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : Scheme.{u} :=
  𝔸(ULift.{u} (Fin m); pullback (uMapA sB V u) (θMapA k θ))

/-- The projection of the model to `𝔸_Q`. -/
noncomputable abbrev prQA {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) :
    ModelA sB V u θ m ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k Q)) :=
  (𝔸(ULift.{u} (Fin m); pullback (uMapA sB V u) (θMapA k θ)) ↘ _) ≫
    pullback.snd (uMapA sB V u) (θMapA k θ)

/-- The projection of the model to the base `B`. -/
noncomputable abbrev prBA {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : ModelA sB V u θ m ⟶ B :=
  (𝔸(ULift.{u} (Fin m); pullback (uMapA sB V u) (θMapA k θ)) ↘ _) ≫
    pullback.fst (uMapA sB V u) (θMapA k θ) ≫ V.ι



/-- If the stalk-level pullback of a section `s` along `φ` has the germ of `b` at `x`, then `φ^* s`
and `b` agree on an open neighbourhood of `x`. -/
lemma exists_open_appLE_eq {X W : Scheme.{u}} (φ : X ⟶ W) (U : W.Opens) (x : X)
    (w : W) (hx : φ.base x = w) (hw : w ∈ U) (s : Γ(W, U)) (b : Γ(X, ⊤))
    (h : (φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom
        (W.presheaf.germ U w hw s)) = X.presheaf.germ ⊤ x trivial b) :
    ∃ (N : X.Opens) (_ : x ∈ N) (hN : N ≤ φ ⁻¹ᵁ U),
      φ.appLE U N hN s = X.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op b := by
  subst hx
  have h1 : (W.presheaf.stalkCongr (.of_eq rfl)).inv.hom (W.presheaf.germ U (φ.base x) hw s) =
      W.presheaf.germ U (φ.base x) hw s := by
    simp [TopCat.Presheaf.stalkCongr]
  rw [h1] at h
  have h2 : (φ.stalkMap x).hom (W.presheaf.germ U (φ.base x) hw s) =
      X.presheaf.germ (φ ⁻¹ᵁ U) x hw (φ.app U s) := by
    have := congrArg (fun t => t.hom s) (Scheme.Hom.germ_stalkMap φ U x hw)
    simpa using this
  rw [h2] at h
  obtain ⟨N, hxN, iU, iV, hN⟩ := TopCat.Presheaf.germ_eq X.presheaf x hw
    (show x ∈ (⊤ : X.Opens) from trivial) _ _ h
  refine ⟨N, hxN, leOfHom iU, ?_⟩
  have e1 : iV = homOfLE (le_top : N ≤ ⊤) := Subsingleton.elim _ _
  have e2 : iU = homOfLE (leOfHom iU) := Subsingleton.elim _ _
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.comp_apply]
  rw [e1, e2] at hN
  exact hN


lemma appLE_top_top_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (b : Γ(Y, ⊤))
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : (f.appLE ⊤ ⊤ e).hom b = f.appTop.hom b := by
  have h1 : X.presheaf.map (homOfLE e).op = 𝟙 _ := by
    have : (homOfLE e).op = 𝟙 (Opposite.op (⊤ : X.Opens)) := rfl
    rw [this]; exact X.presheaf.map_id _
  rw [Scheme.Hom.appLE, h1]
  rfl


/-- A commutative square of schemes gives a commutative square of stalks, up to the canonical
identifications of stalks at equal points. -/
theorem stalk_square {P Hs W' Ux' : Scheme.{u}} (φ2 : P ⟶ Hs) (ιH : Hs ⟶ W')
    (ιI : P ⟶ Ux') (φ1 : Ux' ⟶ W') (hsq : φ2 ≫ ιH = ιI ≫ φ1) {y2 : P} {y : Hs}
    (hy : φ2 y2 = y) (hx : φ1 (ιI y2) = ιH y) (t : W'.presheaf.stalk (ιH y)) :
    (φ2.stalkMap y2).hom ((Hs.presheaf.stalkCongr (.of_eq hy)).inv.hom ((ιH.stalkMap y).hom t)) =
      (ιI.stalkMap y2).hom ((φ1.stalkMap (ιI y2)).hom
        ((W'.presheaf.stalkCongr (.of_eq hx)).inv.hom t)) := by
  subst hy
  have h1 := Scheme.Hom.stalkMap_congr_hom (φ2 ≫ ιH) (ιI ≫ φ1) hsq y2
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h1
  have h2 := congrArg (fun g => g.hom t) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  have h3 : (Hs.presheaf.stalkCongr (.of_eq (rfl : φ2 y2 = φ2 y2))).inv.hom = RingHom.id _ := by
    ext t
    simp [TopCat.Presheaf.stalkCongr]
  rw [h3, RingHom.id_apply]
  refine Eq.trans h2 ?_
  rfl

/-- A point over a closed point can be chosen closed in a scheme locally of finite type over a
field. -/
theorem exists_isClosed_singleton_over {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] (φ : Y ⟶ X) {y : X}
    (hy : IsClosed ({y} : Set X)) (z : Y) (hz : φ z = y) :
    ∃ z' : Y, IsClosed ({z'} : Set Y) ∧ φ z' = y := by
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace sY
  have h1 := JacobsonSpace.closure_inter_closedPoints (X := Y) (Z := closure {z}) isClosed_closure
  have hz1 : z ∈ closure (closure ({z} : Set Y) ∩ closedPoints Y) := by
    rw [h1]; exact subset_closure rfl
  have hne : (closure ({z} : Set Y) ∩ closedPoints Y).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hz1
    exact hz1
  obtain ⟨z', hz'cl, hz'closed⟩ := hne
  refine ⟨z', mem_closedPoints_iff.1 hz'closed, ?_⟩
  have h2 : φ z' ∈ closure ({φ z} : Set X) := by
    exact map_mem_closure φ.continuous hz'cl
      (fun a ha => by rw [Set.mem_singleton_iff.1 ha]; exact Set.mem_singleton _)
  rw [hz, hy.closure_eq] at h2
  exact h2

theorem exists_comp_eq_of_bijective {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (e : A →+* B) (he : Function.Bijective e) (σ : C →+* B) : ∃ τ : C →+* A, e.comp τ = σ := by
  refine ⟨((RingEquiv.ofBijective e he).symm : B →+* A).comp σ, ?_⟩
  refine RingHom.ext fun q => ?_
  exact (RingEquiv.ofBijective e he).apply_symm_apply (σ q)

end Helpers_lem_tzn1_qt_submanifold_branches
