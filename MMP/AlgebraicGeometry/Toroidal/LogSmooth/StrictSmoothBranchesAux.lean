module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationBijectiveAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux

/-!
Helpers of card `lem_tzn1_qt_smooth_branches`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_smooth_branches` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_smooth_branches

universe u v₁ v₂

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits IsLocalRing TopologicalSpace




section SmoothBranchesAux


/-- A ring map between local rings induces a map of henselizations. -/
theorem exists_comp_eq_of_isHenselization {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] {Sh : Type*} [CommRing Sh] [IsLocalRing Sh]
    [Algebra S Sh] [IsHenselization S (ResidueField S) Sh] (γ : R →+* S) [IsLocalHom γ] :
    ∃ ψ : Rh →+* Sh, ψ.comp (algebraMap R Rh) = (algebraMap S Sh).comp γ := by
  haveI : HenselianLocalRing Sh := IsHenselization.henselian S (ResidueField S)
  haveI : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  haveI : IsLocalHom (algebraMap S Sh) := IsHenselization.isLocalHom (L := ResidueField S)
  letI : Algebra R Sh := ((algebraMap S Sh).comp γ).toAlgebra
  haveI : IsLocalHom (algebraMap R Sh) :=
    inferInstanceAs (IsLocalHom ((algebraMap S Sh).comp γ))
  have hind : (CommAlgCat.etale R).ind ↧(ULift.{_, _} Rh) :=
    IsHenselization.ind_etale (R := R) (ResidueField R)
  have hres : Function.Surjective (ResidueField.map (algebraMap R Rh)) :=
    (IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  refine ⟨(HenselianLocalRing.indEtaleAlgHom hind hres : Rh →ₐ[R] Sh).toRingHom, ?_⟩
  ext r
  exact (HenselianLocalRing.indEtaleAlgHom hind hres : Rh →ₐ[R] Sh).commutes r

/-- Two maps of henselizations compatible with the same local ring map are equal. -/
theorem eq_of_comp_eq_of_isHenselization {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] {Sh : Type*} [CommRing Sh] [IsLocalRing Sh]
    [Algebra S Sh] [IsHenselization S (ResidueField S) Sh] (γ : R →+* S) [IsLocalHom γ]
    (F G : Rh →+* Sh) (hF : F.comp (algebraMap R Rh) = (algebraMap S Sh).comp γ)
    (hG : G.comp (algebraMap R Rh) = (algebraMap S Sh).comp γ) : F = G := by
  haveI : HenselianLocalRing Sh := IsHenselization.henselian S (ResidueField S)
  haveI : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  haveI : IsLocalHom (algebraMap S Sh) := IsHenselization.isLocalHom (L := ResidueField S)
  letI : Algebra R Sh := ((algebraMap S Sh).comp γ).toAlgebra
  haveI : IsLocalHom (algebraMap R Sh) :=
    inferInstanceAs (IsLocalHom ((algebraMap S Sh).comp γ))
  have hind : (CommAlgCat.etale R).ind ↧(ULift.{_, _} Rh) :=
    IsHenselization.ind_etale (R := R) (ResidueField R)
  have hres : Function.Surjective (ResidueField.map (algebraMap R Rh)) :=
    (IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  haveI hFl : IsLocalHom F :=
    Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_of_isHenselization_compat (R := R) γ F hF
  haveI hGl : IsLocalHom G :=
    Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_of_isHenselization_compat (R := R) γ G hG
  have cF : ∀ r : R, F (algebraMap R Rh r) = algebraMap R Sh r :=
    fun r => congrArg (fun φ => φ r) hF
  have cG : ∀ r : R, G (algebraMap R Rh r) = algebraMap R Sh r :=
    fun r => congrArg (fun φ => φ r) hG
  let F' : Rh →ₐ[R] Sh := { F with commutes' := cF }
  let G' : Rh →ₐ[R] Sh := { G with commutes' := cG }
  have h1 := HenselianLocalRing.indEtaleAlgHom_unique hind hres F' ⟨hFl.map_nonunit⟩
  have h2 := HenselianLocalRing.indEtaleAlgHom_unique hind hres G' ⟨hGl.map_nonunit⟩
  ext y
  exact congrArg (fun φ : Rh →ₐ[R] Sh => φ y) (h1.trans h2.symm)

/-- `Ideal.map` along a bijective ring map is injective. -/
theorem map_injective_of_bijective' {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Bijective g) : Function.Injective (Ideal.map g) := by
  intro I J h
  rw [← Ideal.comap_map_of_bijective g hg (I := I), h, Ideal.comap_map_of_bijective g hg]

/-- Minimal primes are carried along a ring isomorphism. -/
theorem minimalPrimes_map_eq_image {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Bijective g) (E : Ideal A) :
    (Ideal.map g E).minimalPrimes = Ideal.map g '' E.minimalPrimes := by
  ext q
  constructor
  · intro hq
    let e : A ≃+* B := RingEquiv.ofBijective g hg
    have h1 := Helpers_lem_tzn1_cb_branches_monomial.map_mem_minimalPrimes_of_bijective_aux
      e.symm.toRingHom e.symm.bijective _ hq
    have h2 : Ideal.map e.symm.toRingHom (Ideal.map g E) = E := by
      rw [Ideal.map_map]
      have : e.symm.toRingHom.comp g = RingHom.id A := by
        ext a; exact e.symm_apply_apply a
      rw [this, Ideal.map_id]
    rw [h2] at h1
    refine ⟨_, h1, ?_⟩
    rw [Ideal.map_map]
    have : g.comp e.symm.toRingHom = RingHom.id B := by
      ext b; exact e.apply_symm_apply b
    rw [this, Ideal.map_id]
  · rintro ⟨p, hp, rfl⟩
    exact Helpers_lem_tzn1_cb_branches_monomial.map_mem_minimalPrimes_of_bijective_aux g hg E hp

/-- `γ : 𝒪_{Y,y} → 𝒪_{X,x}` is the stalk map of `φ` at `x`, where `φ x = y`: it is compatible with
the germ maps. The point `y` is allowed to be only propositionally equal to `φ x`. -/
def IsStalkMapAt {X Y : Scheme.{u}} (φ : X ⟶ Y) (x : X) (y : Y) (hxy : φ x = y)
    (γ : Y.presheaf.stalk y →+* X.presheaf.stalk x) : Prop :=
  ∀ (U : Y.Opens) (hy : y ∈ U) (s : Γ(Y, U)),
    γ ((Y.presheaf.germ U y hy).hom s) =
      (X.presheaf.germ (φ ⁻¹ᵁ U) x (show φ x ∈ U by rw [hxy]; exact hy)).hom ((φ.app U).hom s)

theorem isStalkMapAt_stalkMap {X Y : Scheme.{u}} (φ : X ⟶ Y) (x : X) :
    IsStalkMapAt φ x (φ x) rfl (φ.stalkMap x).hom := by
  intro U hy s
  exact Scheme.Hom.germ_stalkMap_apply φ U x hy s

theorem IsStalkMapAt.unique {X Y : Scheme.{u}} {φ : X ⟶ Y} {x : X} {y : Y}
    {hxy : φ x = y} {γ₁ γ₂ : Y.presheaf.stalk y →+* X.presheaf.stalk x}
    (h₁ : IsStalkMapAt φ x y hxy γ₁) (h₂ : IsStalkMapAt φ x y hxy γ₂) : γ₁ = γ₂ := by
  ext t
  obtain ⟨U, hy, s, rfl⟩ := Y.presheaf.germ_exist t
  rw [h₁ U hy s, h₂ U hy s]

theorem IsStalkMapAt.eq_stalkMap {X Y : Scheme.{u}} {φ : X ⟶ Y} {x : X}
    {γ : Y.presheaf.stalk (φ x) →+* X.presheaf.stalk x}
    (h : IsStalkMapAt φ x (φ x) rfl γ) : γ = (φ.stalkMap x).hom :=
  h.unique (isStalkMapAt_stalkMap φ x)

theorem IsStalkMapAt.comp {X Y Z : Scheme.{u}} {φ₁ : X ⟶ Y} {φ₂ : Y ⟶ Z} {x : X} {y : Y}
    {z : Z} {h₁ : φ₁ x = y} {h₂ : φ₂ y = z} {γ₁ : Y.presheaf.stalk y →+* X.presheaf.stalk x}
    {γ₂ : Z.presheaf.stalk z →+* Y.presheaf.stalk y} (hγ₁ : IsStalkMapAt φ₁ x y h₁ γ₁)
    (hγ₂ : IsStalkMapAt φ₂ y z h₂ γ₂) :
    IsStalkMapAt (φ₁ ≫ φ₂) x z (by rw [← h₂, ← h₁]; rfl) (γ₁.comp γ₂) := by
  intro U hz s
  simp only [RingHom.comp_apply]
  rw [hγ₂ U hz s]
  have := hγ₁ (φ₂ ⁻¹ᵁ U) (show φ₂ y ∈ U by rw [h₂]; exact hz) ((φ₂.app U).hom s)
  refine this.trans ?_
  rw [Scheme.Hom.comp_app]
  rfl

theorem IsStalkMapAt.of_eq {X Y : Scheme.{u}} {φ φ' : X ⟶ Y} (e : φ = φ') {x : X} {y : Y}
    {hxy : φ x = y} {hxy' : φ' x = y} {γ : Y.presheaf.stalk y →+* X.presheaf.stalk x}
    (h : IsStalkMapAt φ x y hxy γ) : IsStalkMapAt φ' x y hxy' γ := by
  subst e
  exact h

theorem exists_isStalkMapAt {X Y : Scheme.{u}} (φ : X ⟶ Y) (x : X) (y : Y)
    (hxy : φ x = y) :
    ∃ γ : Y.presheaf.stalk y →+* X.presheaf.stalk x, IsLocalHom γ ∧ IsStalkMapAt φ x y hxy γ := by
  subst hxy
  exact ⟨(φ.stalkMap x).hom, inferInstance, isStalkMapAt_stalkMap φ x⟩


/-- The comparison of two sets of ideals which are both identified, through bijections, with the
extensions of one and the same set of ideals of `R`. -/
theorem eq_image_of_compat {R Hw Hw' Hu Hu'' : Type*} [CommRing R] [CommRing Hw]
    [CommRing Hw'] [CommRing Hu] [CommRing Hu''] (S : Set (Ideal Hw)) (S' : Set (Ideal Hw'))
    (𝓘 : Set (Ideal R)) (gh : Hw →+* Hw') (a : Hw →+* Hu) (a'' : Hw' →+* Hu'')
    (pH : Hu →+* Hu'') (τ : R →+* Hu) (τ'' : R →+* Hu'') (ha : Function.Bijective a)
    (ha'' : Function.Bijective a'') (h4 : a''.comp gh = pH.comp a) (h3 : pH.comp τ = τ'')
    (h1 : Ideal.map a '' S = Ideal.map τ '' 𝓘) (h2 : Ideal.map a'' '' S' = Ideal.map τ'' '' 𝓘) :
    S' = Ideal.map gh '' S := by
  have key : ∀ (I : Ideal R) (p : Ideal Hw), Ideal.map a p = Ideal.map τ I →
      Ideal.map a'' (Ideal.map gh p) = Ideal.map τ'' I := by
    intro I p hp
    rw [Ideal.map_map, h4, ← Ideal.map_map, hp, Ideal.map_map, h3]
  ext p'
  constructor
  · intro hp'
    have hmem : Ideal.map a'' p' ∈ Ideal.map a'' '' S' := ⟨p', hp', rfl⟩
    rw [h2] at hmem
    obtain ⟨I, hI, hIe⟩ := hmem
    have hmem2 : Ideal.map τ I ∈ Ideal.map a '' S := by rw [h1]; exact ⟨I, hI, rfl⟩
    obtain ⟨p, hp, hpe⟩ := hmem2
    refine ⟨p, hp, ?_⟩
    apply map_injective_of_bijective' a'' ha''
    rw [key I p hpe, hIe]
  · rintro ⟨p, hp, rfl⟩
    have hmem : Ideal.map a p ∈ Ideal.map a '' S := ⟨p, hp, rfl⟩
    rw [h1] at hmem
    obtain ⟨I, hI, hIe⟩ := hmem
    have hmem2 : Ideal.map τ'' I ∈ Ideal.map a'' '' S' := by rw [h2]; exact ⟨I, hI, rfl⟩
    obtain ⟨p', hp', hp'e⟩ := hmem2
    have : p' = Ideal.map gh p := by
      apply map_injective_of_bijective' a'' ha''
      rw [hp'e, key I p hIe.symm]
    rw [← this]
    exact hp'

/-- The ring map `R → 𝒪_{Z,z}` induced by a morphism `ρ : Z ⟶ Spec R`. -/
noncomputable def ringOf {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (ρ : Z ⟶ Spec (CommRingCat.of R)) (z : Z) : R →+* Z.presheaf.stalk z :=
  (Z.presheaf.germ ⊤ z trivial).hom.comp
    (ρ.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

theorem IsStalkMapAt.comp_ringOf {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    {φ : X ⟶ Z} {x : X} {z : Z} {h : φ x = z} {γ : Z.presheaf.stalk z →+* X.presheaf.stalk x}
    (hγ : IsStalkMapAt φ x z h γ) (ρ : Z ⟶ Spec (CommRingCat.of R)) :
    γ.comp (ringOf ρ z) = ringOf (φ ≫ ρ) x := by
  ext t
  simp only [ringOf, RingHom.comp_apply]
  rw [hγ ⊤ trivial]
  rw [Scheme.Hom.comp_appTop]
  rfl






end SmoothBranchesAux

end Helpers_lem_tzn1_qt_smooth_branches
