module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_equivariant_chart_map`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_equivariant_chart_map` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_equivariant_chart_map

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



noncomputable def ofRing {U : Scheme.{u}} {R : CommRingCat.{u}} (φ : R ⟶ Γ(U, ⊤)) :
    U ⟶ Spec R :=
  U.toSpecΓ ≫ Spec.map φ

lemma ofRing_appTop {U : Scheme.{u}} {R : CommRingCat.{u}} (φ : R ⟶ Γ(U, ⊤)) :
    (Scheme.ΓSpecIso R).inv ≫ (ofRing φ).appTop = φ := by
  rw [ofRing, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Scheme.toSpecΓ_appTop]
  simp

lemma eq_ofRing {U : Scheme.{u}} {R : CommRingCat.{u}} (g : U ⟶ Spec R) :
    g = ofRing ((Scheme.ΓSpecIso R).inv ≫ g.appTop) := by
  apply ext_of_isAffine
  refine (cancel_epi (Scheme.ΓSpecIso R).inv).mp ?_
  rw [ofRing_appTop]

lemma ofRing_comp {U : Scheme.{u}} {R S : CommRingCat.{u}} (φ : R ⟶ Γ(U, ⊤))
    (ψ : S ⟶ R) : ofRing φ ≫ Spec.map ψ = ofRing (ψ ≫ φ) := by
  simp [ofRing, Spec.map_comp]

/-- twisting a ring map out of a monoid algebra by a multiplicative family -/
lemma exists_twist {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    {A : Type u} [CommRing A] (R0 : AddMonoidAlgebra k Q →+* A) (υ : Multiplicative Q →* A) :
    ∃ Φ : AddMonoidAlgebra k Q →+* A,
      (∀ q : Q, Φ (AddMonoidAlgebra.of' k Q q) = υ (Multiplicative.ofAdd q) *
        R0 (AddMonoidAlgebra.of' k Q q)) ∧
      ∀ c : k, Φ (algebraMap k (AddMonoidAlgebra k Q) c) =
        R0 (algebraMap k (AddMonoidAlgebra k Q) c) := by
  letI : Algebra k A := (R0.comp (algebraMap k (AddMonoidAlgebra k Q))).toAlgebra
  let υ' : Multiplicative Q →* A :=
    { toFun := fun q => υ q * R0 (AddMonoidAlgebra.of' k Q (Multiplicative.toAdd q))
      map_one' := by
        show υ 1 * R0 (AddMonoidAlgebra.single (0 : Q) 1) = 1
        rw [map_one, ← AddMonoidAlgebra.one_def, map_one, one_mul]
      map_mul' := fun x y => by
        have h : AddMonoidAlgebra.of' k Q (Multiplicative.toAdd (x * y)) =
            AddMonoidAlgebra.of' k Q (Multiplicative.toAdd x) *
              AddMonoidAlgebra.of' k Q (Multiplicative.toAdd y) := by
          simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
        simp only [h, map_mul]
        ring }
  refine ⟨(AddMonoidAlgebra.lift k A Q υ').toRingHom, fun q => ?_, fun c => ?_⟩
  · have : AddMonoidAlgebra.of' k Q q = AddMonoidAlgebra.single q 1 := rfl
    simp [this, AddMonoidAlgebra.lift_single, υ']
  · exact (AddMonoidAlgebra.lift k A Q υ').commutes c

lemma upsilon_theta {ι Q A : Type*} [AddCommMonoid Q] [CommRing A]
    (θ : (ι →₀ ℕ) →+ Q) (υ : Multiplicative Q →* A)
    (h : ∀ i, υ (Multiplicative.ofAdd (θ (Finsupp.single i 1))) = 1) (m : ι →₀ ℕ) :
    υ (Multiplicative.ofAdd (θ m)) = 1 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, ofAdd_add, map_mul, hf, hg, one_mul]
  | single i n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finsupp.single_add, map_add, ofAdd_add, map_mul, ih, h, one_mul]

lemma twist_comp_mapDomain {k : Type u} [Field k] {ι Q : Type u} [AddCommMonoid Q]
    {A : Type u} [CommRing A] (θ : (ι →₀ ℕ) →+ Q) (R0 Φ : AddMonoidAlgebra k Q →+* A)
    (υ : Multiplicative Q →* A) (hυ : ∀ m, υ (Multiplicative.ofAdd (θ m)) = 1)
    (hΦ : ∀ q : Q, Φ (AddMonoidAlgebra.of' k Q q) = υ (Multiplicative.ofAdd q) *
        R0 (AddMonoidAlgebra.of' k Q q))
    (hc : ∀ c : k, Φ (algebraMap k (AddMonoidAlgebra k Q) c) =
        R0 (algebraMap k (AddMonoidAlgebra k Q) c)) :
    Φ.comp (AddMonoidAlgebra.mapDomainRingHom k θ) =
      R0.comp (AddMonoidAlgebra.mapDomainRingHom k θ) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    have : AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single 0 c) =
        algebraMap k (AddMonoidAlgebra k Q) c := by
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
      rfl
    simp only [RingHom.comp_apply, this]
    exact hc c
  · intro m
    have : AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single m 1) =
        AddMonoidAlgebra.of' k Q (θ m) := by
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      rfl
    simp only [RingHom.comp_apply, this]
    rw [hΦ, hυ, one_mul]






end Helpers_lem_tzn1_qt_equivariant_chart_map
