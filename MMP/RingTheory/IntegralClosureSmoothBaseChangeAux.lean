module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_integral_closure_smooth`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_integral_closure_smooth` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_integral_closure_smooth

open TensorProduct



theorem isIntegralElem_of_isIntegral_range {R A T : Type*} [CommRing R] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra R T] (g : A →ₐ[R] T) {z : T}
    (hz : IsIntegral g.range z) : g.toRingHom.IsIntegralElem z := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · refine ⟨Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X
    · exact Subsingleton.elim _ _
  obtain ⟨q, hq, hq0⟩ := hz
  have hsurj : Function.Surjective (g.rangeRestrict : A →+* g.range) := g.rangeRestrict_surjective
  have hl : q ∈ Polynomial.lifts (g.rangeRestrict : A →+* g.range) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by simpa using hsurj (q.coeff n)
  obtain ⟨p, hp, -, hpm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  refine ⟨p, hpm, ?_⟩
  rw [← hp, Polynomial.eval₂_map] at hq0
  exact hq0

/-- The identification `(P ⊗[R] R') ⊗[P] L ≃ L ⊗[R] R'`. -/
noncomputable def cbEquiv {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L]
    (P : Subalgebra R L) : (P ⊗[R] R') ⊗[P] L ≃ₐ[P] L ⊗[R] R' :=
  (Algebra.TensorProduct.comm P _ _).trans (Algebra.TensorProduct.cancelBaseChange R P P L R')

theorem cbEquiv_apply {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L]
    (P : Subalgebra R L) (x : (P ⊗[R] R') ⊗[P] L) :
    cbEquiv P x = Algebra.TensorProduct.cancelBaseChange R P P L R'
      (Algebra.TensorProduct.comm P _ L x) := rfl

theorem cbEquiv_tmul {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L]
    (P : Subalgebra R L) (a : P ⊗[R] R') (l : L) :
    cbEquiv P (a ⊗ₜ[P] l) =
      Algebra.TensorProduct.map P.val (AlgHom.id R R') a * (l ⊗ₜ[R] (1 : R')) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul p r => rw [cbEquiv_apply]; simp [Algebra.smul_def]
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, map_add, hx, hy, map_add, add_mul]

theorem cbEquiv_algebraMap {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L]
    (P : Subalgebra R L) (a : P ⊗[R] R') :
    cbEquiv P (algebraMap (P ⊗[R] R') ((P ⊗[R] R') ⊗[P] L) a) =
      Algebra.TensorProduct.map P.val (AlgHom.id R R') a := by
  let φ : (P ⊗[R] R') →+* (L ⊗[R] R') :=
    (cbEquiv (R' := R') P).toRingEquiv.toRingHom.comp
      (algebraMap (P ⊗[R] R') ((P ⊗[R] R') ⊗[P] L))
  show φ a = _
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul p r => show cbEquiv P _ = _; rw [cbEquiv_apply]; simp [Algebra.smul_def]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Helpers_lem_tzn1_cb_integral_closure_smooth
