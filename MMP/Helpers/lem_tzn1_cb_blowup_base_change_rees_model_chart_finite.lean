module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_blowup_base_change_rees_model_chart_finite`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_blowup_base_change_rees_model_chart_finite` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_blowup_base_change_rees_model_chart_finite

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial TensorProduct




lemma map_T {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (T n : R[T;T⁻¹]) = T n := by
  have : (T n : R[T;T⁻¹]) = C 1 * T n := by simp
  rw [this, ← single_eq_C_mul_T]
  erw [AddMonoidAlgebra.mapRingHom_single]
  simp [← single_eq_C_mul_T]
  rfl

lemma map_C_mul_T {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (n : ℤ)
    (a : R) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a * T n : R[T;T⁻¹]) = C (f a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  erw [AddMonoidAlgebra.mapRingHom_single]

lemma isIntegralElem_of_isIntegral_subalgebra {R S L : Type*} [CommRing R] [CommRing S]
    [CommRing L] [Algebra R L] (π : S →+* L) (B : Subalgebra R L)
    (hB : ∀ b ∈ B, b ∈ π.range) {x : L} (hx : IsIntegral B x) : π.IsIntegralElem x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let ι : B →+* π.range := (algebraMap B L).codRestrict π.range (fun b => hB b b.2)
  have hcomp : π.range.subtype.comp ι = algebraMap B L := rfl
  have hmon : (p.map ι).Monic := hp.map ι
  have hev : Polynomial.eval₂ π.range.subtype x (p.map ι) = 0 := by
    rw [Polynomial.eval₂_map, hcomp]; exact hpx
  obtain ⟨q0, hq0⟩ := Polynomial.map_surjective π.rangeRestrict
    (RingHom.rangeRestrict_surjective π) (p.map ι)
  obtain ⟨q, hqm, -, hqmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := π.rangeRestrict) (p := p.map ι) ⟨q0, hq0⟩ hmon
  refine ⟨q, hqmon, ?_⟩
  have : Polynomial.eval₂ π x q = Polynomial.eval₂ π.range.subtype x (q.map π.rangeRestrict) := by
    rw [Polynomial.eval₂_map]; rfl
  rw [this, hqm]; exact hev


end Helpers_lem_tzn1_cb_blowup_base_change_rees_model_chart_finite
