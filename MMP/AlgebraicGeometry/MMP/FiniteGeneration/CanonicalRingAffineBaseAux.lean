module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.FiniteGeneration
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionAlgebraAux
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Positivity.RoundDownAlgebraFiniteType
public import MMP.AlgebraicGeometry.Singularities.GenericSurfacePlaces

/-!
Helpers of card `lem_bqp_mmp_f_fg`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_mmp_f_fg` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_mmp_f_fg

universe u

open CategoryTheory AlgebraicGeometry Opposite
open MMP.Mori MMP.Flips MMP.Fourfold Helpers_lem_voc_sections_non_positive




  Helpers_lem_voc_section_algebra_non_positive

/-- Over an open containing the generic point, the restriction from `K(X)` to `𝒦_X(O)` is
bijective. -/
theorem bijective_restrict {X : Scheme.{u}} [IsIntegral X] (O : X.Opens)
    (h : genericPoint X ∈ O) :
    Function.Bijective (((rationalFunctionsPresheaf X).map (homOfLE le_top : O ⟶ ⊤).op).hom.comp
      ((rationalFunctionsPresheafTopEquiv X).symm.toRingHom.comp
        (rationalFunctionsEquivFunctionField X).symm.toRingHom)) := by
  have hr : Function.Bijective ((rationalFunctionsPresheaf X).map (homOfLE le_top : O ⟶ ⊤).op) := by
    constructor
    · intro a b hab
      funext Z
      have := congrFun hab ⟨Z.1, componentGenericPoint_eq Z.1 ▸ h⟩
      exact this
    · intro b
      refine ⟨fun Z => b ⟨Z.1, componentGenericPoint_eq Z.1 ▸ h⟩, ?_⟩
      funext Z
      rfl
  exact hr.comp ((rationalFunctionsPresheafTopEquiv X).symm.bijective.comp
    (rationalFunctionsEquivFunctionField X).symm.bijective)

/-- The restriction `K(X) → 𝒦_X(O)` precomposed with a bijection `k(Y) → K(X)` is bijective. -/
theorem bijective_restrict_comp {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (O : X.Opens)
    (h : genericPoint X ∈ O) (t : Y.functionField →+* X.functionField)
    (ht : Function.Bijective t) :
    Function.Bijective ((((rationalFunctionsPresheaf X).map (homOfLE le_top : O ⟶ ⊤).op).hom.comp
      ((rationalFunctionsPresheafTopEquiv X).symm.toRingHom.comp
        (rationalFunctionsEquivFunctionField X).symm.toRingHom)).comp t) :=
  (bijective_restrict O h).comp ht

/-- Transport of finite generation along a coefficientwise identification. -/
theorem exists_finset_closure_of_map_eq {S F K1 K2 : Type*} [CommRing F] [CommRing K1]
    [CommRing K2]
    (a1 : S → K1) (a2 : S → K2) (κ1 : F →+* K1) (κ2 : F →+* K2)
    (hκ1 : Function.Bijective κ1) (hκ2 : Function.Bijective κ2)
    (A1 : Set (Polynomial K1)) (A2 : Set (Polynomial K2))
    (h1 : ∀ p : Polynomial F, p.map κ1 ∈ A1 ↔ p.map κ2 ∈ A2)
    (h2 : ∀ r : S, ∃ c : F, κ1 c = a1 r ∧ κ2 c = a2 r)
    (G1 : Finset (Polynomial K1))
    (hA1 : A1 = Subring.closure (Set.range (fun r => Polynomial.C (a1 r)) ∪ ↑G1)) :
    ∃ G2 : Finset (Polynomial K2),
      A2 = Subring.closure (Set.range (fun r => Polynomial.C (a2 r)) ∪ ↑G2) := by
  classical
  let P1 : Polynomial F ≃+* Polynomial K1 :=
    Polynomial.mapEquiv (RingEquiv.ofBijective κ1 hκ1)
  let P2 : Polynomial F ≃+* Polynomial K2 :=
    Polynomial.mapEquiv (RingEquiv.ofBijective κ2 hκ2)
  let g : Polynomial K1 ≃+* Polynomial K2 := P1.symm.trans P2
  have hP1 : ∀ p, P1 p = p.map κ1 := fun p => rfl
  have hP2 : ∀ p, P2 p = p.map κ2 := fun p => rfl
  have hmem : ∀ x : Polynomial K1, g x ∈ A2 ↔ x ∈ A1 := by
    intro x
    obtain ⟨p, rfl⟩ := P1.surjective x
    have : g (P1 p) = P2 p := by simp [g]
    rw [this, hP1, hP2]
    exact (h1 p).symm
  have hconst : ∀ r, g (Polynomial.C (a1 r)) = Polynomial.C (a2 r) := by
    intro r
    obtain ⟨c, hc1, hc2⟩ := h2 r
    have : (Polynomial.C (a1 r) : Polynomial K1) = P1 (Polynomial.C c) := by
      rw [hP1, Polynomial.map_C, hc1]
    rw [this]
    simp [g, hP2, hc2]
  refine ⟨G1.image g.toRingHom, ?_⟩
  have hA2 : A2 = g '' A1 := by
    ext y
    constructor
    · intro hy
      refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      rw [← hmem, g.apply_symm_apply]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).2 hx
  rw [hA2, hA1]
  have hmap := RingHom.map_closure g.toRingHom
    (Set.range (fun r => Polynomial.C (a1 r)) ∪ ↑G1)
  have hr : g.toRingHom '' Set.range (fun r => Polynomial.C (a1 r)) =
      Set.range (fun r => Polynomial.C (a2 r)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hconst)
  have hG : g.toRingHom '' (G1 : Set (Polynomial K1)) = ↑(G1.image g.toRingHom) :=
    (Finset.coe_image).symm
  rw [Set.image_union, hr, hG] at hmap
  rw [← hmap, Subring.coe_map]
  rfl


/-- The degree-`m` piece of the canonical ring is the round-down piece of the section algebra. -/
theorem roundDown_smul_toRDivisor_add {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (K : Divisor X) (Θ : QDivisor X) (m : ℕ) :
    DivisorWithCoeffs.roundDown (m • (Divisor.toRDivisor K + QDivisor.toRDivisor Θ)) =
      m • K + DivisorWithCoeffs.roundDown ((m : ℚ) • Θ) := by
  ext E
  change (DivisorWithCoeffs.roundDown
      (m • (Divisor.toRDivisor K + QDivisor.toRDivisor Θ))).coeff E =
    (m • K + DivisorWithCoeffs.roundDown ((m : ℚ) • Θ)).coeff E
  rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_add,
    DivisorWithCoeffs.coeff_roundDown]
  simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    QDivisor.coeff_toRDivisor, nsmul_eq_mul, smul_eq_mul]
  have : ((m : ℝ) * (((K.coeff E : ℤ) : ℝ) + ((Θ.coeff E : ℚ) : ℝ))) =
      (((m : ℚ) * Θ.coeff E : ℚ) : ℝ) + ((m * K.coeff E : ℤ) : ℝ) := by
    push_cast; ring
  rw [this, Int.floor_add_intCast, Rat.floor_cast]
  ring


/-- Rounding down `m` times a `ℚ`-divisor, computed with rational or real coefficients. -/
theorem roundDown_nsmul_toRDivisor {Y : Scheme.{u}} (M : QDivisor Y) (m : ℕ) :
    DivisorWithCoeffs.roundDown (m • QDivisor.toRDivisor M) =
      DivisorWithCoeffs.roundDown ((m : ℚ) • M) := by
  apply Finsupp.ext
  intro E
  change (DivisorWithCoeffs.roundDown (m • QDivisor.toRDivisor M)).coeff E =
    (DivisorWithCoeffs.roundDown ((m : ℚ) • M)).coeff E
  rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_roundDown]
  have : (m • QDivisor.toRDivisor M).coeff E = (((m : ℚ) • M).coeff E : ℝ) := by
    simp [QDivisor.coeff_toRDivisor, nsmul_eq_mul]
  rw [this]
  exact Rat.floor_cast _


/-- Every `ℚ`-divisor has a positive integral multiple with integral coefficients. -/
theorem exists_pos_smul_mem_range_toQDivisor {Y : Scheme.{u}} (B : QDivisor Y) :
    ∃ m : ℕ, 0 < m ∧ ∃ B' : Divisor Y, Divisor.toQDivisor B' = ((m : ℤ) • B) := by
  refine ⟨∏ E ∈ B.support, (B E).den, Finset.prod_pos fun E _ => (B E).den_pos, ?_⟩
  refine (QDivisor.mem_range_toQDivisor_iff (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B)).mpr
    fun E => ?_
  by_cases hE : E ∈ B.support
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun E => (B E).den) hE
    refine ⟨t * (B E).num, ?_⟩
    change (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B) E = _
    rw [Finsupp.smul_apply, ht, zsmul_eq_mul]
    push_cast
    rw [mul_comm ((B E).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  · refine ⟨0, ?_⟩
    change (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B) E = _
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hE, smul_zero, Int.cast_zero]




end Helpers_lem_bqp_mmp_f_fg
