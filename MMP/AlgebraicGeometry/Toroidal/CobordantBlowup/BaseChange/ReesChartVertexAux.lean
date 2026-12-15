module

public import Mathlib
public import MMP.Attr

/-!
Zero loci of spectra and the map on constants, used for the chart homomorphism of the Rees model
(`MMP/AlgebraicGeometry/Toroidal/CobordantBlowup/BaseChange/ReesChartVertex.lean`).
-/

@[expose] public section

namespace MMP.ReesChartVertex

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial

  TensorProduct



/-- A point of `Spec B` lies in the scheme-theoretic zero locus of a set of global sections iff it
lies in the zero locus of the set in `PrimeSpectrum B`. -/
lemma mem_zeroLocus_spec_iff {B : Type u} [CommRing B] (S : Set B) (x : PrimeSpectrum B) :
    (show Spec (.of B) from x) ∈
        (Spec (.of B)).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso (.of B)).inv '' S) ↔
      x ∈ PrimeSpectrum.zeroLocus S := by
  rw [Scheme.mem_zeroLocus_iff]
  have e : ∀ b : B, (Spec (.of B)).basicOpen ((Scheme.ΓSpecIso (.of B)).inv b) =
      PrimeSpectrum.basicOpen b := fun b => basicOpen_eq_of_affine (R := .of B) b
  simp only [Set.forall_mem_image]
  refine ⟨fun h => ?_, fun h b hb hx => ?_⟩
  · rw [PrimeSpectrum.mem_zeroLocus]
    intro b hb
    by_contra hb'
    refine h hb ?_
    rw [e b]
    exact (PrimeSpectrum.mem_basicOpen _ _).2 hb'
  · rw [PrimeSpectrum.mem_zeroLocus] at h
    rw [e b] at hx
    exact ((PrimeSpectrum.mem_basicOpen _ _).1 hx) (h hb)

lemma mapRingHom_C_aux {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a : R[T;T⁻¹]) = C (f a) :=
  AddMonoidAlgebra.mapRingHom_single f 0 a

end MMP.ReesChartVertex
