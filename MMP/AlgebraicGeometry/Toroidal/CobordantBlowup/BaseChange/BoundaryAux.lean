module

public import Mathlib
public import MMP.Attr

/-!
Zero loci and supports of ideal intersections, used for the boundary of a cobordant blow-up
under base change (`MMP/AlgebraicGeometry/Toroidal/CobordantBlowup/BaseChange/Boundary.lean`).
-/

@[expose] public section

namespace MMP.CobordantBlowupBaseChangeBoundary

universe u

open CategoryTheory AlgebraicGeometry




lemma mem_zeroLocus_span_singleton {X : Scheme.{u}} (s : Γ(X, ⊤)) (x : X) :
    x ∈ X.zeroLocus (Ideal.span {s} : Set Γ(X, ⊤)) ↔ x ∉ X.basicOpen s := by
  rw [Scheme.mem_zeroLocus_iff]
  constructor
  · intro h; exact h s (Ideal.subset_span rfl)
  · intro h f hf
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [mul_comm, Scheme.basicOpen_mul]
    exact fun hx => h hx.1

lemma support_inf_eq_sup {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  have h1 := Scheme.IdealSheafData.radical_inf (I := I) (J := J)
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := I),
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := J),
    ← Scheme.IdealSheafData.vanishingIdeal_sup] at h1
  have := congrArg (fun K => (K.support : Set X)) h1
  simp only [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  exact TopologicalSpace.Closeds.ext (by simpa using this)

lemma radical_inf_eq_vanishingIdeal_sup {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊓ J).radical = Scheme.IdealSheafData.vanishingIdeal (I.support ⊔ J.support) := by
  rw [Scheme.IdealSheafData.radical_inf, Scheme.IdealSheafData.vanishingIdeal_sup,
    Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.vanishingIdeal_support]

lemma coe_support_ofIdealTop_span {X : Scheme.{u}} (s : Γ(X, ⊤)) :
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support : Set X) =
      {x | x ∉ X.basicOpen s} := by
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop]
  ext x
  exact mem_zeroLocus_span_singleton s x

end MMP.CobordantBlowupBaseChangeBoundary
