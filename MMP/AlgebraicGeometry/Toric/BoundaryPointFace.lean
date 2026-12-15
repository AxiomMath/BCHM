module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toric.FaceIdealQuotient
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen

/-!
# The face of a boundary point of an affine toric variety

Let `Q` be a toric monoid, `𝔸_Q = Spec k[Q]` and `a ∈ ∂𝔸_Q` a point of the toric boundary. The
monomials `χ^q` that do not vanish at `a`, i.e. whose image in the residue field `κ(a)` is
nonzero, are indexed by a face of `Q`: a submonoid `F` such that `p + q ∈ F` forces `p, q ∈ F`.
This face is proper, since `a` does not lie on the torus `T_Q`, where every monomial is a unit.

## Main results

* `exists_addSaturated_ne_top_of_mem_support_monoidToricBoundary`: for `a ∈ ∂𝔸_Q`, the set
  of `q ∈ Q` with `χ^q(a) ≠ 0` in `κ(a)` is the carrier of a face `F ≠ Q` of `Q`.

## Implementation notes

A face is an `AddSubmonoid Q` satisfying `AddSubmonoid.AddSaturated`, as in
`isDomain_isIntegrallyClosed_quotient_span_compl_of_addSaturated`. The value `χ^q(a)` is the image
of the global section `χ^q` of `Spec k[Q]` (transported along `Scheme.ΓSpecIso`) under
`Scheme.evaluation` at `a`. In [ATW_relative] the ground field is `ℂ` and `Q` is toric; the
statement holds over any commutative ring `k` and for any finitely generated commutative monoid
`Q`, which is what makes the torus an open subscheme (so that the boundary is exactly its
complement).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry

public section

namespace MMP

universe u

/-- **Boundary points determine proper faces.** Let `Q` be a finitely generated commutative
monoid (e.g. a toric monoid) and `a` a point of the toric boundary `∂𝔸_Q` of `𝔸_Q = Spec k[Q]`.
The set of `q ∈ Q` such that the monomial `χ^q` is nonzero in the residue field `κ(a)` is the
carrier of a face `F` of `Q` (a saturated submonoid) with `F ≠ Q`. -/
@[mmp "lem_tzn1_cb_boundary_faces"]
public theorem exists_addSaturated_ne_top_of_mem_support_monoidToricBoundary (k Q : Type u)
    [CommRing k] [AddCommMonoid Q] [AddMonoid.FG Q] (a : Spec (.of (AddMonoidAlgebra k Q)))
    (ha : a ∈ (monoidToricBoundary k Q).support) :
    ∃ F : AddSubmonoid Q,
      (F : Set Q) = {q | (Spec (.of (AddMonoidAlgebra k Q))).evaluation ⊤ a trivial
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)) ≠ 0} ∧
      F.AddSaturated ∧ F ≠ ⊤ := by
  classical
  have key : ∀ q : Q, (Spec (.of (AddMonoidAlgebra k Q))).evaluation ⊤ a trivial
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)) ≠ 0 ↔
      AddMonoidAlgebra.of' k Q q ∉ a.asIdeal := by
    intro q
    refine (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ (U := ⊤) a trivial _).trans ?_
    rw [basicOpen_eq_of_affine]
    exact Iff.rfl
  have hP : a.asIdeal.IsPrime := a.isPrime
  have hmul : ∀ p q : Q, AddMonoidAlgebra.of' k Q (p + q) =
      AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
    intro p q
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  have hzero : AddMonoidAlgebra.of' k Q 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  let F : AddSubmonoid Q :=
    { carrier := {q | AddMonoidAlgebra.of' k Q q ∉ a.asIdeal}
      zero_mem' := by
        show AddMonoidAlgebra.of' k Q 0 ∉ a.asIdeal
        rw [hzero]; exact hP.ne_top ∘ (Ideal.eq_top_iff_one _).2
      add_mem' := by
        intro p q hp hq h
        rw [Set.mem_setOf_eq, hmul] at *
        rcases hP.mem_or_mem h with h | h
        exacts [hp h, hq h] }
  refine ⟨F, ?_, ?_, ?_⟩
  · ext q
    simp only [SetLike.mem_coe, Set.mem_setOf_eq, key]
    rfl
  · intro x y hxy
    have h : AddMonoidAlgebra.of' k Q (x + y) ∉ a.asIdeal := hxy
    rw [hmul] at h
    exact ⟨fun hx => h (a.asIdeal.mul_mem_right _ hx), fun hy => h (a.asIdeal.mul_mem_left _ hy)⟩
  · intro hF
    obtain ⟨S, hS, hfin⟩ := AddMonoid.fg_iff.1 ‹AddMonoid.FG Q›
    haveI : Fintype S := hfin.fintype
    have hg : AddSubmonoid.closure (Set.range (fun i : S => (i : Q))) = ⊤ := by
      rw [Subtype.range_coe]; exact hS
    obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
      (fun i : S => (i : Q)) hg
    have hsupp : a ∈ ((monoidToricBoundary k Q).support : Set _) := ha
    unfold monoidToricBoundary at hsupp
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hsupp
    rw [TopologicalSpace.Closeds.coe_mk] at hsupp
    rw [hrange] at hsupp
    have hcl : IsClosed ((PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k Q (∑ i : S, (i : Q))) :
        Set (PrimeSpectrum (AddMonoidAlgebra k Q)))ᶜ) :=
      (PrimeSpectrum.basicOpen _).isOpen.isClosed_compl
    have hsupp2 := closure_minimal subset_rfl hcl hsupp
    apply hsupp2
    have : (∑ i : S, (i : Q)) ∈ F := by rw [hF]; trivial
    exact this

end MMP

end
