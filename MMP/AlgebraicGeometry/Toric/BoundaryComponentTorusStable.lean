module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Toric.FaceIdealQuotient

/-!
# Irreducible components of the toric boundary are torus-stable

Let `Q` be a toric monoid and `k` a field. The torus `T_Q = Spec k[Qᵍᵖ]` acts on the affine toric
variety `𝔸_Q = Spec k[Q]` by `χ^q(t · b) = χ^q(t) χ^q(b)`, i.e. through the coaction
`k[Q] → k[Qᵍᵖ] ⊗ k[Q]`, `χ^q ↦ χ^q ⊗ χ^q`. Every irreducible component `E` of the toric boundary
`∂𝔸_Q` is stable under this action: its preimages under the action `act : T_Q × 𝔸_Q → 𝔸_Q` and
under the projection `pr : T_Q × 𝔸_Q → 𝔸_Q` coincide.

## Main results

* `preimage_act_eq_preimage_snd_of_maximal_isIrreducible_subset_support`: an irreducible component
  of `∂𝔸_Q` is `T_Q`-stable.

## Implementation notes

* The product `T_Q × 𝔸_Q = Spec k[Qᵍᵖ] ×_k Spec k[Q]` is written as `Spec k[Qᵍᵖ × Q]`, using
  `k[Qᵍᵖ] ⊗_k k[Q] ≅ k[Qᵍᵖ × Q]`, `χ^g ⊗ χ^q ↦ χ^{(g, q)}`. Under this identification the
  coaction `χ^q ↦ χ^q ⊗ χ^q` is the map induced by the monoid map `q ↦ (q, q)`, and the
  projection `pr^* : χ^q ↦ 1 ⊗ χ^q` is the map induced by `q ↦ (0, q)`.
* The irreducible components of the closed subset `∂𝔸_Q` (the support of
  `monoidToricBoundary k Q`) are the maximal irreducible subsets of `𝔸_Q` contained in it.
* Stability of a closed subset is set-theoretic: `act⁻¹(E) = pr⁻¹(E)`.
* [ATW_relative] works over `ℂ`; here `k` is any field. The hypothesis that `Q` is toric cannot be
  dropped entirely: for `Q = ℕ × ℤ/2` (and `char k ≠ 2`) the boundary consists of two points
  which the finite part `μ₂` of `T_Q` interchanges.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry

@[expose] public section

namespace MMP

universe u

/-- The toric boundary of `𝔸_Q` is the zero locus of a single monomial `χ^{q₀}`. -/
private lemma exists_mem_support_iff (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] :
    ∃ q₀ : Q, ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset Q, AddSubmonoid.closure (s : Set Q) = ⊤ := by
    obtain ⟨s, hs⟩ := IsAddFG.out (M := Q)
    have key : ∀ x, x ∈ AddSubsemigroup.closure (s : Set Q) →
        x ∈ AddSubmonoid.closure (s : Set Q) := by
      intro x hx
      induction hx using AddSubsemigroup.closure_induction with
      | mem x hx => exact AddSubmonoid.subset_closure hx
      | add x y _ _ hx hy => exact add_mem hx hy
    exact ⟨s, eq_top_iff.2 fun x _ => key x (by rw [hs]; trivial)⟩
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rw [Subtype.range_coe]; exact hs
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (Subtype.val : s → Q) hg
  refine ⟨∑ i : s, (i : Q), fun y => ?_⟩
  set T := Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))))).base with hT
  have hsupp : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      closure Tᶜ := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hopen : IsClosed Tᶜ := by
    rw [hrange]
    exact (PrimeSpectrum.basicOpen _).isOpen.isClosed_compl
  rw [hsupp, hopen.closure_eq, Set.mem_compl_iff, hrange]
  exact not_not

/-- An irreducible component of the toric boundary is the zero locus of the face ideal of a face
of `Q`. -/
private lemma exists_addSaturated_eq_setOf_span_le (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (E : Set (Spec (.of (AddMonoidAlgebra k Q))))
    (hE : Maximal (fun S => IsIrreducible S ∧ S ⊆ ((monoidToricBoundary k Q).support :
      Set (Spec (.of (AddMonoidAlgebra k Q))))) E) :
    ∃ F : AddSubmonoid Q, F.AddSaturated ∧
      E = {w : Spec (.of (AddMonoidAlgebra k Q)) |
        Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) ≤ w.asIdeal} := by
  classical
  obtain ⟨q₀, hq₀⟩ := exists_mem_support_iff k Q
  obtain ⟨hirr, hsub⟩ := hE.1
  have hsuppcl : IsClosed ((monoidToricBoundary k Q).support :
      Set (Spec (.of (AddMonoidAlgebra k Q)))) := (monoidToricBoundary k Q).support.isClosed
  have hcl : IsClosed E := by
    have h1 : closure E ⊆ E :=
      hE.2 (y := closure E) ⟨hirr.closure, closure_minimal hsub hsuppcl⟩ subset_closure
    exact closure_subset_iff_isClosed.1 h1
  obtain ⟨z, hz⟩ := QuasiSober.sober hirr hcl
  have hzE : z ∈ E := by rw [← hz.def]; exact subset_closure rfl
  have hzq : AddMonoidAlgebra.of' k Q q₀ ∈ z.asIdeal := (hq₀ z).1 (hsub hzE)
  have hP : z.asIdeal.IsPrime := z.isPrime
  have hmul : ∀ p q : Q, AddMonoidAlgebra.of' k Q (p + q) =
      AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
    intro p q
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  have hzero : AddMonoidAlgebra.of' k Q 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  let F : AddSubmonoid Q :=
    { carrier := {q | AddMonoidAlgebra.of' k Q q ∉ z.asIdeal}
      zero_mem' := by
        show AddMonoidAlgebra.of' k Q 0 ∉ z.asIdeal
        rw [hzero]; exact hP.ne_top ∘ (Ideal.eq_top_iff_one _).2
      add_mem' := by
        intro p q hp hq h
        rw [Set.mem_setOf_eq, hmul] at *
        rcases hP.mem_or_mem h with h | h
        exacts [hp h, hq h] }
  have hFsat : F.AddSaturated := by
    intro x y hxy
    have h : AddMonoidAlgebra.of' k Q (x + y) ∉ z.asIdeal := hxy
    rw [hmul] at h
    exact ⟨fun hx => h (z.asIdeal.mul_mem_right _ hx), fun hy => h (z.asIdeal.mul_mem_left _ hy)⟩
  refine ⟨F, hFsat, ?_⟩
  set I : Ideal (AddMonoidAlgebra k Q) :=
    Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) with hI
  have hIprime : I.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime I).1
      (isDomain_isIntegrallyClosed_quotient_span_compl_of_addSaturated k Q F hFsat).2.1
  have hIz : I ≤ z.asIdeal := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    have h1 : ¬ (q ∈ (F : Set Q)) := hq
    exact not_not.1 h1
  let w₀ : PrimeSpectrum (AddMonoidAlgebra k Q) := ⟨I, hIprime⟩
  have hS : {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} =
      (closure {w₀} : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
    ext w
    exact ((PrimeSpectrum.le_iff_specializes w₀ w).trans specializes_iff_mem_closure :)
  have hSirr : IsIrreducible {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} := by
    rw [hS]; exact isIrreducible_singleton.closure
  have hSclosed : IsClosed {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} := by
    rw [hS]; exact isClosed_closure
  have hSsub : {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} ⊆
      ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
    intro w hw
    rw [hq₀ w]
    refine hw (Ideal.subset_span ⟨q₀, ?_, rfl⟩)
    intro h
    exact h hzq
  have hES : E ⊆ {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} := by
    rw [← hz.def]
    exact closure_minimal (Set.singleton_subset_iff.2 hIz) hSclosed
  exact (hE.2 (y := {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal})
    ⟨hSirr, hSsub⟩ hES).antisymm hES |>.symm

/-- Let `Q` be a toric monoid and `E` an irreducible component of the toric boundary `∂𝔸_Q` of
`𝔸_Q = Spec k[Q]`. Then `E` is stable under the torus `T_Q = Spec k[Qᵍᵖ]`: its preimages in
`T_Q × 𝔸_Q = Spec k[Qᵍᵖ × Q]` under the action (induced by `q ↦ (q, q)`) and under the
projection (induced by `q ↦ (0, q)`) agree. -/
@[mmp "lem_tzn1_qt_boundary_component_stable"]
public theorem preimage_act_eq_preimage_snd_of_maximal_isIrreducible_subset_support
    (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q]
    (E : Set (Spec (.of (AddMonoidAlgebra k Q))))
    (hE : Maximal (fun S => IsIrreducible S ∧ S ⊆ ((monoidToricBoundary k Q).support :
      Set (Spec (.of (AddMonoidAlgebra k Q))))) E) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        ((Algebra.GrothendieckAddGroup.of (M := Q)).prod (AddMonoidHom.id Q))))).base ⁻¹' E =
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (AddMonoidHom.inr (Algebra.GrothendieckAddGroup Q) Q)))).base ⁻¹' E := by
  obtain ⟨F, -, rfl⟩ := exists_addSaturated_eq_setOf_span_le k Q E hE
  ext y
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  have hbase : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S) (y : Spec S),
      ((Spec.map f).base y).asIdeal = y.asIdeal.comap f.hom := fun _ _ => rfl
  rw [hbase, hbase, Ideal.span_le, Ideal.span_le]
  have key : ∀ q : Q, AddMonoidAlgebra.of' k Q q ∈ Ideal.comap
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        ((Algebra.GrothendieckAddGroup.of (M := Q)).prod (AddMonoidHom.id Q)))).hom y.asIdeal ↔
      AddMonoidAlgebra.of' k Q q ∈ Ideal.comap
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (AddMonoidHom.inr (Algebra.GrothendieckAddGroup Q) Q))).hom y.asIdeal := by
    intro q
    simp only [Ideal.mem_comap, CommRingCat.hom_ofHom, AddMonoidAlgebra.of'_apply,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    have hmul : AddMonoidAlgebra.single
        (((Algebra.GrothendieckAddGroup.of (M := Q)).prod (AddMonoidHom.id Q)) q) (1 : k) =
        AddMonoidAlgebra.single (Algebra.GrothendieckAddGroup.of (M := Q) q, (0 : Q)) (1 : k) *
          AddMonoidAlgebra.single (AddMonoidHom.inr (Algebra.GrothendieckAddGroup Q) Q q) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      ext <;> simp
    have hu : IsUnit (AddMonoidAlgebra.single
        (Algebra.GrothendieckAddGroup.of (M := Q) q, (0 : Q)) (1 : k) :
        AddMonoidAlgebra k (Algebra.GrothendieckAddGroup Q × Q)) := by
      refine IsUnit.of_mul_eq_one
        (AddMonoidAlgebra.single (-(Algebra.GrothendieckAddGroup.of (M := Q) q), (0 : Q)) 1) ?_
      rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
      congr 1
      ext <;> simp
    rw [hmul]
    exact Ideal.unit_mul_mem_iff_mem _ hu
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  obtain ⟨q, -, rfl⟩ := hx
  exact key q

end MMP

end
