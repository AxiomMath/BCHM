module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
Helpers of card `lem_iit_monomial_bound`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_iit_monomial_bound` is a card.
-/

@[expose] public section

namespace Helpers_lem_iit_monomial_bound

universe u v

open CategoryTheory AlgebraicGeometry
open Opposite
variable {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]






/-- Over the field of fractions of a family `F`, an algebraically independent family of the
expected length of ratios `F i / F i₀`. -/
theorem exists_algebraicIndependent_div_of_le_trdeg {k K ι : Type u} [Field k] [Field K]
    [Algebra k K] (F : ι → K) (N : ι → Prop) (hN : ∀ i, N i ↔ F i ≠ 0) (i₀ : ι) (h₀ : N i₀)
    (l : ℕ) (hl : (l : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k
        {x : K | ∃ i j, N j ∧ x = F i / F j})) :
    ∃ g : Fin l → K, (∀ i, ∃ j, g i = F j / F i₀) ∧ AlgebraicIndependent k g := by
  have h0 : F i₀ ≠ 0 := (hN i₀).1 h₀
  set S' : Set K := {x | ∃ j, x = F j / F i₀} with hS'
  have hadj : IntermediateField.adjoin k {x : K | ∃ i j, N j ∧ x = F i / F j} =
      IntermediateField.adjoin k S' := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨i, j, hj, rfl⟩
      have hj' := (hN j).1 hj
      rw [← div_div_div_cancel_right₀ h0 (F i) (F j)]
      exact div_mem (IntermediateField.subset_adjoin k S' ⟨i, rfl⟩)
        (IntermediateField.subset_adjoin k S' ⟨j, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin k _ ⟨j, i₀, h₀, rfl⟩
  rw [hadj] at hl
  set L := IntermediateField.adjoin k S' with hL
  set s : Set L := ((↑) : L → K) ⁻¹' S' with hs
  have hmem : ∀ x : L, x ∈ IntermediateField.adjoin k s := by
    intro x
    have hx : (x : K) ∈ (IntermediateField.adjoin k s).map L.val := by
      rw [IntermediateField.adjoin_map]
      have : (L.val : L →ₐ[k] K) '' s = S' := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hy
          exact ⟨⟨y, IntermediateField.subset_adjoin k S' hy⟩, hy, rfl⟩
      rw [this]
      exact x.2
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k s) L := by
    refine ⟨fun x => ?_⟩
    exact isAlgebraic_algebraMap (A := L) (⟨x, hmem x⟩ : IntermediateField.adjoin k s)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k s) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := k) (A := L) s
  have hcard : Cardinal.mk t = Algebra.trdeg k L := htb.cardinalMk_eq_trdeg
  have hle : (l : Cardinal) ≤ Cardinal.mk t := hcard ▸ hl
  have : Nonempty (Fin l ↪ t) := by
    rw [← Cardinal.lift_mk_le']
    simpa using hle
  obtain ⟨e⟩ := this
  refine ⟨fun i => ((e i : t) : L), fun i => ?_, ?_⟩
  · exact (hts (e i).2)
  · have h1 : AlgebraicIndependent k (fun i => ((e i : t) : L)) := htb.1.comp e e.injective
    exact h1.map' (f := L.val) L.val.injective

/-- The monomials of total degree `n` in an algebraically independent family, multiplied by a
nonzero constant `u₀ⁿ`, are linearly independent. -/
theorem linearIndependent_mul_prod_pow_of_algebraicIndependent {k K : Type u} [Field k]
    [Field K] [Algebra k K] {l : ℕ} (x : Fin l → K) (hx : AlgebraicIndependent k x) (u0 : K)
    (hu0 : u0 ≠ 0) (n : ℕ) :
    LinearIndependent k (fun a : (Finset.univ : Finset (Fin (l + 1))).finsuppAntidiag n =>
      u0 ^ n * ∏ j : Fin l, x j ^ (a.1 j.succ)) := by
  let b : (Finset.univ : Finset (Fin (l + 1))).finsuppAntidiag n → (Fin l →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm (fun j => a.1 j.succ)
  have hb : Function.Injective b := by
    rintro ⟨a1, h1⟩ ⟨a2, h2⟩ h
    simp only [Finset.mem_finsuppAntidiag] at h1 h2
    have h' : ∀ j : Fin l, a1 j.succ = a2 j.succ := fun j => by
      have := congrArg (fun f => f j) h
      simpa [b] using this
    have h0 : a1 0 = a2 0 := by
      have e1 := h1.1
      have e2 := h2.1
      rw [Fin.sum_univ_succ] at e1 e2
      simp only [h'] at e1
      omega
    apply Subtype.ext
    ext i
    refine Fin.cases h0 (fun j => h' j) i
  have hli : LinearIndependent k
      (fun s : Fin l →₀ ℕ => MvPolynomial.aeval x (MvPolynomial.monomial s (1 : k))) := by
    have := (MvPolynomial.basisMonomials (Fin l) k).linearIndependent
    have h2 := this.map' (MvPolynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hx))
    convert h2 using 1
    funext s
    simp [MvPolynomial.coe_basisMonomials]
  have h3 := hli.comp b hb
  have h4 := h3.map' (LinearMap.mulLeft k (u0 ^ n)) (by
    rw [LinearMap.ker_eq_bot]
    intro y z h
    exact mul_left_cancel₀ (pow_ne_zero n hu0) h)
  convert h4 using 1
  funext a
  simp [b, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]







end Helpers_lem_iit_monomial_bound
