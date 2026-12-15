module
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.TotallySplit
public import MMP.Attr

/-!
# Adjoining roots of units

For a commutative ring `R`, a natural number `N` invertible in `R` and finitely many units
`ε_i ∈ Rˣ`, `i ∈ ι`, the `R`-algebra `R[η_i : i ∈ ι] / (η_i ^ N - ε_i : i ∈ ι)`, obtained by
adjoining an `N`-th root of each `ε_i`, is finite, étale and faithfully flat over `R`.

## Main results

* `finite_etale_faithfullyFlat_mvPolynomial_quotient_X_pow_sub_C`: the quotient of
  `MvPolynomial ι R` by the ideal spanned by the `X i ^ N - C ε_i` is finite, étale and faithfully
  flat over `R`.

## Implementation notes

Abramovich and Karu work with a `ℂ`-algebra `R`, a positive integer `N` and units
`ε_1, …, ε_r`. The proof only uses that `N` is a unit of `R` (so that the derivative `N η^{N-1}`
of `η^N - ε` is a unit modulo `η^N - ε`), and that the index set is finite, so
`finite_etale_faithfullyFlat_mvPolynomial_quotient_X_pow_sub_C` assumes exactly this. When `R` is
nontrivial, `IsUnit (N : R)` forces `N ≥ 1`; when `R` is the zero ring, the quotient is finite,
étale and faithfully flat for every `N`.

The roots are adjoined one at a time: the quotient for `Option ι` is `AdjoinRoot` of
`X ^ N - ε` over the quotient for `ι`, and finite, étale and faithfully flat algebras are stable
under composition.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

namespace MMP

open MvPolynomial

/-- Adjoining an `N`-th root of a unit to a ring in which `N` is invertible is étale. -/
private theorem adjoinRoot_etale {S : Type*} [CommRing S] {N : ℕ} (hN : IsUnit (N : S))
    (hN0 : N ≠ 0) (u : Sˣ) :
    Algebra.Etale S (AdjoinRoot (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S)) := by
  have hmon : (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S).Monic :=
    Polynomial.monic_X_pow_sub_C _ hN0
  let P : StandardEtalePair S :=
    ⟨Polynomial.X ^ N - Polynomial.C (u : S), hmon, Polynomial.X,
      ⟨Polynomial.C (↑hN.unit⁻¹ : S) * Polynomial.X, 0, N, by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      have h1 : (Polynomial.C ((k.succ : ℕ) : S) : Polynomial S) *
          Polynomial.C (↑hN.unit⁻¹ : S) = 1 := by
        rw [← Polynomial.C_mul, hN.mul_val_inv, Polynomial.C_1]
      have h2 : Polynomial.derivative
          (Polynomial.X ^ k.succ - Polynomial.C (u : S) : Polynomial S) =
          Polynomial.C ((k.succ : ℕ) : S) * Polynomial.X ^ k := by
        simp [Polynomial.derivative_X_pow]
      rw [h2, mul_zero, add_zero, mul_assoc, ← mul_assoc _ (Polynomial.C _),
        mul_comm (Polynomial.X ^ k) (Polynomial.C _), mul_assoc, ← mul_assoc, h1, one_mul,
        ← pow_succ]⟩⟩
  have h1 : Algebra.Etale S (Localization.Away (AdjoinRoot.mk P.f P.g)) :=
    Algebra.Etale.of_equiv P.equivAwayAdjoinRoot
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    have : (AdjoinRoot.mk P.f P.g) ^ N = algebraMap S _ (u : S) := by
      have h0 : AdjoinRoot.mk P.f (Polynomial.X ^ N - Polynomial.C (u : S)) = 0 :=
        AdjoinRoot.mk_self
      have : AdjoinRoot.mk P.f (Polynomial.X ^ N) = AdjoinRoot.mk P.f (Polynomial.C (u : S)) := by
        rw [← sub_eq_zero, ← map_sub]; exact h0
      simpa [P] using this
    exact (isUnit_pow_iff hN0).1 (this ▸ (u.isUnit.map _))
  have e := (IsLocalization.atUnits (AdjoinRoot P.f) (Submonoid.powers (AdjoinRoot.mk P.f P.g))
    (by rw [Submonoid.powers_le]; exact hu) :
    _ ≃ₐ[AdjoinRoot P.f] Localization.Away (AdjoinRoot.mk P.f P.g))
  exact Algebra.Etale.of_equiv (e.restrictScalars S).symm

/-- Adjoining an `N`-th root of a unit to a ring in which `N` is invertible is finite, étale and
faithfully flat. -/
private theorem adjoinRoot_finite_etale_faithfullyFlat {S : Type*} [CommRing S] {N : ℕ}
    (hN : IsUnit (N : S)) (hN0 : N ≠ 0) (u : Sˣ) :
    Module.Finite S (AdjoinRoot (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S)) ∧
      Algebra.Etale S (AdjoinRoot (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S)) ∧
      Module.FaithfullyFlat S
        (AdjoinRoot (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S)) := by
  have hmon : (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S).Monic :=
    Polynomial.monic_X_pow_sub_C _ hN0
  let pb := AdjoinRoot.powerBasis' hmon
  haveI : Module.Finite S (AdjoinRoot (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S)) :=
    Module.Finite.of_basis pb.basis
  haveI : Module.Free S (AdjoinRoot (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S)) :=
    Module.Free.of_basis pb.basis
  refine ⟨inferInstance, adjoinRoot_etale hN hN0 u, ?_⟩
  by_cases hS : Nontrivial S
  · haveI : NeZero pb.dim := ⟨by
      have : pb.dim = N := by
        simp [pb, AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow_sub_C]
      rw [this]; exact hN0⟩
    haveI : Nontrivial (AdjoinRoot (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S)) := by
      haveI : Nonempty (Fin pb.dim) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
      exact pb.basis.repr.symm.injective.nontrivial
    exact Module.FaithfullyFlat.instOfNontrivialOfFree _ _
  · rw [not_nontrivial_iff_subsingleton] at hS
    haveI : Module.Flat S
      (AdjoinRoot (Polynomial.X ^ N - Polynomial.C (u : S) : Polynomial S)) := inferInstance
    refine ⟨fun m hm => ?_⟩
    exact absurd (Subsingleton.elim m ⊤) hm.ne_top

section aux

variable {R : Type*} [CommRing R] {ι : Type*} {N : ℕ}

/-- The algebra `R[η_i] / (η_i ^ N - ε_i)`. -/
private abbrev RootAlg (R : Type*) [CommRing R] {ι : Type*} (N : ℕ) (ε : ι → Rˣ) : Type _ :=
  MvPolynomial ι R ⧸ Ideal.span (Set.range fun i ↦ (X i ^ N - C (ε i : R)))

private noncomputable abbrev rootGen (ε : ι → Rˣ) (i : ι) : RootAlg R N ε :=
  Ideal.Quotient.mk _ (X i)

private theorem rootGen_pow (ε : ι → Rˣ) (i : ι) :
    rootGen (N := N) ε i ^ N = algebraMap R (RootAlg R N ε) (ε i) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦
      (X i ^ N - C (ε i : R)))) (X i ^ N - C (ε i : R)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  rw [map_sub, sub_eq_zero] at h
  have h' : algebraMap R (RootAlg R N ε) (ε i) =
      Ideal.Quotient.mk _ (C (ε i : R)) := rfl
  rw [h', rootGen, ← h, map_pow]

private noncomputable def rootLift (ε : ι → Rˣ) {B : Type*} [CommRing B] [Algebra R B] (x : ι → B)
    (hx : ∀ i, x i ^ N = algebraMap R B (ε i)) : RootAlg R N ε →ₐ[R] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x) (by
    have : Ideal.span (Set.range fun i ↦ (X i ^ N - C (ε i : R))) ≤
        RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι R →ₐ[R] B) :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [hx])
    exact fun a ha => RingHom.mem_ker.1 (this ha))

private theorem rootLift_gen (ε : ι → Rˣ) {B : Type*} [CommRing B] [Algebra R B] (x : ι → B)
    (hx : ∀ i, x i ^ N = algebraMap R B (ε i)) (i : ι) :
    rootLift ε x hx (rootGen ε i) = x i :=
  MvPolynomial.aeval_X x i

private theorem rootAlg_hom_ext (ε : ι → Rˣ) {B : Type*} [CommRing B] [Algebra R B]
    {f g : RootAlg R N ε →ₐ[R] B} (h : ∀ i, f (rootGen ε i) = g (rootGen ε i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  exact MvPolynomial.algHom_ext h

private theorem finite_etale_faithfullyFlat_of_algEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B)
    (h : Module.Finite R A ∧ Algebra.Etale R A ∧ Module.FaithfullyFlat R A) :
    Module.Finite R B ∧ Algebra.Etale R B ∧ Module.FaithfullyFlat R B := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e,
    Module.FaithfullyFlat.of_linearEquiv R A e.symm.toLinearEquiv⟩

private noncomputable def rootRenameEquiv {α β : Type*} (e : α ≃ β) (ε : β → Rˣ) :
    RootAlg R N (ε ∘ e) ≃ₐ[R] RootAlg R N ε :=
  AlgEquiv.ofAlgHom
    (rootLift (ε ∘ e) (fun i => rootGen ε (e i)) (fun i => rootGen_pow ε (e i)))
    (rootLift ε (fun j => rootGen (ε ∘ e) (e.symm j)) (fun j => by
      have := rootGen_pow (N := N) (ε ∘ e) (e.symm j)
      simpa using this))
    (by
      apply rootAlg_hom_ext
      intro j
      simp [rootLift_gen])
    (by
      apply rootAlg_hom_ext
      intro i
      simp [rootLift_gen])

private noncomputable def rootEmptyEquiv (ε : PEmpty → Rˣ) : RootAlg R N ε ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    (rootLift ε PEmpty.elim (fun i => PEmpty.elim i))
    (Algebra.ofId R _)
    (Subsingleton.elim _ _)
    (by apply rootAlg_hom_ext; intro i; exact PEmpty.elim i)

private noncomputable abbrev optUnit {α : Type*} (ε : Option α → Rˣ) :
    (RootAlg R N (ε ∘ some))ˣ :=
  Units.map (algebraMap R (RootAlg R N (ε ∘ some))).toMonoidHom (ε none)

private noncomputable abbrev optPoly {α : Type*} (ε : Option α → Rˣ) :
    Polynomial (RootAlg R N (ε ∘ some)) :=
  Polynomial.X ^ N - Polynomial.C (optUnit (N := N) ε : RootAlg R N (ε ∘ some))

private noncomputable def optFwd {α : Type*} (ε : Option α → Rˣ) :
    RootAlg R N ε →ₐ[R] AdjoinRoot (optPoly (N := N) ε) :=
  rootLift ε (fun o => o.elim (AdjoinRoot.root _)
      (fun i => algebraMap (RootAlg R N (ε ∘ some)) _ (rootGen (ε ∘ some) i)))
    (by
      intro o
      cases o with
      | none =>
        simp only [Option.elim]
        have h0 := AdjoinRoot.mk_self (f := optPoly (N := N) ε)
        rw [optPoly, RingHom.map_sub, sub_eq_zero, RingHom.map_pow, AdjoinRoot.mk_X,
          AdjoinRoot.mk_C] at h0
        rw [h0, IsScalarTower.algebraMap_apply R (RootAlg R N (ε ∘ some))
          (AdjoinRoot (optPoly (N := N) ε)), AdjoinRoot.algebraMap_eq]
        rfl
      | some i =>
        simp only [Option.elim]
        rw [← map_pow, rootGen_pow, ← IsScalarTower.algebraMap_apply]
        rfl)

private noncomputable def optIncl {α : Type*} (ε : Option α → Rˣ) :
    RootAlg R N (ε ∘ some) →ₐ[R] RootAlg R N ε :=
  rootLift (ε ∘ some) (fun i => rootGen ε (some i)) (fun i => rootGen_pow ε (some i))

private noncomputable def optBwd {α : Type*} (ε : Option α → Rˣ) :
    AdjoinRoot (optPoly (N := N) ε) →ₐ[R] RootAlg R N ε :=
  { toRingHom := AdjoinRoot.lift (optIncl (N := N) ε).toRingHom (rootGen ε none) (by
      rw [optPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      show _ = optIncl (N := N) ε (algebraMap R _ (ε none))
      rw [AlgHom.commutes]
      exact rootGen_pow ε none)
    commutes' := fun r => by
      show AdjoinRoot.lift _ _ _ (algebraMap R _ r) = _
      rw [IsScalarTower.algebraMap_apply R (RootAlg R N (ε ∘ some))
          (AdjoinRoot (optPoly (N := N) ε)), AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      exact (optIncl (N := N) ε).commutes r }

private noncomputable def rootOptionEquiv {α : Type*} (ε : Option α → Rˣ) :
    RootAlg R N ε ≃ₐ[R] AdjoinRoot (optPoly (N := N) ε) :=
  AlgEquiv.ofAlgHom (optFwd ε) (optBwd ε)
    (by
      have key : ((optFwd (N := N) ε).comp (optBwd ε)).comp
          (IsScalarTower.toAlgHom R (RootAlg R N (ε ∘ some)) (AdjoinRoot (optPoly (N := N) ε))) =
          IsScalarTower.toAlgHom R (RootAlg R N (ε ∘ some)) (AdjoinRoot (optPoly (N := N) ε)) := by
        apply rootAlg_hom_ext
        intro i
        simp [optFwd, optBwd, optIncl, rootLift_gen, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      have : ((optFwd (N := N) ε).comp (optBwd ε)).toRingHom =
          (AlgHom.id R (AdjoinRoot (optPoly (N := N) ε))).toRingHom := by
        apply AdjoinRoot.ringHom_ext
        · exact RingHom.ext fun a => AlgHom.congr_fun key a
        · simp [optFwd, optBwd, rootLift_gen, AdjoinRoot.lift_root]
      exact AlgHom.ext fun x => RingHom.congr_fun this x)
    (by
      apply rootAlg_hom_ext
      intro o
      cases o with
      | none => simp [optFwd, optBwd, rootLift_gen, AdjoinRoot.lift_root]
      | some i =>
        simp [optFwd, optBwd, optIncl, rootLift_gen, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of])

private theorem rootAlg_finite_etale_faithfullyFlat {R : Type*} [CommRing R] {N : ℕ}
    (hN : IsUnit (N : R)) (hN0 : N ≠ 0) (ι : Type*) [Finite ι] :
    ∀ ε : ι → Rˣ, Module.Finite R (RootAlg R N ε) ∧ Algebra.Etale R (RootAlg R N ε) ∧
      Module.FaithfullyFlat R (RootAlg R N ε) := by
  refine Finite.induction_empty_option
    (P := fun ι => ∀ ε : ι → Rˣ, Module.Finite R (RootAlg R N ε) ∧
      Algebra.Etale R (RootAlg R N ε) ∧ Module.FaithfullyFlat R (RootAlg R N ε)) ?_ ?_ ?_ ι
  · intro α β e h ε
    exact finite_etale_faithfullyFlat_of_algEquiv (rootRenameEquiv e ε) (h (ε ∘ e))
  · intro ε
    exact finite_etale_faithfullyFlat_of_algEquiv (rootEmptyEquiv ε).symm
      ⟨inferInstance, inferInstance, inferInstance⟩
  · intro α _ ih ε
    obtain ⟨h1, h2, h3⟩ := ih (ε ∘ some)
    obtain ⟨g1, g2, g3⟩ := adjoinRoot_finite_etale_faithfullyFlat
      (S := RootAlg R N (ε ∘ some))
      (by simpa using hN.map (algebraMap R (RootAlg R N (ε ∘ some)))) hN0 (optUnit ε)
    refine finite_etale_faithfullyFlat_of_algEquiv (rootOptionEquiv ε).symm ⟨?_, ?_, ?_⟩
    · exact Module.Finite.trans (RootAlg R N (ε ∘ some)) _
    · exact Algebra.Etale.comp R (RootAlg R N (ε ∘ some)) _
    · exact Module.FaithfullyFlat.trans R (RootAlg R N (ε ∘ some)) _

private theorem finite_etale_faithfullyFlat_of_subsingleton {R : Type*} [CommRing R]
    [Subsingleton R] (A : Type*) [CommRing A] [Algebra R A] :
    Module.Finite R A ∧ Algebra.Etale R A ∧ Module.FaithfullyFlat R A := by
  haveI : Subsingleton A := Module.subsingleton R A
  refine ⟨inferInstance, ?_, ?_⟩
  · exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId R A)
      ⟨fun a b _ => Subsingleton.elim a b, fun a => ⟨0, Subsingleton.elim _ _⟩⟩)
  · exact ⟨fun m hm => absurd (Subsingleton.elim m ⊤) hm.ne_top⟩

end aux

/-- **Adjoining roots of units.** For a natural number `N` invertible in `R` and finitely many
units `ε_i ∈ Rˣ`, the `R`-algebra `R[η_i] / (η_i ^ N - ε_i)` is finite, étale and faithfully
flat over `R`. -/
@[mmp "lem_tzn1_base_change_chart_roots"]
public theorem finite_etale_faithfullyFlat_mvPolynomial_quotient_X_pow_sub_C
    {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {N : ℕ} (hN : IsUnit (N : R))
    (ε : ι → Rˣ) :
    Module.Finite R
        (MvPolynomial ι R ⧸ Ideal.span (Set.range fun i ↦ X i ^ N - C (ε i : R))) ∧
      Algebra.Etale R
        (MvPolynomial ι R ⧸ Ideal.span (Set.range fun i ↦ X i ^ N - C (ε i : R))) ∧
      Module.FaithfullyFlat R
        (MvPolynomial ι R ⧸ Ideal.span (Set.range fun i ↦ X i ^ N - C (ε i : R))) := by
  by_cases hN0 : N = 0
  · subst hN0
    haveI : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hN)
    exact finite_etale_faithfullyFlat_of_subsingleton _
  · exact rootAlg_finite_etale_faithfullyFlat hN hN0 ι ε

end MMP
