module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_slice_torified_toroidal_weighted_model`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_torified_toroidal_weighted_model` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_torified_toroidal_weighted_model

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TensorProduct

  AlgebraicGeometry



section alg


variable {k : Type*} [CommRing k]

theorem exists_delta_weighted {Q N ι : Type*} [AddCommMonoid Q] [AddCommMonoid N]
    [DecidableEq N]
    (χ : Q →+ N) (ε : ι → N) {R T A : Type*} [CommRing R] [CommRing T] [Algebra R T] [CommRing A]
    [Algebra k A] [Algebra R (AddMonoidAlgebra k Q)]
    (eM : A ≃+* MvPolynomial ι (T ⊗[R] AddMonoidAlgebra k Q))
    (u : T →+* A) (m : Q → A) (z : ι → A)
    (hu : ∀ t, eM (u t) = MvPolynomial.C (t ⊗ₜ 1))
    (hm : ∀ q, eM (m q) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.of' k Q q))
    (hz : ∀ j, eM (z j) = MvPolynomial.X j)
    (hk : ∀ c : k, eM (algebraMap k A c) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.single 0 c))
    (hθ : ∀ (r : R) (q : Q), (algebraMap R (AddMonoidAlgebra k Q) r).coeff q ≠ 0 → χ q = 0) :
    ∃ δ : A →ₐ[k] AddMonoidAlgebra k N ⊗[k] A,
      (∀ t, δ (u t) = AddMonoidAlgebra.single 0 (1 : k) ⊗ₜ[k] u t) ∧
      (∀ q, δ (m q) = AddMonoidAlgebra.single (χ q) (1 : k) ⊗ₜ[k] m q) ∧
      ∀ j, δ (z j) = AddMonoidAlgebra.single (ε j) (1 : k) ⊗ₜ[k] z j := by
  classical
  let Y := AddMonoidAlgebra k N ⊗[k] A
  letI : Algebra R Y := ((Algebra.TensorProduct.includeRight : A →ₐ[k] Y).toRingHom.comp
    (u.comp (algebraMap R T))).toAlgebra
  have hm0 : m 0 = 1 := by
    apply eM.injective
    rw [hm, map_one]
    simp [AddMonoidAlgebra.of']
    rfl
  have hmadd : ∀ q q', m (q + q') = m q * m q' := by
    intro q q'
    apply eM.injective
    rw [map_mul, hm, hm, hm, ← MvPolynomial.C_mul, Algebra.TensorProduct.tmul_mul_tmul]
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
  let mhom : AddMonoidAlgebra k Q →ₐ[k] A :=
    AddMonoidAlgebra.lift k A Q
      { toFun := fun q => m (Multiplicative.toAdd q)
        map_one' := hm0
        map_mul' := fun q q' => hmadd _ _ }
  have hmhom_apply : ∀ s, mhom s = s.coeff.sum fun a b => b • m a := fun s => by
    simp [mhom, AddMonoidAlgebra.lift_apply]
  have hmhom_single : ∀ (q : Q) (c : k), mhom (AddMonoidAlgebra.single q c) = c • m q := by
    intro q c
    simp [mhom]
  have heM_mhom : ∀ s : AddMonoidAlgebra k Q, eM (mhom s) = MvPolynomial.C (1 ⊗ₜ s) := by
    intro s
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add s s' hs hs' => rw [map_add, map_add, hs, hs', TensorProduct.tmul_add, map_add]
    | single q c =>
      have : (AddMonoidAlgebra.single q c : AddMonoidAlgebra k Q) =
          AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.of' k Q q := by
        simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
      rw [this, map_mul, map_mul]
      have h1 : mhom (AddMonoidAlgebra.single 0 c) = algebraMap k A c := by
        rw [hmhom_single, hm0, Algebra.algebraMap_eq_smul_one]
      have h2 : mhom (AddMonoidAlgebra.of' k Q q) = m q := by
        simp [mhom, AddMonoidAlgebra.of']
      rw [h1, h2, hk, hm, ← MvPolynomial.C_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hχ0 : χ 0 = 0 := map_zero χ
  let g : AddMonoidAlgebra k Q →ₐ[k] Y :=
    AddMonoidAlgebra.lift k Y Q
      { toFun := fun q => AddMonoidAlgebra.single (χ (Multiplicative.toAdd q)) (1 : k) ⊗ₜ[k]
          m (Multiplicative.toAdd q)
        map_one' := by
          simp only [toAdd_one, hχ0, hm0]
          rfl
        map_mul' := fun q q' => by
          simp only [toAdd_mul, map_add, hmadd]
          change _ = ((_ ⊗ₜ[k] _ : AddMonoidAlgebra k N ⊗[k] A)) * (_ ⊗ₜ[k] _)
          rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, mul_one] }
  have hg_of : ∀ q, g (AddMonoidAlgebra.of' k Q q) =
      AddMonoidAlgebra.single (χ q) (1 : k) ⊗ₜ[k] m q := by
    intro q
    simp [g, AddMonoidAlgebra.of']
  have hg_sum : ∀ s : AddMonoidAlgebra k Q, g s =
      s.coeff.sum fun a b => b • (AddMonoidAlgebra.single (χ a) (1 : k) ⊗ₜ[k] m a) := by
    intro s
    simp [g, AddMonoidAlgebra.lift_apply]
  have hmhom_alg : ∀ r : R, mhom (algebraMap R (AddMonoidAlgebra k Q) r) =
      u (algebraMap R T r) := by
    intro r
    apply eM.injective
    rw [heM_mhom, hu]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul]
  have hg_alg : ∀ r : R, g (algebraMap R (AddMonoidAlgebra k Q) r) = algebraMap R Y r := by
    intro r
    set s := algebraMap R (AddMonoidAlgebra k Q) r with hs
    have h1 : g s = Algebra.TensorProduct.includeRight (mhom s) := by
      rw [hg_sum, hmhom_apply, Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : χ a = 0 := hθ r a (Finsupp.mem_support_iff.1 ha)
      rw [this, map_smul, Algebra.TensorProduct.includeRight_apply, ← AddMonoidAlgebra.one_def]
    rw [h1, hmhom_alg]
    rfl
  let f' : T →ₐ[R] Y :=
    { toRingHom := (Algebra.TensorProduct.includeRight : A →ₐ[k] Y).toRingHom.comp u
      commutes' := fun r => rfl }
  let g' : AddMonoidAlgebra k Q →ₐ[R] Y :=
    { toRingHom := g.toRingHom
      commutes' := hg_alg }
  let Φ : T ⊗[R] AddMonoidAlgebra k Q →ₐ[R] Y :=
    Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all _ _)
  let Ψ : MvPolynomial ι (T ⊗[R] AddMonoidAlgebra k Q) →+* Y :=
    MvPolynomial.eval₂Hom (Φ : T ⊗[R] AddMonoidAlgebra k Q →+* Y)
      (fun j => AddMonoidAlgebra.single (ε j) (1 : k) ⊗ₜ[k] z j)
  let δ : A →ₐ[k] Y :=
    { toRingHom := Ψ.comp eM.toRingHom
      commutes' := fun c => by
        have h1 : (AddMonoidAlgebra.single 0 c : AddMonoidAlgebra k Q) = algebraMap k _ c := by
          rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
            AddMonoidAlgebra.smul_single]
          simp
        show Ψ (eM (algebraMap k A c)) = _
        rw [hk, MvPolynomial.eval₂Hom_C]
        show Φ _ = _
        rw [Algebra.TensorProduct.lift_tmul]
        rw [map_one, one_mul]
        show g _ = _
        rw [h1, AlgHom.commutes] }
  refine ⟨δ, fun t => ?_, fun q => ?_, fun j => ?_⟩
  · show Ψ (eM (u t)) = _
    rw [hu, MvPolynomial.eval₂Hom_C]
    show Φ _ = _
    rw [Algebra.TensorProduct.lift_tmul]
    show _ * g 1 = _
    rw [map_one, mul_one, ← AddMonoidAlgebra.one_def]
    rfl
  · show Ψ (eM (m q)) = _
    rw [hm, MvPolynomial.eval₂Hom_C]
    show Φ _ = _
    rw [Algebra.TensorProduct.lift_tmul]
    rw [map_one, one_mul]
    exact hg_of q
  · show Ψ (eM (z j)) = _
    rw [hz, MvPolynomial.eval₂Hom_X']


end alg


end Helpers_lem_tzn1_qt_slice_torified_toroidal_weighted_model
