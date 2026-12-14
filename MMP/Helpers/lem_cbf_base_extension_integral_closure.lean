module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_cbf_base_extension_integral_closure`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_cbf_base_extension_integral_closure` is a card.
-/

@[expose] public section

namespace Helpers_lem_cbf_base_extension_integral_closure

open TensorProduct



section
variable {k K L : Type*} [Field k] [CommRing K] [Field L] [Algebra k K] [Algebra k L] (O : Subalgebra k K)

/-- The `O`-algebra isomorphism `(O ⊗[k] L) ⊗[O] K ≃ K ⊗[k] L`. -/
noncomputable def tensorEquiv : (O ⊗[k] L) ⊗[O] K ≃ₐ[O] K ⊗[k] L := by
  refine AlgEquiv.trans (Algebra.TensorProduct.comm O _ K) ?_
  exact Algebra.TensorProduct.cancelBaseChange k O O K L

theorem tensorEquiv_tmul_one (s : O ⊗[k] L) : tensorEquiv O (s ⊗ₜ[O] (1:K)) =
    Algebra.TensorProduct.map (Algebra.ofId O K) (AlgHom.id k L) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, map_add, hx, map_add, hy]
  | tmul o l =>
    have : tensorEquiv O ((o ⊗ₜ[k] l) ⊗ₜ[O] (1:K)) =
        Algebra.TensorProduct.cancelBaseChange k O O K L
          (Algebra.TensorProduct.comm O _ K ((o ⊗ₜ[k] l) ⊗ₜ[O] (1:K))) := rfl
    rw [this, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul]
    simp [Subalgebra.smul_def]

end

/-- If `S` is smooth and integral over `R`, `R` is integrally closed in `K`, and `S ⊗[R] K ≃ T`
sends `s ⊗ 1` to `φ s`, then the range of `φ` consists of the elements of `T` integral over `R`. -/
theorem mem_range_iff_isIntegral {R K S T : Type*} [CommRing R] [CommRing K] [CommRing S]
    [CommRing T] [Algebra R K] [Algebra R S] [Algebra R T] [IsIntegrallyClosedIn R K]
    [Algebra.Smooth R S] [Algebra.IsIntegral R S] (e : S ⊗[R] K ≃ₐ[R] T) (φ : S →ₐ[R] T)
    (h : ∀ s, e (s ⊗ₜ[R] 1) = φ s) (x : T) : x ∈ φ.range ↔ IsIntegral R x := by
  have hbij := TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)
  -- every integral element of `S ⊗[R] K` is of the form `s ⊗ 1`
  have hA : ∀ x : S ⊗[R] K, IsIntegral R x → ∃ s : S, x = s ⊗ₜ[R] 1 := by
    intro x hx
    have hx' : x ∈ integralClosure S (S ⊗[R] K) := hx.tower_top
    obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx'⟩
    have key : ∀ y : S ⊗[R] (integralClosure R K),
        ∃ s : S, ((TensorProduct.toIntegralClosure R S K) y).1 = s ⊗ₜ[R] 1 := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨s, hs⟩ := ha
        obtain ⟨t, ht⟩ := hb
        have h : (TensorProduct.toIntegralClosure R S K) (a + b) =
            (TensorProduct.toIntegralClosure R S K) a +
              (TensorProduct.toIntegralClosure R S K) b :=
          (TensorProduct.toIntegralClosure R S K).toRingHom.map_add a b
        exact ⟨s + t, by rw [h, Subalgebra.coe_add, hs, ht, TensorProduct.add_tmul]⟩
      | tmul s b =>
        obtain ⟨o, ho⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral b.2
        refine ⟨o • s, ?_⟩
        have h1 : ((TensorProduct.toIntegralClosure R S K) (s ⊗ₜ[R] b)).1 = s ⊗ₜ[R] (b : K) := rfl
        rw [h1, ← ho, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
    obtain ⟨s, hs⟩ := key y
    exact ⟨s, by rw [← hs, hy]⟩
  have hB : ∀ s : S, IsIntegral R (s ⊗ₜ[R] (1 : K) : S ⊗[R] K) := fun s =>
    (Algebra.IsIntegral.isIntegral s).map (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] K)
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    rw [← h]
    exact (hB s).map e
  · intro hx
    obtain ⟨s, hs⟩ := hA _ (hx.map e.symm)
    exact ⟨s, by rw [← h, ← hs]; simp⟩

end Helpers_lem_cbf_base_extension_integral_closure
