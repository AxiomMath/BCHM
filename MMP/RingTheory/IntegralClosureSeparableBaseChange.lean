module
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import MMP.Attr

/-!
# Separable base extension of an integrally closed subring

Let `k` be a field, `K` a `k`-algebra, `L / k` a finite separable field extension and `O ⊆ K` a
`k`-subalgebra that is integrally closed in `K`, such as a discrete valuation ring with fraction
field `K`. Then the natural map `O ⊗[k] L → K ⊗[k] L` is injective, and its image is the
integral closure of `O` in `K ⊗[k] L`.

## Main results

* `injective_and_range_tensorProductMap_eq_integralClosure`: the map `O ⊗[k] L → K ⊗[k] L` is
  injective, and its range is `integralClosure O (K ⊗[k] L)`.

## Implementation notes

The field `L` is assumed finite and separable over `k`, which holds whenever `k` has characteristic
zero, and `K ⊗[k] L` is only a commutative ring. The algebra `O ⊗[k] L` is étale over `O`, and
integral closure commutes with smooth base change
(`TensorProduct.toIntegralClosure_bijective_of_smooth`). The map `O ⊗[k] L → K ⊗[k] L` is
`Algebra.TensorProduct.map (Algebra.ofId O K) (AlgHom.id k L)`.
-/

open TensorProduct

namespace MMP

section

variable {k K L : Type*} [Field k] [CommRing K] [Field L] [Algebra k K] [Algebra k L]
    (O : Subalgebra k K)

/-- The `O`-algebra isomorphism `(O ⊗[k] L) ⊗[O] K ≃ K ⊗[k] L`. -/
private noncomputable def tensorEquiv : (O ⊗[k] L) ⊗[O] K ≃ₐ[O] K ⊗[k] L := by
  refine AlgEquiv.trans (Algebra.TensorProduct.comm O _ K) ?_
  exact Algebra.TensorProduct.cancelBaseChange k O O K L

private theorem tensorEquiv_tmul_one (s : O ⊗[k] L) : tensorEquiv O (s ⊗ₜ[O] (1:K)) =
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
private theorem mem_range_iff_isIntegral {R K S T : Type*} [CommRing R] [CommRing K] [CommRing S]
    [CommRing T] [Algebra R K] [Algebra R S] [Algebra R T] [IsIntegrallyClosedIn R K]
    [Algebra.Smooth R S] [Algebra.IsIntegral R S] (e : S ⊗[R] K ≃ₐ[R] T) (φ : S →ₐ[R] T)
    (h : ∀ s, e (s ⊗ₜ[R] 1) = φ s) (x : T) : x ∈ φ.range ↔ IsIntegral R x := by
  have hbij := TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)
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

/-- Let `L / k` be a finite separable field extension and `O` a `k`-subalgebra of `K` that is
integrally closed in `K`. Then `O ⊗[k] L → K ⊗[k] L` is injective, and its range is the integral
closure of `O` in `K ⊗[k] L`. -/
@[mmp "lem_cbf_base_extension_integral_closure"]
public theorem injective_and_range_tensorProductMap_eq_integralClosure
    {k K L : Type*} [Field k] [CommRing K] [Field L] [Algebra k K] [Algebra k L]
    [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (O : Subalgebra k K) [IsIntegrallyClosedIn O K] :
    Function.Injective (Algebra.TensorProduct.map (Algebra.ofId O K) (AlgHom.id k L)) ∧
      (Algebra.TensorProduct.map (Algebra.ofId O K) (AlgHom.id k L)).range =
        integralClosure O (K ⊗[k] L) := by
  refine ⟨?_, ?_⟩
  · exact Module.Flat.rTensor_preserves_injective_linearMap (M := L)
      (O.val.toLinearMap) Subtype.val_injective
  · haveI : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
    haveI : Algebra.FinitePresentation k L :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    haveI : Algebra.Etale k L := Algebra.Etale.mk
    haveI : Algebra.Etale O (O ⊗[k] L) := Algebra.Etale.baseChange k L O
    haveI : Module.Finite O (O ⊗[k] L) := Module.Finite.base_change k O L
    haveI : Algebra.IsIntegral O (O ⊗[k] L) := Algebra.IsIntegral.of_finite O _
    refine SetLike.ext fun x => ?_
    exact mem_range_iff_isIntegral (tensorEquiv (L := L) O)
      (Algebra.TensorProduct.map (Algebra.ofId O K) (AlgHom.id k L))
      (tensorEquiv_tmul_one (L := L) O) x

end MMP
