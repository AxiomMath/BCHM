module
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import MMP.Attr

/-!
# Integral closure commutes with smooth base change

Let `R → R'` be a smooth ring homomorphism, let `P ⊆ L` be an inclusion of `R`-algebras and let
`P̃` be the integral closure of `P` in `L`. Then the base-changed map `P̃ ⊗_R R' → L ⊗_R R'` is
injective, and its image is the integral closure of (the image of) `P ⊗_R R'` in `L ⊗_R R'`.

## Main results

* `integralClosure_tensorProduct_of_smooth`: for `R → R'` smooth and `P` an `R`-subalgebra of
  `L`, the map `P̃ ⊗[R] R' → L ⊗[R] R'` is injective with image the integral closure of the image
  of `P ⊗[R] R'`.

## Implementation notes

* The rings `R`, `R'` and `L` are arbitrary commutative rings, with `Algebra.Smooth R R'`; they
  need not be noetherian or algebras over a field.
* `P` is an `R`-subalgebra of `L`, `P̃` is `integralClosure P L` viewed as an `R`-subalgebra of
  `L`, and `P ⊗_R R'` is identified with its image in `L ⊗[R] R'` (the map is injective since a
  smooth algebra is flat). The image of `P̃ ⊗[R] R'` is compared with the integral closure of this
  image as subsets of `L ⊗[R] R'`.
* Up to the order of the tensor factors, the case `P = R` is
  `TensorProduct.toIntegralClosure_bijective_of_smooth`. The general case applies that theorem over
  the base `P`, to the `P`-algebra `P ⊗[R] R'` (smooth over `P`) and the `P`-algebra `L`, and
  transports along `(P ⊗[R] R') ⊗[P] L ≃ L ⊗[R] R'`.

## References

* [The Stacks Project, Tag 03GG](https://stacks.math.columbia.edu/tag/03GG)
-/

namespace MMP

open TensorProduct

private theorem isIntegralElem_of_isIntegral_range {R A T : Type*} [CommRing R] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra R T] (g : A →ₐ[R] T) {z : T}
    (hz : IsIntegral g.range z) : g.toRingHom.IsIntegralElem z := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · refine ⟨Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X
    · exact Subsingleton.elim _ _
  obtain ⟨q, hq, hq0⟩ := hz
  have hsurj : Function.Surjective (g.rangeRestrict : A →+* g.range) := g.rangeRestrict_surjective
  have hl : q ∈ Polynomial.lifts (g.rangeRestrict : A →+* g.range) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by simpa using hsurj (q.coeff n)
  obtain ⟨p, hp, -, hpm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  refine ⟨p, hpm, ?_⟩
  rw [← hp, Polynomial.eval₂_map] at hq0
  exact hq0

/-- The identification `(P ⊗[R] R') ⊗[P] L ≃ L ⊗[R] R'`. -/
private noncomputable def cbEquiv {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L]
    (P : Subalgebra R L) : (P ⊗[R] R') ⊗[P] L ≃ₐ[P] L ⊗[R] R' :=
  (Algebra.TensorProduct.comm P _ _).trans (Algebra.TensorProduct.cancelBaseChange R P P L R')

private theorem cbEquiv_apply {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L]
    (P : Subalgebra R L) (x : (P ⊗[R] R') ⊗[P] L) :
    cbEquiv P x = Algebra.TensorProduct.cancelBaseChange R P P L R'
      (Algebra.TensorProduct.comm P _ L x) := rfl

private theorem cbEquiv_tmul {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L]
    (P : Subalgebra R L) (a : P ⊗[R] R') (l : L) :
    cbEquiv P (a ⊗ₜ[P] l) =
      Algebra.TensorProduct.map P.val (AlgHom.id R R') a * (l ⊗ₜ[R] (1 : R')) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul p r => rw [cbEquiv_apply]; simp [Algebra.smul_def]
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, map_add, hx, hy, map_add, add_mul]

private theorem cbEquiv_algebraMap {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L]
    (P : Subalgebra R L) (a : P ⊗[R] R') :
    cbEquiv P (algebraMap (P ⊗[R] R') ((P ⊗[R] R') ⊗[P] L) a) =
      Algebra.TensorProduct.map P.val (AlgHom.id R R') a := by
  let φ : (P ⊗[R] R') →+* (L ⊗[R] R') :=
    (cbEquiv (R' := R') P).toRingEquiv.toRingHom.comp
      (algebraMap (P ⊗[R] R') ((P ⊗[R] R') ⊗[P] L))
  show φ a = _
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul p r => show cbEquiv P _ = _; rw [cbEquiv_apply]; simp [Algebra.smul_def]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Integral closure commutes with smooth base change.** If `R → R'` is smooth and `P` is an
`R`-subalgebra of `L`, then `P̃ ⊗[R] R' → L ⊗[R] R'` is injective, where `P̃` is the integral
closure of `P` in `L`, and its image is the integral closure in `L ⊗[R] R'` of the image of
`P ⊗[R] R'`. -/
@[mmp "lem_tzn1_cb_integral_closure_smooth"]
public theorem integralClosure_tensorProduct_of_smooth {R R' L : Type*} [CommRing R]
    [CommRing R'] [CommRing L] [Algebra R R'] [Algebra R L] [Algebra.Smooth R R']
    (P : Subalgebra R L) :
    Function.Injective (Algebra.TensorProduct.map ((integralClosure P L).restrictScalars R).val
        (AlgHom.id R R')) ∧
      ((Algebra.TensorProduct.map ((integralClosure P L).restrictScalars R).val
        (AlgHom.id R R')).range : Set (L ⊗[R] R')) =
        integralClosure (Algebra.TensorProduct.map P.val (AlgHom.id R R')).range
          (L ⊗[R] R') := by
  haveI : Module.Flat R R' := inferInstance
  set g := Algebra.TensorProduct.map P.val (AlgHom.id R R') with hg
  set f := Algebra.TensorProduct.map ((integralClosure P L).restrictScalars R).val
    (AlgHom.id R R') with hf
  have hP : ∀ x : L, x ∈ P → x ∈ (integralClosure P L).restrictScalars R := fun x hx =>
    isIntegral_algebraMap (x := (⟨x, hx⟩ : P))
  refine ⟨?_, ?_⟩
  · have h := Module.Flat.rTensor_preserves_injective_linearMap (M := R')
      (((integralClosure P L).restrictScalars R).val.toLinearMap) Subtype.val_injective
    convert h using 1
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hf]
    | add x y hx hy => simp [hx, hy]
  have hgf : ∀ a, g a ∈ f.range := by
    intro a
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul p r =>
      exact ⟨(⟨p, hP p p.2⟩ : (integralClosure P L).restrictScalars R) ⊗ₜ r, by simp [hf, hg]⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  ext z
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_integralClosure_iff]
  constructor
  · suffices H : ∀ t, IsIntegral g.range (f t) by
      rintro ⟨t, rfl⟩
      exact H t
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact isIntegral_zero
    | add x y hx hy => rw [map_add]; exact hx.add hy
    | tmul x r =>
      have h1 : f (x ⊗ₜ r) = ((x : L) ⊗ₜ (1 : R')) * ((1 : L) ⊗ₜ r) := by
        simp [hf]
      rw [h1]
      refine IsIntegral.mul ?_ ?_
      · have hx : IsIntegral P (x : L) := x.2
        refine IsIntegral.map_of_comp_eq
          ((g.rangeRestrict : (P ⊗[R] R') →+* g.range).comp (algebraMap P (P ⊗[R] R')))
          (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[R] R') ?_ hx
        ext p
        simp [hg]
      · have : (1 : L) ⊗ₜ[R] r = algebraMap g.range (L ⊗[R] R')
            ⟨(1 : L) ⊗ₜ[R] r, ⟨(1 : P) ⊗ₜ[R] r, by simp [hg]⟩⟩ := rfl
        rw [this]
        exact isIntegral_algebraMap
  · intro hz
    have hz1 := isIntegralElem_of_isIntegral_range g hz
    set e := cbEquiv (R' := R') P with he
    have hcomp : (algebraMap (P ⊗[R] R') ((P ⊗[R] R') ⊗[P] L)) =
        (e.symm.toRingEquiv.toRingHom).comp g.toRingHom := by
      refine RingHom.ext fun a => ?_
      show _ = e.symm (g a)
      rw [← cbEquiv_algebraMap P a]
      exact (e.symm_apply_apply _).symm
    have hz2 : IsIntegral (P ⊗[R] R') (e.symm z) := by
      obtain ⟨p, hpm, hp0⟩ := hz1
      refine ⟨p, hpm, ?_⟩
      rw [hcomp]
      have h3 := Polynomial.hom_eval₂ p g.toRingHom e.symm.toRingEquiv.toRingHom z
      rw [hp0, map_zero] at h3
      exact h3.symm
    obtain ⟨u, hu⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P)
      (S := P ⊗[R] R') (B := L)).2 ⟨e.symm z, hz2⟩
    have hu' : Algebra.TensorProduct.map (AlgHom.id (P ⊗[R] R') (P ⊗[R] R'))
        (integralClosure P L).val u = e.symm z := by
      have := congrArg Subtype.val hu
      simpa [TensorProduct.toIntegralClosure] using this
    have hz3 : z = e (Algebra.TensorProduct.map (AlgHom.id (P ⊗[R] R') (P ⊗[R] R'))
        (integralClosure P L).val u) := by
      rw [hu']
      exact (e.apply_symm_apply z).symm
    clear hu hu' hz2 hz1 hz
    subst hz3
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul a x =>
      have h5 : e (Algebra.TensorProduct.map (AlgHom.id (P ⊗[R] R') (P ⊗[R] R'))
          (integralClosure P L).val (a ⊗ₜ x)) = g a * ((x : L) ⊗ₜ[R] (1 : R')) := by
        rw [Algebra.TensorProduct.map_tmul, he]
        exact cbEquiv_tmul P a x
      rw [h5]
      refine mul_mem (hgf a) ⟨(⟨(x : L), x.2⟩ :
        (integralClosure P L).restrictScalars R) ⊗ₜ (1 : R'), by simp [hf]⟩

end MMP
