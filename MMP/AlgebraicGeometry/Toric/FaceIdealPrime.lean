module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.FaceIdeal

/-!
# The ideal of the face of a point is prime

Let `k` be a commutative ring and `Q` a commutative monoid. For a point `x` of the prime spectrum
of the monoid algebra `AddMonoidAlgebra k Q`, the face `faceOfPoint k Q x` is the set of `q : Q`
whose monomial `AddMonoidAlgebra.of' k Q q` does not lie in `x`, and the ideal `faceIdeal k Q x` is
spanned by the monomials of the elements of `Q` outside the face. This file proves that
`faceIdeal k Q x` is prime when `AddMonoidAlgebra k Q` is a domain.

Write `F` for the face. Since `x` is prime, `p + q ∈ F` forces `p ∈ F` and `q ∈ F`. Hence the
`k`-linear projection `AddMonoidAlgebra k Q → AddMonoidAlgebra k F` killing the monomials outside
`F` is a ring homomorphism. Its kernel is `faceIdeal k Q x`, and it is a left inverse of the
inclusion `AddMonoidAlgebra k F → AddMonoidAlgebra k Q`, so `AddMonoidAlgebra k F` is a domain.

## Main results

* `faceIdeal_isPrime`: `faceIdeal k Q x` is a prime ideal whenever `AddMonoidAlgebra k Q` is a
  domain.

## Implementation notes

[ATW_relative] proves that `faceIdeal k Q x` is prime for `k = ℂ`, a toric monoid `Q` and a closed
point `x`. `faceIdeal_isPrime` allows any commutative ring `k`, any commutative monoid `Q` with
`AddMonoidAlgebra k Q` a domain, and any point `x` of its prime spectrum. For a field `k` and a
toric monoid `Q`, `AddMonoidAlgebra k Q` is a domain, being a subring of the group algebra of the
torsion-free group completion of `Q`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry

public section

namespace MMP

private lemma faceOfPoint_addSaturated (k : Type*) [CommRing k] (Q : Type*) [AddCommMonoid Q]
    (x : Spec (.of (AddMonoidAlgebra k Q))) : (faceOfPoint k Q x).AddSaturated := by
  intro p q h
  have h' : AddMonoidAlgebra.of' k Q (p + q) ∉ x.asIdeal := h
  have e : AddMonoidAlgebra.of' k Q (p + q) =
      AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
  rw [e] at h'
  exact ⟨fun hp => h' (x.asIdeal.mul_mem_right _ hp), fun hq => h' (x.asIdeal.mul_mem_left _ hq)⟩

open scoped Classical in
private noncomputable def faceHom' (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) : Multiplicative Q →* AddMonoidAlgebra k F where
  toFun q := if h : Multiplicative.toAdd q ∈ F then
    AddMonoidAlgebra.single ⟨Multiplicative.toAdd q, h⟩ 1 else 0
  map_one' := by
    rw [dif_pos (by simpa using F.zero_mem), AddMonoidAlgebra.one_def]
    rfl
  map_mul' p q := by
    by_cases hp : Multiplicative.toAdd p ∈ F
    · by_cases hq : Multiplicative.toAdd q ∈ F
      · have hpq : Multiplicative.toAdd (p * q) ∈ F := F.add_mem hp hq
        rw [dif_pos hp, dif_pos hq, dif_pos hpq, AddMonoidAlgebra.single_mul_single, mul_one]
        rfl
      · rw [dif_neg hq, mul_zero, dif_neg]
        exact fun h => hq (hF h).2
    · rw [dif_neg hp, zero_mul, dif_neg]
      exact fun h => hp (hF h).1

private noncomputable abbrev faceProj' (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) :
    AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k F :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k F) Q (faceHom' k F hF)

private lemma coeff_faceProj' (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) (a : AddMonoidAlgebra k Q) (x : F) :
    (faceProj' k F hF a).coeff x = a.coeff x.1 := by
  classical
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rw [AddMonoidAlgebra.lift_single]
    by_cases hm : m ∈ F
    · simp [faceHom', hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Subtype.ext_iff]
    · have : x.1 ≠ m := fun h => hm (h ▸ x.2)
      simp [faceHom', hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, this]

private lemma mem_span_of_faceProj'_eq_zero (k : Type*) [CommSemiring k] {Q : Type*}
    [AddCommMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) (a : AddMonoidAlgebra k Q)
    (ha : faceProj' k F hF a = 0) :
    a ∈ Submodule.span k (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) := by
  rw [← AddMonoidAlgebra.sum_single a]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hqF : q ∉ F := fun h => by
    have := coeff_faceProj' k F hF a ⟨q, h⟩
    rw [ha] at this
    exact (Finsupp.mem_support_iff.1 hq) (by simpa using this.symm)
  have : AddMonoidAlgebra.single q (a.coeff q) =
      a.coeff q • AddMonoidAlgebra.of' k Q q := by
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hqF, rfl⟩)

private lemma faceProj'_of'_of_notMem (k : Type*) [CommSemiring k] {Q : Type*}
    [AddCommMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) {q : Q} (hq : q ∉ F) :
    faceProj' k F hF (AddMonoidAlgebra.of' k Q q) = 0 := by
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.lift_single]
  simp [faceHom', hq]

private lemma faceProj'_mapDomain (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) (b : AddMonoidAlgebra k F) :
    faceProj' k F hF (AddMonoidAlgebra.mapDomainRingHom k F.subtype b) = b := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [coeff_faceProj', AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply' Set.univ (f := F.subtype) b.coeff (Set.subset_univ _)
    Subtype.val_injective.injOn (a := x) trivial

/-- If `AddMonoidAlgebra k Q` is a domain, then for every point `x` of its prime spectrum the ideal
`faceIdeal k Q x`, spanned by the monomials `AddMonoidAlgebra.of' k Q q` with
`q ∉ faceOfPoint k Q x`, is prime. -/
@[mmp "lem_tzn1_qt_face_ideal_prime"]
public theorem faceIdeal_isPrime (k : Type*) [CommRing k] (Q : Type*) [AddCommMonoid Q]
    [IsDomain (AddMonoidAlgebra k Q)] (x : Spec (.of (AddMonoidAlgebra k Q))) :
    (faceIdeal k Q x).IsPrime := by
  have hF := faceOfPoint_addSaturated k Q x
  set F := faceOfPoint k Q x
  set π : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k F := (faceProj' k F hF).toRingHom with hπ
  set ι : AddMonoidAlgebra k F →+* AddMonoidAlgebra k Q :=
    AddMonoidAlgebra.mapDomainRingHom k F.subtype with hι
  have hπι : ∀ b, π (ι b) = b := fun b => faceProj'_mapDomain k F hF b
  have hinj : Function.Injective ι := fun a b hab => by simpa [hπι] using congrArg π hab
  haveI : IsDomain (AddMonoidAlgebra k F) := hinj.isDomain ι
  have hker : faceIdeal k Q x = RingHom.ker π := by
    ext a
    constructor
    · intro ha
      change a ∈ Submodule.span k _ at ha
      induction ha using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨q, hq, rfl⟩ := hy
        exact faceProj'_of'_of_notMem k F hF hq
      | zero => exact map_zero _
      | add y z _ _ hy hz => exact (RingHom.mem_ker).2 (by
          rw [map_add]; rw [RingHom.mem_ker] at hy hz; rw [hy, hz, add_zero])
      | smul c y _ hy => exact (RingHom.mem_ker).2 (by
          have : c • y = algebraMap k (AddMonoidAlgebra k Q) c * y := Algebra.smul_def c y
          rw [this, map_mul, RingHom.mem_ker.1 hy, mul_zero])
    · intro ha
      exact mem_span_of_faceProj'_eq_zero k F hF a ha
  rw [hker]
  exact RingHom.ker_isPrime π

end MMP

end
