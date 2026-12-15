module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_face_quotient`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_face_quotient` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_face_quotient


/-- A retract of an integrally closed domain is an integrally closed domain. -/
lemma isDomain_and_isIntegrallyClosed_of_retract {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [IsIntegrallyClosed S] (ι : R →+* S) (π : S →+* R) (h : ∀ r, π (ι r) = r) :
    IsDomain R ∧ IsIntegrallyClosed R := by
  have hι : Function.Injective ι := fun a b hab => by simpa [h] using congrArg π hab
  haveI : IsDomain R := hι.isDomain ι
  refine ⟨inferInstance, ?_⟩
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨p, hpm, hpz⟩ := hz
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  have hinj : Function.Injective ((algebraMap S (FractionRing S)).comp ι) :=
    (IsFractionRing.injective _ _).comp hι
  obtain ⟨L, hLc⟩ : ∃ L : FractionRing R →+* FractionRing S,
      ∀ r, L (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (ι r) :=
    ⟨IsFractionRing.lift hinj, IsFractionRing.lift_algebraMap hinj⟩
  have hLcomp : L.comp (algebraMap R (FractionRing R)) = (algebraMap S (FractionRing S)).comp ι :=
    RingHom.ext hLc
  have h1 : Polynomial.eval₂ ((algebraMap S (FractionRing S)).comp ι)
      (L (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b)) p = 0 := by
    have := congrArg L hpz
    rw [Polynomial.hom_eval₂, hLcomp, map_zero] at this
    exact this
  have hint :
      IsIntegral S (L (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b)) :=
    ⟨p.map ι, hpm.map ι, by rw [Polynomial.eval₂_map]; exact h1⟩
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hb0 : algebraMap R (FractionRing R) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2
      (nonZeroDivisors.ne_zero hb)
  have hιb0 : algebraMap S (FractionRing S) (ι b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).2
      (fun h0 => nonZeroDivisors.ne_zero hb (hι (by simpa using h0)))
  rw [map_div₀, hLc, hLc] at hs
  have hs' : algebraMap S (FractionRing S) (s * ι b) = algebraMap S (FractionRing S) (ι a) := by
    rw [map_mul, hs, div_mul_cancel₀ _ hιb0]
  have hs'' : s * ι b = ι a := IsFractionRing.injective S (FractionRing S) hs'
  have hπ : π s * b = a := by
    have := congrArg π hs''
    rwa [map_mul, h, h] at this
  refine ⟨π s, ?_⟩
  rw [eq_div_iff hb0, ← map_mul, hπ]

open scoped Classical in
/-- The monomial `χ^q` is sent to the monomial `χ^q` of `k[F]` if `q ∈ F` and to `0` otherwise;
this is multiplicative because `F` is a face. -/
noncomputable def faceHom (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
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

/-- The projection `k[Q] → k[F]` killing the monomials outside the face `F`. -/
noncomputable abbrev faceProj (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) :
    AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k F :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k F) Q (faceHom k F hF)

lemma coeff_faceProj (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) (a : AddMonoidAlgebra k Q) (x : F) :
    (faceProj k F hF a).coeff x = a.coeff x.1 := by
  classical
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rw [AddMonoidAlgebra.lift_single]
    by_cases hm : m ∈ F
    · simp [faceHom, hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Subtype.ext_iff]
    · have : x.1 ≠ m := fun h => hm (h ▸ x.2)
      simp [faceHom, hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, this]

lemma faceProj_mapDomain (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) (b : AddMonoidAlgebra k F) :
    faceProj k F hF (AddMonoidAlgebra.mapDomainRingHom k F.subtype b) = b := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [coeff_faceProj, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply' Set.univ (f := F.subtype) b.coeff (Set.subset_univ _)
    Subtype.val_injective.injOn (a := x) trivial

lemma mem_span_of_faceProj_eq_zero (k : Type*) [CommSemiring k] {Q : Type*}
    [AddCommMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) (a : AddMonoidAlgebra k Q)
    (ha : faceProj k F hF a = 0) :
    a ∈ Submodule.span k (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) := by
  rw [← AddMonoidAlgebra.sum_single a]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hqF : q ∉ F := fun h => by
    have := coeff_faceProj k F hF a ⟨q, h⟩
    rw [ha] at this
    exact (Finsupp.mem_support_iff.1 hq) (by simpa using this.symm)
  have : AddMonoidAlgebra.single q (a.coeff q) =
      a.coeff q • AddMonoidAlgebra.of' k Q q := by
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hqF, rfl⟩)

lemma faceProj_of'_of_notMem (k : Type*) [CommSemiring k] {Q : Type*}
    [AddCommMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) {q : Q} (hq : q ∉ F) :
    faceProj k F hF (AddMonoidAlgebra.of' k Q q) = 0 := by
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.lift_single]
  simp [faceHom, hq]

end Helpers_lem_tzn1_cb_face_quotient
