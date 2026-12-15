module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_boundary_components`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_boundary_components` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_boundary_components

universe u

open AlgebraicGeometry TopologicalSpace CategoryTheory




section toric

/-- A face of a finitely generated monoid is finitely generated. -/
lemma isAddFG_of_addSaturated {Q : Type*} [AddCommMonoid Q] [IsAddFG Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) : IsAddFG F := by
  classical
  obtain ⟨s, hs⟩ := IsAddFG.out (M := Q)
  refine ⟨⟨s.subtype (· ∈ F), ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hxs : x ∈ AddSubsemigroup.closure (s : Set Q) := by rw [hs]; trivial
  have key : ∀ x, x ∈ AddSubsemigroup.closure (s : Set Q) → ∀ hx : x ∈ F,
      (⟨x, hx⟩ : F) ∈ AddSubsemigroup.closure ((s.subtype (· ∈ F) : Finset F) : Set F) := by
    intro x hx
    induction hx using AddSubsemigroup.closure_induction with
    | mem x hx =>
      intro hxF
      exact AddSubsemigroup.subset_closure (Finset.mem_coe.2 (Finset.mem_subtype.2 hx))
    | add x y _ _ ihx ihy =>
      intro hxy
      obtain ⟨hxF, hyF⟩ := hF hxy
      exact add_mem (ihx hxF) (ihy hyF)
  exact key x hxs hx

lemma lift_of'_aux {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

lemma exists_of_sub_aux {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk a 0 := rfl
    have h2 : (Algebra.GrothendieckAddGroup.of (s : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := rfl
    rw [this, h2, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

lemma lift_injective_aux {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (Algebra.GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub_aux x
  rw [map_sub, lift_of'_aux, lift_of'_aux, sub_eq_zero] at hx
  rw [hf hx, sub_self]


end toric

section scheme

/-- A closed immersion `Spec S → Spec R` from a reduced affine scheme, whose image is the closed
set `Z`, is the closed immersion of the reduced subscheme on `Z`. -/
lemma exists_iso_subscheme_vanishingIdeal {R S : CommRingCat.{u}} [IsReduced S]
    (f : R ⟶ S) (hf : Function.Surjective f.hom) (Z : Closeds (Spec R))
    (hZ : (Z : Set (Spec R)) = Set.range (Spec.map f)) :
    ∃ e : Spec S ≅ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme,
      e.hom ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = Spec.map f := by
  haveI : IsClosedImmersion (Spec.map f) := IsClosedImmersion.spec_of_surjective f hf
  set J := (Spec.map f).ker with hJ
  have hsupp : J.support = Z := by
    apply TopologicalSpace.Closeds.ext
    rw [hJ, Scheme.Hom.support_ker, hZ]
    exact (Spec.map f).isClosedEmbedding.isClosed_range.closure_eq
  have hrad : J.radical = J := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.IdealSheafData.radical_ideal, hJ, Scheme.Hom.ker_apply, RingHom.ker_eq_comap_bot]
    exact (Ideal.isRadical_bot.comap _).radical
  have hvan : Scheme.IdealSheafData.vanishingIdeal Z = J := by
    rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support, hrad]
  have hker : (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.ker = J := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hvan]
  let g := IsClosedImmersion.lift (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
    (Spec.map f) hker.le
  have hg : g ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = Spec.map f :=
    IsClosedImmersion.lift_fac _ _ _
  haveI : IsIso g := IsClosedImmersion.isIso_of_ker_eq (Spec.map f)
    (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι g hg hker.symm
  exact ⟨asIso g, hg⟩

end scheme

section face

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

lemma faceProj_of'_of_mem (k : Type*) [CommSemiring k] {Q : Type*}
    [AddCommMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) (q : F) :
    faceProj k F hF (AddMonoidAlgebra.of' k Q q) = AddMonoidAlgebra.of' k F q := by
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.of'_apply]
  simp [faceHom, q.2]

lemma ker_faceProj (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) :
    RingHom.ker (faceProj k F hF : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k F) =
      Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) := by
  refine le_antisymm (fun a ha => ?_) (Ideal.span_le.2 ?_)
  · have := mem_span_of_faceProj_eq_zero k F hF a ha
    exact (Submodule.span_le.2 (fun x hx => Ideal.subset_span hx) :
      Submodule.span k (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) ≤
        (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)).restrictScalars k) this
  · rintro _ ⟨q, hq, rfl⟩
    exact faceProj_of'_of_notMem k F hF hq

lemma faceProj_surjective (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) :
    Function.Surjective (faceProj k F hF : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k F) :=
  fun b => ⟨AddMonoidAlgebra.mapDomainRingHom k F.subtype b, faceProj_mapDomain k F hF b⟩

end face

section boundary



end boundary

end Helpers_lem_tzn1_qt_boundary_components
