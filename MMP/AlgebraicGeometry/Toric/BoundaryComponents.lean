module
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Toric.FaceIdealQuotient
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder

/-!
# Irreducible components of the toric boundary

Let `Q` be a toric monoid, `k` a field and `E` an irreducible component of the toric boundary
`∂𝔸_Q` of `𝔸_Q = Spec k[Q]`. Then `E`, with its reduced structure, is itself an affine toric
variety: there is a submonoid `G ⊆ Q` which is a toric monoid such that the closed immersion
`E → 𝔸_Q` is the morphism `𝔸_G → 𝔸_Q` induced by the `k`-algebra map `k[Q] → k[G]` sending
`χ^q ↦ χ^q` for `q ∈ G` and `χ^q ↦ 0` for `q ∉ G`. Equivalently, the reduced ideal `I_E` of `E`
is the monomial ideal spanned by the `χ^q` with `q ∈ Q ∖ G`.

## Main results

* `exists_isToricAddMonoid_of_maximal_subset_support_monoidToricBoundary`: the description of
  the irreducible components of `∂𝔸_Q` as affine toric varieties `𝔸_G`, `G ⊆ Q`.

## Implementation notes

An irreducible component of `∂𝔸_Q` is an irreducible closed subset `Z` of `𝔸_Q` maximal among those
contained in the support of `monoidToricBoundary k Q`. The reduced closed subscheme on `Z` is the
subscheme of the ideal sheaf `Scheme.IdealSheafData.vanishingIdeal Z`, with closed immersion its
`subschemeι`; its ideal of global functions is `PrimeSpectrum.vanishingIdeal Z ⊆ k[Q]`.

The theorem `exists_isToricAddMonoid_of_maximal_subset_support_monoidToricBoundary` records the map
`φ : k[Q] → k[G]` by its values on monomials, an isomorphism `e : 𝔸_G ≅ E` over `𝔸_Q` with
`e ≫ (E → 𝔸_Q) = Spec φ`, and the equality of `I_E` with the span of the monomials outside `G`. The
base field is arbitrary, whereas [ATW_relative] works over `ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry TopologicalSpace CategoryTheory

namespace MMP

universe u

section toric

/-- A face of a finitely generated monoid is finitely generated. -/
private lemma isAddFG_of_addSaturated {Q : Type*} [AddCommMonoid Q] [IsAddFG Q]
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

private lemma lift_of'_aux {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

private lemma exists_of_sub_aux {M : Type*} [AddCommMonoid M]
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

private lemma lift_injective_aux {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (Algebra.GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub_aux x
  rw [map_sub, lift_of'_aux, lift_of'_aux, sub_eq_zero] at hx
  rw [hf hx, sub_self]

/-- A face of a toric monoid is a toric monoid. -/
private lemma isToricAddMonoid_of_addSaturated {Q : Type*} [AddCommMonoid Q] [IsToricAddMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) : IsToricAddMonoid F := by
  haveI : IsAddFG F := isAddFG_of_addSaturated F hF
  haveI : HasUniqueDiv F :=
    ⟨fun n hn a b h => Subtype.ext (HasUniqueDiv.nsmul_right_injective hn (congrArg Subtype.val h))⟩
  haveI : IsCancelAdd F := inferInstance
  haveI : IsAffineAddMonoid F := {}
  refine ⟨fun {n} x hn hx => ?_⟩
  obtain ⟨f, hf⟩ := hx
  let ψ : Algebra.GrothendieckAddGroup F →+ Algebra.GrothendieckAddGroup Q :=
    Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp F.subtype)
  have hψ : ∀ m : F, ψ (Algebra.GrothendieckAddGroup.of m) =
      Algebra.GrothendieckAddGroup.of (m : Q) := fun m => lift_of'_aux _ m
  have hψinj : Function.Injective ψ :=
    lift_injective_aux _ (Algebra.GrothendieckAddGroup.of_injective.comp Subtype.val_injective)
  have h1 : n • ψ x = Algebra.GrothendieckAddGroup.of (f : Q) := by
    rw [← map_nsmul, ← hf, hψ]
  obtain ⟨c, hc⟩ := IsToricAddMonoid.mem_range_of_nsmul_mem_range (ψ x) hn ⟨f, h1.symm⟩
  have h2 : n • c = (f : Q) := by
    apply Algebra.GrothendieckAddGroup.of_injective (M := Q)
    rw [map_nsmul, hc, h1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hcF : c ∈ F := (hF (show m • c + c ∈ F by rw [← succ_nsmul, h2]; exact f.2)).2
  refine ⟨⟨c, hcF⟩, hψinj ?_⟩
  rw [hψ, hc]

end toric

section scheme

/-- A closed immersion `Spec S → Spec R` from a reduced affine scheme, whose image is the closed
set `Z`, is the closed immersion of the reduced subscheme on `Z`. -/
private lemma exists_iso_subscheme_vanishingIdeal {R S : CommRingCat.{u}} [IsReduced S]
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
private noncomputable def faceHom (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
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
private noncomputable abbrev faceProj (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) :
    AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k F :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k F) Q (faceHom k F hF)

private lemma coeff_faceProj (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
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

private lemma faceProj_mapDomain (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) (b : AddMonoidAlgebra k F) :
    faceProj k F hF (AddMonoidAlgebra.mapDomainRingHom k F.subtype b) = b := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [coeff_faceProj, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply' Set.univ (f := F.subtype) b.coeff (Set.subset_univ _)
    Subtype.val_injective.injOn (a := x) trivial

private lemma mem_span_of_faceProj_eq_zero (k : Type*) [CommSemiring k] {Q : Type*}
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

private lemma faceProj_of'_of_notMem (k : Type*) [CommSemiring k] {Q : Type*}
    [AddCommMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) {q : Q} (hq : q ∉ F) :
    faceProj k F hF (AddMonoidAlgebra.of' k Q q) = 0 := by
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.lift_single]
  simp [faceHom, hq]

private lemma faceProj_of'_of_mem (k : Type*) [CommSemiring k] {Q : Type*}
    [AddCommMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) (q : F) :
    faceProj k F hF (AddMonoidAlgebra.of' k Q q) = AddMonoidAlgebra.of' k F q := by
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.of'_apply]
  simp [faceHom, q.2]

private lemma ker_faceProj (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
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

private lemma faceProj_surjective (k : Type*) [CommSemiring k] {Q : Type*} [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hF : F.AddSaturated) :
    Function.Surjective (faceProj k F hF : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k F) :=
  fun b => ⟨AddMonoidAlgebra.mapDomainRingHom k F.subtype b, faceProj_mapDomain k F hF b⟩

end face

section boundary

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
    rw [Subtype.range_coe]
    exact hs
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

private lemma isPrime_span_compl_of_addSaturated (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) :
    (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).1
    (isDomain_isIntegrallyClosed_quotient_span_compl_of_addSaturated k Q F hF).2.1

private lemma exists_addSaturated_forall_mem_iff_of_isPrime (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] (P : Ideal (AddMonoidAlgebra k Q)) (hP : P.IsPrime) :
    ∃ F : AddSubmonoid Q, F.AddSaturated ∧ ∀ q, q ∈ F ↔ AddMonoidAlgebra.of' k Q q ∉ P := by
  have hmul : ∀ p q : Q, AddMonoidAlgebra.of' k Q (p + q) =
      AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
    intro p q
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  have hzero : AddMonoidAlgebra.of' k Q 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  refine ⟨{ carrier := {q | AddMonoidAlgebra.of' k Q q ∉ P}
            zero_mem' := by
              show AddMonoidAlgebra.of' k Q 0 ∉ P
              rw [hzero]
              exact hP.ne_top ∘ (Ideal.eq_top_iff_one _).2
            add_mem' := by
              intro p q hp hq h
              rw [Set.mem_setOf_eq, hmul] at *
              rcases hP.mem_or_mem h with h | h
              exacts [hp h, hq h] }, ?_, fun q => Iff.rfl⟩
  intro x y hxy
  have h : AddMonoidAlgebra.of' k Q (x + y) ∉ P := hxy
  rw [hmul] at h
  exact ⟨fun hx => h (P.mul_mem_right _ hx), fun hy => h (P.mul_mem_left _ hy)⟩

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
  have hzE : z ∈ E := by
    rw [← hz.def]
    exact subset_closure rfl
  have hzq : AddMonoidAlgebra.of' k Q q₀ ∈ z.asIdeal := (hq₀ z).1 (hsub hzE)
  obtain ⟨F, hFsat, hF⟩ := exists_addSaturated_forall_mem_iff_of_isPrime k Q z.asIdeal z.isPrime
  refine ⟨F, hFsat, ?_⟩
  set I : Ideal (AddMonoidAlgebra k Q) :=
    Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) with hI
  have hIprime : I.IsPrime := isPrime_span_compl_of_addSaturated k Q F hFsat
  have hIz : I ≤ z.asIdeal := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    exact not_not.1 fun h => hq ((hF q).2 h)
  let w₀ : PrimeSpectrum (AddMonoidAlgebra k Q) := ⟨I, hIprime⟩
  have hS : {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} =
      (closure {w₀} : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
    ext w
    exact ((PrimeSpectrum.le_iff_specializes w₀ w).trans specializes_iff_mem_closure :)
  have hSirr : IsIrreducible {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} := by
    rw [hS]
    exact isIrreducible_singleton.closure
  have hSclosed : IsClosed {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} := by
    rw [hS]
    exact isClosed_closure
  have hSsub : {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} ⊆
      ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
    intro w hw
    rw [hq₀ w]
    refine hw (Ideal.subset_span ⟨q₀, ?_, rfl⟩)
    intro h
    exact (hF q₀).1 h hzq
  have hES : E ⊆ {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal} := by
    rw [← hz.def]
    exact closure_minimal (Set.singleton_subset_iff.2 hIz) hSclosed
  exact (hE.2 (y := {w : Spec (.of (AddMonoidAlgebra k Q)) | I ≤ w.asIdeal})
    ⟨hSirr, hSsub⟩ hES).antisymm hES |>.symm

end boundary

/-- **Components of the toric boundary.** Let `Q` be a toric monoid, `k` a field and `Z` an
irreducible component of the toric boundary `∂𝔸_Q ⊆ 𝔸_Q = Spec k[Q]`. Then there is a toric
submonoid `G ⊆ Q` and a `k`-algebra map `φ : k[Q] → k[G]` with `φ χ^q = χ^q` for `q ∈ G` and
`φ χ^q = 0` for `q ∉ G`, such that the reduced closed subscheme on `Z` is isomorphic to
`𝔸_G = Spec k[G]` over `𝔸_Q`, its closed immersion becoming `Spec φ`; and the reduced ideal of `Z`
is spanned by the monomials `χ^q`, `q ∈ Q ∖ G`. -/
@[mmp "lem_tzn1_qt_boundary_components"]
public theorem exists_isToricAddMonoid_of_maximal_subset_support_monoidToricBoundary
    (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q]
    (Z : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))))
    (hZ : Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) Z) :
    ∃ G : AddSubmonoid Q, IsToricAddMonoid G ∧
      ∃ φ : AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k G,
        (∀ q : G, φ (AddMonoidAlgebra.of' k Q q) = AddMonoidAlgebra.of' k G q) ∧
        (∀ q ∉ G, φ (AddMonoidAlgebra.of' k Q q) = 0) ∧
        (∃ e : Spec (.of (AddMonoidAlgebra k G)) ≅ (Scheme.IdealSheafData.vanishingIdeal
              (⟨Z, Z.isClosed⟩ : Closeds (Spec (.of (AddMonoidAlgebra k Q))))).subscheme,
          e.hom ≫ (Scheme.IdealSheafData.vanishingIdeal
              (⟨Z, Z.isClosed⟩ : Closeds (Spec (.of (AddMonoidAlgebra k Q))))).subschemeι =
            Spec.map (CommRingCat.ofHom (φ : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k G))) ∧
        PrimeSpectrum.vanishingIdeal (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
          Ideal.span (AddMonoidAlgebra.of' k Q '' (G : Set Q)ᶜ) := by
  classical
  have hZ' : Maximal (fun S : Set (Spec (.of (AddMonoidAlgebra k Q))) =>
      IsIrreducible S ∧ S ⊆ ((monoidToricBoundary k Q).support :
        Set (Spec (.of (AddMonoidAlgebra k Q))))) (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
    refine ⟨⟨Z.isIrreducible, hZ.1⟩, ?_⟩
    intro S hS hZS
    have hsuppcl : IsClosed ((monoidToricBoundary k Q).support :
        Set (Spec (.of (AddMonoidAlgebra k Q)))) := (monoidToricBoundary k Q).support.isClosed
    have h := hZ.2 (y := ⟨closure S, hS.1.closure, isClosed_closure⟩)
      (closure_minimal hS.2 hsuppcl) (hZS.trans subset_closure)
    exact subset_closure.trans h
  obtain ⟨F, hFsat, hEq⟩ := exists_addSaturated_eq_setOf_span_le k Q _ hZ'
  haveI : IsToricAddMonoid F := isToricAddMonoid_of_addSaturated F hFsat
  haveI : IsDomain (AddMonoidAlgebra k F) :=
    (isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k F).1
  set I : Ideal (AddMonoidAlgebra k Q) :=
    Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) with hI
  have hIprime : I.IsPrime := isPrime_span_compl_of_addSaturated k Q F hFsat
  have hZloc : (Z : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      PrimeSpectrum.zeroLocus (I : Set (AddMonoidAlgebra k Q)) := by
    rw [hEq]; rfl
  refine ⟨F, inferInstance, faceProj k F hFsat, fun q => faceProj_of'_of_mem k F hFsat q,
    fun q hq => faceProj_of'_of_notMem k F hFsat hq, ?_, ?_⟩
  · refine exists_iso_subscheme_vanishingIdeal
      (CommRingCat.ofHom (faceProj k F hFsat : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k F))
      (faceProj_surjective k F hFsat) ⟨Z, Z.isClosed⟩ ?_
    have h1 := range_comap_of_surjective (AddMonoidAlgebra k F)
      (faceProj k F hFsat : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k F)
      (faceProj_surjective k F hFsat)
    rw [ker_faceProj] at h1
    exact hZloc.trans h1.symm
  · rw [hZloc, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hIprime.radical]

end MMP
