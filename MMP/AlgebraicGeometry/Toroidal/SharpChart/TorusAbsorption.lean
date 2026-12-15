module
public import Mathlib
public import MMP.Attr
public import MMP.Algebra.Monoid.ToricMonoid
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.UnitRootAbsorptionAux

/-!
# Absorbing a torus factor into a sharp chart

Let `Q` be a toric monoid, `H` an abelian group, `I ⊆ ι` a set of indices, `θ : ℕ^(ι) → Q` a
monoid homomorphism whose group completion is injective on `ℤ^(I)`, and `c : ι → H`. Then there
are an integer `N ≥ 1` and a group homomorphism `λ : Qᵍᵖ → H` with `λ(θ(e_i)) = N c_i` for
`i ∈ I`, and the `k`-algebra automorphism `α` of `k[Q] ⊗_k k[H]` given by
`χ^q ⊗ χ^h ↦ χ^q ⊗ χ^{h + λ(q)}` maps the ideal `𝔞_Q ⊗_k k[H]` onto itself, where
`𝔞_Q ⊆ k[Q]` is the ideal of the toric boundary `∂𝔸_Q`.

The homomorphism `λ` exists because `θᵍᵖ(ℤ^(I))` has finite index in its saturation, which is a
direct summand of the free abelian group `Qᵍᵖ`. The automorphism `α` preserves `𝔞_Q ⊗_k k[H]`
because `𝔞_Q` is spanned by monomials and `α(χ^q ⊗ 1)` is a unit times `χ^q ⊗ 1`.

## Main results

* `IsToricAddMonoid.exists_algEquiv_tensorProduct_map_monoidToricBoundary`: the existence of `N`,
  `λ` and `α`.

## Implementation notes

* In [ATW_relative] the statement is over `ℂ`, with `ι = {1, …, r}`, `H` free of finite rank
  and `θ(e_i) = 0` for `i ∉ I`. Here `k` is any field, `ι` any type, `H` any abelian group, and
  the vanishing of `θ(e_i)` off `I` is dropped, since the conclusion only involves the `θ(e_i)`
  with `i ∈ I`.
* The group completion is `Algebra.GrothendieckAddGroup`. An element of `θᵍᵖ(ℤ^(I))` is a
  difference `θ(a) - θ(b)` with `a, b ∈ ℕ^(ι)` supported on `I`, so injectivity of `θᵍᵖ` on
  `ℤ^(I)` says that `θ(a) = θ(b)` in `Qᵍᵖ` forces `a = b`.
* The monomial `χ^q` is `AddMonoidAlgebra.of' k Q q`. The ideal `𝔞_Q` is the ideal of global
  sections of `monoidToricBoundary k Q`, transported to `k[Q]` along `Scheme.ΓSpecIso`, and
  `𝔞_Q ⊗_k k[H]` is its extension along `a ↦ a ⊗ 1`.
* The ideal `𝔞_Q` is the radical of `(χ^{q₀})`, `q₀` the sum of a finite generating family. It is
  spanned by monomials because `Q` embeds in a lexicographically ordered group `ℤ^r`, which
  grades `k[Q]` so that the radical of the homogeneous ideal `(χ^{q₀})` is homogeneous.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry
open scoped TensorProduct

universe u v

namespace MMP

section Grading

open AddMonoidAlgebra in
private theorem decompose_gradeBy_apply {k Q ι : Type*} [CommRing k] [AddCommMonoid Q]
    [AddCommMonoid ι] [DecidableEq ι] (D : Q →+ ι) (hD : Function.Injective D)
    (a : AddMonoidAlgebra k Q) (q : Q) :
    ((DirectSum.decompose (gradeBy k D) a (D q) : gradeBy k D (D q)) : AddMonoidAlgebra k Q) =
      single q (a.coeff q) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [DirectSum.decompose_add]
    simp only [DirectSum.add_apply, Submodule.coe_add, ha, hb, AddMonoidAlgebra.coeff_add]
    rw [← single_add]; rfl
  | single q' r =>
    rw [GradesBy.decompose_single]
    by_cases h : q' = q
    · subst h
      simp [DirectSum.of_eq_same]
    · have hne : D q' ≠ D q := fun e => h (hD e)
      rw [DirectSum.of_eq_of_ne _ _ _ hne.symm]
      simp [AddMonoidAlgebra.coeff_single, h]

/-- The radical of a principal monomial ideal in a monoid algebra is spanned by monomials, as soon
as the monoid embeds in a linearly ordered cancellative monoid. -/
private theorem single_mem_radical_of_mem {k Q ι : Type*} [CommRing k] [AddCommMonoid Q]
    [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι] (D : Q →+ ι)
    (hD : Function.Injective D) (q₀ : Q) {a : AddMonoidAlgebra k Q}
    (ha : a ∈ (Ideal.span {AddMonoidAlgebra.of' k Q q₀}).radical) (q : Q) :
    AddMonoidAlgebra.single q (a.coeff q) ∈
      (Ideal.span {AddMonoidAlgebra.of' k Q q₀}).radical := by
  classical
  have h1 : Ideal.IsHomogeneous (AddMonoidAlgebra.gradeBy k D)
      (Ideal.span {AddMonoidAlgebra.of' k Q q₀}) := by
    refine Ideal.homogeneous_span _ _ ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨D q₀, AddMonoidAlgebra.single_mem_gradeBy D q₀ 1⟩
  have h2 := h1.radical
  have := (h2.mem_iff.1 ha) (D q)
  rwa [decompose_gradeBy_apply D hD] at this

private theorem isAddTorsionFree_grothendieck (Q : Type*) [AddCommMonoid Q] [IsToricAddMonoid Q] :
    IsAddTorsionFree (Algebra.GrothendieckAddGroup Q) := by
  refine ⟨fun n hn x y _ h => ?_⟩
  obtain ⟨⟨a, s⟩, hx⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid Q)).surj x
  obtain ⟨⟨b, t⟩, hy⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid Q)).surj y
  have hx' : x + Algebra.GrothendieckAddGroup.of (s : Q) = Algebra.GrothendieckAddGroup.of a := hx
  have hy' : y + Algebra.GrothendieckAddGroup.of (t : Q) = Algebra.GrothendieckAddGroup.of b := hy
  have h1 : Algebra.GrothendieckAddGroup.of (n • (a + (t : Q))) =
      Algebra.GrothendieckAddGroup.of (n • (b + (s : Q))) := by
    simp only [map_nsmul, map_add, ← hx', ← hy', nsmul_add, h]
    abel
  have h2 := HasUniqueDiv.nsmul_right_injective hn
    (Algebra.GrothendieckAddGroup.of_injective h1)
  have h3 := congrArg (Algebra.GrothendieckAddGroup.of (M := Q)) h2
  simp only [map_add] at h3
  rw [← hx', ← hy'] at h3
  refine add_right_cancel (b := Algebra.GrothendieckAddGroup.of (s : Q) +
    Algebra.GrothendieckAddGroup.of (t : Q)) ?_
  calc x + (Algebra.GrothendieckAddGroup.of (s : Q) + Algebra.GrothendieckAddGroup.of (t : Q))
      = x + Algebra.GrothendieckAddGroup.of (s : Q) + Algebra.GrothendieckAddGroup.of (t : Q) := by
        abel
    _ = y + Algebra.GrothendieckAddGroup.of (t : Q) + Algebra.GrothendieckAddGroup.of (s : Q) := by
        rw [← h3]
    _ = y + (Algebra.GrothendieckAddGroup.of (s : Q) + Algebra.GrothendieckAddGroup.of (t : Q)) := by
        abel

private instance (Q : Type*) [AddCommMonoid Q] [AddMonoid.FG Q] :
    AddGroup.FG (Algebra.GrothendieckAddGroup Q) :=
  AddGroup.fg_iff_addMonoid_fg.2 inferInstance

/-- A toric monoid embeds additively in a linearly ordered cancellative monoid. -/
private theorem exists_injective_addMonoidHom_lex (Q : Type*) [AddCommMonoid Q]
    [IsToricAddMonoid Q] :
    ∃ (r : ℕ) (D : Q →+ Lex (Fin r → ℤ)), Function.Injective D := by
  classical
  haveI : IsAddTorsionFree (Algebra.GrothendieckAddGroup Q) := isAddTorsionFree_grothendieck Q
  haveI : AddMonoid.FG Q := inferInstance
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) := Module.Finite.iff_addGroup_fg.2 inferInstance
  haveI : Module.Free ℤ (Algebra.GrothendieckAddGroup Q) := inferInstance
  let b := Module.Free.chooseBasis ℤ (Algebra.GrothendieckAddGroup Q)
  let b' := b.reindex (Fintype.equivFin _)
  refine ⟨_, AddMonoidHom.mk' (fun q => toLex (b'.equivFun (Algebra.GrothendieckAddGroup.of q))) ?_, ?_⟩
  · intro x y
    simp
  · intro x y h
    exact Algebra.GrothendieckAddGroup.of_injective (b'.equivFun.injective (toLex.injective h))

end Grading

section Boundary

private theorem vanishing_top {R : Type u} [CommRing R]
    (Z : TopologicalSpace.Closeds (Spec (CommRingCat.of R))) (x₀ : R)
    (hZ : (Z : Set (Spec (CommRingCat.of R))) = (PrimeSpectrum.zeroLocus {x₀} :
      Set (PrimeSpectrum R))) (a : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a ∈
      (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨⊤, isAffineOpen_top _⟩ ↔
        a ∈ (Ideal.span {x₀}).radical := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec, PrimeSpectrum.mem_vanishingIdeal]
  have hrad : (Ideal.span {x₀}).radical =
      PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus {x₀}) := by
    rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  rw [hrad, PrimeSpectrum.mem_vanishingIdeal]
  set e := Scheme.ΓSpecIso (CommRingCat.of R) with he
  have hinv : ∀ x : PrimeSpectrum Γ(Spec (CommRingCat.of R), ⊤),
      (Scheme.Spec.mapIso e.op).inv x = PrimeSpectrum.comap e.inv.hom x := fun x => rfl
  have hid : ∀ p : PrimeSpectrum R,
      PrimeSpectrum.comap e.inv.hom (PrimeSpectrum.comap e.hom.hom p) = p := by
    intro p
    ext r
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  constructor
  · intro H p hp
    have := H (PrimeSpectrum.comap e.hom.hom p) (by
      show (Scheme.Spec.mapIso e.op).inv (PrimeSpectrum.comap e.hom.hom p) ∈
        (Z : Set (Spec (CommRingCat.of R)))
      rw [hinv, hid, hZ]
      exact hp)
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this
  · intro H x hx
    have hx' : PrimeSpectrum.comap e.inv.hom x ∈ PrimeSpectrum.zeroLocus {x₀} := by
      have : (Scheme.Spec.mapIso e.op).inv x ∈ (Z : Set (Spec (CommRingCat.of R))) := hx
      rw [hinv, hZ] at this
      exact this
    have := H _ hx'
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this

/-- The ideal `𝔞_Q ⊆ k[Q]` of the toric boundary is the radical of `(χ^{q₀})`, for `q₀` the sum of
a finite generating family. -/
private theorem exists_comap_boundary_ideal_eq_radical (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsAddFG Q] :
    ∃ q₀ : Q, Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k Q))).inv.hom
      ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩) =
        (Ideal.span {AddMonoidAlgebra.of' k Q q₀}).radical := by
  obtain ⟨S, hS⟩ := (inferInstance : IsAddFG Q).out
  let g : S → Q := fun s => (s : Q)
  have hg : AddSubmonoid.closure (Set.range g) = ⊤ := by
    have hr : Set.range g = (S : Set Q) := Subtype.range_coe
    rw [hr, eq_top_iff]
    intro x _
    have hx : x ∈ AddSubsemigroup.closure (S : Set Q) := by rw [hS]; exact AddSubsemigroup.mem_top x
    exact (AddSubsemigroup.closure_le.2 (AddSubmonoid.subset_closure (s := (S : Set Q)))) hx
  obtain ⟨-, hq⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k g hg
  refine ⟨∑ i, g i, ?_⟩
  have hZ : ((⟨closure (Set.range (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ,
      isClosed_closure⟩ : TopologicalSpace.Closeds (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))) :
        Set (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))) =
      (PrimeSpectrum.zeroLocus {AddMonoidAlgebra.of' k Q (∑ i, g i)} :
        Set (PrimeSpectrum (AddMonoidAlgebra k Q))) := by
    show closure ((Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ) = _
    rw [hq, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
    exact (congrArg closure (compl_compl (PrimeSpectrum.zeroLocus
      {AddMonoidAlgebra.of' k Q (∑ i, g i)}))).trans (PrimeSpectrum.isClosed_zeroLocus _).closure_eq
  ext a
  rw [Ideal.mem_comap]
  unfold monoidToricBoundary
  exact vanishing_top _ _ hZ a

end Boundary

section Twist

variable {k : Type*} [Field k] {Q H : Type*} [AddCommMonoid Q] [AddCommGroup H]

private noncomputable def twistDelta (ψ : Q →+ H) :
    AddMonoidAlgebra k Q →ₐ[k] (AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) :=
  AddMonoidAlgebra.lift k _ Q
    ((Algebra.TensorProduct.includeLeftRingHom : AddMonoidAlgebra k Q →+* _).toMonoidHom.comp
        (AddMonoidAlgebra.of k Q) *
      (Algebra.TensorProduct.includeRight : AddMonoidAlgebra k H →ₐ[k] _).toMonoidHom.comp
        ((AddMonoidAlgebra.of k H).comp (AddMonoidHom.toMultiplicative ψ)))

private theorem twistDelta_single (ψ : Q →+ H) (q : Q) (r : k) :
    twistDelta ψ (AddMonoidAlgebra.single q r) =
      (AddMonoidAlgebra.single q r ⊗ₜ[k] (1 : AddMonoidAlgebra k H)) *
        ((1 : AddMonoidAlgebra k Q) ⊗ₜ[k] AddMonoidAlgebra.single (ψ q) (1 : k)) := by
  rw [twistDelta, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.mul_apply, MonoidHom.coe_comp, Function.comp_apply,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, AddMonoidAlgebra.of_apply]
  simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', AddMonoidAlgebra.smul_single]

/-- The `k`-algebra endomorphism `χ^q ⊗ χ^h ↦ χ^q ⊗ χ^{h + ψ q}` of `k[Q] ⊗ k[H]`. -/
private noncomputable def twist (ψ : Q →+ H) :
    (AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) →ₐ[k]
      (AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) :=
  Algebra.TensorProduct.lift (R := k) (S := k) (twistDelta ψ)
    (Algebra.TensorProduct.includeRight : AddMonoidAlgebra k H →ₐ[k] _)
    (fun _ _ => Commute.all _ _)

private theorem twist_includeLeft (ψ : Q →+ H) (a : AddMonoidAlgebra k Q) :
    twist ψ ((Algebra.TensorProduct.includeLeft :
      AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) a) =
      twistDelta ψ a := by
  simp [twist, ← Algebra.TensorProduct.one_def]

private theorem twist_tmul_single (ψ : Q →+ H) (q : Q) (r : k) (h : H) (s : k) :
    twist ψ (AddMonoidAlgebra.single q r ⊗ₜ[k] AddMonoidAlgebra.single h s) =
      AddMonoidAlgebra.single q r ⊗ₜ[k] AddMonoidAlgebra.single (h + ψ q) s := by
  rw [twist, Algebra.TensorProduct.lift_tmul, twistDelta_single]
  simp [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, add_comm]

private theorem twist_twist_neg (ψ : Q →+ H) (x : AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) :
    twist (-ψ) (twist ψ x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b =>
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp [TensorProduct.add_tmul, ha, ha']
    | single q r =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' => simp [TensorProduct.tmul_add, hb, hb']
      | single h s =>
        rw [twist_tmul_single, twist_tmul_single]
        simp

private theorem eq_sum_single (a : AddMonoidAlgebra k Q) :
    a = ∑ q ∈ a.coeff.support, AddMonoidAlgebra.single q (a.coeff q) := by
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_sum]
  exact (Finsupp.sum_single a.coeff).symm

/-- The twist preserves the extension to `k[Q] ⊗ k[H]` of an ideal of `k[Q]` spanned by
monomials. -/
private theorem twist_mem_map {𝔞 : Ideal (AddMonoidAlgebra k Q)}
    (hmono : ∀ x ∈ 𝔞, ∀ q, AddMonoidAlgebra.single q (x.coeff q) ∈ 𝔞) (ψ : Q →+ H)
    {x : AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H}
    (hx : x ∈ Ideal.map (Algebra.TensorProduct.includeLeft :
      AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) 𝔞) :
    twist ψ x ∈ Ideal.map (Algebra.TensorProduct.includeLeft :
      AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) 𝔞 := by
  have key : Ideal.map (Algebra.TensorProduct.includeLeft :
      AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) 𝔞 ≤
      Ideal.comap (twist ψ) (Ideal.map (Algebra.TensorProduct.includeLeft :
      AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) 𝔞) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, Ideal.mem_comap, twist_includeLeft]
    rw [eq_sum_single y, map_sum]
    refine Ideal.sum_mem _ fun q _ => ?_
    rw [twistDelta_single]
    refine Ideal.mul_mem_right _ _ ?_
    exact Ideal.mem_map_of_mem _ (hmono y hy q)
  exact key hx

/-- The twist as a `k`-algebra automorphism. -/
private noncomputable def twistEquiv (ψ : Q →+ H) :
    (AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) ≃ₐ[k]
      (AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) :=
  AlgEquiv.ofAlgHom (twist ψ) (twist (-ψ))
    (AlgHom.ext fun x => by simpa using twist_twist_neg (-ψ) x)
    (AlgHom.ext fun x => twist_twist_neg ψ x)

private theorem twistEquiv_apply (ψ : Q →+ H) (x : AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) :
    twistEquiv ψ x = twist ψ x := rfl

private theorem map_twistEquiv {𝔞 : Ideal (AddMonoidAlgebra k Q)}
    (hmono : ∀ x ∈ 𝔞, ∀ q, AddMonoidAlgebra.single q (x.coeff q) ∈ 𝔞) (ψ : Q →+ H) :
    Ideal.map (twistEquiv ψ) (Ideal.map (Algebra.TensorProduct.includeLeft :
      AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) 𝔞) =
    Ideal.map (Algebra.TensorProduct.includeLeft :
      AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) 𝔞 := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, twistEquiv_apply]
    exact twist_mem_map hmono ψ hx
  · intro x hx
    have h1 := twist_mem_map hmono (-ψ) hx
    have h2 : x = twistEquiv ψ (twist (-ψ) x) := by
      rw [twistEquiv_apply]
      simpa using (twist_twist_neg (-ψ) x).symm
    rw [h2]
    exact Ideal.mem_map_of_mem _ h1

end Twist

section Lam

open Helpers_lem_tzn1_or_unit_absorption

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The `ℤ`-linear extension of `ϑ(e_i)` is injective on the finitely supported functions on `I`
as soon as `ϑ` separates the `ℕ`-combinations supported on `I`. -/
private theorem linearCombination_eq_zero {I : Set ι} (ϑ : (ι →₀ ℕ) →+ G)
    (hϑ : ∀ a b : ι →₀ ℕ, ↑a.support ⊆ I → ↑b.support ⊆ I → ϑ a = ϑ b → a = b)
    (p : ι →₀ ℤ) (hp : ↑p.support ⊆ I)
    (h0 : Finsupp.linearCombination ℤ (fun i => ϑ (Finsupp.single i 1)) p = 0) : p = 0 := by
  have hA : ∀ a : ι →₀ ℕ, Finsupp.linearCombination ℤ (fun i => ϑ (Finsupp.single i 1))
      (a.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) = ϑ a := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [show (a + b).mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero =
        a.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero + b.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero
        from Finsupp.mapRange_add (fun _ _ => Nat.cast_add _ _) a b, map_add, map_add, ha, hb]
    | single i n =>
      have h1 : (Finsupp.single i n : ι →₀ ℕ) = n • Finsupp.single i 1 :=
        (Finsupp.smul_single_one i n).symm
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single, h1, map_nsmul]
      simp
  set a : ι →₀ ℕ := p.mapRange Int.toNat Int.toNat_zero with ha
  set b : ι →₀ ℕ := (-p).mapRange Int.toNat Int.toNat_zero with hb
  have hpab : p = a.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero -
      b.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero := by
    ext i
    simp [ha, hb, Int.toNat_sub_toNat_neg]
  have hsa : ↑a.support ⊆ I := fun i hi => hp (Finsupp.support_mapRange hi)
  have hsb : ↑b.support ⊆ I := fun i hi => hp (by
    have := Finsupp.support_mapRange hi
    simpa using this)
  have hab : ϑ a = ϑ b := by
    rw [← hA a, ← hA b, ← sub_eq_zero, ← map_sub, ← hpab]
    exact h0
  have := hϑ a b hsa hsb hab
  have hp0 : p = 0 := by
    rw [hpab, this, sub_self]
  exact hp0

/-- Absorbing `ϑ(e_i)`, `i ∈ I`, into a multiple: there is a homomorphism out of `G` taking
`ϑ(e_i)` to `N • c i`. -/
private theorem exists_hom_nsmul [AddGroup.FG G] {I : Set ι} (ϑ : (ι →₀ ℕ) →+ G)
    (hϑ : ∀ a b : ι →₀ ℕ, ↑a.support ⊆ I → ↑b.support ⊆ I → ϑ a = ϑ b → a = b) (c : ι → H) :
    ∃ N : ℕ, 0 < N ∧ ∃ lam : G →+ H, ∀ i ∈ I, lam (ϑ (Finsupp.single i 1)) = N • c i := by
  classical
  let g : ι → G := fun i => ϑ (Finsupp.single i 1)
  let ϑ' : (I →₀ ℤ) →ₗ[ℤ] G := Finsupp.linearCombination ℤ (fun i : I => g i)
  have hinj : Function.Injective ϑ' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 : Finsupp.linearCombination ℤ g (Finsupp.mapDomain Subtype.val p) = 0 := by
      rw [Finsupp.linearCombination_mapDomain]
      exact hp
    have h2 : ↑(Finsupp.mapDomain (Subtype.val : I → ι) p).support ⊆ I := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
      exact i.2
    have h3 := linearCombination_eq_zero ϑ hϑ _ h2 h1
    rw [← Finsupp.mapDomain_zero (f := (Subtype.val : I → ι))] at h3
    exact Finsupp.mapDomain_injective Subtype.val_injective h3
  haveI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  haveI : Finite I := by
    have : LinearIndependent ℤ (fun i : I => g i) :=
      linearIndependent_iff_injective_finsuppLinearCombination.2 hinj
    exact this.finite_of_isNoetherian
  obtain ⟨n, d, g', γ, hd, hspan, hγ⟩ := exists_smith_data (ϑ'.toAddMonoidHom) hinj
  set N : ℕ := ∏ k, d k with hN
  have hNpos : 0 < N := Finset.prod_pos fun k _ => hd k
  let χ₀ : (I →₀ ℤ) →+ H := Finsupp.liftAddHom (fun i : I => zmultiplesHom H (c i))
  let χ : (I →₀ ℤ) →+ H := N • χ₀
  have hx : ∀ k, d k • ((N / d k) • χ₀ (g' k)) = χ (g' k) := by
    intro k
    rw [← mul_smul, Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))]
    rfl
  obtain ⟨ρ, hρ⟩ := exists_hom_of_smith (ϑ'.toAddMonoidHom) d g' γ hspan hγ χ
    (fun k => (N / d k) • χ₀ (g' k)) hx
  refine ⟨N, hNpos, ρ, fun i hi => ?_⟩
  have h1 : ϑ (Finsupp.single i 1) = ϑ'.toAddMonoidHom (Finsupp.single ⟨i, hi⟩ 1) := by
    simp [ϑ', g]
  rw [h1, hρ]
  simp [χ, χ₀]

end Lam

/-- **Absorbing a torus factor.** Let `Q` be a toric monoid over a field `k`, `H` an abelian group,
`I` a set of indices, `θ : ℕ^(ι) → Q` a monoid homomorphism whose group completion is injective on
`ℤ^(I)`, and `c : ι → H`. Then there are `N ≥ 1`, a homomorphism `λ : Qᵍᵖ → H` with
`λ(θ(e_i)) = N • c_i` for `i ∈ I`, and a `k`-algebra automorphism `α` of `k[Q] ⊗_k k[H]` with
`α(χ^q ⊗ χ^h) = χ^q ⊗ χ^{h + λ(q)}`, which maps `𝔞_Q ⊗_k k[H]` onto itself, `𝔞_Q` the ideal of
the toric boundary `∂𝔸_Q`. -/
@[mmp "lem_tzn1_or_sharp_chart_torus_absorption"]
public theorem IsToricAddMonoid.exists_algEquiv_tensorProduct_map_monoidToricBoundary
    {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] [IsToricAddMonoid Q]
    {H : Type v} [AddCommGroup H] {ι : Type*} (I : Set ι) (θ : (ι →₀ ℕ) →+ Q)
    (hθ : ∀ a b : ι →₀ ℕ, ↑a.support ⊆ I → ↑b.support ⊆ I →
      Algebra.GrothendieckAddGroup.of (θ a) = Algebra.GrothendieckAddGroup.of (θ b) → a = b)
    (c : ι → H) :
    ∃ (N : ℕ) (lam : Algebra.GrothendieckAddGroup Q →+ H)
      (α : (AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H) ≃ₐ[k]
        (AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H)),
      0 < N ∧
      (∀ i ∈ I, lam (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1))) = N • c i) ∧
      (∀ (q : Q) (h : H), α (AddMonoidAlgebra.of' k Q q ⊗ₜ AddMonoidAlgebra.of' k H h) =
        AddMonoidAlgebra.of' k Q q ⊗ₜ
          AddMonoidAlgebra.of' k H (h + lam (Algebra.GrothendieckAddGroup.of q))) ∧
      Ideal.map α (Ideal.map
          (Algebra.TensorProduct.includeLeft :
            AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H)
          (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k Q))).inv.hom
            ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩))) =
        Ideal.map
          (Algebra.TensorProduct.includeLeft :
            AddMonoidAlgebra k Q →ₐ[k] AddMonoidAlgebra k Q ⊗[k] AddMonoidAlgebra k H)
          (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k Q))).inv.hom
            ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩)) := by
  classical
  obtain ⟨N, hN, lam, hlam⟩ := exists_hom_nsmul (G := Algebra.GrothendieckAddGroup Q) (I := I)
    ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)
    (fun a b ha hb h => hθ a b ha hb h) c
  obtain ⟨q₀, hq₀⟩ := exists_comap_boundary_ideal_eq_radical k Q
  obtain ⟨r, D, hD⟩ := exists_injective_addMonoidHom_lex Q
  refine ⟨N, lam, twistEquiv (lam.comp Algebra.GrothendieckAddGroup.of), hN, hlam, ?_, ?_⟩
  · intro q h
    rw [twistEquiv_apply, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply, twist_tmul_single]
    rfl
  · rw [hq₀]
    exact map_twistEquiv (fun x hx q => single_mem_radical_of_mem D hD q₀ hx q) _

end MMP
