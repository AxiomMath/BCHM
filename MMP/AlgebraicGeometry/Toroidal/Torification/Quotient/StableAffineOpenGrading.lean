module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
import all MMP.AlgebraicGeometry.Toroidal.Torification.IdealTrivialFreeLocus

/-!
# Gradings of the sections of a stable affine open

Let `T = Spec k[M]` act on a `k`-scheme `X` and let `U ⊆ X` be an affine open which is
`T`-stable, `act⁻¹(U) = pr⁻¹(U)`. Write `R = 𝒪_X(U)` and `R_χ ⊆ R` for the sections homogeneous
of degree `χ`. Then `R = ⨁_χ R_χ` is a graded ring. For an invariant `a ∈ R_0`, the basic open
`D(a) ⊆ U` is again affine and `T`-stable, restriction `R → 𝒪_X(D(a)) = R_a` maps `R_χ` into
`(R_a)_χ`, and `(R_a)_χ` consists of the `z ∈ R_a` with `z a^n = r|_{D(a)}` for some `n ≥ 0` and
some `r ∈ R_χ`.

## Main results

* `homogeneousSections_isInternal_basicOpen_of_stable`: the grading of `𝒪_X(U)` for a `T`-stable
  affine open `U`, and its behaviour on basic opens of invariant sections.

## Implementation notes

* The group is `Spec k[M]` for any field `k` and any commutative monoid `M`, viewed over
  `Spec k`, and the action is a `CategoryTheory.ModObj` structure; `act` is `ModObj.smul` and
  `pr` is `CartesianMonoidalCategory.snd`.
* The graded pieces of `R` are `homogeneousSections χ X U`, the degree-`χ` sections of the action
  on `X` over `U`; no restricted action on `U` is constructed. That `R` is graded is
  `DirectSum.IsInternal` of these pieces together with `SetLike.GradedMonoid`
  (`1 ∈ R_0` and `R_χ R_ψ ⊆ R_{χ + ψ}`).
* The restriction `R → R_a` is the presheaf map along `X.basicOpen a ≤ U`; that it identifies
  `𝒪_X(D(a))` with the localization `R_a` is
  `AlgebraicGeometry.IsAffineOpen.isLocalization_basicOpen`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.2.1
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

private lemma decompose_map_aux' {Ix M' N' S₁ S₂ : Type*} [DecidableEq Ix] [AddCommMonoid M']
    [AddCommMonoid N'] [SetLike S₁ M'] [AddSubmonoidClass S₁ M'] [SetLike S₂ N']
    [AddSubmonoidClass S₂ N']
    (ℳ : Ix → S₁) (𝒩 : Ix → S₂) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (f : M' →+ N')
    (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 i) (x : M') (ψ : Ix) :
    (DirectSum.decompose 𝒩 (f x) ψ : N') = f (DirectSum.decompose ℳ x ψ) := by
  refine DirectSum.Decomposition.inductionOn ℳ
    (motive := fun x => (DirectSum.decompose 𝒩 (f x) ψ : N') = f (DirectSum.decompose ℳ x ψ))
    ?_ ?_ ?_ x
  · simp
  · intro i m
    by_cases h : i = ψ
    · subst h
      rw [DirectSum.decompose_of_mem_same ℳ m.2,
        DirectSum.decompose_of_mem_same 𝒩 (hf i _ m.2)]
    · rw [DirectSum.decompose_of_mem_ne ℳ m.2 h, DirectSum.decompose_of_mem_ne 𝒩 (hf i _ m.2) h,
        map_zero]
  · intro m m' hm hm'
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add]
    simp only [DirectSum.add_apply, AddMemClass.coe_add, map_add]
    rw [hm, hm']

/-- In a graded ring, if `z * u` is homogeneous of degree `χ` for a unit `u` of degree `0`, then
`z` is homogeneous of degree `χ`. -/
private lemma mem_of_mul_mem_of_isUnit {ι A σ : Type*} [DecidableEq ι] [AddCommMonoid ι]
    [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMonoid 𝒜] {u : A} (hu0 : u ∈ 𝒜 0) (hu : IsUnit u) {z : A} {χ : ι}
    (h : z * u ∈ 𝒜 χ) : z ∈ 𝒜 χ := by
  have key : ∀ ψ, (DirectSum.decompose 𝒜 (z * u) ψ : A) =
      (DirectSum.decompose 𝒜 z ψ : A) * u := by
    intro ψ
    exact decompose_map_aux' 𝒜 𝒜 (AddMonoidHom.mulRight u) (fun i x hx => by
      have := SetLike.mul_mem_graded hx hu0
      rwa [add_zero] at this) z ψ
  have hz : DirectSum.decompose 𝒜 z = DirectSum.of (fun i => 𝒜 i) χ (DirectSum.decompose 𝒜 z χ) := by
    ext ψ
    by_cases hψ : ψ = χ
    · subst hψ
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hψ]
      have h1 := key ψ
      rw [DirectSum.decompose_of_mem_ne 𝒜 h (Ne.symm hψ)] at h1
      have h2 : (DirectSum.decompose 𝒜 z ψ : A) = 0 :=
        hu.mul_left_eq_zero.1 (by simpa using h1.symm)
      simpa using h2
  have := (DirectSum.decompose 𝒜).symm_apply_apply z
  rw [hz, DirectSum.decompose_symm_of] at this
  rw [← this]
  exact (DirectSum.decompose 𝒜 z χ).2

/-- The basic open of an invariant section of a stable open is stable. -/
private lemma stable_basicOpen {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {U : X.left.Opens}
    (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U) {a : Γ(X.left, U)}
    (ha : a ∈ homogeneousSections (0 : M) X U) :
    (actL (M := M) X) ⁻¹ᵁ X.left.basicOpen a = (prL (M := M) X) ⁻¹ᵁ X.left.basicOpen a := by
  have h := (mem_iff (M := M) (Y := X) 0 U a).1 ha
  have hc : (AddMonoidAlgebra.of' k M 0) = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  have hc1 : (Gm k M ⊗ X).left.presheaf.map (homOfLE (le_top :
      actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U ≤ ⊤)).op
      ((fst (Gm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M 0))) = 1 := by
    rw [hc]
    erw [map_one, map_one, map_one]
  rw [hc1, one_mul] at h
  rw [Scheme.preimage_basicOpen, Scheme.preimage_basicOpen]
  have h1 := Scheme.basicOpen_res (X := (Gm k M ⊗ X).left) (actL (M := M) X |>.app U a)
    (homOfLE (inf_le_left : actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U ≤ _)).op
  have h2 := Scheme.basicOpen_res (X := (Gm k M ⊗ X).left) (prL (M := M) X |>.app U a)
    (homOfLE (inf_le_right : actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U ≤ _)).op
  have h3 := congrArg (Gm k M ⊗ X).left.basicOpen h
  have b1 := Scheme.basicOpen_le (Gm k M ⊗ X).left (actL (M := M) X |>.app U a)
  have b2 := Scheme.basicOpen_le (Gm k M ⊗ X).left (prL (M := M) X |>.app U a)
  have e1 := inf_eq_right.2 (le_inf b1 (b1.trans hst.le))
  have e2 := inf_eq_right.2 (le_inf (b2.trans hst.ge) b2)
  rw [e1] at h1
  rw [e2] at h2
  rw [← h1, ← h2]
  exact h3

/-- **Gradings of the sections of a stable affine open.** Let `T = Spec k[M]` act on the
`k`-scheme `X` and let `U` be a `T`-stable affine open (`act⁻¹ U = pr⁻¹ U`), `R = Γ(X, U)`,
`R_χ = homogeneousSections χ X U`. Then `R = ⨁_χ R_χ` is a graded ring, and for every invariant
`a ∈ R_0` the basic open `D(a)` is affine and `T`-stable, restriction `R → Γ(X, D(a))` maps `R_χ`
into `Γ(X, D(a))_χ`, and `z ∈ Γ(X, D(a))` is homogeneous of degree `χ` iff
`z a^n = r|_{D(a)}` for some `n` and some `r ∈ R_χ`. -/
@[mmp "lem_tzn1_qt_torific_quotient_charts_stable_grading"]
public theorem homogeneousSections_isInternal_basicOpen_of_stable {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] [DecidableEq M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {U : X.left.Opens} (hU : IsAffineOpen U)
    (hst : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ⁻¹ᵁ U =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ⁻¹ᵁ U) :
    let G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
    -- `R = ⨁_χ R_χ` is a graded ring
    (DirectSum.IsInternal (fun χ : M ↦ homogeneousSections χ X U) ∧
      SetLike.GradedMonoid (fun χ : M ↦ homogeneousSections χ X U)) ∧
    ∀ a ∈ homogeneousSections (0 : M) X U,
      let ρ := X.left.presheaf.map (homOfLE (X.left.basicOpen_le a)).op
      -- `D(a)` is affine and `T`-stable
      IsAffineOpen (X.left.basicOpen a) ∧
      (ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ X.left.basicOpen a =
        (snd G X).left ⁻¹ᵁ X.left.basicOpen a ∧
      -- restriction maps `R_χ` into `(R_a)_χ`
      (∀ (χ : M) (r : Γ(X.left, U)), r ∈ homogeneousSections χ X U →
        ρ r ∈ homogeneousSections χ X (X.left.basicOpen a)) ∧
      -- `(R_a)_χ = {z | z a^n = r|_{D(a)}, r ∈ R_χ}`
      (∀ (χ : M) (z : Γ(X.left, X.left.basicOpen a)),
        z ∈ homogeneousSections χ X (X.left.basicOpen a) ↔
          ∃ n : ℕ, ∃ r ∈ homogeneousSections χ X U, z * ρ a ^ n = ρ r) := by
  classical
  intro G
  obtain ⟨hI, hmul, hone⟩ := isInternal_homogeneousSections (X := X) hU hst
  refine ⟨⟨hI, { one_mem := hone, mul_mem := fun _ _ _ _ hx hy => hmul _ _ _ _ hx hy }⟩, ?_⟩
  intro a ha ρ
  have hD : IsAffineOpen (X.left.basicOpen a) := hU.basicOpen a
  have hstD := stable_basicOpen (M := M) hst ha
  refine ⟨hD, hstD, fun χ r hr =>
    res_mem_homogeneousSections χ X (X.left.basicOpen_le a) hr, ?_⟩
  intro χ z
  have hle : X.left.basicOpen a ≤ U := X.left.basicOpen_le a
  letI : Algebra Γ(X.left, U) Γ(X.left, X.left.basicOpen a) :=
    (X.left.presheaf.map (homOfLE hle).op).hom.toAlgebra
  haveI : IsLocalization.Away a Γ(X.left, X.left.basicOpen a) := hU.isLocalization_basicOpen a
  obtain ⟨hI', hmul', hone'⟩ := isInternal_homogeneousSections (X := X) hD hstD
  let 𝒜 := fun χ : M => homogeneousSections χ X U
  let 𝒜' := fun χ : M => homogeneousSections χ X (X.left.basicOpen a)
  letI D := DirectSum.IsInternal.chooseDecomposition 𝒜 hI
  letI D' := DirectSum.IsInternal.chooseDecomposition 𝒜' hI'
  haveI : SetLike.GradedMonoid 𝒜' :=
    { one_mem := hone', mul_mem := fun _ _ _ _ hx hy => hmul' _ _ _ _ hx hy }
  have hres : ∀ (ψ : M) (s : Γ(X.left, U)), s ∈ homogeneousSections ψ X U →
      ρ s ∈ homogeneousSections ψ X (X.left.basicOpen a) :=
    fun ψ s hs => res_mem_homogeneousSections ψ X hle hs
  have hpow : ∀ n : ℕ, ρ a ^ n ∈ homogeneousSections (0 : M) X (X.left.basicOpen a) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact hone'
    | succ n ihn =>
      rw [pow_succ]
      have := hmul' 0 0 _ _ ihn (hres _ _ ha)
      rwa [add_zero] at this
  have hunit : IsUnit (ρ a) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(X.left, X.left.basicOpen a)) a
  constructor
  · intro hz
    obtain ⟨⟨a', ⟨_, n, rfl⟩⟩, ha'⟩ := IsLocalization.surj (Submonoid.powers a) z
    have ha'' : z * ρ a ^ n = ρ a' := by
      have := ha'
      change z * (X.left.presheaf.map (homOfLE hle).op).hom (a ^ n) =
        (X.left.presheaf.map (homOfLE hle).op).hom a' at this
      rw [map_pow] at this
      exact this
    have hresa : ρ a' ∈ homogeneousSections χ X (X.left.basicOpen a) := by
      rw [← ha'']
      have := hmul' χ 0 _ _ hz (hpow n)
      rwa [add_zero] at this
    have key : ∀ b : Γ(X.left, U),
        ρ ((DirectSum.decompose 𝒜 b χ : 𝒜 χ) : Γ(X.left, U)) =
        ((DirectSum.decompose 𝒜' (ρ b) χ : 𝒜' χ) : Γ(X.left, X.left.basicOpen a)) := by
      intro b
      exact (decompose_map_aux' 𝒜 𝒜' (X.left.presheaf.map (homOfLE hle).op).hom.toAddMonoidHom
        (fun i x hx => hres i x hx) b χ).symm
    refine ⟨n, (DirectSum.decompose 𝒜 a' χ : 𝒜 χ), (DirectSum.decompose 𝒜 a' χ).2, ?_⟩
    rw [ha'', key a', DirectSum.decompose_of_mem_same 𝒜' hresa]
  · rintro ⟨n, r, hr, hzr⟩
    refine mem_of_mul_mem_of_isUnit 𝒜' (hpow n) (hunit.pow n) ?_
    rw [hzr]
    exact hres χ r hr

end MMP

end
