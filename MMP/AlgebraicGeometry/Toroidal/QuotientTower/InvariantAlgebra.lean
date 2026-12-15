module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.GoodQuotient.Defs
public import MMP.AlgebraicGeometry.ProjectiveSpectrum.RelativeProjProjective
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesVertexIdeal
import all MMP.AlgebraicGeometry.Toroidal.Torification.IdealTrivialFreeLocus
import all MMP.AlgebraicGeometry.DiagonalizableAction.StableIdealHomogeneous
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs

/-!
# The graded algebra of invariants of a cobordant blow-up over a good quotient

Let the diagonalizable group `T = Spec k[M]` act on a `k`-scheme `W` (for the `i`-th scheme
`W = W_i` of a cobordant sequence, `T = T_i` and `M = X(T_i)`), let `π : W → Y` be a good quotient
by `T` (`IsGoodQuotient`), and let `σ : W' → W` be the cobordant blow-up (`IsCobordantBlowup`)
along a centre `J = K^{1/d}` whose ideals of sections `J_e` (`weightedSectionIdeal`) are
`T`-stable, with exceptional coordinate `s`, `u = s⁻¹`, and with the lifted action of `T × 𝔾ₘ` on
`W'`. For an affine open `V ⊆ Y` the preimage `π⁻¹(V) = Spec R` is affine and `T`-stable, each
`J_e(R)` is a homogeneous ideal, the Rees algebra `A = ⨁_e J_e(R) u^e` is graded by `M × ℤ` with
pieces `A_{(χ,e)} = J_e(R)_χ u^e`, and the sections `g u^e` of `σ⁻¹(Spec R)` with `g ∈ J_e(R)_χ`
are homogeneous of degree `(χ, e)` for `T × 𝔾ₘ`, so that the action of `T × 𝔾ₘ` on the affine
charts `D(h) = Spec A_h`, `h ∈ A_{(χ,e)}`, `e > 0`, is the one given by the grading of `A_h`. The
invariant subalgebras `𝒜(V) = ⨁_{e ≥ 0} J_e(R)_0 u^e` are the sections over the affine opens of a
quasi-coherent `ℕ`-graded `𝒪_Y`-algebra `𝒜` with `𝒜_0 = 𝒪_Y`.

## Main results

* `IsGoodQuotient.exists_gradedAlgebra_of_isCobordantBlowup`: the graded algebra of invariants `𝒜`
  over the good quotient `Y`, and the gradings over the affine opens of `Y`.

## Implementation notes

* Only the step `σ = σ_{i+1} : W_{i+1} → W_i` of the cobordant sequence enters, through the data of
  `CobordantSequence.snoc`: the `T_i`-stability of the `J_e`, the cobordant blow-up, and the two
  properties of the lifted action (`σ` is equivariant for `T_i × 𝔾ₘ → T_i`, and `a^*(s) = λ⁻¹ s`).
  The torus `T_i` is any monoid object `G` of `Over (Spec k)` identified with `Spec k[M]` by an
  isomorphism of monoid objects `φ` (for `T_i = 𝔾ₘ^i`, `M = ℤ^i`); degrees of sections of `W` are
  taken for the action of `Spec k[M]` through `φ` (`homogeneousSections`), and a character `χ` of
  `Spec k[M]` is the character `χ ∘ φ⁻¹` of `G`.
* The exceptional coordinate is `s = T` in `Γ(W, U)[T;T⁻¹]`, so `g u^e` is `C g * T (-e)`. On `W'`
  the section `g u^e` is the section `y` of `σ⁻¹(π⁻¹ V)` with
  `y s^{max(e,0)} = σ^* g · s^{max(-e,0)}`; it is unique since `s` is a non-zero-divisor, and its
  homogeneity of degree `(χ, e)` is written as in `IsCobordantBlowup`:
  `a^* y = (χ ∘ φ⁻¹ ∘ pr_G)(t) · λ^e · pr^* y`. Homogeneity of the sections of `σ⁻¹(π⁻¹ V)`
  restricts to every `T × 𝔾ₘ`-stable open, in particular to the charts `D(h)`, whose rings of
  sections are the localizations `A_h`.
* The graded algebra `𝒜` is a `SheafOfModules.GradedAlgebra` on `Y` with the three properties that
  make it a relative `Proj` situation (`Stacks.RelativeProj.Situation`: commutativity, vanishing in
  negative degrees, quasi-coherent pieces) and with `𝒜_0 = 𝒪_Y` written as in
  `isGrothendieckProjective_relativeProjToBase`. The identification `𝒜(V) ≅ ⨁_{e ≥ 0} J_e(R)_0 u^e`
  is a family of injective maps `ι V e : 𝒜_e(V) → Γ(W, π⁻¹ V)` with image `J_e(R)_0` (`ι V e x = g`
  meaning `x ↔ g u^e`), additive, `𝒪_Y(V)`-linear through `π^#`, multiplicative, unital, and
  compatible with restriction between affine opens. Since the pieces of `𝒜` are quasi-coherent,
  this compatibility contains the localization statement `𝒜(D(g)) = 𝒜(V)_g`, and
  `π⁻¹(D(g)) = Spec R_g` is `AlgebraicGeometry.Scheme.preimage_basicOpen`; that `𝒪_Y(V) → R_0` is
  an isomorphism is part of `IsGoodQuotient`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090, Thm. principalization (1)
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite Limits

universe u

namespace MMP

section W2

open TensorProduct

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] (A : Type u) [CommRing A]
  [Algebra k A]

private theorem exists_delta'
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))] :
    ∃ δ : A →+* AddMonoidAlgebra k M ⊗[k] A,
      (∀ I : Ideal A,
        I.map ((Scheme.ΓSpecIso (.of A)).inv ≫
          (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := (Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom =
        I.map ((Scheme.ΓSpecIso (.of A)).inv ≫
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom ↔
        I.map δ = I.map
          (Algebra.TensorProduct.includeRight : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A)) ∧
      ∀ (χ : M) (x : Γ(((Spec (.of A)).asOver (Spec (.of k))).left, ⊤)),
        x ∈ homogeneousSections χ ((Spec (.of A)).asOver (Spec (.of k))) ⊤ ↔
          δ ((Scheme.ΓSpecIso (.of A)).hom x) =
            AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (Scheme.ΓSpecIso (.of A)).hom x := by
  let B := AddMonoidAlgebra k M
  let T := B ⊗[k] A
  let e' := pullbackSpecIso k B A
  have hfst : (fst ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left =
      e'.hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] A)) := by
    rw [Over.fst_left]
    show Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) = _
    rw [← pullbackSpecIso_inv_fst, Iso.hom_inv_id_assoc]
  have hsnd : (snd ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left =
      e'.hom ≫
        Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A) : A →+* B ⊗[k] A)) := by
    rw [Over.snd_left]
    show Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) = _
    rw [← pullbackSpecIso_inv_snd, Iso.hom_inv_id_assoc]
  let Θ : Γ(Spec (.of T), ⊤) ⟶ Γ((((Spec (.of B)).asOver (Spec (.of k))) ⊗
      ((Spec (.of A)).asOver (Spec (.of k)))).left, ⊤) := e'.hom.appTop
  have hΘ : Function.Bijective (ConcreteCategory.hom Θ) := by
    have : IsIso Θ := Scheme.Γ.map_isIso e'.hom.op
    exact ConcreteCategory.bijective_of_isIso Θ
  let Λ : T ≃+* Γ((((Spec (.of B)).asOver (Spec (.of k))) ⊗
      ((Spec (.of A)).asOver (Spec (.of k)))).left, ⊤) :=
    ((Scheme.ΓSpecIso (.of T)).symm.commRingCatIsoToRingEquiv).trans
      (RingEquiv.ofBijective (ConcreteCategory.hom Θ) hΘ)
  have hΛ : ∀ t, Λ t = Θ ((Scheme.ΓSpecIso (.of T)).inv t) := fun _ => rfl
  have h1 : ∀ {Q : Scheme.{u}} (f : Spec (.of T) ⟶ Q) (y : Γ(Q, ⊤)),
      (e'.hom ≫ f).appTop y = Θ (f.appTop y) := by
    intro Q f y
    rw [Scheme.Hom.comp_appTop]
    rfl
  have key : ∀ {A'' : CommRingCat.{u}} (φ : A'' ⟶ .of T) (y : A''),
      Λ (φ y) = (e'.hom ≫ Spec.map φ).appTop ((Scheme.ΓSpecIso A'').inv y) := by
    intro A'' φ y
    rw [h1, hΛ]
    congr 1
    exact congr($(Scheme.ΓSpecIso_inv_naturality φ) y)
  have F1 : ∀ y : A, Λ (Algebra.TensorProduct.includeRight y) =
      (snd ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop
        ((Scheme.ΓSpecIso (.of A)).inv y) := by
    intro y
    rw [hsnd]
    exact key (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A) : A →+* B ⊗[k] A)) y
  have F2 : ∀ χ : M, Λ (AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (1 : A)) =
      (fst ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop
        ((Scheme.ΓSpecIso (.of B)).inv (AddMonoidAlgebra.of' k M χ)) := by
    intro χ
    rw [hfst]
    exact key (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] A)) (AddMonoidAlgebra.of' k M χ)
  let aR := ((Scheme.ΓSpecIso (.of A)).inv ≫
          (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := (Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom
  obtain ⟨δ, hδ⟩ : ∃ δ : A →+* T, aR = (Λ : T →+* _).comp δ :=
    ⟨(Λ.symm : _ →+* T).comp aR, by ext y; simp⟩
  refine ⟨δ, fun I => ?_, fun χ x => ?_⟩
  · have hpR : ((Scheme.ΓSpecIso (.of A)).inv ≫
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom =
        (Λ : _ →+* _).comp (Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A).toRingHom := by
      ext y
      exact (F1 y).symm
    exact map_comp_eq_iff Λ δ _ aR _ hδ hpR I
  · refine (mem_aux _ _ _ x).trans ?_
    obtain ⟨a0, rfl⟩ : ∃ a0, x = (Scheme.ΓSpecIso (.of A)).inv a0 :=
      ⟨(Scheme.ΓSpecIso (.of A)).hom x,
        (ConcreteCategory.congr_hom (Iso.hom_inv_id (Scheme.ΓSpecIso (.of A))) x).symm⟩
    have hh : (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv a0) = a0 := by simp
    rw [hh, ← F2, ← F1, ← map_mul]
    have hl : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := (Spec (.of A)).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of A)).inv a0) = Λ (δ a0) := by
      have := DFunLike.congr_fun hδ a0
      exact this
    rw [hl, Λ.injective.eq_iff]
    have : AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (1 : A) *
        Algebra.TensorProduct.includeRight a0 =
        AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] a0 := by
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]
      simp
    rw [this]

end W2

section F1

open TensorProduct

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] [DecidableEq M]
  {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {U : X.left.Opens}

private theorem isAffine_tensor_Xa [Algebra k Γ(X.left, U)] :
    IsAffine ((Gm k M ⊗ Xa X U).left) :=
  letI e : (Gm k M ⊗ Xa X U).left ≅ Spec (.of (AddMonoidAlgebra k M ⊗[k] Γ(X.left, U))) :=
    pullbackSpecIso k (AddMonoidAlgebra k M) Γ(X.left, U)
  IsAffine.of_isIso e.hom

/-- The second projection, as a morphism to `Spec Γ(X, U)`. -/
private noncomputable abbrev prLA [Algebra k Γ(X.left, U)] :
    (Gm k M ⊗ Xa X U).left ⟶ Spec Γ(X.left, U) := (snd (Gm k M) (Xa X U)).left

/-- A stable ideal sheaf has homogeneous sections over a stable affine open. -/
private theorem ideal_eq_span_homogeneousSections (hU : IsAffineOpen U)
    (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U)
    (J : X.left.IdealSheafData)
    (hJ : J.comap (actL (M := M) X) = J.comap (prL (M := M) X)) :
    J.ideal ⟨U, hU⟩ = Ideal.span (⋃ χ : M, (J.ideal ⟨U, hU⟩ : Set Γ(X.left, U)) ∩
      (homogeneousSections χ X U : Set Γ(X.left, U))) := by
  classical
  letI : Algebra k Γ(X.left, U) := (algHom hU).toAlgebra
  have hcomp : hU.fromSpec ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) := fromSpec_comp_hom hU
  letI := modObjA hU hcomp hst
  haveI := isAffine_tensor_Xa (M := M) (X := X) (U := U)
  obtain ⟨δ, h1, h2⟩ := exists_delta' (k := k) (M := M) Γ(X.left, U)
  set I := J.ideal ⟨U, hU⟩ with hI
  have hJ' : (J.comap hU.fromSpec).comap (smulLeft hU hcomp hst) =
      (J.comap hU.fromSpec).comap (prLA (M := M) (X := X) (U := U)) := by
    calc (J.comap hU.fromSpec).comap (smulLeft hU hcomp hst)
        = J.comap (smulLeft hU hcomp hst ≫ hU.fromSpec) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = J.comap ((Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X) := by
          rw [smulLeft_fac hU hcomp hst]
      _ = (J.comap (actL (M := M) X)).comap (Gm k M ◁ ιa hU hcomp).left :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = (J.comap (prL (M := M) X)).comap (Gm k M ◁ ιa hU hcomp).left := by rw [hJ]
      _ = J.comap ((Gm k M ◁ ιa hU hcomp).left ≫ prL (M := M) X) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = J.comap (prLA (M := M) (X := X) (U := U) ≫ hU.fromSpec) := by
          rw [κ_snd hU hcomp]; rfl
      _ = (J.comap hU.fromSpec).comap (prLA (M := M) (X := X) (U := U)) :=
          Scheme.IdealSheafData.comap_comp _ _ _
  have hI0 : (I.map (Scheme.ΓSpecIso Γ(X.left, U)).inv.hom) =
      (J.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    have : I = ((J.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso Γ(X.left, U)).inv.hom :=
      Ideal.ext fun a => mem_ideal_iff hU J a
    rw [this]
    exact Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2 _
  have hstab : I.map ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv ≫
          (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := (Spec (.of Γ(X.left, U))).asOver (Spec (.of k)))).left.appTop).hom =
        I.map ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv ≫
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            ((Spec (.of Γ(X.left, U))).asOver (Spec (.of k)))).left.appTop).hom := by
    have key := congrArg (fun K => K.ideal ⟨⊤, isAffineOpen_top _⟩) hJ'
    simp only at key
    rw [ideal_comap_top (smulLeft hU hcomp hst) (J.comap hU.fromSpec),
      ideal_comap_top (prLA (M := M) (X := X) (U := U)) (J.comap hU.fromSpec), ← hI0,
      Ideal.map_map, Ideal.map_map] at key
    exact key
  have hδ := (h1 I).1 hstab
  obtain ⟨hint, -, -⟩ := isInternal_homogeneousSections (X := X) hU hst
  letI := hint.chooseDecomposition
  have hhom : ∀ (χ : M) (a : Γ(X.left, U)), a ∈ homogeneousSections χ X U →
      δ a = AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] a := by
    intro χ a ha
    have h3 := (h2 χ _).1 ((cmp hU hcomp hst χ a).1 ha)
    have h4 : (Scheme.ΓSpecIso (.of Γ(X.left, U))).hom
        ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv a) = a :=
      ConcreteCategory.congr_hom (Iso.inv_hom_id _) a
    rw [h4] at h3
    exact h3
  refine le_antisymm ?_ (Ideal.span_le.2 (Set.iUnion_subset fun χ => Set.inter_subset_left))
  intro f hf
  have hmem : δ f ∈ I.map (Algebra.TensorProduct.includeRight :
      Γ(X.left, U) →ₐ[k] AddMonoidAlgebra k M ⊗[k] Γ(X.left, U)) :=
    hδ ▸ Ideal.mem_map_of_mem _ hf
  set g : M → Γ(X.left, U) := fun χ =>
    (DirectSum.decompose (fun χ : M => homogeneousSections χ X U) f χ : Γ(X.left, U)) with hg
  have hgH : ∀ χ, g χ ∈ homogeneousSections χ X U := fun χ =>
    (DirectSum.decompose (fun χ : M => homogeneousSections χ X U) f χ).2
  have hsum : ∑ χ ∈ (DirectSum.decompose (fun χ : M => homogeneousSections χ X U) f).support,
      g χ = f := DirectSum.sum_support_decompose _ f
  have hδf : δ f = ∑ χ ∈ (DirectSum.decompose (fun χ : M => homogeneousSections χ X U) f).support,
      AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] g χ := by
    calc δ f = δ (∑ χ ∈ (DirectSum.decompose (fun χ : M => homogeneousSections χ X U) f).support,
          g χ) := by rw [hsum]
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun χ _ => hhom χ _ (hgH χ)
  rw [← hsum]
  refine Ideal.sum_mem _ fun ψ hψ => ?_
  have hψI : g ψ ∈ I := by
    have := coeffs_mem_of_mem_map I hmem ψ
    rw [hδf, map_sum, Finsupp.finset_sum_apply] at this
    simp only [coeffs_tmul_single, one_smul, Finsupp.single_apply] at this
    rwa [Finset.sum_ite_eq' _ ψ g, if_pos hψ] at this
  exact Ideal.subset_span (Set.mem_iUnion.2 ⟨ψ, hψI, hgH ψ⟩)

end F1

section Rees

variable {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M] [DecidableEq M]

private theorem laurent_eq_sum (f : R[T;T⁻¹]) :
    f = ∑ n ∈ f.coeff.support, AddMonoidAlgebra.single n (f.coeff n) := by
  apply AddMonoidAlgebra.coeff_injective
  ext m
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, AddMonoidAlgebra.coeff_single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simpa using h

private theorem rees_mem_mul (J : ℤ → Ideal R) (hJmul : ∀ e f, J e * J f ≤ J (e + f))
    (S : Submodule R R[T;T⁻¹]) (hS : ∀ f, f ∈ S ↔ ∀ e : ℤ, f.coeff (-e) ∈ J e)
    {f g : R[T;T⁻¹]} (hf : f ∈ S) (hg : g ∈ S) : f * g ∈ S := by
  rw [hS] at hf hg ⊢
  intro e
  rw [AddMonoidAlgebra.coeff_mul]
  refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
  show (if m₁ + m₂ = -e then f.coeff m₁ * g.coeff m₂ else 0) ∈ J e
  split_ifs with h
  · have h1 : f.coeff m₁ ∈ J (-m₁) := by simpa using hf (-m₁)
    have h2 : g.coeff m₂ ∈ J (-m₂) := by simpa using hg (-m₂)
    have h3 : J (-m₁) * J (-m₂) ≤ J e := by
      refine (hJmul _ _).trans (le_of_eq ?_)
      congr 1
      omega
    exact h3 (Ideal.mul_mem_mul h1 h2)
  · exact zero_mem _

private theorem rees_mem_adjoin (J : ℤ → Ideal R) (hJ0 : J 0 = ⊤)
    (hJmul : ∀ e f, J e * J f ≤ J (e + f))
    (S : Submodule R R[T;T⁻¹]) (hS : ∀ f, f ∈ S ↔ ∀ e : ℤ, f.coeff (-e) ∈ J e)
    (f : R[T;T⁻¹]) : f ∈ Algebra.adjoin R (S : Set R[T;T⁻¹]) ↔ f ∈ S := by
  refine ⟨fun hf => ?_, fun hf => Algebra.subset_adjoin hf⟩
  let SA : Subalgebra R R[T;T⁻¹] :=
    { carrier := S
      mul_mem' := fun {a b} ha hb => rees_mem_mul J hJmul S hS ha hb
      add_mem' := fun {a b} ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun r => by
        show _ ∈ S
        rw [hS]
        intro e
        have h : (algebraMap R R[T;T⁻¹] r) = AddMonoidAlgebra.single 0 r := rfl
        rw [h, AddMonoidAlgebra.coeff_single_apply]
        split_ifs with h0
        · have : e = 0 := by omega
          subst this
          rw [hJ0]; exact Submodule.mem_top
        · exact zero_mem _ }
  exact (Algebra.adjoin_le (show (S : Set R[T;T⁻¹]) ⊆ SA from fun a ha => ha)) hf

private theorem single_mem_rees (J : ℤ → Ideal R)
    (S : Submodule R R[T;T⁻¹]) (hS : ∀ f, f ∈ S ↔ ∀ e : ℤ, f.coeff (-e) ∈ J e)
    (n : ℤ) (a : R) (ha : a ∈ J (-n)) : (AddMonoidAlgebra.single n a : R[T;T⁻¹]) ∈ S := by
  rw [hS]
  intro e
  rw [AddMonoidAlgebra.coeff_single_apply]
  split_ifs with h
  · have : -n = e := by omega
    rw [← this]; exact ha
  · exact zero_mem _

/-- Every element of a homogeneous ideal is a sum of homogeneous elements of the ideal. -/
private theorem mem_iSup_of_homogeneous (Rχ : M → AddSubgroup R) (hint : DirectSum.IsInternal Rχ)
    (hRmul : ∀ (χ ψ : M) (x y : R), x ∈ Rχ χ → y ∈ Rχ ψ → x * y ∈ Rχ (χ + ψ))
    (I : Ideal R) (hI : I = Ideal.span (⋃ χ, (I : Set R) ∩ (Rχ χ : Set R))) {a : R} (ha : a ∈ I) :
    a ∈ ⨆ χ, (I.toAddSubgroup ⊓ Rχ χ) := by
  set B : AddSubgroup R := ⨆ χ, (I.toAddSubgroup ⊓ Rχ χ) with hB
  have hbase : ∀ χ x, x ∈ (I : Set R) ∩ (Rχ χ : Set R) → x ∈ B := fun χ x hx =>
    (le_iSup (fun χ => I.toAddSubgroup ⊓ Rχ χ) χ) ⟨hx.1, hx.2⟩
  have htop : ∀ r : R, r ∈ ⨆ χ, Rχ χ := by
    intro r
    obtain ⟨d, hd⟩ := hint.2 r
    have key : ∀ d : DirectSum M (fun i => ↥(Rχ i)), DirectSum.coeAddMonoidHom Rχ d ∈ ⨆ χ, Rχ χ := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => simp
      | of i x =>
        rw [DirectSum.coeAddMonoidHom_of]
        exact (le_iSup Rχ i) x.2
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    rw [← hd]; exact key d
  have hmulB : ∀ (r x : R), x ∈ B → r * x ∈ B := by
    intro r x hx
    refine AddSubgroup.iSup_induction (fun χ => I.toAddSubgroup ⊓ Rχ χ)
      (C := fun x => r * x ∈ B) hx ?_ (by simp) ?_
    · intro χ x hx
      refine AddSubgroup.iSup_induction Rχ (C := fun r => r * x ∈ B) (htop r) ?_ (by simp) ?_
      · intro ψ r hr
        exact hbase (ψ + χ) _ ⟨I.mul_mem_left r hx.1, hRmul ψ χ r x hr hx.2⟩
      · intro r s hr hs
        rw [add_mul]; exact add_mem hr hs
    · intro x y hx hy
      rw [mul_add]; exact add_mem hx hy
  rw [hI] at ha
  refine Submodule.span_induction (p := fun a _ => a ∈ B) ?_ (zero_mem _) ?_ ?_ ha
  · intro x hx
    obtain ⟨χ, hχ⟩ := Set.mem_iUnion.1 hx
    exact hbase χ x hχ
  · intro x y _ _ hx hy; exact add_mem hx hy
  · intro r x _ hx
    exact hmulB r x hx

private theorem rees_graded (Rχ : M → AddSubgroup R) (hint : DirectSum.IsInternal Rχ)
    (hRmul : ∀ (χ ψ : M) (x y : R), x ∈ Rχ χ → y ∈ Rχ ψ → x * y ∈ Rχ (χ + ψ))
    (hR1 : (1 : R) ∈ Rχ 0) (J : ℤ → Ideal R) (hJ0 : J 0 = ⊤)
    (hJmul : ∀ e f, J e * J f ≤ J (e + f))
    (hJhom : ∀ e, J e = Ideal.span (⋃ χ, (J e : Set R) ∩ (Rχ χ : Set R)))
    (S : Submodule R R[T;T⁻¹]) (hS : ∀ f, f ∈ S ↔ ∀ e : ℤ, f.coeff (-e) ∈ J e) :
    let A := Algebra.adjoin R (S : Set R[T;T⁻¹])
    let piece : M × ℤ → AddSubgroup A := fun χe =>
      (((J χe.2).toAddSubgroup ⊓ Rχ χe.1).map
        ((AddMonoidHom.mulRight (T (-χe.2))).comp (C : R →+* R[T;T⁻¹]).toAddMonoidHom)).comap
        A.val.toRingHom.toAddMonoidHom
    DirectSum.IsInternal piece ∧ SetLike.GradedMonoid piece := by
  intro A piece
  have hA : ∀ f, f ∈ A ↔ f ∈ S := rees_mem_adjoin J hJ0 hJmul S hS
  have memPiece : ∀ (i : M × ℤ) (x : A), x ∈ piece i ↔
      ∃ g, g ∈ J i.2 ∧ g ∈ Rχ i.1 ∧ (x : R[T;T⁻¹]) = C g * T (-i.2) := by
    intro i x
    simp only [piece, AddSubgroup.mem_comap, AddSubgroup.mem_map, AddSubgroup.mem_inf]
    constructor
    · rintro ⟨g, ⟨hg1, hg2⟩, hg⟩
      exact ⟨g, hg1, hg2, hg.symm⟩
    · rintro ⟨g, hg1, hg2, hg⟩
      exact ⟨g, ⟨hg1, hg2⟩, hg.symm⟩
  have hmonoS : ∀ (e : ℤ) (g : R), g ∈ J e → (C g * T (-e) : R[T;T⁻¹]) ∈ S := by
    intro e g hg
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    exact single_mem_rees J S hS (-e) g (by simpa using hg)
  refine ⟨?_, ?_⟩
  · -- independence
    have hindep : iSupIndep piece := by
      intro i
      rw [disjoint_iff, AddSubgroup.eq_bot_iff_forall]
      intro x hx
      obtain ⟨hx1, hx2⟩ := AddSubgroup.mem_inf.1 hx
      obtain ⟨g, hgJ, hgR, hxg⟩ := (memPiece i x).1 hx1
      let φ : A →+ R := (Finsupp.applyAddHom (-i.2)).comp
        ((AddMonoidAlgebra.coeffAddEquiv (R := R) (M := ℤ)).toAddMonoidHom.comp
          A.val.toRingHom.toAddMonoidHom)
      have hφx : φ x = g := by
        change (x : R[T;T⁻¹]).coeff (-i.2) = g
        rw [hxg, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply,
          if_pos rfl]
      have hφ : ∀ j : M × ℤ, j ≠ i → ∀ y ∈ piece j, φ y ∈ ⨆ ψ ∈ {ψ | ψ ≠ i.1}, Rχ ψ := by
        intro j hj y hy
        obtain ⟨g', hg'J, hg'R, hyg⟩ := (memPiece j y).1 hy
        have : φ y = if -j.2 = -i.2 then g' else 0 := by
          change (y : R[T;T⁻¹]).coeff (-i.2) = _
          rw [hyg, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]
        rw [this]
        split_ifs with h
        · have hj2 : j.2 = i.2 := by omega
          have hj1 : j.1 ≠ i.1 := fun h1 => hj (Prod.ext h1 hj2)
          exact (le_iSup₂ (f := fun ψ (_ : ψ ∈ {ψ | ψ ≠ i.1}) => Rχ ψ) j.1 hj1) hg'R
        · exact zero_mem _
      have hmem : φ x ∈ ⨆ ψ ∈ {ψ | ψ ≠ i.1}, Rχ ψ := by
        have hle : (⨆ (j) (_ : j ≠ i), piece j) ≤
            (⨆ ψ ∈ {ψ | ψ ≠ i.1}, Rχ ψ).comap φ := by
          refine iSup₂_le fun j hj y hy => ?_
          exact hφ j hj y hy
        exact hle hx2
      have hdis := (hint.addSubgroup_iSupIndep) i.1
      have hg0 : g = 0 := by
        have : g ∈ Rχ i.1 ⊓ ⨆ ψ ∈ {ψ | ψ ≠ i.1}, Rχ ψ := ⟨hgR, hφx ▸ hmem⟩
        have h2 := hdis.le_bot this
        simpa using h2
      have : (x : R[T;T⁻¹]) = 0 := by rw [hxg, hg0]; simp
      exact Subtype.ext this
    have htop : iSup piece = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨f, hf⟩ -
      have hfS : f ∈ S := (hA f).1 hf
      have hcn : ∀ n : ℤ, f.coeff n ∈ J (-n) := fun n => by simpa using (hS f).1 hfS (-n)
      have hsingle : ∀ n : ℤ, (AddMonoidAlgebra.single n (f.coeff n) : R[T;T⁻¹]) ∈ A :=
        fun n => (hA _).2 (single_mem_rees J S hS n _ (hcn n))
      have hsum : (⟨f, hf⟩ : A) = ∑ n ∈ f.coeff.support, (⟨_, hsingle n⟩ : A) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finset_sum]
        exact laurent_eq_sum f
      rw [hsum]
      refine AddSubgroup.sum_mem _ fun n _ => ?_
      have hB := mem_iSup_of_homogeneous Rχ hint hRmul (J (-n)) (hJhom (-n)) (hcn n)
      have key := AddSubgroup.iSup_induction (fun χ => (J (-n)).toAddSubgroup ⊓ Rχ χ)
        (C := fun a => ∃ h : (AddMonoidAlgebra.single n a : R[T;T⁻¹]) ∈ A,
          (⟨_, h⟩ : A) ∈ iSup piece) hB ?_ ?_ ?_
      · obtain ⟨h, hh⟩ := key
        exact hh
      · intro χ a ha
        have h : (AddMonoidAlgebra.single n a : R[T;T⁻¹]) ∈ A :=
          (hA _).2 (single_mem_rees J S hS n a ha.1)
        refine ⟨h, ?_⟩
        refine (le_iSup piece (χ, -n)) ((memPiece (χ, -n) _).2 ⟨a, ha.1, ha.2, ?_⟩)
        simp only [neg_neg]
        exact LaurentPolynomial.single_eq_C_mul_T a n
      · refine ⟨?_, ?_⟩
        · simp only [AddMonoidAlgebra.single_zero]; exact zero_mem _
        · have : (⟨_, (zero_mem A : (0 : R[T;T⁻¹]) ∈ A)⟩ : A) = 0 := rfl
          simp only [AddMonoidAlgebra.single_zero]
          exact zero_mem _
      · rintro a b ⟨h1, h1'⟩ ⟨h2, h2'⟩
        have h : (AddMonoidAlgebra.single n (a + b) : R[T;T⁻¹]) ∈ A := by
          rw [AddMonoidAlgebra.single_add]; exact add_mem h1 h2
        refine ⟨h, ?_⟩
        have : (⟨_, h⟩ : A) = ⟨_, h1⟩ + ⟨_, h2⟩ := Subtype.ext (AddMonoidAlgebra.single_add _ _ _)
        rw [this]; exact add_mem h1' h2'
    have hiZ := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (R := ℤ)
      (A := fun i => AddSubgroup.toIntSubmodule (piece i))
      (hindep.map_orderIso AddSubgroup.toIntSubmodule) (by
        rw [show (⨆ i, AddSubgroup.toIntSubmodule (piece i)) =
          AddSubgroup.toIntSubmodule (⨆ i, piece i) from (OrderIso.map_iSup _ _).symm, htop]
        rfl)
    exact hiZ
  · refine { one_mem := ?_, mul_mem := ?_ }
    · refine (memPiece 0 1).2 ⟨1, ?_, hR1, ?_⟩
      · rw [show ((0 : M × ℤ).2) = 0 from rfl, hJ0]; exact Submodule.mem_top
      · simp
    · intro i j gi gj hgi hgj
      obtain ⟨g, hgJ, hgR, hg⟩ := (memPiece i gi).1 hgi
      obtain ⟨g', hgJ', hgR', hg'⟩ := (memPiece j gj).1 hgj
      refine (memPiece (i + j) (gi * gj)).2 ⟨g * g', ?_, hRmul _ _ _ _ hgR hgR', ?_⟩
      · exact hJmul _ _ (Ideal.mul_mem_mul hgJ hgJ')
      · rw [Subalgebra.coe_mul, hg, hg']
        simp only [Prod.snd_add, map_mul, neg_add]
        rw [LaurentPolynomial.T_add]
        ring

end Rees

section Q1

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {Xo : Over (Spec (.of k))} [ModObj (Gm k M) Xo]

private theorem of'_zero_eq_one' :
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M 0) = 1 := by
  have : AddMonoidAlgebra.of' k M 0 = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  rw [this]
  simp

/-- Invariance of a section, in the form `a^* x = pr^* x` on `a⁻¹W ∩ pr⁻¹W`. -/
private theorem mem_homSec_zero_iff (W : Xo.left.Opens) (s : Γ(Xo.left, W)) :
    s ∈ homogeneousSections (0 : M) Xo W ↔
      Scheme.Hom.appLE (actL (M := M) Xo) W (actL (M := M) Xo ⁻¹ᵁ W ⊓ prL (M := M) Xo ⁻¹ᵁ W)
        inf_le_left s =
      Scheme.Hom.appLE (prL (M := M) Xo) W (actL (M := M) Xo ⁻¹ᵁ W ⊓ prL (M := M) Xo ⁻¹ᵁ W)
        inf_le_right s := by
  rw [mem_iff]
  have : (Gm k M ⊗ Xo).left.presheaf.map (homOfLE (le_top :
          actL (M := M) Xo ⁻¹ᵁ W ⊓ prL (M := M) Xo ⁻¹ᵁ W ≤ ⊤)).op
        ((fst (Gm k M) Xo).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M 0))) = 1 := by
    have e1 : (fst (Gm k M) Xo).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M 0)) = 1 := by
      rw [of'_zero_eq_one']
      exact map_one (Scheme.Hom.appTop (fst (Gm k M) Xo).left).hom
    rw [e1]
    exact map_one _
  rw [this, one_mul]

end Q1

section QJ

variable {X : Scheme.{u}}

/-- `s ∈ Γ(X, W)` lies in the ideal sheaf `I` over `W`: its restriction to every affine open
inside `W` lies in the ideal of that affine open. -/
private def InJ (I : X.IdealSheafData) (W : X.Opens) (s : Γ(X, W)) : Prop :=
  ∀ (U : X.affineOpens) (h : U.1 ≤ W), X.presheaf.map (homOfLE h).op s ∈ I.ideal U

private theorem InJ.add {I : X.IdealSheafData} {W : X.Opens} {s t : Γ(X, W)} (hs : InJ I W s)
    (ht : InJ I W t) : InJ I W (s + t) := fun U h => by
  rw [map_add]; exact add_mem (hs U h) (ht U h)

private theorem InJ.zero (I : X.IdealSheafData) (W : X.Opens) : InJ I W 0 := fun U h => by
  rw [map_zero]; exact zero_mem _

private theorem InJ.neg {I : X.IdealSheafData} {W : X.Opens} {s : Γ(X, W)} (hs : InJ I W s) :
    InJ I W (-s) := fun U h => by
  rw [map_neg]; exact neg_mem (hs U h)

private theorem InJ.mul_left {I : X.IdealSheafData} {W : X.Opens} {s : Γ(X, W)} (r : Γ(X, W))
    (hs : InJ I W s) : InJ I W (r * s) := fun U h => by
  rw [map_mul]; exact Ideal.mul_mem_left _ _ (hs U h)

private theorem InJ.res {I : X.IdealSheafData} {W W' : X.Opens} (h : W' ≤ W) {s : Γ(X, W)}
    (hs : InJ I W s) : InJ I W' (X.presheaf.map (homOfLE h).op s) := fun U hU => by
  have := hs U (hU.trans h)
  rw [← CommRingCat.comp_apply, ← Functor.map_comp] at *
  exact this

private theorem InJ.mul {I J K : X.IdealSheafData} (hIJ : I * J ≤ K) {W : X.Opens}
    {s t : Γ(X, W)} (hs : InJ I W s) (ht : InJ J W t) : InJ K W (s * t) := fun U h => by
  rw [map_mul]
  exact hIJ U (Ideal.mul_mem_mul (hs U h) (ht U h))

private theorem InJ.of_top {I : X.IdealSheafData} (hI : I = ⊤) (W : X.Opens) (s : Γ(X, W)) :
    InJ I W s := fun U h => by
  subst hI
  rw [Scheme.IdealSheafData.ideal_top]; trivial

/-- For an affine open, `InJ` is membership in the ideal of sections. -/
private theorem inJ_iff_of_affine (I : X.IdealSheafData) (U : X.affineOpens) (s : Γ(X, U.1)) :
    InJ I U.1 s ↔ s ∈ I.ideal U := by
  constructor
  · intro h
    have := h U le_rfl
    simpa using this
  · intro h V hV
    exact I.ideal_le_comap_ideal hV h

/-- `InJ` is local on the open. -/
private theorem InJ.of_cover {ι : Type*} {I : X.IdealSheafData} {V : X.Opens} (W : ι → X.Opens)
    (hle : ∀ i, W i ≤ V) (hcov : V ≤ iSup W)
    {s : Γ(X, V)}
    (hs : ∀ i, InJ I (W i) (X.presheaf.map (homOfLE (hle i)).op s)) :
    InJ I V s := by
  intro U hU
  refine Scheme.IdealSheafData.mem_of_forall_mem_basicOpen (S := fun _ => True)
    (J := fun U => I.ideal U) (fun _ _ _ => trivial)
    (fun U V h _ _ => I.map_ideal h) (V := U) trivial _ ?_
  intro x hx
  have hxW : (x : X) ∈ iSup W := hcov (hU hx)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hxW
  obtain ⟨f, hfle, hxf⟩ := U.2.exists_basicOpen_le (V := W i) ⟨x, hi⟩ hx
  refine ⟨f, hxf, ?_⟩
  have h1 := hs i (X.affineBasicOpen f) (by simpa using hfle)
  rw [← CommRingCat.comp_apply, ← Functor.map_comp] at h1 ⊢
  exact h1

end QJ

section QH

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {Xo : Over (Spec (.of k))} [ModObj (Gm k M) Xo]

private theorem homSec0_mul {W : Xo.left.Opens} {s t : Γ(Xo.left, W)}
    (hs : s ∈ homogeneousSections (0 : M) Xo W) (ht : t ∈ homogeneousSections (0 : M) Xo W) :
    s * t ∈ homogeneousSections (0 : M) Xo W := by
  rw [mem_homSec_zero_iff] at *
  rw [map_mul, map_mul, hs, ht]

private theorem homSec0_one (W : Xo.left.Opens) : (1 : Γ(Xo.left, W)) ∈
    homogeneousSections (0 : M) Xo W := by
  rw [mem_homSec_zero_iff, map_one, map_one]

private theorem pull_mem_homSec0 {Y : Scheme.{u}} (π : Xo.left ⟶ Y)
    (hπ : actL (M := M) Xo ≫ π = prL (M := M) Xo ≫ π) (V : Y.Opens) (r : Γ(Y, V)) :
    π.app V r ∈ homogeneousSections (0 : M) Xo (π ⁻¹ᵁ V) := by
  rw [mem_homSec_zero_iff]
  have e2a : (actL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ prL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V)) ≤
      actL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V) := inf_le_left
  have e2p : (actL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ prL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V)) ≤
      prL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V) := inf_le_right
  have h1 := congr($(Scheme.Hom.appLE_comp_appLE (actL (M := M) Xo) π V (π ⁻¹ᵁ V) _
    le_rfl e2a) r)
  have h2 := congr($(Scheme.Hom.appLE_comp_appLE (prL (M := M) Xo) π V (π ⁻¹ᵁ V) _
    le_rfl e2p) r)
  rw [Scheme.Hom.app_eq_appLE]
  refine (h1.trans ?_).trans h2.symm
  exact congr($(appLE_congr_hom hπ V _ _ _) r)

private theorem appLE_res {P Q : Scheme.{u}} (f : P ⟶ Q) {W W' : Q.Opens} {O O' : P.Opens}
    (hW : W' ≤ W) (hO : O' ≤ O) (e : O ≤ f ⁻¹ᵁ W) (e' : O' ≤ f ⁻¹ᵁ W') (s : Γ(Q, W)) :
    Scheme.Hom.appLE f W' O' e' (Q.presheaf.map (homOfLE hW).op s) =
      P.presheaf.map (homOfLE hO).op (Scheme.Hom.appLE f W O e s) := by
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  rw [app_res f hW s, res_res, res_res]

private theorem homSec0_of_iSup {Y : Scheme.{u}} (π : Xo.left ⟶ Y)
    (hπ : actL (M := M) Xo ≫ π = prL (M := M) Xo ≫ π) {ι : Type*} (V : ι → Y.Opens)
    {s : Γ(Xo.left, π ⁻¹ᵁ iSup V)}
    (hs : ∀ i, Xo.left.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π (le_iSup V i))).op s ∈
      homogeneousSections (0 : M) Xo (π ⁻¹ᵁ V i)) :
    s ∈ homogeneousSections (0 : M) Xo (π ⁻¹ᵁ iSup V) := by
  rw [mem_homSec_zero_iff]
  refine TopCat.Presheaf.section_ext (Gm k M ⊗ Xo).left.sheaf _ _ _ (fun z hz => ?_)
  have hzz : π (actL (M := M) Xo z) ∈ iSup V := hz.1
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hzz
  have hπz : π (prL (M := M) Xo z) = π (actL (M := M) Xo z) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hπ]
  have hzi : z ∈ actL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V i) ⊓ prL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V i) :=
    ⟨hi, by show π (prL (M := M) Xo z) ∈ V i; rw [hπz]; exact hi⟩
  have hle : (actL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V i) ⊓ prL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V i)) ≤
      (actL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ iSup V) ⊓ prL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ iSup V)) :=
    inf_le_inf (Scheme.Hom.preimage_mono _ (Scheme.Hom.preimage_mono _ (le_iSup V i)))
      (Scheme.Hom.preimage_mono _ (Scheme.Hom.preimage_mono _ (le_iSup V i)))
  have hsi := (mem_homSec_zero_iff _ _).1 (hs i)
  have hWi : π ⁻¹ᵁ V i ≤ π ⁻¹ᵁ iSup V := Scheme.Hom.preimage_mono π (le_iSup V i)
  have hA := appLE_res (actL (M := M) Xo) hWi hle inf_le_left inf_le_left s
  have hB := appLE_res (prL (M := M) Xo) hWi hle inf_le_right inf_le_right s
  have g1 := TopCat.Presheaf.germ_res_apply (Gm k M ⊗ Xo).left.presheaf (homOfLE hle) z hzi
    (Scheme.Hom.appLE (actL (M := M) Xo) (π ⁻¹ᵁ iSup V) _ inf_le_left s)
  have g2 := TopCat.Presheaf.germ_res_apply (Gm k M ⊗ Xo).left.presheaf (homOfLE hle) z hzi
    (Scheme.Hom.appLE (prL (M := M) Xo) (π ⁻¹ᵁ iSup V) _ inf_le_right s)
  have hgerm := congrArg (ConcreteCategory.hom
    ((Gm k M ⊗ Xo).left.presheaf.germ (actL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V i) ⊓
      prL (M := M) Xo ⁻¹ᵁ (π ⁻¹ᵁ V i)) z hzi)) (hA.symm.trans (hsi.trans hB))
  exact g1.symm.trans (hgerm.trans g2)

end QH

section QS

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {Xo : Over (Spec (.of k))} [ModObj (Gm k M) Xo] {Y : Scheme.{u}}

/-- `Γ(X, π⁻¹V)` is a `Γ(Y, V)`-algebra through `π^#`. -/
private noncomputable instance algPi (π : Xo.left ⟶ Y) (V : Y.Opens) :
    Algebra Γ(Y, V) Γ(Xo.left, π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra

private theorem smul_def' (π : Xo.left ⟶ Y) (V : Y.Opens) (r : Γ(Y, V)) (s : Γ(Xo.left, π ⁻¹ᵁ V)) :
    r • s = π.app V r * s := rfl

variable (π : Xo.left ⟶ Y) (K : Xo.left.IdealSheafData) (d : ℕ)
  (hπ : actL (M := M) Xo ≫ π = prL (M := M) Xo ≫ π)

/-- The sections `(J_e ∩ R_0)(π⁻¹ V)` as a `Γ(Y, V)`-submodule. -/
private noncomputable def secSub (e : ℤ) (V : Y.Opens) : Submodule Γ(Y, V) Γ(Xo.left, π ⁻¹ᵁ V) where
  carrier := {s | InJ (weightedSectionIdeal K d e) (π ⁻¹ᵁ V) s ∧
    s ∈ homogeneousSections (0 : M) Xo (π ⁻¹ᵁ V)}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨InJ.zero _ _, zero_mem _⟩
  smul_mem' := fun r s hs => ⟨by rw [smul_def']; exact hs.1.mul_left _,
    by rw [smul_def']; exact homSec0_mul (pull_mem_homSec0 π hπ V r) hs.2⟩

private theorem mem_secSub (e : ℤ) (V : Y.Opens) (s : Γ(Xo.left, π ⁻¹ᵁ V)) :
    s ∈ secSub π K d hπ e V ↔ InJ (weightedSectionIdeal K d e) (π ⁻¹ᵁ V) s ∧
      s ∈ homogeneousSections (0 : M) Xo (π ⁻¹ᵁ V) := Iff.rfl

private theorem res_mem_secSub (e : ℤ) {V V' : Y.Opens} (h : V' ≤ V) {s : Γ(Xo.left, π ⁻¹ᵁ V)}
    (hs : s ∈ secSub π K d hπ e V) :
    Xo.left.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op s ∈ secSub π K d hπ e V' :=
  ⟨hs.1.res _, res_mem_homogeneousSections _ Xo _ hs.2⟩

private noncomputable def secRes (e : ℤ) {V V' : Y.Opens} (h : V' ≤ V) :
    secSub π K d hπ e V →+ secSub π K d hπ e V' where
  toFun s := ⟨Xo.left.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op s.1,
    res_mem_secSub π K d hπ e h s.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private noncomputable def secPresheafAb (e : ℤ) : TopCat.Presheaf AddCommGrpCat.{u} Y where
  obj V := AddCommGrpCat.of (secSub π K d hπ e V.unop)
  map i := AddCommGrpCat.ofHom (secRes π K d hπ e (leOfHom i.unop))
  map_id V := by
    ext s
    change Xo.left.presheaf.map _ s.1 = s.1
    have : (homOfLE (Scheme.Hom.preimage_mono π (leOfHom (𝟙 V).unop))) = 𝟙 _ := rfl
    rw [this, op_id, Xo.left.presheaf.map_id]; rfl
  map_comp f g := by
    ext s
    change Xo.left.presheaf.map _ s.1 = Xo.left.presheaf.map _ (Xo.left.presheaf.map _ s.1)
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

private theorem isSheaf_secPresheafAb (e : ℤ) : (secPresheafAb π K d hπ e).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hcomp : TopCat.Presheaf.IsCompatible Xo.left.sheaf.obj (fun i => π ⁻¹ᵁ U i)
      (fun i => (sf i).1) := by
    intro i j
    exact congrArg Subtype.val (hsf i j)
  obtain ⟨s, hs, huniq⟩ := TopCat.Sheaf.existsUnique_gluing' Xo.left.sheaf
    (fun i => π ⁻¹ᵁ U i) (π ⁻¹ᵁ iSup U)
    (fun i => homOfLE (Scheme.Hom.preimage_mono π (le_iSup U i)))
    (by rw [Scheme.Hom.preimage_iSup]) (fun i => (sf i).1) hcomp
  have hsmem : s ∈ secSub π K d hπ e (iSup U) := by
    refine ⟨InJ.of_cover (fun i => π ⁻¹ᵁ U i)
      (fun i => Scheme.Hom.preimage_mono π (le_iSup U i))
      (by rw [Scheme.Hom.preimage_iSup]) ?_, homSec0_of_iSup π hπ U ?_⟩
    · intro i
      exact Eq.mpr (congrArg (InJ (weightedSectionIdeal K d e) (π ⁻¹ᵁ U i)) (hs i)) (sf i).2.1
    · intro i
      exact Eq.mpr (congrArg (fun t => t ∈ homogeneousSections (0 : M) Xo (π ⁻¹ᵁ U i)) (hs i))
        (sf i).2.2
  refine ⟨⟨s, hsmem⟩, ?_, ?_⟩
  · intro i; apply Subtype.ext; exact hs i
  · intro t ht
    apply Subtype.ext
    apply huniq
    intro i; exact congrArg Subtype.val (ht i)

private noncomputable instance secModuleInst (e : ℤ) (U : Y.Opensᵒᵖ) :
    Module (Y.ringCatSheaf.obj.obj U) ((secPresheafAb π K d hπ e).obj U) :=
  inferInstanceAs (Module Γ(Y, U.unop) (secSub π K d hπ e U.unop))

/-- The `𝒪_Y`-module `(π_* J_e)^T`, with `e`-th graded piece of the algebra of invariants. -/
private noncomputable def secModule (e : ℤ) : Y.Modules where
  val := PresheafOfModules.ofPresheaf (secPresheafAb π K d hπ e) (fun U V f r m => by
    apply Subtype.ext
    change Xo.left.presheaf.map _ (π.app U.unop r * m.1) =
      π.app V.unop (Y.presheaf.map f r) * Xo.left.presheaf.map _ m.1
    rw [map_mul]
    exact congrArg (· * _) (app_res π (leOfHom f.unop) r).symm)
  isSheaf := isSheaf_secPresheafAb π K d hπ e

end QS

section QQ

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] [DecidableEq M]
  {Xo : Over (Spec (.of k))} [ModObj (Gm k M) Xo] {Y : Scheme.{u}}
  (π : Xo.left ⟶ Y) [IsAffineHom π] (K : Xo.left.IdealSheafData) (d : ℕ)
  (hπ : actL (M := M) Xo ≫ π = prL (M := M) Xo ≫ π)

private theorem homSec0_pow {W : Xo.left.Opens} {s : Γ(Xo.left, W)}
    (hs : s ∈ homogeneousSections (0 : M) Xo W) (n : ℕ) :
    s ^ n ∈ homogeneousSections (0 : M) Xo W := by
  induction n with
  | zero => rw [pow_zero]; exact homSec0_one W
  | succ n ih => rw [pow_succ]; exact homSec0_mul ih hs

/-- The preimage of the basic open `D(a)` is the basic open of `π^* a`. -/
private theorem preimage_basicOpen_le {V : Y.Opens} (a : Γ(Y, V)) :
    π ⁻¹ᵁ Y.basicOpen a ≤ π ⁻¹ᵁ V := Scheme.Hom.preimage_mono π (Y.basicOpen_le a)

private theorem loc_surj {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (c : R)
    [IsLocalization.Away c S] (I : Ideal R) (H : Submonoid R) (hc : c ∈ H) (ψ : S)
    (hψI : ψ ∈ I.map (algebraMap R S)) (n : ℕ) (r : R) (hr : r ∈ H)
    (hrψ : algebraMap R S r = ψ * algebraMap R S c ^ n) :
    ∃ (N : ℕ) (φ : R), φ ∈ I ∧ φ ∈ H ∧ algebraMap R S φ = algebraMap R S c ^ N * ψ := by
  obtain ⟨⟨⟨j, hjJ⟩, ⟨_, m, rfl⟩⟩, hj⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers c) S).1 hψI
  have hjρ : ψ * algebraMap R S c ^ m = algebraMap R S j := by
    simpa [map_pow] using hj
  have hdiff : algebraMap R S (r * c ^ m) = algebraMap R S (j * c ^ n) := by
    rw [map_mul, map_mul, map_pow, map_pow, hrψ, ← hjρ]
    ring
  obtain ⟨⟨_, L, rfl⟩, hL⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers c) S).1 hdiff
  have hL' : c ^ L * (r * c ^ m) = c ^ L * (j * c ^ n) := hL
  refine ⟨L + n + m, c ^ L * (r * c ^ m), ?_, ?_, ?_⟩
  · rw [hL']
    exact I.mul_mem_left _ (I.mul_mem_right _ hjJ)
  · exact H.mul_mem (H.pow_mem hc L) (H.mul_mem hr (H.pow_mem hc m))
  · rw [map_mul, map_mul, map_pow, map_pow, hrψ]
    ring

/-- The invariant sections as a submonoid. -/
private noncomputable def homSec0Monoid (W : Xo.left.Opens) : Submonoid Γ(Xo.left, W) where
  carrier := homogeneousSections (0 : M) Xo W
  mul_mem' := fun ha hb => homSec0_mul ha hb
  one_mem' := homSec0_one W

/-- Surjectivity part of the localization of the invariant sections of `J_e`. -/
private theorem secSub_surj (e : ℤ) {V : Y.Opens} (hV : IsAffineOpen V) (a : Γ(Y, V))
    (ψ : secSub π K d hπ e (Y.basicOpen a)) :
    ∃ (n : ℕ) (φ : secSub π K d hπ e V),
      Xo.left.presheaf.map (homOfLE (preimage_basicOpen_le π a)).op φ.1 =
        (Xo.left.presheaf.map (homOfLE (preimage_basicOpen_le π a)).op (π.app V a)) ^ n * ψ.1 := by
  have hU : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  have hD : IsAffineOpen (Y.basicOpen a) := hV.basicOpen a
  have hU' : IsAffineOpen (π ⁻¹ᵁ Y.basicOpen a) := hD.preimage π
  have hle := preimage_basicOpen_le π a
  have heq : π ⁻¹ᵁ Y.basicOpen a = Xo.left.basicOpen (π.app V a) := Scheme.preimage_basicOpen π a
  letI : Algebra Γ(Xo.left, π ⁻¹ᵁ V) Γ(Xo.left, π ⁻¹ᵁ Y.basicOpen a) :=
    (Xo.left.presheaf.map (homOfLE hle).op).hom.toAlgebra
  haveI := hU.isLocalization_of_eq_basicOpen (π.app V a) (homOfLE hle) heq
  obtain ⟨n, r, hr, hrres⟩ := exists_homogeneous_of_basicOpen π hπ hV a
    (pull_mem_homSec0 π hπ V a) 0 ψ.1 ψ.2.2
  have hψJ : ψ.1 ∈ Ideal.map (algebraMap Γ(Xo.left, π ⁻¹ᵁ V) Γ(Xo.left, π ⁻¹ᵁ Y.basicOpen a))
      ((weightedSectionIdeal K d e).ideal ⟨π ⁻¹ᵁ V, hU⟩) := by
    have h1 := (weightedSectionIdeal K d e).map_ideal (U := ⟨π ⁻¹ᵁ Y.basicOpen a, hU'⟩)
      (V := ⟨π ⁻¹ᵁ V, hU⟩) hle
    have h2 := (inJ_iff_of_affine _ ⟨_, hU'⟩ _).1 ψ.2.1
    rw [← h1] at h2
    exact h2
  obtain ⟨N, φ, hφI, hφH, hφ⟩ := loc_surj (S := Γ(Xo.left, π ⁻¹ᵁ Y.basicOpen a))
    (π.app V a) ((weightedSectionIdeal K d e).ideal ⟨π ⁻¹ᵁ V, hU⟩)
    (homSec0Monoid (M := M) (Xo := Xo) (π ⁻¹ᵁ V)) (pull_mem_homSec0 π hπ V a) ψ.1 hψJ n r hr
    hrres
  exact ⟨N, ⟨φ, (inJ_iff_of_affine _ ⟨_, hU⟩ _).2 hφI, hφH⟩, hφ⟩

/-- Injectivity part of the localization of the invariant sections of `J_e`. -/
private theorem secSub_inj (e : ℤ) {V : Y.Opens} (hV : IsAffineOpen V) (a : Γ(Y, V))
    (φ : secSub π K d hπ e V)
    (h : Xo.left.presheaf.map (homOfLE (preimage_basicOpen_le π a)).op φ.1 = 0) :
    ∃ n : ℕ, (π.app V a) ^ n * φ.1 = 0 := by
  have hU : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  have hle := preimage_basicOpen_le π a
  have heq : π ⁻¹ᵁ Y.basicOpen a = Xo.left.basicOpen (π.app V a) := Scheme.preimage_basicOpen π a
  letI : Algebra Γ(Xo.left, π ⁻¹ᵁ V) Γ(Xo.left, π ⁻¹ᵁ Y.basicOpen a) :=
    (Xo.left.presheaf.map (homOfLE hle).op).hom.toAlgebra
  haveI := hU.isLocalization_of_eq_basicOpen (π.app V a) (homOfLE hle) heq
  have h0 : algebraMap Γ(Xo.left, π ⁻¹ᵁ V) Γ(Xo.left, π ⁻¹ᵁ Y.basicOpen a) φ.1 =
      algebraMap Γ(Xo.left, π ⁻¹ᵁ V) Γ(Xo.left, π ⁻¹ᵁ Y.basicOpen a) 0 := by
    rw [map_zero]; exact h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (π.app V a))
    Γ(Xo.left, π ⁻¹ᵁ Y.basicOpen a)).1 h0
  have hn' : (π.app V a) ^ n * φ.1 = (π.app V a) ^ n * 0 := hn
  rw [mul_zero] at hn'
  exact ⟨n, hn'⟩

end QQ

section QC

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] [DecidableEq M]
  {Xo : Over (Spec (.of k))} [ModObj (Gm k M) Xo] {Y : Scheme.{u}}
  (π : Xo.left ⟶ Y) [IsAffineHom π] (K : Xo.left.IdealSheafData) (d : ℕ)
  (hπ : actL (M := M) Xo ≫ π = prL (M := M) Xo ≫ π)

private theorem secModule_isQuasicoherent (e : ℤ) :
    SheafOfModules.IsQuasicoherent (secModule π K d hπ e) := by
  refine Stacks.AlgebraicGeometry.TorsionQuasicoherent.isQuasicoherent_of_isLocalizedModule_restrictₗ
    _ fun V hV a => ?_
  letI := moduleOfLE (secModule π K d hπ e) (Y.basicOpen_le a)
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
  · have hu : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op a) :=
      Y.toRingedSpace.isUnit_res_basicOpen a
    have ha : ∀ ψ : Γ(secModule π K d hπ e, Y.basicOpen a),
        a • ψ = (Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op a) • ψ := fun _ => rfl
    refine (Module.End.isUnit_iff _).mpr ⟨fun ψ₁ ψ₂ h => ?_, fun ψ => ?_⟩
    · simp only [Module.algebraMap_end_apply, ha] at h
      exact (hu.smul_left_cancel).mp h
    · refine ⟨((hu.unit⁻¹ : (Γ(Y, Y.basicOpen a))ˣ) : Γ(Y, Y.basicOpen a)) • ψ, ?_⟩
      simp only [Module.algebraMap_end_apply, ha]
      change (hu.unit : Γ(Y, Y.basicOpen a)) •
        ((hu.unit⁻¹ : (Γ(Y, Y.basicOpen a))ˣ) : Γ(Y, Y.basicOpen a)) • ψ = ψ
      rw [smul_smul, hu.unit.mul_inv, one_smul]
  · intro ψ
    obtain ⟨n, φ, hφ⟩ := secSub_surj π K d hπ e hV a ψ
    refine ⟨n, φ, ?_⟩
    apply Subtype.ext
    have e1 : π.app (Y.basicOpen a) ((Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op) (a ^ n)) =
        (Xo.left.presheaf.map (homOfLE (preimage_basicOpen_le π a)).op (π.app V a)) ^ n := by
      rw [map_pow, map_pow, app_res π (Y.basicOpen_le a) a]
    show π.app (Y.basicOpen a) ((Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op) (a ^ n)) *
      ψ.1 = Xo.left.presheaf.map (homOfLE (preimage_basicOpen_le π a)).op φ.1
    rw [e1]
    exact hφ.symm
  · intro φ hφ
    have h0 : Xo.left.presheaf.map (homOfLE (preimage_basicOpen_le π a)).op φ.1 = 0 :=
      congrArg Subtype.val hφ
    obtain ⟨n, hn⟩ := secSub_inj π K d hπ e hV a φ h0
    refine ⟨n, Subtype.ext ?_⟩
    show π.app V (a ^ n) * φ.1 = 0
    rw [map_pow]
    exact hn

end QC

section QG

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

private theorem weighted_eq_top_of_nonpos' {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (e : ℤ) (he : e ≤ 0) : weightedSectionIdeal K d e = ⊤ := by
  have hn : e.toNat = 0 := by omega
  rw [eq_top_iff]
  unfold weightedSectionIdeal
  rw [Scheme.IdealSheafData.le_ofIdeals_iff, Scheme.IdealSheafData.ideal_top]
  intro U
  show (⊤ : Ideal Γ(X, U)) ≤ _
  rw [top_le_iff, Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, by simp,
    fun i => ?_⟩
  have : (K ^ e.toNat).ideal U = ⊤ := by
    rw [Scheme.IdealSheafData.ideal_pow, hn]; simp
  rw [this, Ideal.top_pow]; trivial

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {Xo : Over (Spec (.of k))} [ModObj (Gm k M) Xo] {Y : Scheme.{u}}
  (π : Xo.left ⟶ Y) (K : Xo.left.IdealSheafData) (d : ℕ)
  (hπ : actL (M := M) Xo ≫ π = prL (M := M) Xo ≫ π)

/-- The graded pieces of `𝒜`: `(π_* J_e)^T` in degrees `e ≥ 0` and the zero sheaf below. -/
private noncomputable def gPiece : ℤ → Y.Modules
  | .ofNat n => secModule π K d hπ (Int.ofNat n)
  | .negSucc _ => SheafOfModules.free (R := Y.ringCatSheaf) PEmpty

/-- The embedding of the sections of the pieces into `Γ(X, π⁻¹ V)`. -/
private noncomputable def gAmb : (e : ℤ) → (V : Y.Opens) →
    (gPiece π K d hπ e).val.obj (op V) → Γ(Xo.left, π ⁻¹ᵁ V)
  | .ofNat n, V, x => (x : secSub π K d hπ (Int.ofNat n) V).1
  | .negSucc _, _, _ => 0

private theorem isZero_gPiece_neg (n : ℤ) (hn : n < 0) : Limits.IsZero (gPiece π K d hπ n) := by
  cases n with
  | ofNat k => exact absurd hn (not_lt.mpr (Int.natCast_nonneg k))
  | negSucc k =>
    change Limits.IsZero (SheafOfModules.free (R := Y.ringCatSheaf) PEmpty)
    rw [Limits.IsZero.iff_id_eq_zero]
    exact Limits.Sigma.hom_ext _ _ fun i => i.elim

private theorem gPiece_eq_zero_of_neg {n : ℤ} (hn : n < 0) {V : Y.Opens}
    (x : (gPiece π K d hπ n).val.obj (op V)) : x = 0 := by
  let E := Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)
  exact (ModuleCat.subsingleton_of_isZero
    (E.map_isZero (isZero_gPiece_neg π K d hπ n hn))).elim _ _

private theorem gAmb_zero (e : ℤ) (V : Y.Opens) : gAmb π K d hπ e V 0 = 0 := by
  cases e <;> rfl

private theorem gAmb_add (e : ℤ) (V : Y.Opens) (x y : (gPiece π K d hπ e).val.obj (op V)) :
    gAmb π K d hπ e V (x + y) = gAmb π K d hπ e V x + gAmb π K d hπ e V y := by
  cases e with
  | ofNat n => rfl
  | negSucc n => exact (add_zero _).symm

private theorem gAmb_smul (e : ℤ) (V : Y.Opens) (r : Y.ringCatSheaf.obj.obj (op V))
    (x : (gPiece π K d hπ e).val.obj (op V)) :
    gAmb π K d hπ e V (r • x) = π.app V r * gAmb π K d hπ e V x := by
  cases e with
  | ofNat n => rfl
  | negSucc n => exact (mul_zero _).symm

private theorem heq_of_gAmb_eq {n m : ℤ} (h : n = m) {V : Y.Opens}
    (x : (gPiece π K d hπ n).val.obj (op V)) (y : (gPiece π K d hπ m).val.obj (op V))
    (hxy : gAmb π K d hπ n V x = gAmb π K d hπ m V y) : HEq x y := by
  subst h
  refine heq_of_eq ?_
  cases n with
  | ofNat k => exact Subtype.ext hxy
  | negSucc k =>
    exact (gPiece_eq_zero_of_neg π K d hπ (Int.negSucc_lt_zero k) x).trans
      (gPiece_eq_zero_of_neg π K d hπ (Int.negSucc_lt_zero k) y).symm

private theorem secSub_mul_mem (e f : ℤ) {V : Y.Opens} {s t : Γ(Xo.left, π ⁻¹ᵁ V)}
    (hs : s ∈ secSub π K d hπ e V) (ht : t ∈ secSub π K d hπ f V) :
    s * t ∈ secSub π K d hπ (e + f) V :=
  ⟨InJ.mul ((weightedSectionIdeal_mul_le_and_antitone K d).1 e f) hs.1 ht.1,
    homSec0_mul hs.2 ht.2⟩

private noncomputable def secMulHom (e f : ℤ) (V : Y.Opens) :
    secSub π K d hπ e V →+ secSub π K d hπ f V →+ secSub π K d hπ (e + f) V :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => ⟨x.1 * y.1, secSub_mul_mem π K d hπ e f x.2 y.2⟩)
    (fun y y' => Subtype.ext (mul_add _ _ _)))
    (fun x x' => AddMonoidHom.ext fun y => Subtype.ext (add_mul _ _ _))

private def zeroMul (M N P : Y.Modules) : SheafOfModules.BilinearMap M N P where
  app _ := 0
  map_smul_left _ _ _ _ := by simp
  map_smul_right _ _ _ _ := by simp
  naturality f _ _ := by
    change ConcreteCategory.hom (P.val.map f) 0 = 0
    exact map_zero _

private noncomputable def gMul : (i j : ℤ) →
    SheafOfModules.BilinearMap (gPiece π K d hπ i) (gPiece π K d hπ j)
      (gPiece π K d hπ (i + j))
  | .ofNat k, .ofNat m =>
    { app U := secMulHom π K d hπ (Int.ofNat k) (Int.ofNat m) U.unop
      map_smul_left U r x y := Subtype.ext (mul_assoc _ _ _)
      map_smul_right U r x y := Subtype.ext (mul_left_comm _ _ _)
      naturality f x y := Subtype.ext (map_mul _ _ _) }
  | .ofNat _, .negSucc _ => zeroMul _ _ _
  | .negSucc _, _ => zeroMul _ _ _

private theorem gAmb_mul : ∀ (i j : ℤ) (V : Y.Opens) (x : (gPiece π K d hπ i).val.obj (op V))
    (y : (gPiece π K d hπ j).val.obj (op V)),
    gAmb π K d hπ (i + j) V ((gMul π K d hπ i j).app (op V) x y) =
      gAmb π K d hπ i V x * gAmb π K d hπ j V y
  | .ofNat k, .ofNat m, V, x, y => rfl
  | .ofNat k, .negSucc m, V, x, y =>
    (gAmb_zero π K d hπ _ V).trans (mul_zero _).symm
  | .negSucc k, j, V, x, y =>
    (gAmb_zero π K d hπ _ V).trans (zero_mul _).symm

private theorem one_mem_secSub_zero (V : Y.Opens) :
    (1 : Γ(Xo.left, π ⁻¹ᵁ V)) ∈ secSub π K d hπ (Int.ofNat 0) V :=
  ⟨InJ.of_top (weighted_eq_top_of_nonpos' K d (Int.ofNat 0) le_rfl) _ _, homSec0_one _⟩

/-- The unit of `𝒜`. -/
private noncomputable def gOne : (gPiece π K d hπ 0).sections :=
  PresheafOfModules.sectionsMk (M := (gPiece π K d hπ 0).val)
    (fun U => (⟨1, one_mem_secSub_zero π K d hπ U.unop⟩ : secSub π K d hπ (Int.ofNat 0) U.unop))
    (fun {U V} f => Subtype.ext (map_one _))

private theorem gAmb_one (V : Y.Opens) :
    gAmb π K d hπ 0 V (PresheafOfModules.sections.eval (gOne π K d hπ) (op V)) = 1 := rfl

/-- The sheaf of graded `𝒪_Y`-algebras `𝒜 = ⨁_{e ≥ 0} (π_* J_e)^T`. -/
private noncomputable def gAlg : SheafOfModules.GradedAlgebra.{u, u, u, u} Y.ringCatSheaf where
  piece := gPiece π K d hπ
  mul := gMul π K d hπ
  one := gOne π K d hπ
  mul_assoc i j k U x y z := by
    obtain ⟨V⟩ := U
    exact heq_of_gAmb_eq π K d hπ (add_assoc i j k) _ _ (by
      rw [gAmb_mul, gAmb_mul, gAmb_mul, gAmb_mul, mul_assoc])
  one_mul i U x := by
    obtain ⟨V⟩ := U
    exact heq_of_gAmb_eq π K d hπ (zero_add i) _ _ (by
      rw [gAmb_mul, gAmb_one, one_mul])
  mul_one i U x := by
    obtain ⟨V⟩ := U
    exact heq_of_gAmb_eq π K d hπ (add_zero i) _ _ (by
      rw [gAmb_mul, gAmb_one, mul_one])

private theorem gAlg_mul_comm (i j : ℤ) (U : Y.Opensᵒᵖ)
    (a : ((gAlg π K d hπ).piece i).val.obj U) (b : ((gAlg π K d hπ).piece j).val.obj U) :
    HEq (((gAlg π K d hπ).mul i j).app U a b) (((gAlg π K d hπ).mul j i).app U b a) := by
  obtain ⟨V⟩ := U
  exact heq_of_gAmb_eq π K d hπ (add_comm i j) _ _
    ((gAmb_mul π K d hπ i j V a b).trans
      ((mul_comm _ _).trans (gAmb_mul π K d hπ j i V b a).symm))

end QG

section QO

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
  {Xo : Over (Spec (.of k))} [ModObj (Gm k M) Xo] {Y : Scheme.{u}}
  (π : Xo.left ⟶ Y)

private theorem exists_affine_of_mem {V : Y.Opens} {y : Y} (hy : y ∈ V) :
    ∃ W : Y.Opens, IsAffineOpen W ∧ y ∈ W ∧ W ≤ V := by
  obtain ⟨W, hW, hyW, hWV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hy
  exact ⟨W, hW, hyW, hWV⟩

/-- `π^#` is injective over every open if it is over every affine open. -/
private theorem piApp_injective
    (hinj : ∀ V : Y.Opens, IsAffineOpen V → Function.Injective (π.app V)) (V : Y.Opens) :
    Function.Injective (π.app V) := by
  intro r s h
  have h0 : π.app V (r - s) = 0 := by rw [map_sub, h, sub_self]
  rw [← sub_eq_zero]
  refine TopCat.Presheaf.section_ext Y.sheaf V (r - s) 0 (fun y hy => ?_)
  obtain ⟨W, hW, hyW, hWV⟩ := exists_affine_of_mem hy
  have hres : Y.presheaf.map (homOfLE hWV).op (r - s) = 0 := by
    refine hinj W hW ?_
    rw [app_res π hWV, h0, map_zero, map_zero]
  have := TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hWV) y hyW (r - s)
  change (Y.presheaf.germ W y hyW) (Y.presheaf.map (homOfLE hWV).op (r - s)) = _ at this
  rw [hres, map_zero] at this
  exact this.symm.trans (map_zero _).symm

/-- Every invariant section over `π⁻¹ V` is a pullback, over every open `V`, if this holds over
the affine opens. -/
private theorem piApp_surjective_homSec0
    (hinj : ∀ V : Y.Opens, IsAffineOpen V → Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, IsAffineOpen V → ∀ x : Γ(Xo.left, π ⁻¹ᵁ V),
      x ∈ homogeneousSections (0 : M) Xo (π ⁻¹ᵁ V) → ∃ r, π.app V r = x)
    (V : Y.Opens) (x : Γ(Xo.left, π ⁻¹ᵁ V))
    (hx : x ∈ homogeneousSections (0 : M) Xo (π ⁻¹ᵁ V)) : ∃ r, π.app V r = x := by
  have hinj' := piApp_injective π hinj
  let ι := {W : Y.Opens // IsAffineOpen W ∧ W ≤ V}
  have hWV : ∀ W : ι, π ⁻¹ᵁ W.1 ≤ π ⁻¹ᵁ V := fun W => Scheme.Hom.preimage_mono π W.2.2
  choose r hr using fun W : ι => hrange W.1 W.2.1
    (Xo.left.presheaf.map (homOfLE (hWV W)).op x) (res_mem_homogeneousSections 0 Xo (hWV W) hx)
  have hcomp : TopCat.Presheaf.IsCompatible Y.sheaf.obj (fun W : ι => W.1) r := by
    intro W W'
    apply hinj' (W.1 ⊓ W'.1)
    change π.app (W.1 ⊓ W'.1) (Y.presheaf.map (homOfLE inf_le_left).op (r W)) =
      π.app (W.1 ⊓ W'.1) (Y.presheaf.map (homOfLE inf_le_right).op (r W'))
    rw [app_res π inf_le_left, app_res π inf_le_right, hr W, hr W', res_res, res_res]
  have hcov : V ≤ iSup (fun W : ι => W.1) := by
    intro y hy
    obtain ⟨W, hW, hyW, hWV'⟩ := exists_affine_of_mem hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hW, hWV'⟩, hyW⟩
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf (fun W : ι => W.1) V
    (fun W => homOfLE W.2.2) hcov r hcomp
  let s' : Γ(Y, V) := s
  have hs' : ∀ i : ι, Y.presheaf.map (homOfLE i.2.2).op s' = r i := hs
  refine ⟨s', ?_⟩
  refine TopCat.Presheaf.section_ext Xo.left.sheaf (π ⁻¹ᵁ V) _ _ (fun z hz => ?_)
  obtain ⟨W, hW, hzW, hWV'⟩ := exists_affine_of_mem (show π z ∈ V from hz)
  let W' : ι := ⟨W, hW, hWV'⟩
  have h1 := TopCat.Presheaf.germ_res_apply Xo.left.presheaf (homOfLE (hWV W')) z hzW (π.app V s')
  have h2 := TopCat.Presheaf.germ_res_apply Xo.left.presheaf (homOfLE (hWV W')) z hzW x
  have h3 : Xo.left.presheaf.map (homOfLE (hWV W')).op (π.app V s') =
      Xo.left.presheaf.map (homOfLE (hWV W')).op x := by
    have := app_res π hWV' s'
    rw [← this, hs' W']
    exact hr W'
  exact h1.symm.trans ((congrArg _ h3).trans h2)

end QO

section QF

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] [DecidableEq M]
  {Xo : Over (Spec (.of k))} [ModObj (Gm k M) Xo] {Y : Scheme.{u}}
  (π : Xo.left ⟶ Y) [IsAffineHom π] (K : Xo.left.IdealSheafData) (d : ℕ)
  (hπ : actL (M := M) Xo ≫ π = prL (M := M) Xo ≫ π)

private theorem gAlg_isQuasicoherent (n : ℤ) :
    ((gAlg π K d hπ).piece n).IsQuasicoherent := by
  cases n with
  | ofNat k => exact secModule_isQuasicoherent π K d hπ (Int.ofNat k)
  | negSucc k =>
    exact (inferInstance : (SheafOfModules.free (R := Y.ringCatSheaf) PEmpty).IsQuasicoherent)

private theorem gAlg_h0
    (hinj : ∀ V : Y.Opens, IsAffineOpen V → Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, IsAffineOpen V → ∀ x : Γ(Xo.left, π ⁻¹ᵁ V),
      x ∈ homogeneousSections (0 : M) Xo (π ⁻¹ᵁ V) → ∃ r, π.app V r = x) (V : Y.Opens) :
    Function.Bijective (fun r : Y.ringCatSheaf.obj.obj (op V) ↦
      r • (gAlg π K d hπ).one.eval (op V)) := by
  have e : ∀ t : Y.ringCatSheaf.obj.obj (op V),
      gAmb π K d hπ 0 V (t • (gAlg π K d hπ).one.eval (op V)) = π.app V t :=
    fun t => (gAmb_smul π K d hπ 0 V t _).trans (mul_one _)
  refine ⟨fun r s h => ?_, fun y => ?_⟩
  · have h1 := congrArg (gAmb π K d hπ 0 V) h
    exact piApp_injective π hinj V ((e r).symm.trans (h1.trans (e s)))
  · obtain ⟨r, hr⟩ := piApp_surjective_homSec0 π hinj hrange V
      (gAmb π K d hπ 0 V y) (y : secSub π K d hπ (Int.ofNat 0) V).2.2
    refine ⟨r, ?_⟩
    apply Subtype.ext
    show π.app V r * 1 = (y : secSub π K d hπ (Int.ofNat 0) V).1
    rw [mul_one]
    exact hr

private theorem gAlg_iota_props (V : Y.Opens) (hV : IsAffineOpen V) :
    (∀ e : ℤ, Function.Injective (gAmb π K d hπ e V)) ∧
    (∀ e : ℕ, Set.range (gAmb π K d hπ e V) =
      ((weightedSectionIdeal K d e).ideal ⟨π ⁻¹ᵁ V, hV.preimage π⟩ : Set Γ(Xo.left, π ⁻¹ᵁ V)) ∩
        (homogeneousSections (0 : M) Xo (π ⁻¹ᵁ V) : Set Γ(Xo.left, π ⁻¹ᵁ V))) ∧
    (∀ (e : ℤ) (x y : ((gAlg π K d hπ).piece e).val.obj (op V)),
      gAmb π K d hπ e V (x + y) = gAmb π K d hπ e V x + gAmb π K d hπ e V y) ∧
    (∀ (e : ℤ) (r : Y.ringCatSheaf.obj.obj (op V)) (x : ((gAlg π K d hπ).piece e).val.obj (op V)),
      gAmb π K d hπ e V (r • x) = π.app V r * gAmb π K d hπ e V x) ∧
    (∀ (i j : ℤ) (x : ((gAlg π K d hπ).piece i).val.obj (op V))
      (y : ((gAlg π K d hπ).piece j).val.obj (op V)),
      gAmb π K d hπ (i + j) V (((gAlg π K d hπ).mul i j).app (op V) x y) =
        gAmb π K d hπ i V x * gAmb π K d hπ j V y) ∧
    gAmb π K d hπ 0 V (((gAlg π K d hπ).one).eval (op V)) = 1 ∧
    (∀ (V' : Y.Opens) (_ : IsAffineOpen V') (h : V' ≤ V) (e : ℤ)
      (x : ((gAlg π K d hπ).piece e).val.obj (op V)),
      gAmb π K d hπ e V' (((gAlg π K d hπ).piece e).val.map (homOfLE h).op x) =
        Xo.left.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op
          (gAmb π K d hπ e V x)) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e x y => gAmb_add π K d hπ e V x y,
    fun e r x => gAmb_smul π K d hπ e V r x, fun i j x y => gAmb_mul π K d hπ i j V x y,
    gAmb_one π K d hπ V, fun V' _ h e x => ?_⟩
  · cases e with
    | ofNat n => exact Subtype.val_injective
    | negSucc n =>
      intro x y _
      exact (gPiece_eq_zero_of_neg π K d hπ (Int.negSucc_lt_zero n) x).trans
        (gPiece_eq_zero_of_neg π K d hπ (Int.negSucc_lt_zero n) y).symm
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(inJ_iff_of_affine _ ⟨_, hV.preimage π⟩ _).1 (s : secSub π K d hπ (e : ℤ) V).2.1,
        (s : secSub π K d hπ (e : ℤ) V).2.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, (inJ_iff_of_affine _ ⟨_, hV.preimage π⟩ _).2 h1, h2⟩, rfl⟩
  · cases e with
    | ofNat n => rfl
    | negSucc n =>
      change (0 : Γ(Xo.left, π ⁻¹ᵁ V')) =
        Xo.left.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op
          (0 : Γ(Xo.left, π ⁻¹ᵁ V))
      exact (map_zero (Xo.left.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op).hom).symm

end QF

section N1

private theorem isSMulRegular_germ_pullback {Z W : Scheme.{u}} (f : Z ⟶ W) [Flat f] {V : W.Opens}
    (s : Γ(W, V)) (z : Z) (hz : z ∈ f ⁻¹ᵁ V)
    (hs : IsSMulRegular (W.presheaf.stalk (f z)) (W.presheaf.germ V (f z) hz s)) :
    IsSMulRegular (Z.presheaf.stalk z) (Z.presheaf.germ (f ⁻¹ᵁ V) z hz (f.app V s)) := by
  have h := congr($(Scheme.Hom.germ_stalkMap f V z hz) s)
  change (Scheme.Hom.stalkMap f z).hom (W.presheaf.germ V (f z) hz s) =
    Z.presheaf.germ (f ⁻¹ᵁ V) z hz (f.app V s) at h
  rw [← h]
  algebraize [(Scheme.Hom.stalkMap f z).hom]
  haveI : Module.Flat (W.presheaf.stalk (f z)) (Z.presheaf.stalk z) := Flat.stalkMap f z
  exact IsSMulRegular.of_flat hs

private theorem isSMulRegular_of_germ {Z : Scheme.{u}} {W : Z.Opens} (t : Γ(Z, W))
    (ht : ∀ (z : Z) (hz : z ∈ W),
      IsSMulRegular (Z.presheaf.stalk z) (Z.presheaf.germ W z hz t)) :
    IsSMulRegular Γ(Z, W) t := by
  intro a b hab
  refine TopCat.Presheaf.section_ext Z.sheaf W a b fun z hz => ?_
  apply ht z hz
  have h := congrArg (fun w => Z.presheaf.germ W z hz w) hab
  change (Z.presheaf.germ W z hz) (t * a) = (Z.presheaf.germ W z hz) (t * b) at h
  rw [map_mul, map_mul] at h
  exact h

private theorem isSMulRegular_map_of_bijective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) {a : R} :
    IsSMulRegular R a ↔ IsSMulRegular S (φ a) := by
  constructor
  · intro ha u v h
    obtain ⟨u', rfl⟩ := hφ.2 u
    obtain ⟨v', rfl⟩ := hφ.2 v
    have h' : φ (a * u') = φ (a * v') := by simpa [smul_eq_mul, map_mul] using h
    have := ha (show a • u' = a • v' from hφ.1 h')
    rw [this]
  · intro ha u v h
    have h' : φ a • φ u = φ a • φ v := by simpa [smul_eq_mul, map_mul] using congrArg φ h
    exact hφ.1 (ha h')

private theorem isSMulRegular_germ_of_affine {Z : Scheme.{u}} [IsAffine Z] (a : Γ(Z, ⊤))
    (ha : IsSMulRegular Γ(Z, ⊤) a) (z : Z) :
    IsSMulRegular (Z.presheaf.stalk z) (Z.presheaf.germ ⊤ z trivial a) := by
  letI : Algebra Γ(Z, ⊤) (Z.presheaf.stalk z) := TopCat.Presheaf.algebra_section_stalk Z.presheaf
    (⟨z, trivial⟩ : (⊤ : Z.Opens))
  haveI := (isAffineOpen_top Z).isLocalization_stalk ⟨z, trivial⟩
  haveI : Module.Flat Γ(Z, ⊤) (Z.presheaf.stalk z) :=
    IsLocalization.flat (Z.presheaf.stalk z) ((isAffineOpen_top Z).primeIdealOf ⟨z, trivial⟩).asIdeal.primeCompl
  exact IsSMulRegular.of_flat ha

private theorem stalk_regular_of_chart {X' W : Scheme.{u}} (ι : W ⟶ X') [IsOpenImmersion ι]
    (s : Γ(X', ⊤)) {A : Type u} [CommRing A] (j : W ⟶ Spec (.of A)) [IsOpenImmersion j]
    (a : A) (ha : IsSMulRegular A a)
    (hs : j.appTop ((Scheme.ΓSpecIso (.of A)).inv a) = ι.appTop s) (x : W) :
    IsSMulRegular (X'.presheaf.stalk (ι x)) (X'.presheaf.germ ⊤ (ι x) trivial s) := by
  have h1 : IsSMulRegular Γ(Spec (.of A), ⊤) ((Scheme.ΓSpecIso (.of A)).inv a) :=
    (isSMulRegular_map_of_bijective (Scheme.ΓSpecIso (.of A)).inv.hom
      (ConcreteCategory.bijective_of_isIso _)).1 ha
  have h2 := isSMulRegular_germ_of_affine _ h1 (j x)
  have e1 := congr($(Scheme.Hom.germ_stalkMap j ⊤ x trivial) ((Scheme.ΓSpecIso (.of A)).inv a))
  have e2 := congr($(Scheme.Hom.germ_stalkMap ι ⊤ x trivial) s)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at e1 e2
  haveI hj : IsIso (Scheme.Hom.stalkMap j x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap j x
  haveI hι : IsIso (Scheme.Hom.stalkMap ι x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap ι x
  have h3 := (isSMulRegular_map_of_bijective (Scheme.Hom.stalkMap j x).hom
    (ConcreteCategory.bijective_of_isIso (Scheme.Hom.stalkMap j x))).1 h2
  rw [e1] at h3
  have h4 : IsSMulRegular (W.presheaf.stalk x)
      (W.presheaf.germ (ι ⁻¹ᵁ ⊤) x trivial (ι.app ⊤ s)) := by
    have : j.app ⊤ ((Scheme.ΓSpecIso (.of A)).inv a) = ι.app ⊤ s := hs
    rw [← this]
    exact h3
  rw [← e2] at h4
  exact (isSMulRegular_map_of_bijective (Scheme.Hom.stalkMap ι x).hom
    (ConcreteCategory.bijective_of_isIso (Scheme.Hom.stalkMap ι x))).2 h4

private theorem appLE_res_top {P Q : Scheme.{u}} (ρ : P ⟶ Q) (O : Q.Opens) (O' : P.Opens)
    (hO : O' ≤ ρ ⁻¹ᵁ O) (c : Γ(Q, ⊤)) :
    Scheme.Hom.appLE ρ O O' hO (Q.presheaf.map (homOfLE le_top).op c) =
      P.presheaf.map (homOfLE le_top).op (ρ.appTop c) := by
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  rw [app_res ρ le_top c, res_res]
  rfl

private theorem homogeneity_alg {Γ : Type*} [CommRing Γ] (A0 B0 Sa Sp L Li Ga Gp c₁ c₂ : Γ)
    (en em : ℕ) (hreg : IsSMulRegular Γ (Sp ^ en)) (hL : L * Li = 1) (hSa : Sa = Li * Sp)
    (hya : A0 * Sa ^ en = Ga * Sa ^ em) (hyp : B0 * Sp ^ en = Gp * Sp ^ em) (hG : Ga = c₁ * Gp)
    (hc₂ : c₂ = L ^ en * Li ^ em) : A0 = c₁ * c₂ * B0 := by
  have h1 : Sp ^ en • (A0 * Li ^ en) = Sp ^ en • (c₁ * Li ^ em * B0) := by
    simp only [smul_eq_mul]
    have : A0 * Sa ^ en = A0 * Li ^ en * Sp ^ en := by rw [hSa, mul_pow]; ring
    have h2 : Ga * Sa ^ em = c₁ * Li ^ em * (Gp * Sp ^ em) := by rw [hG, hSa, mul_pow]; ring
    calc Sp ^ en * (A0 * Li ^ en) = A0 * Li ^ en * Sp ^ en := by ring
      _ = A0 * Sa ^ en := this.symm
      _ = Ga * Sa ^ em := hya
      _ = c₁ * Li ^ em * (B0 * Sp ^ en) := by rw [h2, ← hyp]
      _ = Sp ^ en * (c₁ * Li ^ em * B0) := by ring
  have h3 := hreg h1
  calc A0 = A0 * (L * Li) ^ en := by rw [hL, one_pow, mul_one]
    _ = L ^ en * (A0 * Li ^ en) := by rw [mul_pow]; ring
    _ = L ^ en * (c₁ * Li ^ em * B0) := by rw [h3]
    _ = c₁ * c₂ * B0 := by rw [hc₂]; ring

/-- Transfer of the homogeneity relation `a^* x = c · pr^* x` along a morphism `ρ`. -/
private theorem transfer_hom {P Q Xs Ys : Scheme.{u}} (ρ : P ⟶ Q) (τ : Ys ⟶ Xs)
    (a pr : Q ⟶ Xs) (a' pr' : P ⟶ Ys) (ha : a' ≫ τ = ρ ≫ a) (hp : pr' ≫ τ = ρ ≫ pr)
    (W : Xs.Opens) (x : Γ(Xs, W)) (O : Q.Opens) (O' : P.Opens)
    (hOa : O ≤ a ⁻¹ᵁ W) (hOp : O ≤ pr ⁻¹ᵁ W) (hOa' : O' ≤ a' ⁻¹ᵁ (τ ⁻¹ᵁ W))
    (hOp' : O' ≤ pr' ⁻¹ᵁ (τ ⁻¹ᵁ W)) (hO : O' ≤ ρ ⁻¹ᵁ O) (c : Γ(Q, O))
    (hx : Scheme.Hom.appLE a W O hOa x = c * Scheme.Hom.appLE pr W O hOp x) :
    Scheme.Hom.appLE a' (τ ⁻¹ᵁ W) O' hOa' (τ.app W x) =
      Scheme.Hom.appLE ρ O O' hO c * Scheme.Hom.appLE pr' (τ ⁻¹ᵁ W) O' hOp' (τ.app W x) := by
  have e1 : Scheme.Hom.appLE a' (τ ⁻¹ᵁ W) O' hOa' (τ.app W x) =
      Scheme.Hom.appLE ρ O O' hO (Scheme.Hom.appLE a W O hOa x) := by
    have h1 := congr($(Scheme.Hom.appLE_comp_appLE a' τ W (τ ⁻¹ᵁ W) O' le_rfl hOa') x)
    have h2 := congr($(Scheme.Hom.appLE_comp_appLE ρ a W O O' hOa hO) x)
    have h3 := congr($(appLE_congr_hom ha W O' (by simpa using hOa') (by
      show O' ≤ (ρ ≫ a) ⁻¹ᵁ W
      exact hO.trans (Scheme.Hom.preimage_mono ρ hOa))) x)
    rw [Scheme.Hom.app_eq_appLE]
    exact h1.trans (h3.trans h2.symm)
  have e2 : Scheme.Hom.appLE pr' (τ ⁻¹ᵁ W) O' hOp' (τ.app W x) =
      Scheme.Hom.appLE ρ O O' hO (Scheme.Hom.appLE pr W O hOp x) := by
    have h1 := congr($(Scheme.Hom.appLE_comp_appLE pr' τ W (τ ⁻¹ᵁ W) O' le_rfl hOp') x)
    have h2 := congr($(Scheme.Hom.appLE_comp_appLE ρ pr W O O' hOp hO) x)
    have h3 := congr($(appLE_congr_hom hp W O' (by simpa using hOp') (by
      show O' ≤ (ρ ≫ pr) ⁻¹ᵁ W
      exact hO.trans (Scheme.Hom.preimage_mono ρ hOp))) x)
    rw [Scheme.Hom.app_eq_appLE]
    exact h1.trans (h3.trans h2.symm)
  rw [e1, e2, hx, map_mul]

/-- The restriction of a global section along `appLE`. -/
private theorem appLE_top_res {P Q : Scheme.{u}} (f : P ⟶ Q) (W : Q.Opens) (O : P.Opens)
    (hO : O ≤ f ⁻¹ᵁ W) (s : Γ(Q, ⊤)) :
    Scheme.Hom.appLE f W O hO (Q.presheaf.map (homOfLE le_top).op s) =
      P.presheaf.map (homOfLE le_top).op (f.appTop s) := by
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  rw [app_res f le_top s, res_res]
  rfl

/-- The algebraic core of the homogeneity of `g u^e` for the action of `G × 𝔾ₘ`. -/
private theorem hom_core {P X' : Scheme.{u}} (a' pr' : P ⟶ X') [Flat pr'] (W' : X'.Opens)
    (O' : P.Opens) (hOa : O' ≤ a' ⁻¹ᵁ W') (hOp : O' ≤ pr' ⁻¹ᵁ W')
    (s : Γ(X', ⊤)) (y gσ : Γ(X', W')) (en em : ℕ)
    (hy : y * X'.presheaf.map (homOfLE le_top).op s ^ en =
      gσ * X'.presheaf.map (homOfLE le_top).op s ^ em)
    (hreg : ∀ (x : X') (hx : x ∈ W'),
      IsSMulRegular (X'.presheaf.stalk x) (X'.presheaf.germ ⊤ x trivial s))
    (Lg Lgi : Γ(P, ⊤)) (hL : Lg * Lgi = 1) (hS : a'.appTop s = Lgi * pr'.appTop s)
    (cc : Γ(P, O'))
    (hG : Scheme.Hom.appLE a' W' O' hOa gσ = cc * Scheme.Hom.appLE pr' W' O' hOp gσ) :
    Scheme.Hom.appLE a' W' O' hOa y =
      cc * (P.presheaf.map (homOfLE le_top).op Lg ^ en *
        P.presheaf.map (homOfLE le_top).op Lgi ^ em) * Scheme.Hom.appLE pr' W' O' hOp y := by
  have hya := congrArg (Scheme.Hom.appLE a' W' O' hOa).hom hy
  have hyp := congrArg (Scheme.Hom.appLE pr' W' O' hOp).hom hy
  simp only [map_mul, map_pow] at hya hyp
  rw [appLE_top_res] at hya hyp
  refine homogeneity_alg _ _ _ _ (P.presheaf.map (homOfLE le_top).op Lg)
    (P.presheaf.map (homOfLE le_top).op Lgi) _ _ cc _ en em ?_ ?_ ?_ hya hyp hG rfl
  · -- regularity of `Sp ^ en`
    refine IsSMulRegular.pow en ?_
    refine isSMulRegular_of_germ _ (fun z hz => ?_)
    have h1 := isSMulRegular_germ_pullback pr' s z trivial (hreg (pr' z) (hOp hz))
    have h2 := TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE le_top) z hz (pr'.appTop s)
    change IsSMulRegular _ (P.presheaf.germ O' z hz
      (P.presheaf.map (homOfLE le_top).op (pr'.appTop s)))
    rw [h2]
    exact h1
  · rw [← map_mul, hL, map_one]
  · rw [hS, map_mul]

end N1

section N2

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  {G : Mon (Over (Spec (.of k)))} {act : ModObj G.X (Over.mk p)}
  (M : Type u) [AddCommMonoid M]
  (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ G)
  [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
  (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
  {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
  (act' : ModObj (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
    (Over.mk (σ ≫ p)))

private theorem appTop_T_one_mul_inv {R : Type u} [CommRing R] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of R[T;T⁻¹])) :
    f.appTop ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T 1)) *
      f.appTop ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T (-1))) = 1 := by
  rw [← map_mul, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one, map_one]

private theorem restrict_T_e {R : Type u} [CommRing R] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of R[T;T⁻¹])) (O : P.Opens) (e : ℤ) :
    P.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
        (f.appTop ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e))) =
      P.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
          (f.appTop ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T 1))) ^ e.toNat *
        P.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
          (f.appTop ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T (-1)))) ^ (-e).toNat := by
  have hTe : (T 1 : R[T;T⁻¹]) ^ e.toNat * T (-1) ^ (-e).toNat = T e := by
    rw [T_pow, T_pow, ← T_add]
    congr 1
    omega
  rw [← hTe]
  simp only [map_mul, map_pow]

include φ in
private theorem phi_inv_hom : φ.inv.hom ≫ φ.hom.hom = 𝟙 _ := by
  have := congrArg Mon.Hom.hom φ.inv_hom_id
  rwa [Mon.comp_hom', Mon.id_hom'] at this

include hφ in
/-- Homogeneity of `g` for the action of `G`, transported from the action of `Spec k[M]`. -/
private theorem hom_G (U : X.Opens) (χ : M) (g : Γ(X, U))
    (hg : g ∈ homogeneousSections χ (Over.mk p) U) :
    Scheme.Hom.appLE act.smul.left U (act.smul.left ⁻¹ᵁ U ⊓ (snd G.X (Over.mk p)).left ⁻¹ᵁ U)
        inf_le_left g =
      (G.X ⊗ Over.mk p).left.presheaf.map (homOfLE (le_top : act.smul.left ⁻¹ᵁ U ⊓
        (snd G.X (Over.mk p)).left ⁻¹ᵁ U ≤ ⊤)).op
          ((fst G.X (Over.mk p) ≫ φ.inv.hom).left.appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) *
        Scheme.Hom.appLE (snd G.X (Over.mk p)).left U (act.smul.left ⁻¹ᵁ U ⊓
          (snd G.X (Over.mk p)).left ⁻¹ᵁ U) inf_le_right g := by
  have h1 := (mem_iff (M := M) (Y := Over.mk p) χ U g).1 hg
  have hρ : (φ.inv.hom ▷ Over.mk p) ≫ actM.smul = act.smul := by
    rw [hφ, ← Category.assoc, ← comp_whiskerRight, phi_inv_hom M φ, id_whiskerRight,
      Category.id_comp]
  have ha : act.smul.left ≫ 𝟙 X = (φ.inv.hom ▷ Over.mk p).left ≫
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := Over.mk p)).left := by
    refine (Category.comp_id _).trans ?_
    rw [← Over.comp_left, hρ]
  have hp : (snd G.X (Over.mk p)).left ≫ 𝟙 X = (φ.inv.hom ▷ Over.mk p).left ≫
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)).left := by
    refine (Category.comp_id _).trans ?_
    rw [← Over.comp_left, whiskerRight_snd]
  have hO : (act.smul.left ⁻¹ᵁ U ⊓ (snd G.X (Over.mk p)).left ⁻¹ᵁ U) ≤
      (φ.inv.hom ▷ Over.mk p).left ⁻¹ᵁ (actL (M := M) (Over.mk p) ⁻¹ᵁ U ⊓
        prL (M := M) (Over.mk p) ⁻¹ᵁ U) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have h2 : actL (M := M) (Over.mk p) ((φ.inv.hom ▷ Over.mk p).left z) = act.smul.left z := by
        rw [← Scheme.Hom.comp_apply, ← ha]; rfl
      show actL (M := M) (Over.mk p) ((φ.inv.hom ▷ Over.mk p).left z) ∈ U
      rw [h2]; exact hz.1
    · have h2 : prL (M := M) (Over.mk p) ((φ.inv.hom ▷ Over.mk p).left z) =
          (snd G.X (Over.mk p)).left z := by
        rw [← Scheme.Hom.comp_apply, ← hp]; rfl
      show prL (M := M) (Over.mk p) ((φ.inv.hom ▷ Over.mk p).left z) ∈ U
      rw [h2]; exact hz.2
  have key := transfer_hom (φ.inv.hom ▷ Over.mk p).left (𝟙 X) (actL (M := M) (Over.mk p))
    (prL (M := M) (Over.mk p)) act.smul.left (snd G.X (Over.mk p)).left ha hp U g _ _
    inf_le_left inf_le_right inf_le_left inf_le_right hO _ h1
  have hid : (𝟙 X : X ⟶ X).app U g = g := by simp; rfl
  rw [hid] at key
  have hfst : (φ.inv.hom ▷ Over.mk p).left ≫ (fst (Gm k M) (Over.mk p)).left =
      (fst G.X (Over.mk p) ≫ φ.inv.hom).left := by
    rw [← Over.comp_left, whiskerRight_fst]
  have hc : (φ.inv.hom ▷ Over.mk p).left.appTop ((fst (Gm k M) (Over.mk p)).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) =
      (fst G.X (Over.mk p) ≫ φ.inv.hom).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) := by
    rw [← hfst, Scheme.Hom.comp_appTop]; rfl
  have hconst := (appLE_res_top (φ.inv.hom ▷ Over.mk p).left
    (actL (M := M) (Over.mk p) ⁻¹ᵁ U ⊓ prL (M := M) (Over.mk p) ⁻¹ᵁ U)
    (act.smul.left ⁻¹ᵁ U ⊓ (snd G.X (Over.mk p)).left ⁻¹ᵁ U) hO
    ((fst (Gm k M) (Over.mk p)).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)))).trans
    (congrArg _ hc)
  exact key.trans (congrArg (fun t => t * Scheme.Hom.appLE (snd G.X (Over.mk p)).left U
    (act.smul.left ⁻¹ᵁ U ⊓ (snd G.X (Over.mk p)).left ⁻¹ᵁ U) inf_le_right g) hconst)

include hφ in
private theorem cobordant_hom (U : X.affineOpens)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ p))).left.appTop s)
    (hreg : ∀ (x : X') , x ∈ σ ⁻¹ᵁ U →
      IsSMulRegular (X'.presheaf.stalk x) (X'.presheaf.germ ⊤ x trivial s))
    (e : ℤ) (χ : M) (g : Γ(X, U)) (hg : g ∈ homogeneousSections χ (Over.mk p) U.1)
    (y : Γ(X', σ ⁻¹ᵁ U))
    (hy : y * X'.presheaf.map (homOfLE le_top).op s ^ e.toNat =
      σ.app U g * X'.presheaf.map (homOfLE le_top).op s ^ (-e).toNat) :
    let Gm := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))
    let G' := (G ⊗ Mon.mk Gm).X
    let a' := (ModObj.smul (M := G') (X := Over.mk (σ ≫ p))).left
    let pr' := (snd G' (Over.mk (σ ≫ p))).left
    let O' := a' ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr' ⁻¹ᵁ (σ ⁻¹ᵁ U)
    let c : Γ((G' ⊗ Over.mk (σ ≫ p)).left, ⊤) :=
      (fst G' (Over.mk (σ ≫ p)) ≫ fst G.X Gm ≫ φ.inv.hom).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
            (AddMonoidAlgebra.of' k M χ)) *
        (fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))
    (a'.app _ y |_ O') = (c |_ O') * (pr'.app _ y |_ O') := by
  intro Gm G' a' pr' O' c
  have hHG := hom_G M φ hφ U.1 χ g hg
  obtain ⟨ρ₂, ha2, hp2, hfst2⟩ : ∃ ρ₂ : (G' ⊗ Over.mk (σ ≫ p)).left ⟶ (G.X ⊗ Over.mk p).left,
      a' ≫ σ = ρ₂ ≫ act.smul.left ∧ pr' ≫ σ = ρ₂ ≫ (snd G.X (Over.mk p)).left ∧
      ρ₂ ≫ (fst G.X (Over.mk p)).left = (fst G' (Over.mk (σ ≫ p)) ≫ fst G.X Gm).left := by
    refine ⟨(fst G.X Gm ⊗ₘ Over.homMk σ rfl).left, ?_, ?_, ?_⟩
    · rw [smul_comp_σ, Over.comp_left]
    · show (snd G' (Over.mk (σ ≫ p))).left ≫ σ = _
      rw [← Over.comp_left, tensorHom_snd]
      rfl
    · rw [← Over.comp_left, tensorHom_fst]
      rfl
  have hO2 : O' ≤ ρ₂ ⁻¹ᵁ (act.smul.left ⁻¹ᵁ U.1 ⊓ (snd G.X (Over.mk p)).left ⁻¹ᵁ U.1) := by
    intro z hz
    have h2 : act.smul.left (ρ₂ z) = σ (a' z) := by
      rw [← Scheme.Hom.comp_apply, ← ha2]; rfl
    have h3 : σ (a' z) ∈ U.1 := hz.1
    have h4 : (snd G.X (Over.mk p)).left (ρ₂ z) = σ (pr' z) := by
      rw [← Scheme.Hom.comp_apply, ← hp2]; rfl
    have h5 : σ (pr' z) ∈ U.1 := hz.2
    have h6 : act.smul.left (ρ₂ z) ∈ U.1 := h2 ▸ h3
    have h7 : (snd G.X (Over.mk p)).left (ρ₂ z) ∈ U.1 := h4 ▸ h5
    exact ⟨h6, h7⟩
  have key2 := transfer_hom ρ₂ σ act.smul.left (snd G.X (Over.mk p)).left a' pr' ha2 hp2 U.1 g
    _ O' inf_le_left inf_le_right inf_le_left inf_le_right hO2 _ hHG
  have hfst3 : ρ₂ ≫ (fst G.X (Over.mk p) ≫ φ.inv.hom).left =
      (fst G' (Over.mk (σ ≫ p)) ≫ fst G.X Gm ≫ φ.inv.hom).left := by
    rw [Over.comp_left, ← Category.assoc, hfst2, ← Over.comp_left, Category.assoc]
  have hc1 : ρ₂.appTop ((fst G.X (Over.mk p) ≫ φ.inv.hom).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) =
      (fst G' (Over.mk (σ ≫ p)) ≫ fst G.X Gm ≫ φ.inv.hom).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) := by
    rw [← hfst3, Scheme.Hom.comp_appTop]; rfl
  have hconst2 := (appLE_res_top ρ₂ (act.smul.left ⁻¹ᵁ U.1 ⊓
      (snd G.X (Over.mk p)).left ⁻¹ᵁ U.1) O' hO2
    ((fst G.X (Over.mk p) ≫ φ.inv.hom).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)))).trans
    (congrArg _ hc1)
  have hflat : Flat pr' :=
    inferInstanceAs (Flat (Limits.pullback.snd G'.hom (Over.mk (σ ≫ p)).hom))
  have hG : Scheme.Hom.appLE a' (σ ⁻¹ᵁ U.1) O' inf_le_left (σ.app U.1 g) =
      (G' ⊗ Over.mk (σ ≫ p)).left.presheaf.map (homOfLE le_top).op
        ((fst G' (Over.mk (σ ≫ p)) ≫ fst G.X Gm ≫ φ.inv.hom).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) *
        Scheme.Hom.appLE pr' (σ ⁻¹ᵁ U.1) O' inf_le_right (σ.app U.1 g) :=
    key2.trans (congrArg (fun t => t * Scheme.Hom.appLE pr' (σ ⁻¹ᵁ U.1) O' inf_le_right
      (σ.app U.1 g)) hconst2)
  have hL : (fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) *
      (fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
    exact appTop_T_one_mul_inv _
  have hmain := hom_core a' pr' (σ ⁻¹ᵁ U.1) O' inf_le_left inf_le_right s y (σ.app U.1 g)
    e.toNat (-e).toNat hy hreg
    ((fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)))
    ((fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) hL smul_s _ hG
  have hc2 : (G' ⊗ Over.mk (σ ≫ p)).left.presheaf.map (homOfLE le_top).op
      ((fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) =
      (G' ⊗ Over.mk (σ ≫ p)).left.presheaf.map (homOfLE le_top).op
        ((fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) ^ e.toNat *
      (G' ⊗ Over.mk (σ ≫ p)).left.presheaf.map (homOfLE le_top).op
        ((fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) ^ (-e).toNat :=
    restrict_T_e _ O' e
  change Scheme.Hom.appLE a' (σ ⁻¹ᵁ U.1) O' inf_le_left y =
    (G' ⊗ Over.mk (σ ≫ p)).left.presheaf.map (homOfLE le_top).op c *
      Scheme.Hom.appLE pr' (σ ⁻¹ᵁ U.1) O' inf_le_right y
  refine hmain.trans (congrArg (fun t => t * Scheme.Hom.appLE pr' (σ ⁻¹ᵁ U.1) O' inf_le_right y)
    ((congrArg (fun t => _ * t) hc2.symm).trans (map_mul _ _ _).symm))

end N2

section N3

private theorem res_bijective {X' : Scheme.{u}} {V₁ V₂ : X'.Opens} (e : V₁ ≤ V₂) (h : V₂ ≤ V₁) :
    Function.Bijective (X'.presheaf.map (homOfLE e).op) := by
  obtain rfl := le_antisymm e h
  have : (homOfLE e) = 𝟙 _ := rfl
  rw [this, op_id, X'.presheaf.map_id]
  exact Function.bijective_id

/-- The identification `Γ(X', V') ≅ Γ(V', ⊤)` of an open subscheme, as a restriction. -/
private theorem iota_appLE_eq {X' : Scheme.{u}} (V : X'.Opens)
    (h : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Scheme.Hom.appLE V.ι V ⊤ h = X'.presheaf.map (homOfLE (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2)).op := by
  rw [Scheme.Opens.ι_appLE]
  rfl

private theorem appLE_top_top {P Q : Scheme.{u}} (f : P ⟶ Q) (h : (⊤ : P.Opens) ≤ f ⁻¹ᵁ ⊤)
    (x : Γ(Q, ⊤)) : Scheme.Hom.appLE f ⊤ ⊤ h x = f.appTop x := by
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  have h1 : P.presheaf.map (homOfLE h).op = 𝟙 _ := by
    rw [← P.presheaf.map_id]
    rfl
  rw [h1]
  rfl

/-- `Φ g = j^* (g)`, the compatibility of the chart with `σ^*`. -/
private theorem chart_pullback {X X' : Scheme.{u}} (σ : X' ⟶ X) (U : X.affineOpens) {A : Type u}
    [CommRing A] [Algebra Γ(X, U) A] (j : (σ ⁻¹ᵁ U).toScheme ⟶ Spec (.of A))
    (hcomm : σ ∣_ U ≫ U.2.isoSpec.hom = j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)))
    (g : Γ(X, U)) :
    Scheme.Hom.appLE (σ ⁻¹ᵁ U.1).ι (σ ⁻¹ᵁ U.1) ⊤ (by simp) (σ.app U.1 g) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv (algebraMap Γ(X, U) A g)) := by
  have e1 : (σ ⁻¹ᵁ U.1).ι ≫ σ = j ≫ (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)) ≫
      U.2.fromSpec) := by
    have h1 : σ ∣_ U.1 ≫ U.2.isoSpec.hom ≫ U.2.fromSpec = (σ ⁻¹ᵁ U.1).ι ≫ σ := by
      rw [← morphismRestrict_ι]
      exact congrArg (σ ∣_ U.1 ≫ ·) (IsAffineOpen.isoSpec_hom_fromSpec U.2)
    rw [← h1, ← Category.assoc, hcomm, Category.assoc]
  have hT : (⊤ : (Spec (.of A)).Opens) ≤
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)) ≫ U.2.fromSpec) ⁻¹ᵁ U.1 := by
    intro x _
    have : (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)) ≫ U.2.fromSpec) x ∈
        Set.range U.2.fromSpec := ⟨_, rfl⟩
    rwa [U.2.range_fromSpec] at this
  have hF : (⊤ : (Spec Γ(X, U)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.1 := by
    rw [U.2.fromSpec_preimage_self]
  have hS : (⊤ : (Spec (.of A)).Opens) ≤
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A))) ⁻¹ᵁ ⊤ := fun x _ => trivial
  have hΦ1 := congr($(Scheme.Hom.appLE_comp_appLE (σ ⁻¹ᵁ U.1).ι σ U.1 (σ ⁻¹ᵁ U.1) ⊤ le_rfl
    (by simp)) g)
  have hΦ2 := congr($(appLE_congr_hom e1 U.1 ⊤ (by simp) (fun x _ => hT trivial)) g)
  have hΦ3 := congr($(Scheme.Hom.appLE_comp_appLE j
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)) ≫ U.2.fromSpec) U.1 ⊤ ⊤ hT
    (fun x _ => trivial)) g)
  have hΦ4 := congr($(Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X, U) A))) U.2.fromSpec U.1 ⊤ ⊤ hF hS) g)
  have hF1 := appLE_fromSpec U.2 hF
  have hN := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap Γ(X, U) A))) g)
  simp only [CommRingCat.comp_apply] at hΦ1 hΦ3 hΦ4 hN
  have happ : σ.app U.1 g = Scheme.Hom.appLE σ U.1 (σ ⁻¹ᵁ U.1) le_rfl g :=
    congr($(Scheme.Hom.app_eq_appLE (U := U.1) σ) g)
  refine (congrArg (Scheme.Hom.appLE (σ ⁻¹ᵁ U.1).ι (σ ⁻¹ᵁ U.1) ⊤ (by simp)) happ).trans
    (hΦ1.trans (hΦ2.trans (hΦ3.symm.trans ((appLE_top_top j _ _).trans ?_))))
  refine congrArg (fun t => j.appTop t) ?_
  have h5 : (Scheme.Hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A))) ⊤ ⊤ hS)
      ((Scheme.Hom.appLE U.2.fromSpec U.1 ⊤ hF) g) =
      (Scheme.ΓSpecIso (.of A)).inv (algebraMap Γ(X, U) A g) := by
    rw [hF1, appLE_top_top]
    exact hN.symm
  exact hΦ4.symm.trans h5

private theorem affine_basicOpen_of_chart {X' : Scheme.{u}} (V' : X'.Opens) (s : Γ(X', ⊤))
    {A : Type u} [CommRing A] (j : V'.toScheme ⟶ Spec (.of A)) [IsOpenImmersion j]
    (xT a : A) (G : Γ(X', V')) (e : ℕ)
    (hrel : j.appTop ((Scheme.ΓSpecIso (.of A)).inv a) *
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) ^ e =
      Scheme.Hom.appLE V'.ι V' ⊤ (by simp) G)
    (hs : j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) = V'.ι.appTop s)
    (hrangeD : (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a) ≤ j.opensRange)
    (hreg : ∀ (x : X'), x ∈ V' →
      IsSMulRegular (X'.presheaf.stalk x) (X'.presheaf.germ ⊤ x trivial s))
    (y : Γ(X', V')) (hy : y * X'.presheaf.map (homOfLE le_top).op s ^ e = G) :
    IsAffineOpen (X'.basicOpen y) := by
  have hle1 : V'.ι ''ᵁ ⊤ ≤ V' := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hle2 : V' ≤ V'.ι ''ᵁ ⊤ := by
    intro x hx
    exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hΦ : Function.Bijective (Scheme.Hom.appLE V'.ι V' ⊤ (by simp)) := by
    rw [iota_appLE_eq]
    exact res_bijective hle1 hle2
  obtain ⟨y₀, hy₀⟩ := hΦ.2 (j.appTop ((Scheme.ΓSpecIso (.of A)).inv a))
  have h1 : Scheme.Hom.appLE V'.ι V' ⊤ (by simp) (X'.presheaf.map (homOfLE le_top).op s) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) := by
    rw [hs]
    refine (appLE_top_res V'.ι V' ⊤ (by simp) s).trans ?_
    have h2 : (V'.toScheme).presheaf.map (homOfLE (le_top : (⊤ : V'.toScheme.Opens) ≤ ⊤)).op =
        𝟙 _ := by
      rw [← V'.toScheme.presheaf.map_id]
      rfl
    rw [h2]
    rfl
  have h4 : y₀ * X'.presheaf.map (homOfLE le_top).op s ^ e = G := by
    apply hΦ.1
    rw [map_mul, map_pow, hy₀, h1]
    exact hrel
  have hregs : IsSMulRegular Γ(X', V') (X'.presheaf.map (homOfLE le_top).op s) :=
    isSMulRegular_of_germ _ (fun x hx => by
      have := TopCat.Presheaf.germ_res_apply X'.presheaf (homOfLE (le_top : V' ≤ ⊤)) x hx s
      rw [this]
      exact hreg x hx)
  have hyy : y = y₀ := by
    have := (hregs.pow e) (show _ • y = _ • y₀ from by
      simp only [smul_eq_mul]
      rw [mul_comm, hy, ← h4, mul_comm])
    exact this
  subst hyy
  have hΦres : Scheme.Hom.appLE V'.ι V' ⊤ (by simp) y =
      X'.presheaf.map (homOfLE hle1).op y := by
    rw [iota_appLE_eq]
    rfl
  have hb : X'.basicOpen (Scheme.Hom.appLE V'.ι V' ⊤ (by simp) y : Γ(X', V'.ι ''ᵁ ⊤)) =
      X'.basicOpen y := by
    refine (congrArg X'.basicOpen hΦres).trans
      ((Scheme.basicOpen_res X' y (homOfLE hle1).op).trans ?_)
    exact inf_eq_right.2 (le_trans (X'.basicOpen_le y) hle2)
  have hc := Scheme.Opens.ι_image_basicOpen V' (Scheme.Hom.appLE V'.ι V' ⊤ (by simp) y)
  have hd := Scheme.preimage_basicOpen j ((Scheme.ΓSpecIso (.of A)).inv a)
  have hD : IsAffineOpen ((Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a)) :=
    (isAffineOpen_top _).basicOpen _
  have hE := (hD.preimage_of_isOpenImmersion j hrangeD).image_of_isOpenImmersion V'.ι
  have hfin : X'.basicOpen y = V'.ι ''ᵁ (j ⁻¹ᵁ (Spec (.of A)).basicOpen
      ((Scheme.ΓSpecIso (.of A)).inv a)) :=
    (hb.symm.trans hc.symm).trans (congrArg (V'.ι ''ᵁ ·)
      ((congrArg V'.toScheme.basicOpen hy₀).trans hd.symm))
  rw [hfin]
  exact hE

end N3

section N4

private theorem isSMulRegular_T_sub {R : Type*} [CommRing R] (A : Subalgebra R R[T;T⁻¹]) (a : A)
    (ha : (a : R[T;T⁻¹]) = T 1) : IsSMulRegular A a := by
  intro u v h
  apply Subtype.ext
  have h' : (a : R[T;T⁻¹]) * u = a * v := by
    have := congrArg Subtype.val h
    simpa using this
  rw [ha] at h'
  exact (isUnit_T (R := R) 1).mul_right_injective h'

private theorem rangeD_aux {A : Type u} [CommRing A] {W : Scheme.{u}} (j : W ⟶ Spec (.of A))
    [IsOpenImmersion j] (S : Set A) (hrange : (j.opensRange : Set (Spec (.of A))) =
      ((Spec (.of A)).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso (.of A)).inv '' S))ᶜ)
    (a : A) (ha : a ∈ S) :
    (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a) ≤ j.opensRange := by
  intro x hx
  rw [← SetLike.mem_coe, hrange]
  intro hz
  rw [Scheme.mem_zeroLocus_iff] at hz
  exact hz _ ⟨a, ha, rfl⟩ hx

private theorem hrel_aux {Γ A : Type u} [CommRing Γ] [CommRing A] [Algebra Γ A] {P : Scheme.{u}}
    (j : P ⟶ Spec (.of A)) (a xT : A) (g : Γ) (e : ℕ) (hrel : a * xT ^ e = algebraMap Γ A g)
    (G : Γ(P, ⊤)) (hG : G = j.appTop ((Scheme.ΓSpecIso (.of A)).inv (algebraMap Γ A g))) :
    j.appTop ((Scheme.ΓSpecIso (.of A)).inv a) *
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) ^ e = G := by
  rw [hG, ← hrel]
  simp only [map_mul, map_pow]

private theorem rees_C_T_mem {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) (U : X.affineOpens)
    (e : ℤ) (g : Γ(X, U)) (hg : g ∈ (weightedSectionIdeal K d e).ideal U) :
    (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  intro e'
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]
  split_ifs with h
  · have : e = e' := by omega
    rw [← this]; exact hg
  · exact zero_mem _

private theorem chart_facts {k : Type u} [Field k] {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    (K : X.IdealSheafData) (d : ℕ) (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (hcob : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p)),
      IsCobordantBlowup p K d σ s)
    (h1 : ∀ U : X.affineOpens, (1 : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U)
    (U : X.affineOpens) :
    (∀ x : X', x ∈ σ ⁻¹ᵁ U.1 →
      IsSMulRegular (X'.presheaf.stalk x) (X'.presheaf.germ ⊤ x trivial s)) ∧
    (∀ (e : ℤ) (g : Γ(X, U)), 0 < e → g ∈ (weightedSectionIdeal K d e).ideal U →
      ∀ y : Γ(X', σ ⁻¹ᵁ U.1), y * X'.presheaf.map (homOfLE le_top).op s ^ e.toNat =
        σ.app U.1 g * X'.presheaf.map (homOfLE le_top).op s ^ (-e).toNat →
      IsAffineOpen (X'.basicOpen y)) := by
  obtain ⟨_, hc⟩ := hcob
  obtain ⟨j, hj, hrange, hcomm, ⟨xT, hxT, hs⟩, -⟩ := hc.exists_chart U
  haveI := hj
  have hxreg : IsSMulRegular _ xT := isSMulRegular_T_sub _ xT hxT
  have hreg1 : ∀ x : X', x ∈ σ ⁻¹ᵁ U.1 →
      IsSMulRegular (X'.presheaf.stalk x) (X'.presheaf.germ ⊤ x trivial s) :=
    fun x hx => stalk_regular_of_chart (σ ⁻¹ᵁ U.1).ι s j xT hxreg hs ⟨x, hx⟩
  refine ⟨hreg1, fun e g he hg y hy => ?_⟩
  have hmem : (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈
      Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) :=
    Algebra.subset_adjoin (rees_C_T_mem K d U e g hg)
  have hTT : (C g * T (-e) : Γ(X, U)[T;T⁻¹]) * T 1 ^ e.toNat = C g := by
    rw [T_pow, mul_one, mul_assoc, ← T_add]
    have : -e + (e.toNat : ℤ) = 0 := by omega
    rw [this, T_zero, mul_one]
  have hrel : (⟨C g * T (-e), hmem⟩ : Algebra.adjoin Γ(X, U)
      (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])) * xT ^ e.toNat =
      algebraMap Γ(X, U) _ g := by
    apply Subtype.ext
    show (C g * T (-e) : Γ(X, U)[T;T⁻¹]) * (xT : Γ(X, U)[T;T⁻¹]) ^ e.toNat = C g
    rw [hxT]
    exact hTT
  have hvert : (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U := by
    have h2 : (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U ⊓
        Submodule.span Γ(X, U) (T '' Set.Iio 0) := by
      refine ⟨rees_C_T_mem K d U e g hg, ?_⟩
      have : (C g * T (-e) : Γ(X, U)[T;T⁻¹]) = g • T (-e) := (smul_eq_C_mul g (T (-e))).symm
      rw [this]
      exact Submodule.smul_mem _ g (Submodule.subset_span ⟨-e, by simp only [Set.mem_Iio]; omega,
        rfl⟩)
    have := Submodule.mul_mem_mul h2 (h1 U)
    rwa [mul_one] at this
  have hrangeD := rangeD_aux j
    {x | (x : Γ(X, U)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U} hrange
    ⟨C g * T (-e), hmem⟩ hvert
  have hrel2 := hrel_aux j ⟨C g * T (-e), hmem⟩ xT g e.toNat hrel
    (Scheme.Hom.appLE (σ ⁻¹ᵁ U.1).ι (σ ⁻¹ᵁ U.1) ⊤ (by simp) (σ.app U.1 g))
    (chart_pullback σ U j hcomm g)
  have hy' : y * X'.presheaf.map (homOfLE le_top).op s ^ e.toNat = σ.app U.1 g := by
    have h0 : (-e).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at hy
    exact hy
  exact affine_basicOpen_of_chart (σ ⁻¹ᵁ U.1) s j xT _ (σ.app U.1 g) e.toNat hrel2 hs hrangeD
    hreg1 y hy'

end N4

section Final

private theorem one_mem_weightedReesAlgebra {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) : (1 : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  have := rees_C_T_mem K d U 0 1 (by
    rw [weighted_eq_top_of_nonpos' K d 0 le_rfl, Scheme.IdealSheafData.ideal_top]; trivial)
  simpa using this

private theorem ideal_mul_le_of_le {X : Scheme.{u}} {I J K : X.IdealSheafData} (h : I * J ≤ K)
    (U : X.affineOpens) : I.ideal U * J.ideal U ≤ K.ideal U := by
  refine Ideal.mul_le.2 fun a ha b hb => ?_
  exact h U (Ideal.mul_mem_mul ha hb)

private theorem comap_stable_of_iso {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    {G : Mon (Over (Spec (.of k)))} {act : ModObj G.X (Over.mk p)}
    {M : Type u} [AddCommMonoid M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ G)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
    (J : X.IdealSheafData)
    (h : J.comap act.smul.left = J.comap (snd _ (Over.mk p)).left) :
    J.comap (actL (M := M) (Over.mk p)) = J.comap (prL (M := M) (Over.mk p)) := by
  have h1 : actL (M := M) (Over.mk p) = (φ.hom.hom ▷ Over.mk p).left ≫ act.smul.left := by
    show (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (X := Over.mk p)).left = _
    rw [hφ]; rfl
  have h2 : prL (M := M) (Over.mk p) =
      (φ.hom.hom ▷ Over.mk p).left ≫ (snd G.X (Over.mk p)).left := by
    show (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)).left = _
    rw [← Over.comp_left, whiskerRight_snd]
  rw [h1, h2, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h]

end Final

open Classical in
/-- **The graded algebra of invariants over the previous quotient.** Let `Spec k[M]` act on `W`
through the isomorphism `φ` with the monoid object `G`, let `π : W ⟶ Y` be a good quotient, let
the ideals of sections `J_e` of `K^{1/d}` be `G`-stable, and let `σ : W' ⟶ W` be the cobordant
blow-up along `K^{1/d}` with exceptional coordinate `s`, with an action of `G × 𝔾ₘ` for which `σ`
is equivariant and `a^*(s) = λ⁻¹ s`. Then there is a quasi-coherent `ℕ`-graded `𝒪_Y`-algebra `𝒜`
with `𝒜_0 = 𝒪_Y` such that for every affine open `V ⊆ Y`, with `π⁻¹(V) = Spec R` affine:
`π⁻¹(V)` is stable; each `J_e(R)` is homogeneous; `A(J)(R)` is graded by `M × ℤ` with pieces
`J_e(R)_χ u^e`; the sections `g u^e`, `g ∈ J_e(R)_χ`, of `σ⁻¹(π⁻¹ V)` are homogeneous of degree
`(χ, e)` for `G × 𝔾ₘ`, and their non-vanishing loci are affine for `e > 0`; and
`𝒜(V) ≅ ⨁_{e ≥ 0} J_e(R)_0 u^e` as graded `𝒪_Y(V)`-algebras, compatibly with restriction. -/
@[mmp "lem_tzn1_qt_tower_invariant_algebra"]
public theorem IsGoodQuotient.exists_gradedAlgebra_of_isCobordantBlowup {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {G : Mon (Over (Spec (.of k)))}
    {act : ModObj G.X (Over.mk p)}
    (M : Type u) [AddCommMonoid M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ G)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
    {Y : Scheme.{u}} {π : X ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk p) M π)
    (K : X.IdealSheafData) (d : ℕ)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk p)).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (act' : ModObj (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p)))
    (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ p)), IsCobordantBlowup p K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ p))).left.appTop s) :
    let Gm := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))
    let D := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
    ∃ (𝒜 : SheafOfModules.GradedAlgebra.{u, u, u, u} Y.ringCatSheaf)
      (_ : ∀ (i j : ℤ) (V : Y.Opensᵒᵖ) (a : (𝒜.piece i).val.obj V)
        (b : (𝒜.piece j).val.obj V), (𝒜.mul i j).app V a b ≍ (𝒜.mul j i).app V b a)
      (_ : ∀ n < 0, IsZero (𝒜.piece n))
      (_ : ∀ n, (𝒜.piece n).IsQuasicoherent),
      (∀ V : Y.Opens, Function.Bijective
        (fun r : Y.ringCatSheaf.obj.obj (op V) ↦ r • 𝒜.one.eval (op V))) ∧
      ∃ ι : ∀ (V : Y.Opens) (e : ℤ), (𝒜.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V),
        ∀ V : Y.Opens, IsAffineOpen V → ∃ hO : IsAffineOpen (π ⁻¹ᵁ V),
          let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
          let J : ℤ → Ideal Γ(X, U) := fun e ↦ (weightedSectionIdeal K d e).ideal U
          let R : M → AddSubgroup Γ(X, U) := fun χ ↦ homogeneousSections χ (Over.mk p) U.1
          -- `π⁻¹(V)` is stable under the action
          (ModObj.smul (M := D) (X := Over.mk p)).left ⁻¹ᵁ (U : X.Opens) =
            (snd D (Over.mk p)).left ⁻¹ᵁ (U : X.Opens) ∧
          -- each `J_e(R)` is homogeneous
          (∀ e : ℤ, J e = Ideal.span (⋃ χ : M, (J e : Set Γ(X, U)) ∩ (R χ : Set Γ(X, U)))) ∧
          -- `A = A(J)(U)` is graded by `M × ℤ` with pieces `J_e(R)_χ u^e`
          (let A := Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])
           let piece : M × ℤ → AddSubgroup A := fun χe ↦
             ((J χe.2).toAddSubgroup ⊓ R χe.1).map
                 ((AddMonoidHom.mulRight (T (-χe.2))).comp
                   (C : Γ(X, U) →+* Γ(X, U)[T;T⁻¹]).toAddMonoidHom)
               |>.comap A.val.toRingHom.toAddMonoidHom
           DirectSum.IsInternal piece ∧ SetLike.GradedMonoid piece) ∧
          -- the sections `g u^e` of `σ⁻¹(U)` are homogeneous of degree `(χ, e)` for `T × 𝔾ₘ`
          (∀ (e : ℤ) (χ : M) (g : Γ(X, U)), g ∈ J e → g ∈ R χ →
            ∀ y : Γ(X', σ ⁻¹ᵁ U),
              y * X'.presheaf.map (homOfLE le_top).op s ^ e.toNat =
                σ.app U g * X'.presheaf.map (homOfLE le_top).op s ^ (-e).toNat →
              (let G' := (G ⊗ Mon.mk Gm).X
               let a' := (ModObj.smul (M := G') (X := Over.mk (σ ≫ p))).left
               let pr' := (snd G' (Over.mk (σ ≫ p))).left
               let O' := a' ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr' ⁻¹ᵁ (σ ⁻¹ᵁ U)
               let c : Γ((G' ⊗ Over.mk (σ ≫ p)).left, ⊤) :=
                 (fst G' (Over.mk (σ ≫ p)) ≫ fst G.X Gm ≫ φ.inv.hom).left.appTop
                     ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
                       (AddMonoidAlgebra.of' k M χ)) *
                   (fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
                     ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))
               (a'.app _ y |_ O') = (c |_ O') * (pr'.app _ y |_ O')) ∧
              (0 < e → IsAffineOpen (X'.basicOpen y))) ∧
          -- `𝒜(V) ≅ ⨁_{e ≥ 0} J_e(R)_0 u^e`, as graded `𝒪_Y(V)`-algebras, naturally in `V`
          (∀ e : ℤ, Function.Injective (ι V e)) ∧
          (∀ e : ℕ, Set.range (ι V e) = (J e : Set Γ(X, U)) ∩ (R 0 : Set Γ(X, U))) ∧
          (∀ (e : ℤ) (x y : (𝒜.piece e).val.obj (op V)), ι V e (x + y) = ι V e x + ι V e y) ∧
          (∀ (e : ℤ) (r : Y.ringCatSheaf.obj.obj (op V)) (x : (𝒜.piece e).val.obj (op V)),
            ι V e (r • x) = π.app V r * ι V e x) ∧
          (∀ (i j : ℤ) (x : (𝒜.piece i).val.obj (op V)) (y : (𝒜.piece j).val.obj (op V)),
            ι V (i + j) ((𝒜.mul i j).app (op V) x y) = ι V i x * ι V j y) ∧
          ι V 0 (𝒜.one.eval (op V)) = 1 ∧
          (∀ (V' : Y.Opens) (_ : IsAffineOpen V') (h : V' ≤ V) (e : ℤ)
            (x : (𝒜.piece e).val.obj (op V)),
            ι V' e ((𝒜.piece e).val.map (homOfLE h).op x) =
              X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x)) := by
  intro Gm D
  obtain ⟨hπaff, hπinv, hπV⟩ := hπ
  haveI := hπaff
  have hinj : ∀ V : Y.Opens, IsAffineOpen V → Function.Injective (π.app V) :=
    fun V hV => (hπV V hV).1
  have hrange : ∀ V : Y.Opens, IsAffineOpen V → ∀ x : Γ((Over.mk p).left, π ⁻¹ᵁ V),
      x ∈ homogeneousSections (0 : M) (Over.mk p) (π ⁻¹ᵁ V) → ∃ r, π.app V r = x :=
    fun V hV x hx => (Set.ext_iff.1 (hπV V hV).2 x).2 hx
  have hπ' : actL (M := M) (Over.mk p) ≫ π = prL (M := M) (Over.mk p) ≫ π := hπinv
  refine ⟨gAlg (Xo := Over.mk p) π K d hπ', ?_, ?_, ?_, ?_,
    fun V e => gAmb (Xo := Over.mk p) π K d hπ' e V, ?_⟩
  · exact gAlg_mul_comm (Xo := Over.mk p) π K d hπ'
  · exact fun n hn => isZero_gPiece_neg (Xo := Over.mk p) π K d hπ' n hn
  · exact gAlg_isQuasicoherent (Xo := Over.mk p) π K d hπ'
  · exact gAlg_h0 (Xo := Over.mk p) π K d hπ' hinj hrange
  intro V hV
  have hO : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  refine ⟨hO, ?_⟩
  intro U J R
  have hst : (actL (M := M) (Over.mk p)) ⁻¹ᵁ (π ⁻¹ᵁ V) = (prL (M := M) (Over.mk p)) ⁻¹ᵁ (π ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ']
  have hJD : ∀ e : ℤ, (weightedSectionIdeal K d e).comap (actL (M := M) (Over.mk p)) =
      (weightedSectionIdeal K d e).comap (prL (M := M) (Over.mk p)) := fun e =>
    comap_stable_of_iso φ hφ _ (comap_weightedSectionIdeal e)
  have hJhom : ∀ e : ℤ, J e = Ideal.span (⋃ χ : M, (J e : Set Γ(X, U)) ∩ (R χ : Set Γ(X, U))) :=
    fun e => ideal_eq_span_homogeneousSections (X := Over.mk p) hO hst _ (hJD e)
  obtain ⟨hint, hRmul, hR1⟩ := isInternal_homogeneousSections (X := Over.mk p) hO hst
  obtain ⟨hreg, haff⟩ := chart_facts (p := p) K d σ s isCobordantBlowup
    (one_mem_weightedReesAlgebra K d) U
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := gAlg_iota_props (Xo := Over.mk p) π K d hπ' V hV
  refine ⟨hst, hJhom, ?_, ?_, i1, fun e => i2 e, i3, i4, i5, i6, i7⟩
  · have hJ0 : J 0 = ⊤ := by
      show (weightedSectionIdeal K d 0).ideal U = ⊤
      rw [weighted_eq_top_of_nonpos' K d 0 le_rfl, Scheme.IdealSheafData.ideal_top]
      rfl
    exact rees_graded (fun χ : M => homogeneousSections χ (Over.mk p) U.1) hint hRmul hR1 J hJ0
      (fun e f => ideal_mul_le_of_le ((weightedSectionIdeal_mul_le_and_antitone K d).1 e f) U)
      hJhom (weightedReesAlgebra K d U) (fun f => Iff.rfl)
  · intro e χ g hg hgχ y hy
    refine ⟨cobordant_hom M φ hφ σ s act' U smul_comp_σ smul_s hreg e χ g hgχ y hy, ?_⟩
    intro he
    exact haff e g he hg y hy

end MMP
