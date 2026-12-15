module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Kaehler.FormallySmoothFundamentalSequence

/-!
# Twisting coordinates by units keeps smoothness

Let `h = (h_i)_i : Z ⟶ 𝔸(n; S)` be a smooth morphism of schemes over `S`, with `n` finite, and
let `z₀ ∈ Z` be a point at which every coordinate `h_i` vanishes. For units `ε_i ∈ Γ(Z, ⊤)ˣ`
the twisted morphism `(ε_i h_i)_i : Z ⟶ 𝔸(n; S)` is smooth on an open neighbourhood of `z₀`.

Indeed `Z` is smooth over `S`, and a morphism `Z ⟶ 𝔸(n; S)` over `S` is smooth at `z₀` exactly
when the differentials of its coordinates are linearly independent in `Ω_{Z/S} ⊗ κ(z₀)`. Since
`h_i(z₀) = 0`, one has `d(ε_i h_i)(z₀) = ε_i(z₀) · dh_i(z₀)` with `ε_i(z₀) ≠ 0`, so the twisted
differentials are again linearly independent.

## Main results

* `exists_smooth_homOfVector_units_mul`: the twisted morphism `(ε_i h_i)_i` is smooth on an
  open neighbourhood of `z₀`.

## Implementation notes

Classically, `Z` is a smooth complex variety, `h` is a morphism to `𝔸^r_ℂ` and `z₀` is a closed
point mapping to the origin. Here the base is an arbitrary scheme `S` and the point
`z₀` is arbitrary; "`h(z₀) = 0`" is expressed as `z₀ ∉ Z.basicOpen (h_i)` for every coordinate
`h_i`, that is, each `h_i` vanishes in the residue field `κ(z₀)`. Smoothness of `Z` over the base
is not assumed, since it follows from that of `h` and of `𝔸(n; S) ⟶ S`. The coordinates of a
morphism to affine space are `h.appTop (AffineSpace.coord S i)`, and the twisted morphism is
`AffineSpace.homOfVector` of the twisted coordinates over the structure map `Z ⟶ S`.

The proof works on an affine open `W ⊆ S` around the image of `z₀`, where the sections of
`𝔸(n; S)` over the preimage of `W` form the polynomial ring `Γ(S, W)[X_i]`. At the local ring of
`z₀` the Jacobi–Zariski criterion for formal smoothness of `Γ(Z, V)` over this polynomial ring is
the injectivity of `κ(z₀) ⊗ Ω_{Γ(S, W)[X_i]/Γ(S, W)} → κ(z₀) ⊗ Ω_{Γ(Z, V)/Γ(S, W)}`, and the
twist rescales the images of the basis `dX_i` by the nonzero scalars `ε_i(z₀)`.

## References

* [Stacks Project, Tag 02K4](https://stacks.math.columbia.edu/tag/02K4)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

section Algebraic

open TensorProduct IsLocalRing

/-- **Jacobi–Zariski criterion for formal smoothness.** Let `R → A → B` with `B` local and
formally smooth over `R`, `Ω[A⁄R]`, `Ω[B⁄R]` finite. Then `B` is formally smooth over `A` if and
only if `K ⊗[B] (B ⊗[A] Ω[A⁄R]) → K ⊗[B] Ω[B⁄R]` is injective, `K` the residue field of `B`. -/
private theorem formallySmooth_iff_injective_lTensor_mapBaseChange {R A B : Type*} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [IsLocalRing B] [Module.Finite A Ω[A⁄R]]
    [Algebra.FormallySmooth R B] [Module.Finite B Ω[B⁄R]] :
    Algebra.FormallySmooth A B ↔
      Function.Injective ((KaehlerDifferential.mapBaseChange R A B).lTensor (ResidueField B)) := by
  have hex := KaehlerDifferential.exact_mapBaseChange_map R A B
  have hsurj := KaehlerDifferential.map_surjective R A B
  rw [Algebra.formallySmooth_iff A B]
  constructor
  · rintro ⟨_, _⟩
    have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R A B) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := ((Algebra.H1Cotangent.exact_δ_mapBaseChange R A B) x).mp hx
      rw [Subsingleton.elim y 0, map_zero]
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (KaehlerDifferential.map R A B B) LinearMap.id hsurj
    have h12 := hex.split_tfae'.out 1 2
    obtain ⟨-, l, hl⟩ := h12.mp ⟨hinj, s, hs⟩
    refine Function.LeftInverse.injective (g := l.lTensor _) fun x => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hl, LinearMap.lTensor_id,
      LinearMap.id_apply]
  · intro hF
    have : Module.Projective B Ω[B⁄R] := ((Algebra.formallySmooth_iff R B).mp inferInstance).1
    have : Module.Free B Ω[B⁄R] := Module.free_of_flat_of_isLocalRing
    obtain ⟨l, hl⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).mpr hF
    have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R A B) :=
      Function.LeftInverse.injective (g := l) (LinearMap.congr_fun hl)
    have h21 := hex.split_tfae'.out 2 1
    obtain ⟨-, s, hs⟩ := h21.mp ⟨hsurj, l, hl⟩
    refine ⟨.of_split s _ hs, ⟨fun x y => ?_⟩⟩
    have hδ : ∀ x, Algebra.H1Cotangent.δ R A B x = 0 := fun x => hinj (by
      rw [(Algebra.H1Cotangent.exact_δ_mapBaseChange R A B).apply_apply_eq_zero, map_zero])
    have hδi : Function.Injective (Algebra.H1Cotangent.δ R A B) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, rfl⟩ := ((Algebra.H1Cotangent.exact_map_δ R A B) x).mp hx
      rw [Subsingleton.elim z 0, map_zero]
    exact hδi (by rw [hδ x, hδ y])

variable {R B ι : Type*} [CommRing R] [CommRing B] [Algebra R B] [IsLocalRing B]

private theorem one_tmul_smul (b : B) (y : Ω[B⁄R]) :
    (1 : ResidueField B) ⊗ₜ[B] (b • y) = residue B b ⊗ₜ[B] y := by
  rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
  rfl

private theorem tmul_D_mul {x u : B} (hx : x ∈ maximalIdeal B) :
    (1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B (u * x) =
      residue B u • ((1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B x) := by
  rw [Derivation.leibniz, tmul_add, one_tmul_smul, one_tmul_smul,
    (residue_eq_zero_iff x).mpr hx, zero_tmul, add_zero, smul_tmul', smul_eq_mul, mul_one]

variable [Fintype ι] [DecidableEq ι]

private theorem injective_lTensor_mapBaseChange_iff
    [Algebra (MvPolynomial ι R) B] [IsScalarTower R (MvPolynomial ι R) B] :
    Function.Injective ((KaehlerDifferential.mapBaseChange R (MvPolynomial ι R) B).lTensor
        (ResidueField B)) ↔
      Function.Injective (fun c : ι → ResidueField B => ∑ i, c i •
        ((1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B
          (algebraMap (MvPolynomial ι R) B (MvPolynomial.X i)))) := by
  let b := (KaehlerDifferential.mvPolynomialBasis R ι).baseChange B
  let bK := b.baseChange (ResidueField B)
  have hG : ∀ c : ι → ResidueField B,
      (KaehlerDifferential.mapBaseChange R (MvPolynomial ι R) B).lTensor (ResidueField B)
        (bK.equivFun.symm c) = ∑ i, c i •
        ((1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B
          (algebraMap (MvPolynomial ι R) B (MvPolynomial.X i))) := by
    intro c
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bK, Module.Basis.baseChange_apply, b, KaehlerDifferential.mvPolynomialBasis_apply,
      smul_tmul', smul_eq_mul, mul_one, LinearMap.lTensor_tmul]
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  have : (fun c : ι → ResidueField B => ∑ i, c i •
        ((1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B
          (algebraMap (MvPolynomial ι R) B (MvPolynomial.X i)))) =
      ((KaehlerDifferential.mapBaseChange R (MvPolynomial ι R) B).lTensor
        (ResidueField B)) ∘ bK.equivFun.symm := by
    ext c; exact (hG c).symm
  rw [this]
  exact (Function.Injective.of_comp_iff' _ bK.equivFun.symm.bijective).symm

private theorem formallySmooth_iff_injective_sum (σ : MvPolynomial ι R →ₐ[R] B)
    [Algebra.FormallySmooth R B] [Module.Finite B Ω[B⁄R]] :
    σ.toRingHom.FormallySmooth ↔
      Function.Injective (fun c : ι → ResidueField B => ∑ i, c i •
        ((1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B (σ (MvPolynomial.X i)))) := by
  letI := σ.toRingHom.toAlgebra
  haveI : IsScalarTower R (MvPolynomial ι R) B :=
    IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  haveI : Module.Finite (MvPolynomial ι R) Ω[MvPolynomial ι R⁄R] :=
    Module.Finite.of_basis (KaehlerDifferential.mvPolynomialBasis R ι)
  exact (formallySmooth_iff_injective_lTensor_mapBaseChange (R := R)).trans
    injective_lTensor_mapBaseChange_iff

/-- Twisting the coordinates of a formally smooth map `R[X_i] → B` by units, at a local ring `B`
where the coordinates lie in the maximal ideal, keeps it formally smooth. -/
private theorem formallySmooth_twist [Algebra.FormallySmooth R B] [Module.Finite B Ω[B⁄R]]
    (φ ψ : MvPolynomial ι R →ₐ[R] B) (u : ι → B) (hu : ∀ i, IsUnit (u i))
    (hψ : ∀ i, ψ (MvPolynomial.X i) = u i * φ (MvPolynomial.X i))
    (hφ : ∀ i, φ (MvPolynomial.X i) ∈ maximalIdeal B) (h : φ.toRingHom.FormallySmooth) :
    ψ.toRingHom.FormallySmooth := by
  rw [formallySmooth_iff_injective_sum] at h ⊢
  have key : (fun c : ι → ResidueField B => ∑ i, c i •
        ((1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B (ψ (MvPolynomial.X i)))) =
      (fun c : ι → ResidueField B => ∑ i, c i •
        ((1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B (φ (MvPolynomial.X i)))) ∘
      (fun c i => c i * residue B (u i)) := by
    ext c
    simp only [Function.comp_apply, hψ, tmul_D_mul (hφ _), smul_smul]
  rw [key]
  refine h.comp fun c d hcd => funext fun i => ?_
  have := congrFun hcd i
  exact mul_right_cancel₀ ((residue_ne_zero_iff_isUnit _ |>.mpr (hu i))) this

end Algebraic

section Smoothness

open IsLocalRing

private theorem isSmoothAt_iff_formallySmooth_comp {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (p : Ideal B) [p.IsPrime] :
    (letI := f.toAlgebra; Algebra.IsSmoothAt A p) ↔
      ((algebraMap B (Localization.AtPrime p)).comp f).FormallySmooth := by
  letI := f.toAlgebra
  have : ((algebraMap B (Localization.AtPrime p)).comp f).toAlgebra =
      (inferInstance : Algebra A (Localization.AtPrime p)) :=
    Algebra.algebra_ext _ _ fun a =>
      (IsScalarTower.algebraMap_apply A B (Localization.AtPrime p) a).symm
  unfold RingHom.FormallySmooth
  rw [this]

/-- Smoothness at a prime `p` of `B` over a polynomial ring `A ≅ R[X_i]` survives twisting the
images of the coordinates by units, as long as the coordinates lie in `p`. -/
private theorem isSmoothAt_twist {R A B ι : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.Smooth R B] [Fintype ι] [DecidableEq ι]
    (E : MvPolynomial ι R ≃ₐ[R] A) (φ ψ : A →ₐ[R] B) (u : ι → B) (hu : ∀ i, IsUnit (u i))
    (hrel : ∀ i, ψ (E (MvPolynomial.X i)) = u i * φ (E (MvPolynomial.X i)))
    (p : Ideal B) [p.IsPrime] (hm : ∀ i, φ (E (MvPolynomial.X i)) ∈ p)
    (h : letI := φ.toRingHom.toAlgebra; Algebra.IsSmoothAt A p) :
    letI := ψ.toRingHom.toAlgebra; Algebra.IsSmoothAt A p := by
  refine (isSmoothAt_iff_formallySmooth_comp _ p).mpr ?_
  have h := (isSmoothAt_iff_formallySmooth_comp _ p).mp h
  let B' := Localization.AtPrime p
  let φ' : MvPolynomial ι R →ₐ[R] B' := ((IsScalarTower.toAlgHom R B B').comp φ).comp E.toAlgHom
  let ψ' : MvPolynomial ι R →ₐ[R] B' := ((IsScalarTower.toAlgHom R B B').comp ψ).comp E.toAlgHom
  have hE : (E.toRingEquiv.toRingHom).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective E.bijective
  have hE' : (E.symm.toRingEquiv.toRingHom).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective E.symm.bijective
  have h1 : φ'.toRingHom.FormallySmooth := by
    have := RingHom.FormallySmooth.comp hE h
    exact this
  have h2 : ψ'.toRingHom.FormallySmooth := by
    refine formallySmooth_twist φ' ψ' (fun i => algebraMap B B' (u i)) (fun i => (hu i).map _)
      ?_ ?_ h1
    · intro i
      simp [φ', ψ', hrel]
    · intro i
      simpa [φ'] using (IsLocalization.AtPrime.to_map_mem_maximal_iff B' p _).mpr (hm i)
  have := RingHom.FormallySmooth.comp hE' h2
  convert this using 1
  ext x
  simp [ψ']
  rfl

end Smoothness

section Geometric

open CategoryTheory.Limits

private theorem appLE_congr_hom {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ f' ⁻¹ᵁ U) :
    f.appLE U V e = f'.appLE U V e' := by
  subst h; rfl

private theorem appTop_eq_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appTop = f.appLE ⊤ ⊤ le_rfl := by
  unfold Scheme.Hom.appLE; simp; exact (Category.comp_id _).symm

private theorem bijective_appLE_of_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (V : X.Opens) (h : U = f ''ᵁ V) (e : V ≤ f ⁻¹ᵁ U) :
    Function.Bijective (f.appLE U V e).hom := by
  subst h
  have := ConcreteCategory.bijective_of_isIso (C := CommRingCat) (f.appIso V).hom
  rwa [Scheme.Hom.appIso_hom'] at this

private theorem bijective_eval₂Hom_coord {n : Type u} (W : Scheme.{u}) [IsAffine W] :
    Function.Bijective (MvPolynomial.eval₂Hom (𝔸(n; W) ↘ W).appTop.hom
      (AffineSpace.coord W) : MvPolynomial n Γ(W, ⊤) →+* Γ(𝔸(n; W), ⊤)) := by
  have h1 := AffineSpace.isoOfIsAffine_hom_appTop (n := n) W
  have : CommRingCat.ofHom (MvPolynomial.eval₂Hom (𝔸(n; W) ↘ W).appTop.hom
      (AffineSpace.coord W)) =
     (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(W, ⊤)))).inv ≫
      (AffineSpace.isoOfIsAffine n W).hom.appTop := by
    rw [h1, Iso.inv_hom_id_assoc]
  have h2 : IsIso (AffineSpace.isoOfIsAffine n W).hom.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (AffineSpace.isoOfIsAffine n W).hom.op))
  have h3 := ConcreteCategory.bijective_of_isIso (C := CommRingCat)
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(W, ⊤)))).inv ≫
      (AffineSpace.isoOfIsAffine n W).hom.appTop)
  rw [← this] at h3
  exact h3

/-- Over an affine open `W` of `S`, the sections of `𝔸(n; S)` over the preimage of `W` form the
polynomial ring over `Γ(S, W)` in the coordinates. -/
private theorem exists_ringEquiv_affineSpace {S : Scheme.{u}} {n : Type u} (W : S.Opens)
    (hW : IsAffineOpen W) :
    ∃ (U : (𝔸(n; S)).Opens) (_ : IsAffineOpen U) (hUW : U = (𝔸(n; S) ↘ S) ⁻¹ᵁ W)
      (E : MvPolynomial n Γ(S, W) ≃+* Γ(𝔸(n; S), U)),
      (∀ r, E (MvPolynomial.C r) = ((𝔸(n; S) ↘ S).appLE W U hUW.le).hom r) ∧
      ∀ i, E (MvPolynomial.X i) =
        (𝔸(n; S)).presheaf.map (homOfLE le_top).op (AffineSpace.coord S i) := by
  haveI : IsAffine (W : Scheme) := hW
  let j : 𝔸(n; (W : Scheme)) ⟶ 𝔸(n; S) := AffineSpace.map n W.ι
  have pb : IsPullback (𝔸(n; (W : Scheme)) ↘ (W : Scheme)) j W.ι (𝔸(n; S) ↘ S) :=
    (AffineSpace.isPullback_map W.ι).flip
  haveI : IsOpenImmersion j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback pb inferInstance
  have hUW : j ''ᵁ ⊤ = (𝔸(n; S) ↘ S) ⁻¹ᵁ W := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    ext x
    have e1 : pb.isoPullback.inv ≫ j = pullback.snd _ _ := by
      rw [Iso.inv_comp_eq, pb.isoPullback_hom_snd]
    have h1 : Set.range j = (𝔸(n; S) ↘ S) ⁻¹' Set.range W.ι := by
      rw [← Scheme.Pullback.range_snd]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨pb.isoPullback.hom y, by rw [← Scheme.Hom.comp_apply, pb.isoPullback_hom_snd]⟩
      · rintro ⟨y, rfl⟩
        refine ⟨pb.isoPullback.inv y, ?_⟩
        rw [← Scheme.Hom.comp_apply, e1]
    have : x ∈ Set.range j ↔ x ∈ ((𝔸(n; S) ↘ S) ⁻¹ᵁ W : Set _) := by
      rw [h1, Scheme.Opens.range_ι]; rfl
    exact this
  have he : ⊤ ≤ (j ≫ 𝔸(n; S) ↘ S) ⁻¹ᵁ W := by
    intro x _
    have : j x ∈ (j ''ᵁ ⊤ : Set _) := ⟨x, trivial, rfl⟩
    rw [hUW] at this
    exact this
  have hρ : Function.Bijective (W.ι.appLE W ⊤ (by simp)).hom :=
    bijective_appLE_of_eq W.ι W ⊤ (by simp) _
  have hκ : Function.Bijective (j.appLE (j ''ᵁ ⊤) ⊤ (by simp)).hom :=
    bijective_appLE_of_eq j _ ⊤ rfl _
  let ρ := RingEquiv.ofBijective (W.ι.appLE W ⊤ (by simp)).hom hρ
  let κ := RingEquiv.ofBijective (j.appLE (j ''ᵁ ⊤) ⊤ (by simp)).hom hκ
  let Θ := RingEquiv.ofBijective (MvPolynomial.eval₂Hom
    (𝔸(n; (W : Scheme)) ↘ (W : Scheme)).appTop.hom (AffineSpace.coord (W : Scheme)))
    (bijective_eval₂Hom_coord (n := n) (W : Scheme))
  let E : MvPolynomial n Γ(S, W) ≃+* Γ(𝔸(n; S), j ''ᵁ ⊤) :=
    ((MvPolynomial.mapEquiv n ρ).trans Θ).trans κ.symm
  refine ⟨j ''ᵁ ⊤, (isAffineOpen_top (𝔸(n; (W : Scheme)))).image_of_isOpenImmersion j, hUW, E,
    ?_, ?_⟩
  · intro r
    apply κ.injective
    have h1 : κ (E (MvPolynomial.C r)) =
        Θ (MvPolynomial.map ρ.toRingHom (MvPolynomial.C r)) := κ.apply_symm_apply _
    rw [h1]
    have key : ((𝔸(n; S) ↘ S).appLE W (j ''ᵁ ⊤) hUW.le) ≫ (j.appLE (j ''ᵁ ⊤) ⊤ (by simp)) =
        W.ι.appLE W ⊤ (by simp) ≫ (𝔸(n; (W : Scheme)) ↘ (W : Scheme)).appTop := by
      rw [appTop_eq_appLE]
      calc _ = (j ≫ 𝔸(n; S) ↘ S).appLE W ⊤ he := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
        _ = ((𝔸(n; (W : Scheme)) ↘ (W : Scheme)) ≫ W.ι).appLE W ⊤ (by simp) :=
          appLE_congr_hom pb.w.symm _ _ _ _
        _ = _ := (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
    have := congrArg (fun f => f.hom r) key
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    simp [Θ, κ, ρ, this]
  · intro i
    apply κ.injective
    have h1 : κ (E (MvPolynomial.X i)) =
        Θ (MvPolynomial.map ρ.toRingHom (MvPolynomial.X i)) := κ.apply_symm_apply _
    rw [h1]
    have := Scheme.Hom.map_appLE j (U := j ''ᵁ ⊤) (V := ⊤) (by simp)
      (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op
    have h2 := congrArg (fun f => f.hom (AffineSpace.coord S i)) this
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    simp only [Θ, κ, RingEquiv.ofBijective_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
    erw [h2]
    rw [← appTop_eq_appLE]
    exact (AffineSpace.map_appTop_coord W.ι i).symm

private theorem appLE_map_top {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) (c : Γ(Y, ⊤)) :
    (f.appLE U V e).hom (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op c) =
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (f.appTop c) := by
  have h1 := Scheme.Hom.map_appLE f (U := U) (U' := ⊤) (V := V) e (homOfLE (le_top : U ≤ ⊤)).op
  have h2 := Scheme.Hom.appLE_map f (U := ⊤) (V := ⊤) (V' := V) le_top
    (homOfLE (le_top : V ≤ ⊤)).op
  have h3 := congrArg (fun k => k.hom c) h1
  have h4 := congrArg (fun k => k.hom c) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3 h4
  erw [h3, ← h4]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem mem_primeIdealOf_of_notMem_basicOpen {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) {x : Z} (hx : x ∈ V) {r : Γ(Z, ⊤)} (hr : x ∉ Z.basicOpen r) :
    Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  by_contra hmem
  apply hr
  rw [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
    ← hV.fromSpec_preimage_basicOpen, Scheme.Hom.mem_preimage,
    ← Scheme.Hom.comp_apply, IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec,
    Scheme.basicOpen_res] at hmem
  exact hmem.2

/-- The morphism `(ε_i h_i)_i : Z ⟶ 𝔸(n; S)` over `S`. -/
private noncomputable abbrev twist {S Z : Scheme.{u}} {n : Type u} (h : Z ⟶ 𝔸(n; S)) (ε : n → Γ(Z, ⊤)ˣ) :
    Z ⟶ 𝔸(n; S) :=
  AffineSpace.homOfVector (h ≫ 𝔸(n; S) ↘ S)
    (fun i => (ε i : Γ(Z, ⊤)) * h.appTop (AffineSpace.coord S i))

/-- Local ring-level data for the twisted morphism `g = (ε_i h_i)_i` around a point `x`: affine
opens `U` of `𝔸(n; S)` and `V ∋ x` of `Z` such that `Γ(U) → Γ(V)` along `g` is of finite
presentation, and smoothness at the prime of `x` along `h` implies smoothness along `g`. -/
private theorem exists_local_data {S Z : Scheme.{u}} {n : Type u} [Fintype n] [DecidableEq n]
    (h : Z ⟶ 𝔸(n; S)) [Smooth h] (ε : n → Γ(Z, ⊤)ˣ) (x : Z) :
    ∃ (U : (𝔸(n; S)).Opens) (_ : IsAffineOpen U) (V : Z.Opens) (hV : IsAffineOpen V)
      (hxV : x ∈ V) (hVg : V ≤ (twist h ε) ⁻¹ᵁ U) (hVh : V ≤ h ⁻¹ᵁ U),
      ((twist h ε).appLE U V hVg).hom.FinitePresentation ∧
      ((∀ i, x ∉ Z.basicOpen (h.appTop (AffineSpace.coord S i))) →
        (letI := (h.appLE U V hVh).hom.toAlgebra;
          Algebra.IsSmoothAt Γ(𝔸(n; S), U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) →
        (letI := ((twist h ε).appLE U V hVg).hom.toAlgebra;
          Algebra.IsSmoothAt Γ(𝔸(n; S), U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal)) := by
  set π : 𝔸(n; S) ⟶ S := 𝔸(n; S) ↘ S with hπ
  set g := twist h ε with hg
  have hgπ : g ≫ π = h ≫ π := AffineSpace.homOfVector_over _ _
  haveI : Smooth (h ≫ π) := inferInstance
  obtain ⟨_, ⟨W, hW, rfl⟩, hsW, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((h ≫ π) x)) isOpen_univ
  obtain ⟨U, hU, hUW, E, hEC, hEX⟩ := exists_ringEquiv_affineSpace (n := n) W hW
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((h ≫ π) ⁻¹ᵁ W : Z.Opens) from hsW) ((h ≫ π) ⁻¹ᵁ W).isOpen
  have hVq : V ≤ (h ≫ π) ⁻¹ᵁ W := hVW
  have hVh : V ≤ h ⁻¹ᵁ U := by
    subst hUW
    exact hVq
  have hVg : V ≤ g ⁻¹ᵁ U := by
    subst hUW
    intro y hy
    have := hVq hy
    show π (g y) ∈ W
    rw [← Scheme.Hom.comp_apply, hgπ]
    exact this
  let α : Γ(S, W) →+* Γ(𝔸(n; S), U) := (π.appLE W U hUW.le).hom
  let a : Γ(S, W) →+* Γ(Z, V) := ((h ≫ π).appLE W V hVq).hom
  let φ : Γ(𝔸(n; S), U) →+* Γ(Z, V) := (h.appLE U V hVh).hom
  let ψ : Γ(𝔸(n; S), U) →+* Γ(Z, V) := (g.appLE U V hVg).hom
  have hφα : ∀ r, φ (α r) = a r := fun r =>
    congrArg (fun k => k.hom r) (Scheme.Hom.appLE_comp_appLE h π W U V hUW.le hVh)
  have hψα : ∀ r, ψ (α r) = a r := fun r =>
    (congrArg (fun k => k.hom r) (Scheme.Hom.appLE_comp_appLE g π W U V hUW.le hVg)).trans
      (congrArg (fun k => k.hom r) (appLE_congr_hom hgπ W V (by rw [hgπ]; exact hVq) hVq))
  letI : Algebra Γ(S, W) Γ(𝔸(n; S), U) := α.toAlgebra
  letI : Algebra Γ(S, W) Γ(Z, V) := a.toAlgebra
  haveI : Algebra.Smooth Γ(S, W) Γ(Z, V) := Smooth.smooth_appLE (h ≫ π) hW hV hVq
  let E' : MvPolynomial n Γ(S, W) ≃ₐ[Γ(S, W)] Γ(𝔸(n; S), U) :=
    AlgEquiv.ofRingEquiv (f := E) (fun r => by
      rw [MvPolynomial.algebraMap_eq]; exact hEC r)
  let φ' : Γ(𝔸(n; S), U) →ₐ[Γ(S, W)] Γ(Z, V) := { φ with commutes' := hφα }
  let ψ' : Γ(𝔸(n; S), U) →ₐ[Γ(S, W)] Γ(Z, V) := { ψ with commutes' := hψα }
  refine ⟨U, hU, V, hV, hxV, hVg, hVh, ?_, ?_⟩
  · letI : Algebra Γ(𝔸(n; S), U) Γ(Z, V) := ψ.toAlgebra
    haveI : IsScalarTower Γ(S, W) Γ(𝔸(n; S), U) Γ(Z, V) :=
      IsScalarTower.of_algebraMap_eq fun r => (hψα r).symm
    haveI : Algebra.FiniteType Γ(S, W) Γ(𝔸(n; S), U) :=
      Algebra.FiniteType.of_surjective E'.toAlgHom E'.surjective
    exact Algebra.FinitePresentation.of_restrict_scalars_finitePresentation Γ(S, W)
      Γ(𝔸(n; S), U) Γ(Z, V)
  · intro hz hsm
    let u : n → Γ(Z, V) := fun i => Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (ε i : Γ(Z, ⊤))
    refine isSmoothAt_twist E' φ' ψ' u (fun i => (ε i).isUnit.map _) ?_ _ ?_ hsm
    · intro i
      show ψ (E (MvPolynomial.X i)) = u i * φ (E (MvPolynomial.X i))
      rw [hEX, appLE_map_top g hVg, appLE_map_top h hVh,
        AffineSpace.homOfVector_appTop_coord, map_mul]
    · intro i
      show φ (E (MvPolynomial.X i)) ∈ _
      rw [hEX, appLE_map_top h hVh]
      exact mem_primeIdealOf_of_notMem_basicOpen hV hxV (hz i)

end Geometric

/-- **Twisting coordinates by units keeps smoothness.** Let `h : Z ⟶ 𝔸(n; S)` be smooth, with `n`
finite, and let `z₀ ∈ Z` be a point at which every coordinate `h_i` of `h` vanishes. Then for
units `ε_i ∈ Γ(Z, ⊤)ˣ` the morphism `(ε_i h_i)_i : Z ⟶ 𝔸(n; S)` over `S` is smooth on an open
neighbourhood of `z₀`. -/
@[mmp "lem_tsr_ak_unit_twist_smooth"]
public theorem exists_smooth_homOfVector_units_mul {S Z : Scheme.{u}} {n : Type u} [Finite n]
    (h : Z ⟶ 𝔸(n; S)) [Smooth h] (z₀ : Z)
    (hz₀ : ∀ i, z₀ ∉ Z.basicOpen (h.appTop (AffineSpace.coord S i)))
    (ε : n → Γ(Z, ⊤)ˣ) :
    ∃ U : Z.Opens, z₀ ∈ U ∧
      Smooth (U.ι ≫ AffineSpace.homOfVector (h ≫ 𝔸(n; S) ↘ S)
        (fun i => (ε i : Γ(Z, ⊤)) * h.appTop (AffineSpace.coord S i))) := by
  classical
  haveI := Fintype.ofFinite n
  set g := twist h ε with hg
  haveI : LocallyOfFinitePresentation g := by
    have stab : RingHom.StableUnderCompositionWithLocalizationAwaySource
        (fun {R S} [CommRing R] [CommRing S] (f : R →+* S) => f.FinitePresentation) := by
      intro R S T _ _ _ _ r _ f hf
      exact RingHom.finitePresentation_stableUnderComposition _ _
        (RingHom.finitePresentation_holdsForLocalizationAway S r) hf
    rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation) stab]
    intro x
    obtain ⟨U, hU, V, hV, hxV, hVg, hVh, hfp, -⟩ := exists_local_data h ε x
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVg, hfp⟩
  have hz : z₀ ∈ g.smoothLocus := by
    obtain ⟨U, hU, V, hV, hxV, hVg, hVh, -, hsm⟩ := exists_local_data h ε z₀
    rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff U hU V hV hVg hxV]
    refine hsm hz₀ ?_
    have : (h.stalkMap z₀).hom.FormallySmooth := by
      rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]; trivial
    exact (formallySmooth_stalkMap_iff U hU V hV hVh hxV).mp this
  refine ⟨g.smoothLocus, hz, ?_⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact Scheme.Opens.ι_preimage_self _

end MMP
