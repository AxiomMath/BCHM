module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Ideals of sections of a centre in an adapted chart

Let `k` be a field, `f : W ⟶ B` a morphism of `k`-schemes, `D_W` an ideal sheaf on `W`, `K` an
ideal sheaf on `W` and `d ≥ 1`, and write `J_e(K, d)` for the ideal of sections of weight `e` of
`K^{1/d}` (`weightedSectionIdeal`). Let `(V, u, Q, θ, m, φ : U ⟶ W, ψ : U ⟶ M)`, with
`M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`, be a toroidal chart of `(W, D_W, f)` at a point `w`
(`ToroidalChartOverBase`), adapted to a pair `(K, d)` with parameters `z_1, …, z_n` (the pullbacks
along `ψ` of the first `n` coordinates of `𝔸^m`) and monomials `χ^{q_1}, …, χ^{q_r}`: that is,
`J_e(K 𝒪_U, d) = J_e(K_ψ, d)` for all `e ∈ ℤ`, with
`K_ψ = (z_1^d, …, z_n^d) + (χ^{q_1}, …, χ^{q_r}) ⊆ 𝒪_U` (`IsToroidalCentre`). Put
`R₁ = k[Q][z_1, …, z_n]`, `K₁ = (z_1^d, …, z_n^d) + (χ^{q_1}, …, χ^{q_r}) ⊆ R₁` and let
`ρ : U ⟶ Spec R₁ = 𝔸_Q × 𝔸^n` be the morphism given by the `ψ^* χ^q` and `ψ^* z_1, …, ψ^* z_n`.
Then `J_e(K, d) 𝒪_U = J_e(K₁, d) 𝒪_U` for every `e ∈ ℤ`.

Indeed `φ` is étale, so `J_e(K, d) 𝒪_U = J_e(K 𝒪_U, d) = J_e(K_ψ, d)`; moreover `K_ψ = K₁ 𝒪_U`, and
`ρ` is smooth (the étale `ψ` followed by the projection `M ⟶ 𝔸_Q × 𝔸^n`, a base change of the
smooth `u` followed by a projection of affine spaces), so `J_e(K₁ 𝒪_U, d) = J_e(K₁, d) 𝒪_U`.

## Main results

* `ToroidalChartOverBase.comap_weightedSectionIdeal_eq_comap_model`: for a chart adapted to
  `(K, d)`, `J_e(K, d) 𝒪_U = J_e(K₁, d) 𝒪_U` for all `e ∈ ℤ`.

## Implementation notes

* `K 𝒪_U` is the scheme-theoretic preimage `Scheme.IdealSheafData.comap`. The ring `R₁` is
  `MvPolynomial (Fin n) k[Q]`, the ideal sheaf `K₁` on `Spec R₁` is
  `Scheme.IdealSheafData.ofIdealTop` of the image of the ideal `K₁ ⊆ R₁` under `Scheme.ΓSpecIso`,
  and `ρ` is `U.toSpecΓ` followed by `Spec` of the ring map `R₁ ⟶ Γ(U, ⊤)` sending `χ^q` to
  `ψ^* χ^q` and `z_i` to `ψ^* z_i`.
* Adaptedness is stated as the equality of the `J_e` occurring in `IsToroidalCentre`, for the given
  chart, `n ≤ m` and `q_1, …, q_r`. Neither the centre condition at the other points of `V(K)`, nor
  log smoothness of `W`, nor that the `q_j` are non-units is used; only `d ≥ 1` is. The base field
  is an arbitrary field `k`; Włodarczyk works over `k = ℂ`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

section Aux

open MvPolynomial

/-- The inclusion `R[m] → R[T ⊕ m]` of a polynomial ring into one with finitely many extra
variables is smooth. -/
private theorem smooth_rename_inr (R : Type u) [CommRing R] (T m : Type u) [Finite T] :
    (rename (R := R) (Sum.inr : m → T ⊕ m)).toRingHom.Smooth := by
  let A := MvPolynomial m R
  let e := sumAlgEquiv R T m
  have h : (rename (R := R) (Sum.inr : m → T ⊕ m)).toRingHom =
      e.symm.toRingEquiv.toRingHom.comp (algebraMap A (MvPolynomial T A)) := by
    refine RingHom.ext fun q ↦ ?_
    have h2 := DFunLike.congr_fun
      (congrArg AlgHom.toRingHom (sumAlgEquiv_comp_rename_inr (R := R) (S₁ := T) (S₂ := m))) q
    change e (rename Sum.inr q) = C q at h2
    change rename Sum.inr q = e.symm (C q)
    rw [← h2, AlgEquiv.symm_apply_apply]
  rw [h]
  have : Algebra.Smooth A (MvPolynomial T A) := ⟨inferInstance, inferInstance⟩
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr this)
    (RingHom.Smooth.of_bijective e.symm.bijective)

/-- Renaming the variables of `R[m]` along an injection into a finite type is a smooth ring map. -/
private theorem smooth_rename {R : Type u} [CommRing R] {m n : Type u} [Finite n] (i : m → n)
    (hi : Function.Injective i) : (rename (R := R) i).toRingHom.Smooth := by
  classical
  let E : n ≃ (↥(Set.range i)ᶜ) ⊕ m :=
    ((Equiv.sumCompl (· ∈ Set.range i)).symm.trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective i hi).symm)
  have hE : ∀ j, E.symm (Sum.inr j) = i j := fun j => by simp [E, Equiv.ofInjective]
  have : (rename (R := R) i).toRingHom =
      (renameEquiv R E.symm).toRingEquiv.toRingHom.comp (rename (R := R) Sum.inr).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun q ↦ ?_)
    · change rename i (C r) = renameEquiv R E.symm (rename Sum.inr (C r))
      simp
    · change rename i (X q) = renameEquiv R E.symm (rename Sum.inr (X q))
      simp [hE]
  rw [this]
  exact RingHom.Smooth.comp (smooth_rename_inr R _ m)
    (RingHom.Smooth.of_bijective (renameEquiv R E.symm).bijective)

/-- Over an affine base, the global sections of `𝔸(n; S)` are the polynomials in the
coordinates. -/
private theorem bijective_eval₂Hom_coord (n : Type u) (S : Scheme.{u}) [IsAffine S] :
    Function.Bijective
      (eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (AffineSpace.coord (n := n) S)) := by
  have : IsIso (AffineSpace.isoOfIsAffine n S).hom.appTop :=
    inferInstanceAs (IsIso ((AffineSpace.isoOfIsAffine n S).hom.app ⊤))
  have h1 := ConcreteCategory.bijective_of_isIso (AffineSpace.isoOfIsAffine n S).hom.appTop
  have h2 := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
    (CommRingCat.of (MvPolynomial n Γ(S, ⊤)))).inv
  have := h1.comp h2
  rw [AffineSpace.isoOfIsAffine_hom_appTop] at this
  convert this using 1
  ext q
  simp only [Function.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

/-- The coordinate projection `𝔸(n; S) ⟶ 𝔸(m; S)` along an injection `m → n`, `n` finite, is
smooth over an affine base `S`. -/
private theorem smooth_reindex {m n : Type u} [Finite n] (i : m → n) (hi : Function.Injective i)
    (S : Scheme.{u}) [IsAffine S] : Smooth (AffineSpace.reindex i S) := by
  suffices H : Smooth (AffineSpace.reindex i S ≫ (AffineSpace.isoOfIsAffine m S).hom) by
    have : Smooth ((AffineSpace.reindex i S ≫ (AffineSpace.isoOfIsAffine m S).hom) ≫
      (AffineSpace.isoOfIsAffine m S).inv) := inferInstance
    simpa using this
  rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth), Scheme.Hom.comp_appTop,
    AffineSpace.isoOfIsAffine_hom_appTop]
  have heq : ((AffineSpace.reindex i S).appTop.hom).comp
      (eval₂Hom ((𝔸(m; S) ↘ S).appTop).hom (AffineSpace.coord S)) =
      (eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (AffineSpace.coord S)).comp
        (rename (R := Γ(S, ⊤)) i).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp only [RingHom.comp_apply, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rename_C]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.reindex_over]
    · simp
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  rw [← RingHom.comp_assoc, heq]
  exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _))
    (RingHom.Smooth.comp (smooth_rename i hi)
      (RingHom.Smooth.of_bijective (bijective_eval₂Hom_coord n S)))

/-- The morphism `X ⟶ Spec R[σ]` given by sections `v` is, up to the canonical isomorphism of
`Spec R[σ]` with affine space, the morphism `AffineSpace.homOfVector`. -/
private theorem toSpecΓ_comp_eval₂_comp_specIso_inv {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) {σ : Type u} (v : σ → Γ(X, ⊤)) :
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v))) ≫ (AffineSpace.SpecIso σ R).inv
      = AffineSpace.homOfVector f v := by
  apply AffineSpace.hom_ext
  · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial σ R) ≫
        CommRingCat.ofHom (MvPolynomial.eval₂Hom
          ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v) =
        (Scheme.ΓSpecIso R).inv ≫ f.appTop := by
      ext a; simp
    rw [this, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro i
    set φ : CommRingCat.of (MvPolynomial σ R) ⟶ Γ(X, ⊤) := CommRingCat.ofHom (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v) with hφ
    have h := congrArg (fun g => g.hom (MvPolynomial.X i : MvPolynomial σ R))
      (Scheme.ΓSpecIso_inv_naturality φ)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      Scheme.toSpecΓ_appTop]
    erw [← h]
    simp [hφ]

/-- Smoothness of the morphism `X ⟶ Spec R[σ]` given by sections `v` follows from smoothness of
the corresponding morphism to affine space. -/
private theorem smooth_toSpecΓ_comp_eval₂ {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) {σ : Type u} (v : σ → Γ(X, ⊤))
    (h : Smooth (AffineSpace.homOfVector f v)) :
    Smooth (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v))) := by
  have e := toSpecΓ_comp_eval₂_comp_specIso_inv f v
  have : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom v)) =
      AffineSpace.homOfVector f v ≫ (AffineSpace.SpecIso σ R).hom := by
    rw [← e]; simp
  rw [this]
  infer_instance

/-- The morphism `U ⟶ Spec R[n]` given by an étale `ψ : U ⟶ 𝔸(m; P)`, a smooth `P ⟶ Spec R`
and `n` of the coordinates of `𝔸(m; P)` is smooth. -/
private theorem smooth_toSpecΓ_comp_eval₂_coord {R : CommRingCat.{u}} {P : Scheme.{u}}
    (pP : P ⟶ Spec R) [Smooth pP] {m n : Type u} [Finite m]
    (g : 𝔸(m; P) ⟶ Spec R) (hg : g = (𝔸(m; P) ↘ P) ≫ pP) (ι : n → m)
    (hι : Function.Injective ι) {U : Scheme.{u}} (ψ : U ⟶ 𝔸(m; P)) [Etale ψ] :
    Smooth (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ (ψ ≫ g).appTop).hom
      fun i : n ↦ ψ.appTop (AffineSpace.coord P (ι i))))) := by
  subst hg
  apply smooth_toSpecΓ_comp_eval₂
  have : AffineSpace.homOfVector (ψ ≫ (𝔸(m; P) ↘ P) ≫ pP)
      (fun i : n ↦ ψ.appTop (AffineSpace.coord P (ι i))) =
      ψ ≫ (AffineSpace.map m pP ≫ AffineSpace.reindex ι (Spec R)) := by
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, Category.assoc, Category.assoc, AffineSpace.reindex_over,
        AffineSpace.map_over]
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.map_appTop_coord]
  rw [this]
  haveI : Smooth (AffineSpace.map m pP) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map pP).flip inferInstance
  haveI : Smooth (AffineSpace.reindex ι (Spec R)) := smooth_reindex ι hι _
  infer_instance

/-- The morphism `U ⟶ Spec R[Fin n]` given by an étale `ψ : U ⟶ 𝔸(m; P)`, a smooth `P ⟶ Spec R`
and an injective choice of `n` of the coordinates of `𝔸(m; P)` is smooth. -/
private theorem smooth_toSpecΓ_comp_eval₂_coord_fin {R : CommRingCat.{u}} {P : Scheme.{u}}
    (pP : P ⟶ Spec R) [Smooth pP] {m : Type u} [Finite m]
    (g : 𝔸(m; P) ⟶ Spec R) (hg : g = (𝔸(m; P) ↘ P) ≫ pP) {n : ℕ} (ι : Fin n → m)
    (hι : Function.Injective ι) {U : Scheme.{u}} (ψ : U ⟶ 𝔸(m; P)) [Etale ψ] :
    Smooth (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso R).inv ≫ (ψ ≫ g).appTop).hom
      fun i : Fin n ↦ ψ.appTop (AffineSpace.coord P (ι i))))) := by
  have key := smooth_toSpecΓ_comp_eval₂_coord pP g hg (n := ULift.{u} (Fin n))
    (fun i => ι i.down) (fun i j h => congrArg ULift.up (hι h)) ψ
  let rn : MvPolynomial (Fin n) R →+* MvPolynomial (ULift.{u} (Fin n)) R :=
    (MvPolynomial.renameEquiv R Equiv.ulift.symm).toRingEquiv.toRingHom
  have hφ : CommRingCat.ofHom (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso R).inv ≫ (ψ ≫ g).appTop).hom
        fun i : Fin n ↦ ψ.appTop (AffineSpace.coord P (ι i))) =
      CommRingCat.ofHom rn ≫ CommRingCat.ofHom (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso R).inv ≫ (ψ ≫ g).appTop).hom
        fun i : ULift.{u} (Fin n) ↦ ψ.appTop (AffineSpace.coord P (ι i.down))) := by
    apply CommRingCat.hom_ext
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [rn]
    · simp only [rn, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.toRingEquiv_eq_coe, RingHom.coe_coe,
        AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Equiv.ulift_symm_apply]
  have hrn : Smooth (Spec.map (CommRingCat.ofHom rn)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.Smooth.of_bijective (MvPolynomial.renameEquiv _ Equiv.ulift.symm).bijective
  rw [hφ, Spec.map_comp, ← Category.assoc]
  infer_instance

/-- The pullback of a global section `x` of `Spec R` along `X.toSpecΓ ≫ Spec.map φ` is `φ x`. -/
theorem appTop_toSpecΓ_comp_specMap_ΓSpecIso_inv {R : CommRingCat.{u}} {X : Scheme.{u}}
    (φ : R ⟶ Γ(X, ⊤)) (x : R) :
    (X.toSpecΓ ≫ Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv.hom x) = φ.hom x := by
  have h := congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_inv_naturality φ)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  erw [← h]
  rw [Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply]
  exact congrArg (fun g => g.hom (φ.hom x)) (Iso.inv_hom_id (Scheme.ΓSpecIso Γ(X, ⊤)))

/-- The inverse image of the ideal sheaf generated by a set of global sections of an affine scheme
is the ideal sheaf generated by the pull-backs of these sections. -/
private theorem comap_ofIdealTop_span_image {X A : Scheme.{u}} [IsAffine A]
    (G : Set Γ(A, ⊤)) (h : X ⟶ A) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span G)).comap h =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (h.appTop '' G)) := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have h1 : (Scheme.IdealSheafData.ofIdealTop (Ideal.span G)).ideal
      ⟨⊤, isAffineOpen_top A⟩ = Ideal.span G := by
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    simp
  rw [Stacks.IdealSheaf.ideal_comap_appLE _ h ⟨⊤, isAffineOpen_top A⟩ V le_top, h1,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.map_span, Set.image_image]
  rfl

end Aux

/-- **Sections of a centre in an adapted chart come from the polynomial model.** Let
`c = (V, u, Q, θ, m, φ, ψ)` be a toroidal chart adapted to `(K, d)` with parameters
`z_i = ψ^* coord_i` (`i < n ≤ m`) and monomials `χ^{q_1}, …, χ^{q_r}`, i.e.
`J_e(K 𝒪_U, d) = J_e(K_ψ, d)` for all `e`, where `K_ψ = (z_1^d, …, z_n^d) + (ψ^* χ^{q_j})`. Let
`K₁ = (z_1^d, …, z_n^d) + (χ^{q_1}, …, χ^{q_r}) ⊆ R₁ = k[Q][z_1, …, z_n]` and
`ρ : U ⟶ Spec R₁` the morphism given by the `ψ^* χ^q` and `ψ^* z_i`. Then
`J_e(K, d) 𝒪_U = J_e(K₁, d) 𝒪_U` for every `e ∈ ℤ`. -/
@[mmp "lem_tzn1_cb_sections_chart_model"]
public theorem ToroidalChartOverBase.comap_weightedSectionIdeal_eq_comap_model {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (K : W.IdealSheafData) {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : n ≤ c.m) {r : ℕ}
    (q : Fin r → c.Q) :
    -- the projection `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); _) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))
    -- the ideal `K_ψ = (z_1^d, …, z_n^d) + (χ^{q_1}, …, χ^{q_r}) ⊆ 𝒪_U`
    let Kψ : c.U.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span
      ((fun i : ULift.{u} (Fin c.m) ↦ c.ψ.appTop (AffineSpace.coord _ i) ^ d) ''
          {i | i.down.val < n} ∪
        Set.range fun j ↦ (c.ψ ≫ prQ).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.single (q j) 1))))
    -- the ideal `K₁ = (z_1^d, …, z_n^d) + (χ^{q_1}, …, χ^{q_r}) ⊆ R₁ = k[Q][z_1, …, z_n]`
    let K₁ : (Spec (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).IdealSheafData :=
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span
        (Set.range (fun i : Fin n ↦ MvPolynomial.X i ^ d) ∪
          Set.range fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k c.Q (q j)))).map
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom)
    -- the ring map `R₁ ⟶ Γ(U, ⊤)`, `χ^q ↦ ψ^* χ^q`, `z_i ↦ ψ^* z_i`, defining `ρ : U ⟶ Spec R₁`
    let φρ : MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q) →+* Γ(c.U, ⊤) :=
      MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv ≫ (c.ψ ≫ prQ).appTop).hom
        fun i ↦ c.ψ.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)
    (∀ e : ℤ, weightedSectionIdeal (K.comap c.φ) d e = weightedSectionIdeal Kψ d e) →
      ∀ e : ℤ, (weightedSectionIdeal K d e).comap c.φ =
        (weightedSectionIdeal K₁ d e).comap (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)) := by
  intro prQ Kψ K₁ φρ hadapt e
  haveI := c.isBaseChart.smooth
  haveI := c.etale_φ
  haveI := c.etale_ψ
  have hρ : Smooth (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)) :=
    smooth_toSpecΓ_comp_eval₂_coord_fin (R := CommRingCat.of (AddMonoidAlgebra k c.Q))
      (pP := pullback.snd _ _) (g := prQ) rfl (fun i => ⟨Fin.castLE hn i⟩)
      (fun i j h => Fin.castLE_injective hn (congrArg ULift.down h)) c.ψ
  have hkey : ∀ x, (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)).appTop
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom x) =
        φρ x := fun x ↦
    appTop_toSpecΓ_comp_specMap_ΓSpecIso_inv (CommRingCat.ofHom φρ) x
  have hKe : Kψ = K₁.comap (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)) := by
    have h1 : K₁.comap (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)) =
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (φρ '' (Set.range (fun i : Fin n ↦
            (MvPolynomial.X i : MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)) ^ d) ∪
          Set.range fun j : Fin r ↦ MvPolynomial.C (AddMonoidAlgebra.of' k c.Q (q j))))) := by
      show (Scheme.IdealSheafData.ofIdealTop (Ideal.map _ (Ideal.span _))).comap _ = _
      rw [Ideal.map_span, comap_ofIdealTop_span_image, Set.image_image]
      simp only [hkey]
    rw [h1]
    refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
    ext z
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨MvPolynomial.X ⟨i.down.val, hi⟩ ^ d, Or.inl ⟨_, rfl⟩, ?_⟩
        simp only [φρ, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rfl
      · refine ⟨MvPolynomial.C (AddMonoidAlgebra.of' k c.Q (q j)), Or.inr ⟨j, rfl⟩, ?_⟩
        simp only [φρ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        rfl
    · rintro ⟨s, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · refine Or.inl ⟨⟨Fin.castLE hn i⟩, ?_, ?_⟩
        · exact i.2
        · simp only [φρ, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      · refine Or.inr ⟨j, ?_⟩
        simp only [φρ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        rfl
  haveI := hρ
  rw [← weightedSectionIdeal_comap_of_smooth c.φ K hd e, hadapt e, hKe,
    weightedSectionIdeal_comap_of_smooth _ K₁ hd e]

end MMP

end
