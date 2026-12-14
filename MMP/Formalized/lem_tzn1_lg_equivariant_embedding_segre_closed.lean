module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSeries

/-!
# The Segre morphism of a finite product of projective spaces is a closed immersion

Let `R` be a commutative ring, `S` a finite set and, for `γ ∈ S`, let
`ℙ_γ = Proj R[x_{γ,i} : i ∈ ι γ]`. Write `P = ∏_{γ ∈ S} ℙ_γ` for the fibre product over
`Spec R`, with projections `pr_γ`, let `Λ = ∏_{γ ∈ S} ι γ` and `ℙ^Λ = Proj R[y_I : I ∈ Λ]`. For
`I ∈ Λ` put `U_I = ⋂_γ pr_γ⁻¹ D₊(x_{γ,I γ})`. If a morphism `s : P ⟶ ℙ^Λ` satisfies
`s⁻¹ D₊(y_I) = U_I` and `s^*(y_K / y_I) = ∏_γ x_{γ,K γ} / x_{γ,I γ}` on `U_I` for all
`I, K ∈ Λ`, and `s` lies over `Spec R`, then `s` is a closed immersion.

Indeed, on the affine chart `D₊(y_I)` the ring map `s^*` hits every generator
`x_{γ,j} / x_{γ,I γ}` of `𝒪(U_I)` (take `K` equal to `I` except at `γ`, where `K γ = j`), so
`s` is a closed immersion over each chart of a cover of `ℙ^Λ`.

## Main results

* `Mori.isClosedImmersion_of_segre`: the Segre morphism is a closed immersion.

## Implementation notes

* [Włodarczyk] works over `ℂ`, with all `ι γ = {0, …, M}`. Here the base is any commutative
  ring `R` and the factors may have different (possibly infinite) sets of coordinates `ι γ`,
  so `Λ` is the type of dependent functions `(γ : S) → ι γ`; the case of [Włodarczyk] is
  `ι = fun _ => ULift (Fin (M + 1))`.
* Projective space is `Proj R[xᵢ : i ∈ ι]` for the grading by total degree, over `Spec R` by
  `Proj.toSpecZero` followed by the map induced by `R → R[x]₀`. The fibre product of the
  factors is the wide pullback over `Spec R`, with projections `WidePullback.π`.
* The fraction `x_j / x_i` is the section `Proj.awayToSection` of the degree-zero fraction
  `HomogeneousLocalization.Away.mk _ _ 1 (X j) _` over `D₊(xᵢ)`. Sections over `pr_γ⁻¹ D₊(…)`
  and `s⁻¹ D₊(y_I)` are restricted to `U_I` along the evident inclusions.
* In [Włodarczyk] all morphisms are morphisms of schemes over the base field, so `s` is assumed
  to lie over `Spec R`. This is needed: for `S` a point and `ι` a point, `s` is an arbitrary
  endomorphism of `Spec R`, which need not be a closed immersion.
* [Włodarczyk] asks `S` to be nonempty; the statement holds without it.

## References

* [J. Włodarczyk, *Cobordant blow-ups*][Włodarczyk], arXiv:2203.03090
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace MMP.Mori

open Stacks.AlgebraicGeometry.PolyChart

private theorem mem_iInf_opens' {P S : Type*} [TopologicalSpace P] [Finite S]
    (O : S → TopologicalSpace.Opens P) (x : P) : x ∈ ⨅ γ, O γ ↔ ∀ γ, x ∈ O γ := by
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
  simp

/-- If `s` over `T` maps the preimage of an affine open `V` to the intersection of the preimages
of affine opens `D γ`, and `s ∣_ V` has a retraction `V ⟶ s⁻¹ V` compatible with the projections
to the `D γ`, then `s ∣_ V` is a closed immersion: the preimage is a limit of affine schemes, hence
affine, and a section of a morphism of affine schemes is a closed immersion. -/
private theorem isClosedImmersion_morphismRestrict_of_retraction {S : Type u} [Fintype S]
    {T Q : Scheme.{u}} [IsAffine T] {X : S → Scheme.{u}} (f : ∀ γ, X γ ⟶ T) (q : Q ⟶ T)
    (s : widePullback T X f ⟶ Q) (hsT : s ≫ q = WidePullback.base f)
    (V : Q.Opens) [IsAffine V.toScheme] (D : ∀ γ, (X γ).Opens) [∀ γ, IsAffine (D γ).toScheme]
    (hU : s ⁻¹ᵁ V = ⨅ γ, WidePullback.π f γ ⁻¹ᵁ D γ)
    (g : ∀ γ, V.toScheme ⟶ (D γ).toScheme)
    (hg₀ : ∀ γ, g γ ≫ (D γ).ι ≫ f γ = V.ι ≫ q)
    (hg : ∀ γ, (s ∣_ V) ≫ g γ = (WidePullback.π f γ).resLE (D γ) (s ⁻¹ᵁ V)
      (hU.le.trans (iInf_le _ γ))) :
    IsClosedImmersion (s ∣_ V) := by
  classical
  let U : (widePullback T X f).Opens := s ⁻¹ᵁ V
  let Dg : WidePullbackShape S ⥤ Scheme.{u} :=
    WidePullbackShape.wideCospan T (fun γ => (D γ).toScheme) (fun γ => (D γ).ι ≫ f γ)
  have hπ : ∀ γ, U ≤ WidePullback.π f γ ⁻¹ᵁ D γ := fun γ => hU.le.trans (iInf_le _ γ)
  let c : Cone Dg := WidePullbackShape.mkCone (F := Dg) (X := U.toScheme)
    (U.ι ≫ WidePullback.base f)
    (fun γ => (WidePullback.π f γ).resLE (D γ) U (hπ γ)) (by
      intro γ
      show _ ≫ ((D γ).ι ≫ f γ) = _
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, WidePullback.π_arrow])
  haveI hDg : ∀ i, IsAffine (Dg.obj i) := by
    rintro (_ | γ)
    · exact (inferInstance : IsAffine T)
    · exact (inferInstance : IsAffine (D γ).toScheme)
  have hc : IsLimit c := by
    refine IsLimit.ofExistsUnique fun t => ?_
    let w : ∀ γ, (t.π.app (some γ) ≫ (D γ).ι) ≫ f γ = t.π.app none := fun γ => by
      rw [Category.assoc]
      exact t.w (WidePullbackShape.Hom.term γ)
    let G : t.pt ⟶ widePullback T X f :=
      WidePullback.lift (t.π.app none) (fun γ => t.π.app (some γ) ≫ (D γ).ι) w
    have hG : Set.range G ⊆ Set.range U.ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      show G y ∈ s ⁻¹ᵁ V
      rw [hU, mem_iInf_opens']
      intro γ
      have : WidePullback.π f γ (G y) = ((t.π.app (some γ)) ≫ (D γ).ι) y := by
        rw [← Scheme.Hom.comp_apply, WidePullback.lift_π]
      show WidePullback.π f γ (G y) ∈ D γ
      rw [this, Scheme.Hom.comp_apply]
      have h3 : (D γ).ι ((t.π.app (some γ)) y) ∈ Set.range (D γ).ι := Set.mem_range_self _
      rwa [Scheme.Opens.range_ι] at h3
    have hl : IsOpenImmersion.lift U.ι G hG ≫ U.ι = G := IsOpenImmersion.lift_fac _ _ _
    refine ⟨IsOpenImmersion.lift U.ι G hG, ?_, ?_⟩
    · rintro (_ | γ)
      · show _ ≫ U.ι ≫ WidePullback.base f = _
        rw [← Category.assoc, hl, WidePullback.lift_base]
      · show _ ≫ (WidePullback.π f γ).resLE (D γ) U (hπ γ) = _
        rw [← cancel_mono (D γ).ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hl,
          WidePullback.lift_π]
    · intro m hm
      rw [← cancel_mono U.ι, hl]
      apply WidePullback.hom_ext
      · intro γ
        have := hm (some γ)
        have h2 : m ≫ (WidePullback.π f γ).resLE (D γ) U (hπ γ) ≫ (D γ).ι =
            t.π.app (some γ) ≫ (D γ).ι := by
          rw [← Category.assoc]; exact congrArg (· ≫ (D γ).ι) this
        rw [Scheme.Hom.resLE_comp_ι, ← Category.assoc] at h2
        rw [Category.assoc, WidePullback.lift_π]
        exact h2
      · have := hm none
        rw [Category.assoc, WidePullback.lift_base]
        exact this
  haveI hAff : IsAffine U.toScheme := Scheme.isAffine_of_isLimit c hc
  let c' : Cone Dg := WidePullbackShape.mkCone (F := Dg) (X := V.toScheme) (V.ι ≫ q) g (by
    intro γ
    exact hg₀ γ)
  let r : V.toScheme ⟶ U.toScheme := hc.lift c'
  have hr : (s ∣_ V) ≫ r = 𝟙 _ := by
    apply hc.hom_ext
    rintro (_ | γ)
    · have : r ≫ c.π.app none = V.ι ≫ q := hc.fac c' none
      show ((s ∣_ V) ≫ r) ≫ c.π.app none = _
      rw [Category.assoc, this, ← Category.assoc, morphismRestrict_ι, Category.assoc, hsT]
      rfl
    · show ((s ∣_ V) ≫ r) ≫ c.π.app (some γ) = 𝟙 _ ≫ c.π.app (some γ)
      have : r ≫ c.π.app (some γ) = g γ := hc.fac c' (some γ)
      rw [Category.assoc, this, hg γ, Category.id_comp]
      rfl
  haveI : IsClosedImmersion ((s ∣_ V) ≫ r) := by rw [hr]; infer_instance
  exact IsClosedImmersion.of_comp (s ∣_ V) r

/-- Structure morphism of projective space over `Spec R`. -/
private noncomputable abbrev strMap (R σ : Type u) [CommRing R] :
    AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule σ R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule σ R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0)))

private theorem const_pullback' {R σ : Type u} [CommRing R] {X : Scheme.{u}} (i : σ)
    (V : X.Opens) (h : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule σ R))
    (hi : (MvPolynomial.X i : MvPolynomial σ R) ∈ MvPolynomial.homogeneousSubmodule σ R 1)
    (H : V.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))))
    (hH : H ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) hi
      one_pos = V.ι ≫ h) :
    CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
      (MvPolynomial.homogeneousSubmodule σ R) (Submonoid.powers (MvPolynomial.X i))).comp
        (algebraMap R _)) ≫ ((Scheme.ΓSpecIso _).inv ≫ H.appTop) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (V.ι ≫ h ≫ strMap R σ).appTop := by
  have e1 : V.ι ≫ h ≫ strMap R σ = H ≫ Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule σ R)
        (Submonoid.powers (MvPolynomial.X i))).comp (algebraMap R _))) := by
    rw [← Category.assoc, ← hH, Category.assoc, strMap,
      ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero]
    simp [← Spec.map_comp]
  rw [e1, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
    Scheme.ΓSpecIso_inv_naturality]

private theorem rho_resLE' {R σ : Type u} [CommRing R] {X : Scheme.{u}} (i : σ)
    (V : X.Opens) (f : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule σ R))
    (hi : (MvPolynomial.X i : MvPolynomial σ R) ∈ MvPolynomial.homogeneousSubmodule σ R 1)
    (h₁ : V ≤ f ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) :
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)))).inv ≫
        (f.resLE _ V h₁ ≫ (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule σ R)
          (MvPolynomial.X i) hi one_pos).hom).appTop =
      Proj.awayToSection _ (MvPolynomial.X i) ≫ f.appLE _ V h₁ ≫ V.topIso.inv := by
  rw [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom, Scheme.Hom.appTop, Scheme.Hom.appTop,
    Proj.basicOpenToSpec_app_top, Scheme.Hom.resLE_app_top]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The structure map of `R` into the sections over `V`, read through the chart `D₊(xᵢ)`. -/
private theorem const_resLE' {R σ : Type u} [CommRing R] {X : Scheme.{u}} (i : σ)
    (V : X.Opens) (f : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule σ R))
    (hi : (MvPolynomial.X i : MvPolynomial σ R) ∈ MvPolynomial.homogeneousSubmodule σ R 1)
    (h₁ : V ≤ f ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) :
    CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
      (MvPolynomial.homogeneousSubmodule σ R) (Submonoid.powers (MvPolynomial.X i))).comp
        (algebraMap R _)) ≫ Proj.awayToSection _ (MvPolynomial.X i) ≫ f.appLE _ V h₁ ≫
          V.topIso.inv =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (V.ι ≫ f ≫ strMap R σ).appTop := by
  have hF : (f.resLE _ V h₁ ≫ (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule σ R)
      (MvPolynomial.X i) hi one_pos).hom) ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.X i) hi one_pos = V.ι ≫ f := by
    simp [← Proj.basicOpenIsoSpec_inv_ι _ (MvPolynomial.X i) hi one_pos,
      Scheme.Hom.resLE_comp_ι]
  have := const_pullback' i V f hi _ hF
  rw [rho_resLE' i V f hi h₁] at this
  exact this

/-- The section `x_K / x_i` of `D₊(x_i)`. -/
private noncomputable def gen (R : Type u) [CommRing R] {σ : Type u} (i K : σ) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk _ (X_mem_one R i) 1 (MvPolynomial.X K)
    (by simpa using MvPolynomial.isHomogeneous_X R K)

private theorem gen_self (R : Type u) [CommRing R] {σ : Type u} (i : σ) : gen R i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [gen, HomogeneousLocalization.Away.val_mk]

/-- The structure map `R ⟶ 𝒪(D₊(x_i))`. -/
private noncomputable def fromZero (R : Type u) [CommRing R] (σ : Type u) (i : σ) :
    R →+* HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule σ R)
      (MvPolynomial.X i) :=
  (HomogeneousLocalization.fromZeroRingHom
      (MvPolynomial.homogeneousSubmodule σ R) (Submonoid.powers (MvPolynomial.X i))).comp
        (algebraMap R _)

open Classical in
/-- The ring map `R[x_{γ,j}/x_{γ,i}] → 𝒪(D₊(y_I))` sending `x_{γ,j}/x_{γ,i}` to `y_K/y_I`. -/
private noncomputable def chartPsi (R : Type u) [CommRing R] {S : Type u} {ι : S → Type u}
    (I : (γ : S) → ι γ) (γ : S) :
    MvPolynomial {k // k ≠ I γ} R →+* HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R) (MvPolynomial.X I) :=
  MvPolynomial.eval₂Hom (fromZero R _ I) (fun k => gen R I (Function.update I γ k.1))

open Classical in
/-- The ring map `𝒪(D₊(x_{γ, I γ})) → 𝒪(D₊(y_I))` sending `x_{γ,j}/x_{γ,I γ}` to `y_K/y_I` for
`K` equal to `I` except at `γ`, where `K γ = j`. -/
private noncomputable def chartTheta (R : Type u) [CommRing R] {S : Type u} {ι : S → Type u}
    (I : (γ : S) → ι γ) (γ : S) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (ι γ) R)
      (MvPolynomial.X (I γ)) →+* HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R) (MvPolynomial.X I) :=
  (chartPsi R I γ).comp (chartIso R (I γ)).toRingHom

open Classical in
private theorem chartTheta_toAway (R : Type u) [CommRing R] {S : Type u} {ι : S → Type u}
    (I : (γ : S) → ι γ) (γ : S) (p : MvPolynomial {k // k ≠ I γ} R) :
    chartTheta R I γ (toAway R (I γ) p) = chartPsi R I γ p := by
  simp [chartTheta, ← chartIso_symm_apply]

open Classical in
private theorem toAway_C (R : Type u) [CommRing R] {σ : Type u} (i : σ) (r : R) :
    toAway R i (MvPolynomial.C r) = fromZero R σ i r := by
  simp only [toAway, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, fromZero]
  congr 1

private theorem toAway_X (R : Type u) [CommRing R] {σ : Type u} (i : σ) (k : {k // k ≠ i}) :
    toAway R i (MvPolynomial.X k) = gen R i k.1 := by
  simp [toAway, chartVar, gen]

/-- Constants: the structure map of `R` in `Γ(P, W)` read through a chart. -/
private theorem const_apply {R σ : Type u} [CommRing R] {X : Scheme.{u}} (i : σ)
    (V : X.Opens) (f : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule σ R))
    (h₁ : V ≤ f ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
    (r : R) :
    V.topIso.inv.hom ((f.appLE _ V h₁).hom ((Proj.awayToSection _ (MvPolynomial.X i)).hom
      (fromZero R σ i r))) =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (V.ι ≫ f ≫ strMap R σ).appTop).hom r := by
  have := const_resLE' i V f (X_mem_one R i) h₁
  exact congrArg (fun m => m.hom r) this

open Classical in
/-- The ring map `θ_γ` of the chart `D₊(x_{γ, I γ})` into `𝒪(D₊(y_I))` is compatible with the
pullbacks of sections to `W`. -/
private theorem theta_comp {R : Type u} [CommRing R] {S : Type u} [Fintype S] {ι : S → Type u}
    (I : (γ : S) → ι γ) {P : Scheme.{u}}
    (s : P ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R))
    (π : ∀ γ, P ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (ι γ) R))
    (W : P.Opens)
    (hW1 : W ≤ s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R)
      (MvPolynomial.X I))
    (hW2 : ∀ γ, W ≤ π γ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ι γ) R)
      (MvPolynomial.X (I γ)))
    (hconst : ∀ γ, W.ι ≫ s ≫ strMap R ((γ : S) → ι γ) = W.ι ≫ π γ ≫ strMap R (ι γ))
    (hK : ∀ K : (γ : S) → ι γ,
      (s.appLE _ W hW1).hom ((Proj.awayToSection _ (MvPolynomial.X I)).hom (gen R I K)) =
        ∏ γ, ((π γ).appLE _ W (hW2 γ)).hom ((Proj.awayToSection _ (MvPolynomial.X (I γ))).hom
          (gen R (I γ) (K γ))))
    (γ : S) :
    ((s.appLE _ W hW1).hom.comp (Proj.awayToSection _ (MvPolynomial.X I)).hom).comp
        (chartTheta R I γ) =
      ((π γ).appLE _ W (hW2 γ)).hom.comp (Proj.awayToSection _ (MvPolynomial.X (I γ))).hom := by
  have hsurj : Function.Surjective (toAway R (I γ)) :=
    fun z => ⟨fromAway R (I γ) z, toAway_fromAway R (I γ) z⟩
  refine (RingHom.cancel_right hsurj).1 ?_
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply]
    rw [chartTheta_toAway, toAway_C]
    simp only [chartPsi, MvPolynomial.eval₂Hom_C]
    apply (ConcreteCategory.bijective_of_isIso W.topIso.inv).1
    rw [const_apply I W s hW1, const_apply (I γ) W (π γ) (hW2 γ), hconst γ]
  · intro k
    simp only [RingHom.comp_apply]
    rw [chartTheta_toAway, toAway_X]
    simp only [chartPsi, MvPolynomial.eval₂Hom_X']
    rw [hK, Fintype.prod_eq_single γ]
    · simp
    · intro γ' hγ'
      simp [Function.update_of_ne hγ', gen_self]

/-- The `D₊(y_I)` cover the projective space. -/
private theorem iSup_basicOpen_X_eq_top (R σ : Type u) [CommRing R] :
    ⨆ i : σ, Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, X_mem_one R i⟩) ?_
  refine eq_top_iff.2 fun p _ => ?_
  clear * - p
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : (MvPolynomial.C a : MvPolynomial σ R) ∈ MvPolynomial.homogeneousSubmodule σ R 0 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)
    exact Subalgebra.algebraMap_mem _ (⟨_, hC⟩ : MvPolynomial.homogeneousSubmodule σ R 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem awayι_strMap (R : Type u) [CommRing R] (σ : Type u) (i : σ) :
    Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) (X_mem_one R i)
      one_pos ≫ strMap R σ = Spec.map (CommRingCat.ofHom (fromZero R σ i)) := by
  rw [strMap, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

open Classical in
private theorem chartTheta_fromZero (R : Type u) [CommRing R] {S : Type u} {ι : S → Type u}
    (I : (γ : S) → ι γ) (γ : S) (r : R) :
    chartTheta R I γ (fromZero R (ι γ) (I γ) r) = fromZero R ((γ : S) → ι γ) I r := by
  rw [← toAway_C, chartTheta_toAway]
  simp [chartPsi]

open Classical in
/-- On the chart `D₊(y_I)`, the Segre morphism is a closed immersion. -/
private theorem isClosedImmersion_restrict_segre {R : Type u} [CommRing R] {S : Type u}
    [Fintype S] {ι : S → Type u}
    (s : widePullback (Spec (.of R))
        (fun γ => AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (ι γ) R))
        (fun γ => strMap R (ι γ)) ⟶
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R))
    (hsR : s ≫ strMap R ((γ : S) → ι γ) = WidePullback.base (fun γ => strMap R (ι γ)))
    (I : (γ : S) → ι γ)
    (W : (widePullback (Spec (.of R))
        (fun γ => AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (ι γ) R))
        (fun γ => strMap R (ι γ))).Opens)
    (hs : s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R)
        (MvPolynomial.X I) = W)
    (hW : W = ⨅ γ, WidePullback.π (fun γ => strMap R (ι γ)) γ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ι γ) R) (MvPolynomial.X (I γ)))
    (hK : ∀ K : (γ : S) → ι γ,
      (s.appLE _ W hs.ge).hom ((Proj.awayToSection _ (MvPolynomial.X I)).hom (gen R I K)) =
        ∏ γ, ((WidePullback.π (fun γ => strMap R (ι γ)) γ).appLE _ W
          (hW.le.trans (iInf_le _ γ))).hom
          ((Proj.awayToSection _ (MvPolynomial.X (I γ))).hom (gen R (I γ) (K γ)))) :
    IsClosedImmersion (s ∣_ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R) (MvPolynomial.X I)) := by
  subst hs
  set π := WidePullback.π (fun γ => strMap R (ι γ)) with hπdef
  set V := Proj.basicOpen (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R)
    (MvPolynomial.X I) with hV
  set D : ∀ γ, (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (ι γ) R)).Opens :=
    fun γ => Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ι γ) R) (MvPolynomial.X (I γ))
    with hD
  let eV := Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R)
    (MvPolynomial.X I) (X_mem_one R I) one_pos
  let eD : ∀ γ, (D γ).toScheme ≅ Spec (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (ι γ) R) (MvPolynomial.X (I γ)))) := fun γ =>
    Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (ι γ) R)
      (MvPolynomial.X (I γ)) (X_mem_one R (I γ)) one_pos
  haveI : IsAffine V.toScheme := IsAffine.of_isIso eV.hom
  haveI : ∀ γ, IsAffine (D γ).toScheme := fun γ => IsAffine.of_isIso (eD γ).hom
  let g : ∀ γ, V.toScheme ⟶ (D γ).toScheme := fun γ =>
    eV.hom ≫ Spec.map (CommRingCat.ofHom (chartTheta R I γ)) ≫ (eD γ).inv
  have hVι : eV.hom ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R)
      (MvPolynomial.X I) (X_mem_one R I) one_pos = V.ι := by
    rw [← Proj.basicOpenIsoSpec_inv_ι _ (MvPolynomial.X I) (X_mem_one R I) one_pos]
    simp [eV]
    rfl
  have hg₀ : ∀ γ, g γ ≫ (D γ).ι ≫ strMap R (ι γ) = V.ι ≫ strMap R ((γ : S) → ι γ) := by
    intro γ
    have h1 : (eD γ).inv ≫ (D γ).ι = Proj.awayι (MvPolynomial.homogeneousSubmodule (ι γ) R)
        (MvPolynomial.X (I γ)) (X_mem_one R (I γ)) one_pos :=
      Proj.basicOpenIsoSpec_inv_ι _ (MvPolynomial.X (I γ)) (X_mem_one R (I γ)) one_pos
    calc g γ ≫ (D γ).ι ≫ strMap R (ι γ)
        = eV.hom ≫ Spec.map (CommRingCat.ofHom (chartTheta R I γ)) ≫
            ((eD γ).inv ≫ (D γ).ι) ≫ strMap R (ι γ) := by simp [g]
      _ = eV.hom ≫ Spec.map (CommRingCat.ofHom (chartTheta R I γ)) ≫
            Spec.map (CommRingCat.ofHom (fromZero R (ι γ) (I γ))) := by
          rw [h1, awayι_strMap]
      _ = eV.hom ≫ Spec.map (CommRingCat.ofHom (fromZero R ((γ : S) → ι γ) I)) := by
          rw [← Spec.map_comp]
          congr 2
          exact CommRingCat.hom_ext (RingHom.ext fun r => chartTheta_fromZero R I γ r)
      _ = V.ι ≫ strMap R ((γ : S) → ι γ) := by
          rw [← hVι, Category.assoc, awayι_strMap]
  have hconst : ∀ γ, (s ⁻¹ᵁ V).ι ≫ s ≫ strMap R ((γ : S) → ι γ) =
      (s ⁻¹ᵁ V).ι ≫ π γ ≫ strMap R (ι γ) := by
    intro γ
    rw [hsR, WidePullback.π_arrow]
  have hg : ∀ γ, (s ∣_ V) ≫ g γ = (π γ).resLE (D γ) (s ⁻¹ᵁ V) (hW.le.trans (iInf_le _ γ)) := by
    intro γ
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, ← cancel_mono (eD γ).hom]
    simp only [g, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc]
    apply ext_to_Spec
    rw [Scheme.Γ_map_op, Scheme.Γ_map_op]
    erw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, rho_resLE' I (s ⁻¹ᵁ V) s (X_mem_one R I) le_rfl,
      rho_resLE' (I γ) (s ⁻¹ᵁ V) (π γ) (X_mem_one R (I γ)) (hW.le.trans (iInf_le _ γ))]
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    have h := theta_comp I s π (s ⁻¹ᵁ V) le_rfl (fun γ => hW.le.trans (iInf_le _ γ)) hconst hK γ
    have h' := congrArg (fun m => (s ⁻¹ᵁ V).topIso.inv.hom (m z)) h
    exact h'
  exact isClosedImmersion_morphismRestrict_of_retraction (fun γ => strMap R (ι γ))
    (strMap R ((γ : S) → ι γ)) s hsR V D hW g hg₀ hg

/-- **The Segre morphism is a closed immersion.** Let `P` be the fibre product over `Spec R` of
the projective spaces `Proj R[x_{γ,i} : i ∈ ι γ]`, `γ ∈ S`, with projections `pr_γ`, and let
`s : P ⟶ Proj R[y_I : I ∈ ∏_γ ι γ]` be a morphism over `Spec R` satisfying, for all `I, K`,
`s⁻¹ D₊(y_I) = ⋂_γ pr_γ⁻¹ D₊(x_{γ,I γ}) =: U_I` and `s^*(y_K / y_I) = ∏_γ x_{γ,K γ} / x_{γ,I γ}`
on `U_I`. Then `s` is a closed immersion. -/
@[mmp "lem_tzn1_lg_equivariant_embedding_segre_closed"]
public theorem isClosedImmersion_of_segre {R : Type u} [CommRing R] {S : Type u} [Fintype S]
    {ι : S → Type u}
    (s : widePullback (Spec (.of R))
        (fun γ => Proj (MvPolynomial.homogeneousSubmodule (ι γ) R))
        (fun γ => Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ι γ) R) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap R (MvPolynomial.homogeneousSubmodule (ι γ) R 0)))) ⟶
      Proj (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R))
    (hsR : s ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R 0))) =
      WidePullback.base (fun γ => Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ι γ) R) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap R (MvPolynomial.homogeneousSubmodule (ι γ) R 0)))))
    (hs : ∀ I : (γ : S) → ι γ,
      s ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X I) =
        ⨅ γ, WidePullback.π (fun γ => Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ι γ) R) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap R (MvPolynomial.homogeneousSubmodule (ι γ) R 0)))) γ ⁻¹ᵁ
            Proj.basicOpen _ (MvPolynomial.X (I γ)))
    (hs' : ∀ I K : (γ : S) → ι γ,
      (widePullback (Spec (.of R))
        (fun γ => Proj (MvPolynomial.homogeneousSubmodule (ι γ) R))
        (fun γ => Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ι γ) R) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap R (MvPolynomial.homogeneousSubmodule (ι γ) R 0))))).presheaf.map
          (homOfLE (hs I).ge).op
          (s.app _ (Proj.awayToSection _ _ (HomogeneousLocalization.Away.mk _ (d := 1)
            (by simpa using MvPolynomial.isHomogeneous_X R I) 1 (MvPolynomial.X K)
            (by simpa using MvPolynomial.isHomogeneous_X R K)))) =
        ∏ γ, (widePullback (Spec (.of R))
          (fun γ => Proj (MvPolynomial.homogeneousSubmodule (ι γ) R))
          (fun γ => Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ι γ) R) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap R (MvPolynomial.homogeneousSubmodule (ι γ) R 0))))).presheaf.map
          (homOfLE (iInf_le _ γ)).op
          ((WidePullback.π (fun γ => Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ι γ) R) ≫
              Spec.map (CommRingCat.ofHom
                (algebraMap R (MvPolynomial.homogeneousSubmodule (ι γ) R 0)))) γ).app _
            (Proj.awayToSection _ _ (HomogeneousLocalization.Away.mk _ (d := 1)
              (by simpa using MvPolynomial.isHomogeneous_X R (I γ)) 1 (MvPolynomial.X (K γ))
              (by simpa using MvPolynomial.isHomogeneous_X R (K γ)))))) :
    IsClosedImmersion s := by
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun I : (γ : S) → ι γ => Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule ((γ : S) → ι γ) R) (MvPolynomial.X I))
    (iSup_basicOpen_X_eq_top R _)).2 fun I => ?_
  exact isClosedImmersion_restrict_segre s hsR I _ (hs I) rfl (fun K => hs' I K)

end MMP.Mori
