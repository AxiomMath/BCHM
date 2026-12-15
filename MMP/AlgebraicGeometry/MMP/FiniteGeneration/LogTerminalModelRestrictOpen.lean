module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPrimeDivisor
public import MMP.AlgebraicGeometry.MMP.Abundance.LogElliptic.GenericFibreDegree
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.Positivity.RestrictOpenBase
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Singularities.BoundaryComparison
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Log terminal models restrict to open subsets of the base

Let `π̄ : X̄ ⟶ Ū` be a projective morphism of normal varieties, `U ⊆ Ū` an open subset,
`X = π̄⁻¹(U)` and `π = π̄|_X : X ⟶ U`. Let `(X̄, Δ̄)` be a log canonical pair, with canonical
divisor `K̄` of `X̄`, and let `φ̄ : X̄ ⤏ Ȳ` be a log terminal model of `K̄ + Δ̄` over `Ū`, with
structure morphism `ψ̄ : Ȳ ⟶ Ū`. Put `Y = ψ̄⁻¹(U)`. Then the restriction `φ : X ⤏ Y` of `φ̄` is a
log terminal model of `K̄|_X + Δ̄|_X` over `U`.

## Main results

* `BCHM.RationalMap.IsLogTerminalModel.exists_isLogTerminalModel_restrict`: the restriction of a
  log terminal model over `Ū` to the open subset `U ⊆ Ū` of the base is a log terminal model over
  `U`.

## Implementation notes

The open subset is `U : Ū.Opens`; `X` and `Y` are the open subschemes `π̄ ⁻¹ᵁ U` and `ψ̄ ⁻¹ᵁ U`,
with `k`-structures obtained by composing their inclusions with those of `X̄` and `Ȳ`, and with
the restricted morphisms `π̄ ∣_ U` and `ψ̄ ∣_ U` to `U`. Divisors are restricted by
`Mori.DivisorWithCoeffs.restrictOpen`, so the canonical divisor of `X` is `K̄|_X`.

A rational map `φ : X ⤏ Y` is the restriction of `φ̄` when there are representatives `ḡ` of `φ̄`
and `h` of `φ` such that `h` is, on its domain, `ḡ` read through the inclusions of `X` into `X̄`
and of `Y` into `Ȳ`. As `X` is reduced and `Ȳ` separated, this determines `φ`; the result asserts
that such a `φ` exists and is a log terminal model.

[BCHM] asks that `U` be nonempty; here the hypothesis is that `X = π̄⁻¹(U)` is nonempty, which
implies it and is what makes `X` a variety (`π̄` need not be dominant). The normality of `Ū` and
its structure of a variety are not used, and the lc hypothesis of [BCHM] on `(X̄, Δ̄)` is part of
`BCHM.RationalMap.IsLogTerminalModel`.

The base field `k` is perfect, as for the comparison of discrepancies of a divisor over `X̄` with
those of its restriction to an open subscheme, which the log canonical and dlt conditions on `X`
require. The base `Ū` is separated: being over `Ū` is an equality of rational maps, and over a
separated base it holds as an equality of morphisms on the whole domain of a representative, which
is what restricts the common resolution and the domain of `φ̄` to `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap.IsLogTerminalModel

open MMP.Mori MMP.Flips

/-- `homOfLE` between opens of the form `M ≤ W` is dominant when `M` is dense in `W`. -/
private theorem isDominant_homOfLE_of_dense {A : Scheme.{u}} {M W : A.Opens} (hMW : M ≤ W)
    (hd : Dense (W.ι ⁻¹' (M : Set A))) : IsDominant (A.homOfLE hMW) := by
  have hr : Set.range (A.homOfLE hMW) = W.ι ⁻¹' (M : Set A) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have e1 : W.ι (A.homOfLE hMW y) = M.ι y :=
        congrArg (fun f => f y) (Scheme.homOfLE_ι A hMW)
      show W.ι (A.homOfLE hMW y) ∈ M
      rw [e1]; exact y.2
    · intro hx
      exact ⟨⟨W.ι x, hx⟩, W.ι.isOpenEmbedding.injective
        (congrArg (fun f => f (⟨W.ι x, hx⟩ : M)) (Scheme.homOfLE_ι A hMW))⟩
  exact ⟨by rw [DenseRange, hr]; exact hd⟩

/-- A partial map over a base over a separated `Ū`: the compatibility holds on all of the
domain. -/
private theorem partialMap_comp_eq {Xbar Ybar Ubar : Scheme.{u}} [IrreducibleSpace Xbar]
    [IsReduced Xbar] [Ubar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} (g : Xbar.PartialMap Ybar)
    (hg : g.toRationalMap.compHom ψbar = πbar.toRationalMap) :
    g.hom ≫ ψbar = g.domain.ι ≫ πbar := by
  rw [← Scheme.RationalMap.compHom_toRationalMap] at hg
  obtain ⟨W, hWd, hWl0, hWr0, hEq0⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg
  have hWl : W ≤ g.domain := hWl0
  have hWr : W ≤ ⊤ := hWr0
  have hEq : Xbar.homOfLE hWl ≫ g.hom ≫ ψbar = Xbar.homOfLE hWr ≫ Xbar.topIso.hom ≫ πbar :=
    hEq0
  have hdense : Dense ((g.domain).ι ⁻¹' (W : Set Xbar)) :=
    Dense.preimage hWd g.domain.ι.isOpenEmbedding.isOpenMap
  haveI hdom : IsDominant (Xbar.homOfLE hWl) := isDominant_homOfLE_of_dense hWl hdense
  have h2 : Xbar.homOfLE hWl ≫ g.domain.ι = W.ι := Scheme.homOfLE_ι Xbar (hWl : W ≤ g.domain)
  have h3 : Xbar.homOfLE hWr ≫ Xbar.topIso.hom = W.ι := by
    rw [Scheme.topIso_hom]; exact Scheme.homOfLE_ι Xbar (hWr : W ≤ ⊤)
  have hR : Xbar.homOfLE hWr ≫ Xbar.topIso.hom ≫ πbar =
      (Xbar.homOfLE hWl ≫ g.domain.ι) ≫ πbar := by
    rw [h2, ← h3, Category.assoc]
  have key : Xbar.homOfLE hWl ≫ g.hom ≫ ψbar = Xbar.homOfLE hWl ≫ g.domain.ι ≫ πbar := by
    rw [hEq, hR, Category.assoc]
  exact ext_of_isDominant (Xbar.homOfLE hWl) key

/-- A rational map of an open subscheme defined at `x` is, as a rational map of the ambient
irreducible scheme, defined at `x`. -/
private theorem mem_domain_of_mem_domain_restrict {Xbar Ybar : Scheme.{u}}
    [IrreducibleSpace Xbar]
    (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    (g : Xbar.PartialMap Ybar) (h : X.toScheme.PartialMap V.toScheme)
    (hle : h.domain ≤ X.ι ⁻¹ᵁ g.domain)
    (hcomm : X.ι.resLE g.domain h.domain hle ≫ g.hom = h.hom ≫ V.ι)
    {x : X.toScheme} (hx : x ∈ h.toRationalMap.domain) :
    X.ι x ∈ g.toRationalMap.domain := by
  obtain ⟨g₁, hxg₁, hg₁⟩ := Scheme.RationalMap.mem_domain.mp hx
  obtain ⟨W₁, hW₁d, hW₁l, hW₁r, hW₁⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg₁
  let N' : Xbar.Opens := X.ι ''ᵁ g₁.domain
  let eN : g₁.domain.toScheme ≅ N'.toScheme := Scheme.Hom.isoImage X.ι g₁.domain
  have hN' : X.ι x ∈ N' := ⟨x, hxg₁, rfl⟩
  let g' : Xbar.PartialMap Ybar :=
    ⟨N', (N'.isOpen.dense ⟨_, hN'⟩), eN.inv ≫ g₁.hom ≫ V.ι⟩
  refine Scheme.RationalMap.mem_domain.mpr ⟨g', hN', ?_⟩
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  let W : Xbar.Opens := X.ι ''ᵁ W₁
  let eW : W₁.toScheme ≅ W.toScheme := Scheme.Hom.isoImage X.ι W₁
  have iW : eW.hom ≫ W.ι = W₁.ι ≫ X.ι := Scheme.Hom.isoImage_hom_ι X.ι W₁
  have iN : eN.hom ≫ N'.ι = g₁.domain.ι ≫ X.ι := Scheme.Hom.isoImage_hom_ι X.ι g₁.domain
  have hWne : (W : Set Xbar).Nonempty := by
    obtain ⟨p, hp⟩ := hW₁d.nonempty
    exact ⟨X.ι p, p, hp, rfl⟩
  have hWl' : W ≤ N' := fun y ⟨w, hw, hy⟩ => ⟨w, hW₁l hw, hy⟩
  have hWl : W ≤ g'.domain := hWl'
  have hWr : W ≤ g.domain := by
    rintro _ ⟨w, hw, rfl⟩
    exact hle (hW₁r hw)
  refine ⟨W, W.isOpen.dense hWne, hWl, hWr, ?_⟩
  have e1 : eW.hom ≫ Xbar.homOfLE hWl' = Scheme.homOfLE X.toScheme hW₁l ≫ eN.hom := by
    rw [← cancel_mono N'.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, iW,
      iN, ← Category.assoc, Scheme.homOfLE_ι]
  have e2 : eW.hom ≫ Xbar.homOfLE hWr =
      Scheme.homOfLE X.toScheme hW₁r ≫ X.ι.resLE g.domain h.domain hle := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, iW,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hW₁' : Scheme.homOfLE X.toScheme hW₁l ≫ g₁.hom =
      Scheme.homOfLE X.toScheme hW₁r ≫ h.hom := hW₁
  have key : Xbar.homOfLE hWl' ≫ g'.hom = Xbar.homOfLE hWr ≫ g.hom := by
    rw [← cancel_epi eW.hom, ← Category.assoc eW.hom, ← Category.assoc eW.hom, e1, e2]
    change (Scheme.homOfLE X.toScheme hW₁l ≫ eN.hom) ≫ (eN.inv ≫ g₁.hom ≫ V.ι) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (Scheme.homOfLE X.toScheme hW₁l), hW₁', Category.assoc, ← hcomm]
  exact key

/-- A partial map over a base restricts to the preimage of an open subset of the base, with
domain the preimage of the domain. -/
private theorem exists_restrictPartialMap_full {Xbar Ybar Ubar : Scheme.{u}}
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} (g : Xbar.PartialMap Ybar)
    (hE : g.hom ≫ ψbar = g.domain.ι ≫ πbar) (U : Ubar.Opens) :
    ∃ h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme,
      ∃ hdom : h.domain = (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain,
        (πbar ⁻¹ᵁ U).ι.resLE g.domain h.domain hdom.le ≫ g.hom = h.hom ≫ (ψbar ⁻¹ᵁ U).ι := by
  have hd0 : Dense ((πbar ⁻¹ᵁ U).ι ⁻¹' (g.domain : Set Xbar)) :=
    Dense.preimage g.dense_domain (πbar ⁻¹ᵁ U).ι.isOpenEmbedding.isOpenMap
  have hdense : Dense (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain : (πbar ⁻¹ᵁ U).toScheme.Opens) :
      Set (πbar ⁻¹ᵁ U).toScheme) := hd0
  have hrange : Set.range ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl ≫
      g.hom) ⊆ Set.range (ψbar ⁻¹ᵁ U).ι := by
    rintro _ ⟨d, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h1 := congrArg (fun f => f ((πbar ⁻¹ᵁ U).ι.resLE g.domain
      ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) hE
    have h2 : g.domain.ι ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d) =
        (πbar ⁻¹ᵁ U).ι (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d) :=
      congrArg (fun f => f d) (Scheme.Hom.resLE_comp_ι (πbar ⁻¹ᵁ U).ι (le_refl _))
    show ψbar (g.hom ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) ∈ U
    have h3 : ψbar (g.hom ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) =
        πbar ((πbar ⁻¹ᵁ U).ι (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d)) := by
      simp only [Scheme.Hom.comp_apply] at h1
      rw [h1, h2]
    rw [h3]
    exact (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d).2
  exact ⟨⟨_, hdense, IsOpenImmersion.lift (ψbar ⁻¹ᵁ U).ι _ hrange⟩, rfl,
    (IsOpenImmersion.lift_fac _ _ hrange).symm⟩

/-- A birational map of integral schemes identifies their function fields. -/
private theorem exists_functionField_hom {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {h : X.RationalMap Y} (hh : MMP.Mori.RationalMap.IsBirational h) :
    ∃ θ : Y.functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
        h.fromFunctionField := by
  obtain ⟨g, hg⟩ := h.exists_rep
  obtain ⟨W, hWg, hWne, hoi⟩ := hh.exists_isOpenImmersion_homOfLE_comp g hg
  haveI : Nonempty W := ⟨⟨hWne.some, hWne.some_mem⟩⟩
  haveI : IsDominant (X.homOfLE hWg ≫ g.hom) := by
    constructor
    obtain ⟨x⟩ := ‹Nonempty W›
    exact (X.homOfLE hWg ≫ g.hom).isOpenEmbedding.isOpenMap.isOpen_range.dense ⟨_, ⟨x, rfl⟩⟩
  haveI : IsDominant W.ι := Scheme.Opens.isDominant_ι_of_nonempty W
  have hxW : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  have hι : Function.Bijective (functionFieldMap W.ι) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion W.ι ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  have hq : Function.Bijective (functionFieldMap (X.homOfLE hWg ≫ g.hom)) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  let ep := RingEquiv.ofBijective _ hι
  let θ : Y.functionField →+* X.functionField :=
    ep.symm.toRingHom.comp (functionFieldMap (X.homOfLE hWg ≫ g.hom))
  have hθ' : (functionFieldMap W.ι).comp θ = functionFieldMap (X.homOfLE hWg ≫ g.hom) :=
    RingHom.ext fun s => ep.apply_symm_apply _
  refine ⟨θ, ?_⟩
  have hA : Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫
      W.fromSpecStalkOfMem (genericPoint X) hxW =
        W.toScheme.fromSpecStalk (genericPoint W.toScheme) := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      functionFieldMap_fromSpecStalk W.ι]
  have hm : h.fromFunctionField = g.domain.fromSpecStalkOfMem (genericPoint X)
      g.genericPoint_mem_domain ≫ g.hom := by
    rw [← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  have hW : W.fromSpecStalkOfMem (genericPoint X) hxW ≫ X.homOfLE hWg =
      g.domain.fromSpecStalkOfMem (genericPoint X) g.genericPoint_mem_domain := by
    rw [← cancel_mono g.domain.ι]
    simp
  have : IsIso (CommRingCat.ofHom (functionFieldMap W.ι)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hι
  refine (cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)))).1 ?_
  calc Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫
        Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y)
      = Spec.map (CommRingCat.ofHom (functionFieldMap (X.homOfLE hWg ≫ g.hom))) ≫
        Y.fromSpecStalk (genericPoint Y) := by
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ']
    _ = W.toScheme.fromSpecStalk (genericPoint W.toScheme) ≫ (X.homOfLE hWg ≫ g.hom) :=
        functionFieldMap_fromSpecStalk _
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫ h.fromFunctionField := by
        rw [hm, ← hW, ← hA]
        simp only [Category.assoc]

/-- **The restriction commutes with the push-forward of divisors.** -/
private theorem transformDivisor_restrictOpen_of_restrict {Xbar Ybar Ubar : Scheme.{u}}
    [IsIntegral Xbar] [Xbar.IsSeparated] [IsIntegral Ybar] [IsLocallyNoetherian Ybar]
    [IsNormal Ybar] [Ybar.IsSeparated] [Ubar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} {φbar : Xbar.RationalMap Ybar}
    (hφ : MMP.BCHM.RationalMap.IsBirationalContractionOver πbar ψbar φbar)
    (U : Ubar.Opens) (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    (hXU : ∀ x, x ∈ X ↔ πbar x ∈ U) (hVU : ∀ y, y ∈ V ↔ ψbar y ∈ U)
    (h : X.toScheme.PartialMap V.toScheme)
    (hdom : h.domain = X.ι ⁻¹ᵁ φbar.toPartialMap.domain)
    (hcomm : X.ι.resLE φbar.toPartialMap.domain h.domain hdom.le ≫
      φbar.toPartialMap.hom = h.hom ≫ V.ι)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R Xbar) :
    MMP.Mori.RationalMap.transformDivisor h.toRationalMap (D.restrictOpen X) =
      (MMP.Mori.RationalMap.transformDivisor φbar D).restrictOpen V := by
  classical
  set g := φbar.toPartialMap with hgdef
  have hg : g.toRationalMap = φbar := Scheme.RationalMap.toRationalMap_toPartialMap φbar
  have hE : g.hom ≫ ψbar = g.domain.ι ≫ πbar :=
    partialMap_comp_eq g (hg ▸ hφ.isOver)
  haveI : IsSeparated (Ybar ↘ ⊤_ Scheme) := inferInstance
  haveI : IsSeparated (V.toScheme ↘ ⊤_ Scheme) := by
    rw [show (V.toScheme ↘ ⊤_ Scheme) = V.ι ≫ (Ybar ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  refine Finsupp.ext fun Q' => ?_
  set Q := OpenWeilRestriction.primeDivisorMap V.ι Q' with hQdef
  obtain ⟨θ, hθ⟩ := exists_functionField_hom hφ.isBirational
  obtain ⟨P, hP, -, hPu⟩ := hφ.exists_transformPrimeDivisor_eq_some θ hθ Q
  have hPd : P.genericPoint ∈ g.domain :=
    (MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hP).1
  have hQg : Q.genericPoint = g.hom ⟨P.genericPoint, hPd⟩ :=
    MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP g hg hPd
  have hQ'g : Q.genericPoint = V.ι Q'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hηX : P.genericPoint ∈ X := by
    have h1 : ψbar (g.hom ⟨P.genericPoint, hPd⟩) = πbar P.genericPoint :=
      congrArg (fun f => f (⟨P.genericPoint, hPd⟩ : g.domain.toScheme)) hE
    refine (hXU _).2 ?_
    rw [← h1, ← hQg, hQ'g]
    exact (hVU _).1 (Q'.genericPoint).2
  obtain ⟨P', hP'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff X.ι P).2
    (by rwa [Scheme.Opens.range_ι])
  have hP'g : P.genericPoint = X.ι P'.genericPoint := by
    rw [← hP']; exact OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hP'dom : P'.genericPoint ∈ h.domain := by
    rw [hdom]
    show X.ι P'.genericPoint ∈ g.domain
    rw [← hP'g]; exact hPd
  have hres_pt : ∀ (y : h.domain.toScheme) (z : g.domain.toScheme),
      X.ι (h.domain.ι y) = g.domain.ι z → X.ι.resLE g.domain h.domain hdom.le y = z :=
    fun y z hyz => g.domain.ι.isOpenEmbedding.injective (by
      have this : g.domain.ι (X.ι.resLE g.domain h.domain hdom.le y) = X.ι (h.domain.ι y) :=
        congrArg (fun f => f y) (Scheme.Hom.resLE_comp_ι X.ι hdom.le)
      exact this.trans hyz)
  have hP'E : Q'.genericPoint = h.hom ⟨P'.genericPoint, hP'dom⟩ := by
    apply V.ι.isOpenEmbedding.injective
    have hx := hres_pt ⟨P'.genericPoint, hP'dom⟩ ⟨P.genericPoint, hPd⟩ hP'g.symm
    have h1 : g.hom (X.ι.resLE g.domain h.domain hdom.le ⟨P'.genericPoint, hP'dom⟩) =
        V.ι (h.hom ⟨P'.genericPoint, hP'dom⟩) :=
      congrArg (fun f => f (⟨P'.genericPoint, hP'dom⟩ : h.domain.toScheme)) hcomm
    rw [hx, ← hQg, hQ'g] at h1
    exact h1
  have hT : MMP.Mori.RationalMap.transformPrimeDivisor h.toRationalMap P' = some Q' :=
    MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq h rfl hP'dom hP'E
  have hu : ∀ E' : MMP.Mori.PrimeDivisor X,
      MMP.Mori.RationalMap.transformPrimeDivisor h.toRationalMap E' = some Q' → E' = P' := by
    intro E' hE'
    have hEd : E'.genericPoint ∈ h.toRationalMap.domain :=
      (MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hE').1
    have hEd' : X.ι E'.genericPoint ∈ φbar.domain := by
      rw [← hg]
      exact mem_domain_of_mem_domain_restrict X V g h hdom.le hcomm hEd
    have hηE : E'.genericPoint ∈ h.domain := by
      rw [hdom]; exact hEd'
    have hQ'E := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hE' h rfl hηE
    set PE := OpenWeilRestriction.primeDivisorMap X.ι E' with hPE
    have hPEg : PE.genericPoint = X.ι E'.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap _ _
    have hPEd : PE.genericPoint ∈ g.domain := by rw [hPEg]; exact hEd'
    have hQE : Q.genericPoint = g.hom ⟨PE.genericPoint, hPEd⟩ := by
      rw [hQ'g, hQ'E]
      have hx := hres_pt ⟨E'.genericPoint, hηE⟩ ⟨PE.genericPoint, hPEd⟩ hPEg.symm
      have h1 : g.hom (X.ι.resLE g.domain h.domain hdom.le ⟨E'.genericPoint, hηE⟩) =
          V.ι (h.hom ⟨E'.genericPoint, hηE⟩) :=
        congrArg (fun f => f (⟨E'.genericPoint, hηE⟩ : h.domain.toScheme)) hcomm
      rw [hx] at h1
      exact h1.symm
    have hTE : MMP.Mori.RationalMap.transformPrimeDivisor φbar PE = some Q :=
      MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hPEd hQE
    exact OpenWeilRestriction.primeDivisorMap_injective X.ι ((hPu PE hTE).trans hP'.symm)
  have hL : MMP.Mori.RationalMap.transformDivisor h.toRationalMap (D.restrictOpen X) Q' =
      D.restrictOpen X P' :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hT hu _
  have hR : MMP.Mori.RationalMap.transformDivisor φbar D Q = D P :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hP hPu D
  refine hL.trans ?_
  change D (OpenWeilRestriction.primeDivisorMap X.ι P') = _
  rw [hP']
  exact hR.symm

/-- The degree of a Cartier divisor along a curve only depends on the morphism. -/
private theorem degreeOn_congr_hom {k : Type u} [Field k] {X C : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] {L : Divisor X}
    (hL : L.IsCartier) {i i' : C ⟶ X} (h : i = i') [IsProper (i ≫ sX)] [IsProper (i' ≫ sX)]
    (hdim : topologicalKrullDim C ≤ 1) :
    L.degreeOn k sX i hdim hL = L.degreeOn k sX i' hdim hL := by
  subst h; rfl

/-- The degree of the restriction of a Cartier divisor to an open subscheme along a curve in it is
its degree along the curve in the ambient scheme. -/
private theorem degreeOn_restrictOpen {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
    (U : X.Opens) [Nonempty U] [QuasiCompact (U.ι ≫ sX)] {L : Divisor X} (hL : L.IsCartier)
    (hLU : Divisor.IsCartier (L.restrictOpen U)) {C : Scheme.{u}} (i : C ⟶ U.toScheme)
    [IsProper (i ≫ U.ι ≫ sX)] (hdim : topologicalKrullDim C ≤ 1) :
    haveI : IsProper ((i ≫ U.ι) ≫ sX) := by rw [Category.assoc]; infer_instance
    Divisor.degreeOn (D := L.restrictOpen U) k (U.ι ≫ sX) i hdim hLU =
      L.degreeOn k sX (i ≫ U.ι) hdim hL := by
  haveI : IsProper ((i ≫ U.ι) ≫ sX) := by rw [Category.assoc]; infer_instance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (U.ι ≫ sX)
  haveI : IsDominant U.ι := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion U.ι
  have hp := MMP.Flips.isPullback_restrictOpen U hL
  have := hL.isInvertibleModule_divisorialSheaf
  have := hLU.isInvertibleModule_divisorialSheaf
  change MMP.Mori.degreeOn k (U.ι ≫ sX) i hdim (Divisor.divisorialSheaf (L.restrictOpen U)) =
    MMP.Mori.degreeOn k sX (i ≫ U.ι) hdim L.divisorialSheaf
  rw [degreeOn_eq_of_iso k (U.ι ≫ sX) i hdim
      (Divisor.IsPullback.divisorialSheafIso (hBc := hL) hp),
    degreeOn_pullback_eq_degreeOn_comp (U.ι ≫ sX) sX U.ι i rfl]

/-- **Relative nefness restricts to open subschemes over open subschemes of the base.** -/
private theorem isRelativelyNef_restrictOpen {k : Type u} [Field k] {X B T : Scheme.{u}}
    [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} [IsSeparated sX]
    [QuasiCompact sX] {π : X ⟶ B} {j : T ⟶ B} (U : X.Opens) [Nonempty U]
    [QuasiCompact (U.ι ≫ sX)] {πU : U.toScheme ⟶ T} (hπU : πU ≫ j = U.ι ≫ π) {D : RDivisor X}
    (hD : MMP.Flips.IsRelativelyNef k sX π D) :
    MMP.Flips.IsRelativelyNef k (U.ι ≫ sX) πU (D.restrictOpen U) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (U.ι ≫ sX)
  haveI : IsDominant U.ι := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion U.ι
  obtain ⟨m, r, L, hL, hDL, hnef⟩ := hD
  have hLU : ∀ j, Divisor.IsCartier ((L j).restrictOpen U) := fun j =>
    Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hL j) U
  refine ⟨m, r, fun j => (L j).restrictOpen U, hLU, ?_, fun C hC x hx => ?_⟩
  · refine DivisorWithCoeffs.ext' fun P => ?_
    rw [DivisorWithCoeffs.coeff_restrictOpen, hDL, MMP.Flips.coeff_sum_smul_toRDivisor,
      MMP.Flips.coeff_sum_smul_toRDivisor]
    rfl
  obtain ⟨Γ, e, hΓpt, he⟩ := MMP.Flips.exists_properCurve_of_opens sX U C
  obtain ⟨hL', d, hDeq, hd, hxd⟩ := hx
  refine hnef Γ ?_ x ⟨hL, d, hDL, fun j => ?_, hxd⟩
  · intro y hy
    rw [← MMP.Mori.ProperCurve.range_ι] at hy
    obtain ⟨z, rfl⟩ := hy
    have h1 : e.inv ≫ e.hom ≫ Γ.ι = e.inv ≫ C.ι ≫ U.ι := by rw [he]
    rw [Iso.inv_hom_id_assoc] at h1
    have hz := congrArg (fun g : Γ.scheme ⟶ X => g z) h1
    simp only [Scheme.Hom.comp_apply] at hz
    have hc : C.ι (e.inv z) ∈ closure {C.point} := by
      rw [← MMP.Mori.ProperCurve.range_ι]; exact ⟨_, rfl⟩
    have hπ : ∀ c, π (U.ι c) = j (πU c) := fun c => by
      rw [← Scheme.Hom.comp_apply, ← hπU, Scheme.Hom.comp_apply]
    rw [hz, hΓpt, hπ, hπ, hC _ hc]
  · obtain ⟨C', ν, hν, hdim, hdj⟩ := hd j
    haveI := hν.isFinite
    haveI := hν.isIntegral
    refine ⟨C', ν ≫ e.hom, ⟨hν.isIntegral, hν.isNormal, inferInstance, ?_⟩, hdim, ?_⟩
    · exact MMP.Fourfold.Crepant.isBirationalMorphism_comp hν.isBirationalMorphism
        (isBirationalMorphism_of_isIso e.hom)
    · haveI : IsProper ((ν ≫ C.ι) ≫ U.ι ≫ sX) := by
        rw [Category.assoc]; infer_instance
      haveI : IsProper (((ν ≫ C.ι) ≫ U.ι) ≫ sX) := by
        rw [Category.assoc, Category.assoc]; infer_instance
      haveI : IsProper (((ν ≫ e.hom) ≫ Γ.ι) ≫ sX) := by
        rw [Category.assoc]; infer_instance
      rw [hdj, degreeOn_restrictOpen U (hL j) (hLU j) (ν ≫ C.ι) hdim]
      exact degreeOn_congr_hom (hL j) (by rw [Category.assoc, Category.assoc, he]) hdim

/-- A divisor over an open subscheme `X ⊆ X̄` of a variety lifts to a divisor `Ē` over `X̄` with
the same valuation and whose generic point maps to the image of the generic point. -/
private theorem exists_lift_properDivisorOver {k : Type u} [Field k] {Xbar : Scheme.{u}}
    {sXbar : Xbar ⟶ Spec (.of k)} [AlgebraicGeometry.IsVariety k sXbar]
    [IsLocallyNoetherian Xbar] [IsNormal Xbar]
    (X : Xbar.Opens) [Nonempty X] (E : ProperDivisorOver k (X.ι ≫ sXbar)) :
    haveI : IsIntegral Xbar := ‹AlgebraicGeometry.IsVariety k sXbar›.toIsIntegral
    haveI : IsDominant X.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty X
    ∃ Ebar : ProperDivisorOver k sXbar,
      Ebar.f Ebar.E.genericPoint = X.ι (E.f E.E.genericPoint) ∧
      Ebar.valuation = E.valuation.comap (functionFieldMap X.ι) := by
  haveI : IsIntegral Xbar := ‹AlgebraicGeometry.IsVariety k sXbar›.toIsIntegral
  haveI : IsDominant X.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty X
  have hbij := Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective X
  have hdiv : IsDivisorOfFunctionField k sXbar (E.valuation.comap (functionFieldMap X.ι)) := by
    have h0 := (Helpers_lem_bcv_model_dlt_lc.hasNonemptyCenter_valuation E).1
    obtain ⟨Y, sY, hY, F, hF⟩ := h0
    refine ⟨Y, sY, hY, F, ?_⟩
    haveI : IsIntegral Y := hY.1.toIsIntegral
    haveI : IsNormal Y := hY.2
    haveI : IsLocallyNoetherian Y :=
      haveI := hY.1.toLocallyOfFiniteType
      LocallyOfFiniteType.isLocallyNoetherian sY
    letI := functionFieldAlgebra sY
    letI := functionFieldAlgebra sXbar
    letI := functionFieldAlgebra (X.ι ≫ sXbar)
    obtain ⟨e, he⟩ := hF
    refine ⟨(functionFieldAlgEquiv sXbar X.ι hbij).trans e, ?_⟩
    rw [he]
    ext g
    rfl
  have hle : ∀ a : Xbar.presheaf.stalk (X.ι (E.f E.E.genericPoint)),
      (E.valuation.comap (functionFieldMap X.ι)) (algebraMap _ Xbar.functionField a) ≤ 1 := by
    intro a
    rw [Valuation.comap_apply, MMP.Mori.functionFieldMap_algebraMap_stalk]
    exact MMP.Positivity.DivisorOver.valuation_algebraMap_le_one E.toDivisorOver _ rfl _
  have hlt : ∀ a ∈ IsLocalRing.maximalIdeal (Xbar.presheaf.stalk (X.ι (E.f E.E.genericPoint))),
      (E.valuation.comap (functionFieldMap X.ι)) (algebraMap _ Xbar.functionField a) < 1 := by
    intro a ha
    rw [Valuation.comap_apply, MMP.Mori.functionFieldMap_algebraMap_stalk]
    refine MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one E.toDivisorOver _ rfl _ ?_
    exact (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
      (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_of_map_unit _ _ hu)
  obtain ⟨D, -, hD, hDx⟩ := exists_properDivisorOver_isProjective_of_dominates sXbar hdiv
    (X.ι (E.f E.E.genericPoint)) hle hlt
  exact ⟨D, hDx, hD⟩

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap {Y V : Scheme.{u}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : MMP.Mori.PrimeDivisor V) :
    MMP.Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

/-- `E` and `E ∩ f⁻¹(U)` have the same valuation. -/
private theorem valuation_eq_comap {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] (D : DivisorOver k sX) (U : X.Opens) [Nonempty U]
    [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : MMP.Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    D.valuation =
      (DivisorOver.valuation (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))).comap
        (functionFieldMap U.ι) := by
  have := D.isIntegral
  have := D.isNormal
  have := D.isLocallyNoetherian
  have := D.isDominant
  have := hY.isIntegral
  have := hY.isNormal
  have := hY.isLocallyNoetherian
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  have := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap]
  rfl

/-- The restriction of an `ℝ`-Cartier combination to a nonempty open subscheme is one. -/
private theorem isCartierCombination_restrictOpen {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] {D : RDivisor Y} (h : IsCartierCombination D)
    (V : Y.Opens) [Nonempty V] : IsCartierCombination (D.restrictOpen V) := by
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  obtain ⟨m, r, L, hL, hsum⟩ := h
  have hsum' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hsum
  refine ⟨m, r, fun j => (L j).restrictOpen V,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hL j) V, ?_⟩
  simp only [toRDivisor_eq_mapCoeffs]
  refine DivisorWithCoeffs.ext' fun P => ?_
  have key : D.coeff (OpenWeilRestriction.primeDivisorMap V.ι P) =
      (∑ j, r j • Divisor.toRDivisor (L j)).coeff (OpenWeilRestriction.primeDivisorMap V.ι P) :=
    congrArg (fun D : RDivisor Y => D.coeff (OpenWeilRestriction.primeDivisorMap V.ι P)) hsum'
  rw [coeff_sum_smul_toRDivisor] at key
  rw [DivisorWithCoeffs.coeff_restrictOpen, key]
  simp only [← toRDivisor_eq_mapCoeffs]
  rw [coeff_sum_smul_toRDivisor]
  rfl

/-- **Log canonicity restricts to nonempty open subschemes.** -/
private theorem isLogCanonical_restrictOpen {k : Type u} [Field k] [PerfectField k]
    {Xbar : Scheme.{u}}
    {sXbar : Xbar ⟶ Spec (.of k)} [IsIntegral Xbar] [IsLocallyNoetherian Xbar] [IsNormal Xbar]
    [CompactSpace Xbar] [LocallyOfFiniteType sXbar] {n : ℕ} {K : Divisor Xbar} {Δ : RDivisor Xbar}
    (h : IsLogCanonical sXbar n K Δ) (X : Xbar.Opens) [Nonempty X] [CompactSpace X] :
    IsLogCanonical (X.ι ≫ sXbar) n (K.restrictOpen X) (Δ.restrictOpen X) := by
  haveI : IsDominant X.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty X
  obtain ⟨hlv, hK, hKΔ, hdisc⟩ := h
  have hXnv := hlv.isNormalVariety
  haveI : AlgebraicGeometry.IsVariety k sXbar := hXnv.1
  have hres : DivisorWithCoeffs.restrictOpen X (Divisor.toRDivisor K + Δ) =
      Divisor.toRDivisor (K.restrictOpen X) + Δ.restrictOpen X := by
    ext P
    simp [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor]
  have hcart : IsCartierCombination (Divisor.toRDivisor (K.restrictOpen X) + Δ.restrictOpen X) :=
    hres ▸ isCartierCombination_restrictOpen hKΔ X
  refine ⟨⟨hXnv.restrictOpen X, fun E => ?_⟩, hK.restrictOpen hXnv X, hcart, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hlv.isBoundary _
  intro F hF a ha
  obtain ⟨-, -, -, E', ω', m, r, L, hEF, hωK, hw⟩ := id ha
  obtain ⟨Ebar, hEbarpt, hval⟩ := exists_lift_properDivisorOver X E'
  have hEbarX : Ebar.f Ebar.E.genericPoint ∈ X := by
    rw [hEbarpt]; exact (E'.f E'.E.genericPoint).2
  haveI : AlgebraicGeometry.IsVariety k sXbar := hXnv.1
  have hU : ((Ebar.center : Set Xbar) ∩ X).Nonempty :=
    ⟨Ebar.f Ebar.E.genericPoint, ⟨Ebar.E.genericPoint, by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl, rfl⟩,
      hEbarX⟩
  obtain ⟨hY, hf, hp, E'', hE''⟩ := ProperDivisorOver.exists_restrictOpen Ebar X hU
  have hbij := Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective X
  have hvR := valuation_eq_comap Ebar.toDivisorOver X hY hf E'' hE''
  have hRE : (ProperDivisorOver.mk ⟨_, Ebar.f ∣_ X, hY, hf, E''⟩ hp).valuation = E'.valuation := by
    ext g
    obtain ⟨g₀, rfl⟩ := hbij.2 g
    have := congrArg (fun v => v g₀) (hvR.symm.trans hval)
    exact this
  have ha' : IsDiscrepancy (X.ι ≫ sXbar) n (K.restrictOpen X) (Δ.restrictOpen X)
      (ProperDivisorOver.mk ⟨_, Ebar.f ∣_ X, hY, hf, E''⟩ hp).valuation a := by
    rw [hRE, hEF]; exact ha
  have hLD := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hXnv hK hKΔ Ebar X hU hY hf E'' hE''
    (1 + a)).mp ⟨a, ha', rfl⟩
  obtain ⟨a', ha'', hb⟩ := hLD
  have := hdisc _ (Helpers_lem_bcv_model_dlt_lc.hasNonemptyCenter_valuation Ebar) a' ha''
  linarith

/-- Quasi-projectivity restricts to nonempty open subschemes. -/
private theorem isQuasiProjectiveVariety_restrictOpen {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] (h : Mori.IsQuasiProjectiveVariety k sY)
    (V : Y.Opens) [Nonempty V] : Mori.IsQuasiProjectiveVariety k (V.ι ≫ sY) := by
  haveI := h.toIsVariety
  haveI : AlgebraicGeometry.IsVariety k (V.ι ≫ sY) := {}
  refine ⟨?_⟩
  have h2 := h.isQuasiProjective
  rw [isQuasiProjective_iff_isHQuasiProjective_of_isAffine] at h2 ⊢
  obtain ⟨n, i, hi, hqc, hcomp⟩ := h2
  refine ⟨n, V.ι ≫ i, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc]
  exact congrArg (fun f => V.ι ≫ f) hcomp

/-- `ℚ`-factoriality restricts to nonempty open subschemes. -/
private theorem isQFactorial_restrictOpen {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] (h : Fourfold.IsQFactorial sY) (V : Y.Opens) [Nonempty V]
    [CompactSpace V] : Fourfold.IsQFactorial (V.ι ≫ sY) := by
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  refine ⟨h.1.restrictOpen V, fun D => ?_⟩
  obtain ⟨m, hm, hmD⟩ := h.2 (Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap V.ι) D)
  refine ⟨m, hm, ?_⟩
  have := Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen hmD V
  convert this using 1
  refine Finsupp.ext fun W => ?_
  have hD : DivisorWithCoeffs.restrictOpen V
      (Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap V.ι) D) = D :=
    Finsupp.comapDomain_mapDomain _ (OpenWeilRestriction.primeDivisorMap_injective _) D
  have := congrArg (fun E : Divisor V => E W) hD
  simp only [DivisorWithCoeffs.restrictOpen, Finsupp.comapDomain_apply, Finsupp.smul_apply,
    Finsupp.coe_smul, Pi.smul_apply] at this ⊢
  rw [this]

/-- A point closed in an open subscheme is closed in the ambient scheme. -/
private theorem isClosed_singleton_comp {k : Type u} [Field k] {A B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) [LocallyOfFiniteType sB] (j : A ⟶ B) [IsOpenImmersion j] {x : A}
    (hx : IsClosed ({x} : Set A)) : IsClosed ({j x} : Set B) := by
  have := LocallyOfFiniteType.jacobsonSpace sB
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  have h1 : ({j x} : Set B) = j '' {x} := by simp
  rw [h1]
  exact (hx.isLocallyClosed).image j.isOpenEmbedding.toIsInducing
    j.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- The restriction of an snc divisor along an open immersion is snc. -/
private theorem isSNCDivisor_comap {k : Type u} [Field k] {A B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) [LocallyOfFiniteType sB] (j : A ⟶ B) [IsOpenImmersion j]
    {S : Divisor B} (hS : IsSNCDivisor sB S) :
    IsSNCDivisor (j ≫ sB) (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) S
      (OpenWeilRestriction.primeDivisorMap_injective j).injOn : Divisor A) := by
  refine ⟨fun E => hS.1 _, fun E hE => ?_, fun p hp => ?_⟩
  · have hE' : OpenWeilRestriction.primeDivisorMap j E ∈ S.support := by
      rw [Finsupp.mem_support_iff] at hE ⊢
      exact hE
    have hsm := hS.2.1 _ hE'
    have : LocallyOfFinitePresentation
        ((OpenWeilRestriction.primeDivisorMap j E).idealSheaf.subschemeι ≫ sB) :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType
        (f := (OpenWeilRestriction.primeDivisorMap j E).idealSheaf.subschemeι ≫ sB)).mpr
        inferInstance
    refine (MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff j sB
      (OpenWeilRestriction.primeDivisorMap j E).idealSheaf E.idealSheaf
      (MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap j E)).mpr ?_
    intro z _
    have h1 : z ∈ smoothLocus
        ((OpenWeilRestriction.primeDivisorMap j E).idealSheaf.subschemeι ≫ sB) := by
      rw [hsm]; trivial
    rwa [smoothLocus_eq_smoothLocus] at h1
  · exact (MMP.Threefold.Mori.OpenRestriction.sncStalk_restrict_iff j S p).mpr
      (hS.2.2 _ (isClosed_singleton_comp sB j hp))

/-- Smoothness restricts along open immersions. -/
private theorem isSmoothScheme_comp {k : Type u} [Field k] {A B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) [LocallyOfFiniteType sB] (j : A ⟶ B) [IsOpenImmersion j]
    (h : IsSmoothScheme sB) : IsSmoothScheme (j ≫ sB) := by
  rw [IsSmoothScheme, smoothLocus_eq_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq]
  rw [IsSmoothScheme, smoothLocus_eq_smoothLocus] at h
  rw [h]
  rfl

/-- Composing restriction maps of prime divisors along open immersions. -/
private theorem primeDivisorMap_comp' {W V X : Scheme.{u}} (a : W ⟶ V) (b : V ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (E : MMP.Mori.PrimeDivisor W) :
    OpenWeilRestriction.primeDivisorMap (a ≫ b) E =
      OpenWeilRestriction.primeDivisorMap b (OpenWeilRestriction.primeDivisorMap a E) := by
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  simp only [OpenWeilRestriction.genericPoint_primeDivisorMap, Scheme.Hom.comp_base,
    TopCat.comp_app]

/-- Restriction maps of prime divisors along equal open immersions agree. -/
private theorem primeDivisorMap_congr' {V X : Scheme.{u}} {a b : V ⟶ X} (h : a = b)
    [IsOpenImmersion a] [IsOpenImmersion b] (E : MMP.Mori.PrimeDivisor V) :
    OpenWeilRestriction.primeDivisorMap a E = OpenWeilRestriction.primeDivisorMap b E := by
  subst h
  rfl

/-- The discrepancy of a divisor over `X` does not depend on the canonical divisor chosen. -/
private theorem isDiscrepancy_eq_of_canonical {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K K' : Divisor X}
    {D : RDivisor X} {F : Valuation X.functionField (WithZero (Multiplicative ℤ))} {a a' : ℝ}
    (h : IsDiscrepancy sX n K D F a) (h' : IsDiscrepancy sX n K' D F a') : a = a' := by
  obtain ⟨-, -, -, E₁, ω₁, m₁, r₁, L₁, hE₁, -, hw₁⟩ := h
  obtain ⟨-, -, -, E₂, ω₂, m₂, r₂, L₂, hE₂, -, hw₂⟩ := h'
  exact hw₁.eq hw₂ (hE₁.trans hE₂.symm)

/-- **Log pairs restrict to nonempty open subschemes.** -/
private theorem isLogPair_restrictOpen {k : Type u} [Field k] [PerfectField k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] {Γ : RDivisor Y} (h : IsLogPair sY Γ)
    (V : Y.Opens) [Nonempty V] [CompactSpace V] : IsLogPair (V.ι ≫ sY) (Γ.restrictOpen V) := by
  obtain ⟨hX, hEff, n, K, hK, hKΓ⟩ := h
  have hres : DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor K + Γ) =
      Divisor.toRDivisor (K.restrictOpen V) + Γ.restrictOpen V := by
    ext P
    simp [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor]
  refine ⟨hX.restrictOpen V, fun P => ?_, n, K.restrictOpen V, hK.restrictOpen hX V,
    hres ▸ isCartierCombination_restrictOpen hKΓ V⟩
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  exact hEff _

/-- **Divisorial log terminality restricts to nonempty open subschemes.** -/
private theorem isDivisoriallyLogTerminal_restrictOpen {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY] {Γ : RDivisor Y}
    (h : IsDivisoriallyLogTerminal sY Γ) (V : Y.Opens) [Nonempty V] [CompactSpace V] :
    IsDivisoriallyLogTerminal (V.ι ≫ sY) (Γ.restrictOpen V) := by
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  have hLP := h.toIsLogPair
  obtain ⟨hXnv, hEff, n₀, K₀, hK₀, hKΓ⟩ := id hLP
  obtain ⟨Z, hZls, hZpos⟩ := h.exists_closeds
  have hLPV := isLogPair_restrictOpen hLP V
  let Z' : TopologicalSpace.Closeds V.toScheme :=
    ⟨V.ι ⁻¹' (Z : Set Y), Z.isClosed.preimage V.ι.continuous⟩
  refine ⟨hLPV, fun P => ?_, Z', ?_, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact h.isBoundary _
  · let O : Y.Opens := Z.compl
    haveI hOint : IsIntegral O.toScheme := hZls.isLogPair.isNormalVariety.1.toIsIntegral
    obtain ⟨x⟩ : Nonempty O.toScheme := inferInstance
    obtain ⟨v⟩ : Nonempty V.toScheme := inferInstance
    obtain ⟨y, hyO, hyV⟩ := (V.isOpen.dense ⟨v.1, v.2⟩).inter_open_nonempty _
      O.isOpen ⟨x.1, x.2⟩
    let O' : V.toScheme.Opens := Z'.compl
    have hne : Nonempty O'.toScheme := ⟨⟨⟨y, hyV⟩, hyO⟩⟩
    haveI : IsNoetherian V.toScheme := {}
    haveI : CompactSpace O'.toScheme :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    have hr : Set.range (O'.ι ≫ V.ι) ⊆ Set.range O.ι := by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact w.2
    let j : O'.toScheme ⟶ O.toScheme := IsOpenImmersion.lift O.ι (O'.ι ≫ V.ι) hr
    have hj : j ≫ O.ι = O'.ι ≫ V.ι := IsOpenImmersion.lift_fac _ _ _
    haveI : IsOpenImmersion j := IsOpenImmersion.of_comp j O.ι
    have hD : DivisorWithCoeffs.restrictOpen O' (Γ.restrictOpen V) =
        Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) (Γ.restrictOpen O)
          (OpenWeilRestriction.primeDivisorMap_injective j).injOn := by
      ext W
      change Γ (OpenWeilRestriction.primeDivisorMap V.ι
          (OpenWeilRestriction.primeDivisorMap O'.ι W)) =
        Γ (OpenWeilRestriction.primeDivisorMap O.ι (OpenWeilRestriction.primeDivisorMap j W))
      rw [← primeDivisorMap_comp', ← primeDivisorMap_comp', primeDivisorMap_congr' hj]
    have hred : MMP.Intersection.reducedDivisor (Finsupp.comapDomain
        (OpenWeilRestriction.primeDivisorMap j) (Γ.restrictOpen O)
          (OpenWeilRestriction.primeDivisorMap_injective j).injOn) =
        Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j)
          (MMP.Intersection.reducedDivisor (Γ.restrictOpen O))
          (OpenWeilRestriction.primeDivisorMap_injective j).injOn := by
      ext W
      unfold MMP.Intersection.reducedDivisor
      have h1 := MMP.Intersection.coeff_reducedDivisorOf
        (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) (Γ.restrictOpen O)
          (OpenWeilRestriction.primeDivisorMap_injective j).injOn).support W
      have h2 := MMP.Intersection.coeff_reducedDivisorOf (Γ.restrictOpen O).support
        (OpenWeilRestriction.primeDivisorMap j W)
      refine h1.trans (Eq.trans ?_ h2.symm)
      simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
    refine ⟨isLogPair_restrictOpen hLPV O', ?_, ?_⟩
    · have := isSmoothScheme_comp (O.ι ≫ sY) j hZls.isSmoothScheme
      rwa [← Category.assoc, hj, Category.assoc] at this
    · have h1 := isSNCDivisor_comap (O.ι ≫ sY) j hZls.isSNCDivisor
      rw [← hred, ← hD] at h1
      rwa [← Category.assoc, hj, Category.assoc] at h1
  · intro n K E' hE' b hb
    obtain ⟨a, ha, rfl⟩ := hb
    haveI : AlgebraicGeometry.IsVariety k sY := hXnv.1
    obtain ⟨Ebar, hEbarpt, hval⟩ := exists_lift_properDivisorOver V E'
    have hEbarZ : (Ebar.center : Set Y) ⊆ Z := by
      rw [Ebar.center_eq_toDivisorOver_center, Ebar.toDivisorOver.center_eq_closure_genericPoint]
      refine closure_minimal ?_ Z.isClosed
      rintro _ rfl
      rw [hEbarpt]
      refine hE' ?_
      rw [E'.center_eq_toDivisorOver_center, E'.toDivisorOver.center_eq_closure_genericPoint]
      exact subset_closure rfl
    have hU : ((Ebar.center : Set Y) ∩ V).Nonempty :=
      ⟨Ebar.f Ebar.E.genericPoint, ⟨Ebar.E.genericPoint, by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl, rfl⟩,
        by rw [hEbarpt]; exact (E'.f E'.E.genericPoint).2⟩
    obtain ⟨hY, hf, hp, E'', hE''⟩ := ProperDivisorOver.exists_restrictOpen Ebar V hU
    have hbij := Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective V
    have hvR := valuation_eq_comap Ebar.toDivisorOver V hY hf E'' hE''
    have hRE : (ProperDivisorOver.mk ⟨_, Ebar.f ∣_ V, hY, hf, E''⟩ hp).valuation =
        E'.valuation := by
      ext g
      obtain ⟨g₀, rfl⟩ := hbij.2 g
      have := congrArg (fun v => v g₀) (hvR.symm.trans hval)
      exact this
    have hres : DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor K₀ + Γ) =
        Divisor.toRDivisor (K₀.restrictOpen V) + Γ.restrictOpen V := by
      ext P
      simp [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor]
    have hK₀V := hK₀.restrictOpen hXnv V
    have hKΓV : IsCartierCombination
        (Divisor.toRDivisor (K₀.restrictOpen V) + Γ.restrictOpen V) :=
      hres ▸ isCartierCombination_restrictOpen hKΓ V
    obtain ⟨a₀, ha₀⟩ :=
      Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
        (hXnv.restrictOpen V) hK₀V hKΓV E'
    obtain rfl : n = n₀ := by
      have h1 := ha.1.topologicalKrullDim_eq
      have h2 := hK₀V.topologicalKrullDim_eq
      exact_mod_cast h1.symm.trans h2
    have hab : a = a₀ := isDiscrepancy_eq_of_canonical ha ha₀
    have ha' : IsDiscrepancy (V.ι ≫ sY) n (K₀.restrictOpen V) (Γ.restrictOpen V)
        (ProperDivisorOver.mk ⟨_, Ebar.f ∣_ V, hY, hf, E''⟩ hp).valuation a₀ := by
      rw [hRE]; exact ha₀
    have hLD := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hXnv hK₀ hKΓ Ebar V hU hY hf
      E'' hE'' (1 + a₀)).mp ⟨a₀, ha', rfl⟩
    have := hZpos n K₀ Ebar hEbarZ _ hLD
    rw [hab]; exact this

/-- Two partial maps with the same rational map into a separated scheme agree on every open
contained in both domains. -/
private theorem homOfLE_comp_eq_of_toRationalMap_eq {A B : Scheme.{u}} [IrreducibleSpace A]
    [IsReduced A] [B.IsSeparated] {f g : A.PartialMap B}
    (h : f.toRationalMap = g.toRationalMap) {W : A.Opens} (hf : W ≤ f.domain)
    (hg : W ≤ g.domain) : A.homOfLE hf ≫ f.hom = A.homOfLE hg ≫ g.hom := by
  obtain ⟨W₀, hW₀d, hl0, hr0, hEq0⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp h
  have hl : W₀ ≤ f.domain := hl0
  have hr : W₀ ≤ g.domain := hr0
  have hEq : A.homOfLE hl ≫ f.hom = A.homOfLE hr ≫ g.hom := hEq0
  have hd : Dense (W.ι ⁻¹' ((W ⊓ W₀ : A.Opens) : Set A)) := by
    have : W.ι ⁻¹' ((W ⊓ W₀ : A.Opens) : Set A) = W.ι ⁻¹' (W₀ : Set A) := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
    rw [this]
    exact Dense.preimage hW₀d W.ι.isOpenEmbedding.isOpenMap
  haveI := isDominant_homOfLE_of_dense (inf_le_left : W ⊓ W₀ ≤ W) hd
  refine ext_of_isDominant (A.homOfLE (inf_le_left : W ⊓ W₀ ≤ W)) ?_
  have c1 : ∀ {M N R : A.Opens} (a : M ≤ N) (b : N ≤ R),
      A.homOfLE a ≫ A.homOfLE b = A.homOfLE (a.trans b) := fun {M N R} a b => by
    rw [← cancel_mono R.ι]; simp
  rw [← Category.assoc, ← Category.assoc, c1 (inf_le_left : W ⊓ W₀ ≤ W) hf,
    c1 (inf_le_left : W ⊓ W₀ ≤ W) hg]
  have e1 : (inf_le_left : W ⊓ W₀ ≤ W).trans hf = (inf_le_right : W ⊓ W₀ ≤ W₀).trans hl :=
    Subsingleton.elim _ _
  have e2 : (inf_le_left : W ⊓ W₀ ≤ W).trans hg = (inf_le_right : W ⊓ W₀ ≤ W₀).trans hr :=
    Subsingleton.elim _ _
  rw [e1, e2, ← c1 (inf_le_right : W ⊓ W₀ ≤ W₀) hl, ← c1 (inf_le_right : W ⊓ W₀ ≤ W₀) hr,
    Category.assoc, Category.assoc, hEq]

/-- A partial map into an irreducible scheme whose underlying morphism is an open immersion is
birational. -/
private theorem isBirational_of_isOpenImmersion_hom {A B : Scheme.{u}} [IrreducibleSpace A]
    [IrreducibleSpace B] (f : A.PartialMap B) [IsOpenImmersion f.hom] :
    MMP.Mori.RationalMap.IsBirational f.toRationalMap := by
  haveI : Nonempty A := (IrreducibleSpace.isIrreducible_univ A).nonempty.to_subtype.map Subtype.val
  have hne : Nonempty f.domain := f.dense_domain.nonempty.to_subtype
  have hd : Dense (f.hom.opensRange : Set B) :=
    f.hom.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  refine ⟨⟨f.domain, f.dense_domain, f.hom.opensRange, hd, f.hom.isoOpensRange⟩, ?_⟩
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨f.domain, f.dense_domain, le_rfl, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.isoOpensRange_hom_ι]
  rfl

/-- The restriction of an open immersion to opens is an open immersion. -/
private theorem isOpenImmersion_resLE' {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) : IsOpenImmersion (f.resLE U V e) := by
  haveI : IsOpenImmersion (f.resLE U V e ≫ U.ι) := by
    rw [Scheme.Hom.resLE_comp_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ U.ι

/-- The restriction `h` of a partial map `g` which agrees with a partial isomorphism `e` is
birational. -/
private theorem isBirational_restrict {Xbar Ybar : Scheme.{u}} [IsIntegral Xbar] [IsIntegral Ybar]
    [Ybar.IsSeparated] (g : Xbar.PartialMap Ybar) (e : Xbar.PartialIso Ybar)
    (he : e.toRationalMap = g.toRationalMap)
    (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    (h : X.toScheme.PartialMap V.toScheme) (hdom : h.domain = X.ι ⁻¹ᵁ g.domain)
    (hcomm : X.ι.resLE g.domain h.domain hdom.le ≫ g.hom = h.hom ≫ V.ι) :
    MMP.Mori.RationalMap.IsBirational h.toRationalMap := by
  haveI : Nonempty h.domain := h.dense_domain.nonempty.to_subtype
  haveI : Nonempty V := ⟨(h.hom (Classical.arbitrary _))⟩
  haveI : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  haveI : IsIntegral X.toScheme := isIntegral_of_isOpenImmersion X.ι
  obtain ⟨M, hM⟩ : ∃ M : Xbar.Opens, M = e.source ⊓ g.domain := ⟨_, rfl⟩
  have hMg : M ≤ g.domain := hM ▸ inf_le_right
  have hMe : M ≤ e.source := hM ▸ inf_le_left
  have hMd : Dense (M : Set Xbar) := by
    rw [hM]
    exact e.dense_source.inter_of_isOpen_left g.dense_domain e.source.isOpen
  obtain ⟨N, hN⟩ : ∃ N : X.toScheme.Opens, N = X.ι ⁻¹ᵁ M := ⟨_, rfl⟩
  have hNM : N ≤ X.ι ⁻¹ᵁ M := hN.le
  have hd0 : Dense (X.ι ⁻¹' (M : Set Xbar)) :=
    Dense.preimage hMd X.ι.isOpenEmbedding.isOpenMap
  have hNd : Dense (N : Set X) := by rw [hN]; exact hd0
  have hNle : N ≤ h.domain := by
    rw [hdom]; exact fun x hx => hMg (hNM hx)
  let h₀ := h.restrict N hNd hNle
  have hh₀ : h₀.toRationalMap = h.toRationalMap :=
    Scheme.PartialMap.restrict_toRationalMap h N hNd hNle
  rw [← hh₀]
  have hag := homOfLE_comp_eq_of_toRationalMap_eq (f := g) (g := e.toPartialMap) he.symm hMg hMe
  have hr : X.ι.resLE M N hNM ≫ Xbar.homOfLE hMg =
      X.toScheme.homOfLE hNle ≫ X.ι.resLE g.domain h.domain hdom.le := by
    rw [← cancel_mono g.domain.ι]
    simp
  haveI hres : IsOpenImmersion (X.ι.resLE M N hNM) := isOpenImmersion_resLE' X.ι M N hNM
  have hh : h₀.hom ≫ V.ι = X.ι.resLE M N hNM ≫ Xbar.homOfLE hMe ≫ e.iso.hom ≫ e.target.ι := by
    change X.toScheme.homOfLE hNle ≫ h.hom ≫ V.ι = _
    rw [← hcomm, ← Category.assoc, ← hr, Category.assoc, hag]
    rfl
  haveI h1 : IsOpenImmersion (Xbar.homOfLE hMe) := inferInstance
  haveI h2 : IsOpenImmersion e.iso.hom := inferInstance
  haveI h3 : IsOpenImmersion e.target.ι := inferInstance
  haveI : IsOpenImmersion (h₀.hom ≫ V.ι) := by
    rw [hh]
    exact IsOpenImmersion.comp (X.ι.resLE M N hNM)
      (Xbar.homOfLE hMe ≫ e.iso.hom ≫ e.target.ι)
  haveI : IsOpenImmersion h₀.hom := IsOpenImmersion.of_comp h₀.hom V.ι
  exact isBirational_of_isOpenImmersion_hom h₀

/-- Every prime divisor `Q'` of `V ⊆ Ȳ` is the push-forward of a prime divisor of the restricted
source `X`. -/
private theorem exists_transformPrimeDivisor_restrict {Xbar Ybar Ubar : Scheme.{u}}
    [IsIntegral Xbar] [Xbar.IsSeparated] [IsIntegral Ybar] [IsLocallyNoetherian Ybar]
    [IsNormal Ybar] [Ybar.IsSeparated] [Ubar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} {φbar : Xbar.RationalMap Ybar}
    (hφ : MMP.BCHM.RationalMap.IsBirationalContractionOver πbar ψbar φbar)
    (U : Ubar.Opens) (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    (hXU : ∀ x, x ∈ X ↔ πbar x ∈ U) (hVU : ∀ y, y ∈ V ↔ ψbar y ∈ U)
    (h : X.toScheme.PartialMap V.toScheme)
    (hdom : h.domain = X.ι ⁻¹ᵁ φbar.toPartialMap.domain)
    (hcomm : X.ι.resLE φbar.toPartialMap.domain h.domain hdom.le ≫
      φbar.toPartialMap.hom = h.hom ≫ V.ι) (Q' : MMP.Mori.PrimeDivisor V.toScheme) :
    ∃ P' : MMP.Mori.PrimeDivisor X.toScheme,
      MMP.Mori.RationalMap.transformPrimeDivisor h.toRationalMap P' = some Q' := by
  classical
  set g := φbar.toPartialMap with hgdef
  have hg : g.toRationalMap = φbar := Scheme.RationalMap.toRationalMap_toPartialMap φbar
  have hE : g.hom ≫ ψbar = g.domain.ι ≫ πbar :=
    partialMap_comp_eq g (hg ▸ hφ.isOver)
  haveI : IsSeparated (Ybar ↘ ⊤_ Scheme) := inferInstance
  haveI : IsSeparated (V.toScheme ↘ ⊤_ Scheme) := by
    rw [show (V.toScheme ↘ ⊤_ Scheme) = V.ι ≫ (Ybar ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  set Q := OpenWeilRestriction.primeDivisorMap V.ι Q' with hQdef
  obtain ⟨θ, hθ⟩ := exists_functionField_hom hφ.isBirational
  obtain ⟨P, hP, -, hPu⟩ := hφ.exists_transformPrimeDivisor_eq_some θ hθ Q
  have hPd : P.genericPoint ∈ g.domain :=
    (MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hP).1
  have hQg : Q.genericPoint = g.hom ⟨P.genericPoint, hPd⟩ :=
    MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP g hg hPd
  have hQ'g : Q.genericPoint = V.ι Q'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hηX : P.genericPoint ∈ X := by
    have h1 : ψbar (g.hom ⟨P.genericPoint, hPd⟩) = πbar P.genericPoint :=
      congrArg (fun f => f (⟨P.genericPoint, hPd⟩ : g.domain.toScheme)) hE
    refine (hXU _).2 ?_
    rw [← h1, ← hQg, hQ'g]
    exact (hVU _).1 (Q'.genericPoint).2
  obtain ⟨P', hP'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff X.ι P).2
    (by rwa [Scheme.Opens.range_ι])
  have hP'g : P.genericPoint = X.ι P'.genericPoint := by
    rw [← hP']; exact OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hP'dom : P'.genericPoint ∈ h.domain := by
    rw [hdom]
    show X.ι P'.genericPoint ∈ g.domain
    rw [← hP'g]; exact hPd
  have hres_pt : ∀ (y : h.domain.toScheme) (z : g.domain.toScheme),
      X.ι (h.domain.ι y) = g.domain.ι z → X.ι.resLE g.domain h.domain hdom.le y = z :=
    fun y z hyz => g.domain.ι.isOpenEmbedding.injective (by
      have this : g.domain.ι (X.ι.resLE g.domain h.domain hdom.le y) = X.ι (h.domain.ι y) :=
        congrArg (fun f => f y) (Scheme.Hom.resLE_comp_ι X.ι hdom.le)
      exact this.trans hyz)
  have hP'E : Q'.genericPoint = h.hom ⟨P'.genericPoint, hP'dom⟩ := by
    apply V.ι.isOpenEmbedding.injective
    have hx := hres_pt ⟨P'.genericPoint, hP'dom⟩ ⟨P.genericPoint, hPd⟩ hP'g.symm
    have h1 : g.hom (X.ι.resLE g.domain h.domain hdom.le ⟨P'.genericPoint, hP'dom⟩) =
        V.ι (h.hom ⟨P'.genericPoint, hP'dom⟩) :=
      congrArg (fun f => f (⟨P'.genericPoint, hP'dom⟩ : h.domain.toScheme)) hcomm
    rw [hx, ← hQg, hQ'g] at h1
    exact h1
  exact ⟨P', MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq h rfl hP'dom hP'E⟩

/-- The restriction of a map over the base is a map over the restricted base. -/
private theorem isOver_restrict {Xbar Ybar Ubar : Scheme.{u}}
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} (g : Xbar.PartialMap Ybar)
    (hE : g.hom ≫ ψbar = g.domain.ι ≫ πbar) (U : Ubar.Opens)
    (h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme)
    (hdom : h.domain = (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain)
    (hcomm : (πbar ⁻¹ᵁ U).ι.resLE g.domain h.domain hdom.le ≫ g.hom =
      h.hom ≫ (ψbar ⁻¹ᵁ U).ι) :
    MMP.Flips.RationalMap.IsOver (πbar ∣_ U) (ψbar ∣_ U) h.toRationalMap := by
  have key : h.hom ≫ (ψbar ⁻¹ᵁ U).ι ≫ ψbar = h.domain.ι ≫ (πbar ⁻¹ᵁ U).ι ≫ πbar := by
    rw [← Category.assoc, ← hcomm, Category.assoc, hE, ← Category.assoc, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc]
  unfold MMP.Flips.RationalMap.IsOver
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨h.domain, h.dense_domain, le_rfl, le_top, ?_⟩
  have key3 : (πbar ⁻¹ᵁ U).toScheme.homOfLE (le_rfl : h.domain ≤ h.domain) ≫ h.hom ≫
      (ψbar ∣_ U) = (πbar ⁻¹ᵁ U).toScheme.homOfLE (le_top : h.domain ≤ ⊤) ≫
        (πbar ⁻¹ᵁ U).toScheme.topIso.hom ≫ (πbar ∣_ U) := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.topIso_hom]
    rw [key]
    simp only [Scheme.homOfLE_ι_assoc]
  exact key3

/-- The restriction of a morphism in codimension one is a morphism in codimension one. -/
private theorem isMorphismInCodimOne_restrict {Xbar Ybar Ubar : Scheme.{u}}
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} {φbar : Xbar.RationalMap Ybar}
    [IsReduced Xbar] [Ybar.IsSeparated]
    (hc : MMP.Flips.RationalMap.IsMorphismInCodimOne φbar)
    (g : Xbar.PartialMap Ybar) (hgd : g.domain = MMP.Mori.RationalMap.dom φbar)
    (U : Ubar.Opens)
    (h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme)
    (hdom : h.domain = (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) :
    MMP.Flips.RationalMap.IsMorphismInCodimOne h.toRationalMap := by
  unfold MMP.Flips.RationalMap.IsMorphismInCodimOne at hc ⊢
  rw [MMP.Flips.le_closedsCodimension_iff_le_coheight] at hc ⊢
  intro x hx
  have hx' : (πbar ⁻¹ᵁ U).ι x ∉ MMP.Mori.RationalMap.dom φbar := by
    intro hm
    refine hx (MMP.Mori.RationalMap.le_dom h ?_)
    rw [hdom]
    change (πbar ⁻¹ᵁ U).ι x ∈ g.domain
    rw [hgd]
    exact hm
  have := hc ((πbar ⁻¹ᵁ U).ι x) hx'
  rwa [Helpers_lem_bqp_exceptional_contracted.coheight_openι] at this

/-- At the generic point, the restriction of a rational map is the rational map. -/
private theorem fromFunctionField_restrict {Xbar Ybar : Scheme.{u}} [IsIntegral Xbar]
    [IsIntegral Ybar] [Ybar.IsSeparated] (g : Xbar.PartialMap Ybar)
    (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    (h : X.toScheme.PartialMap V.toScheme) (hdom : h.domain = X.ι ⁻¹ᵁ g.domain)
    (hcomm : X.ι.resLE g.domain h.domain hdom.le ≫ g.hom = h.hom ≫ V.ι) :
    haveI : IsDominant X.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty X
    haveI : IsIntegral X.toScheme := isIntegral_of_isOpenImmersion X.ι
    h.toRationalMap.fromFunctionField ≫ V.ι =
      Spec.map (CommRingCat.ofHom (functionFieldMap X.ι)) ≫ g.toRationalMap.fromFunctionField := by
  haveI : IsDominant X.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty X
  haveI : IsIntegral X.toScheme := isIntegral_of_isOpenImmersion X.ι
  have hηb : genericPoint Xbar ∈ g.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense g.dense_domain
  have hη : genericPoint X.toScheme ∈ h.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense h.dense_domain
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap,
    Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' h hη,
    Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' g hηb,
    Category.assoc, ← hcomm]
  have key : h.domain.fromSpecStalkOfMem (genericPoint X.toScheme) hη ≫
      X.ι.resLE g.domain h.domain hdom.le =
      Spec.map (CommRingCat.ofHom (functionFieldMap X.ι)) ≫
        g.domain.fromSpecStalkOfMem (genericPoint Xbar) hηb := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      functionFieldMap_fromSpecStalk]
  rw [← Category.assoc, key, Category.assoc]

/-- The restriction of a common resolution compares generic points as the common resolution
does. -/
private theorem fromFunctionField_restrict_comp {Xbar Wbar Ybar : Scheme.{u}} [IsIntegral Xbar]
    [IsIntegral Wbar] [IsIntegral Ybar] [Ybar.IsSeparated] (g : Xbar.PartialMap Ybar)
    (p : Wbar ⟶ Xbar) [IsDominant p] (q : Wbar ⟶ Ybar)
    (BI : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫
      g.toRationalMap.fromFunctionField = Wbar.fromSpecStalk (genericPoint Wbar) ≫ q)
    (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens) [Nonempty (p ⁻¹ᵁ X)]
    (h : X.toScheme.PartialMap V.toScheme) (hdom : h.domain = X.ι ⁻¹ᵁ g.domain)
    (hcomm : X.ι.resLE g.domain h.domain hdom.le ≫ g.hom = h.hom ≫ V.ι)
    (q' : (p ⁻¹ᵁ X).toScheme ⟶ V.toScheme) (hq' : q' ≫ V.ι = (p ⁻¹ᵁ X).ι ≫ q) :
    haveI : IsIntegral X.toScheme := isIntegral_of_isOpenImmersion X.ι
    haveI : IsIntegral (p ⁻¹ᵁ X).toScheme := isIntegral_of_isOpenImmersion (p ⁻¹ᵁ X).ι
    haveI : IsDominant (p ∣_ X) := IsDominant.morphismRestrict p X
    Spec.map (CommRingCat.ofHom (functionFieldMap (p ∣_ X))) ≫ h.toRationalMap.fromFunctionField =
      (p ⁻¹ᵁ X).toScheme.fromSpecStalk (genericPoint _) ≫ q' := by
  haveI : IsDominant X.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty X
  haveI : IsDominant (p ⁻¹ᵁ X).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (p ⁻¹ᵁ X)
  haveI : IsIntegral X.toScheme := isIntegral_of_isOpenImmersion X.ι
  haveI : IsIntegral (p ⁻¹ᵁ X).toScheme := isIntegral_of_isOpenImmersion (p ⁻¹ᵁ X).ι
  haveI : IsDominant (p ∣_ X) := IsDominant.morphismRestrict p X
  have C1 := fromFunctionField_restrict g X V h hdom hcomm
  have C3 : Spec.map (CommRingCat.ofHom (functionFieldMap (p ∣_ X))) ≫
      Spec.map (CommRingCat.ofHom (functionFieldMap X.ι)) =
      Spec.map (CommRingCat.ofHom (functionFieldMap (p ⁻¹ᵁ X).ι)) ≫
        Spec.map (CommRingCat.ofHom (functionFieldMap p)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    change functionFieldMap (p ∣_ X) (functionFieldMap X.ι a) =
      functionFieldMap (p ⁻¹ᵁ X).ι (functionFieldMap p a)
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
      MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply]
    exact congrFun (congrArg DFunLike.coe
      (MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι p X))) a
  rw [← cancel_mono V.ι, Category.assoc, C1, Category.assoc, hq', ← Category.assoc, C3,
    Category.assoc, BI, ← Category.assoc, ← Category.assoc,
    functionFieldMap_fromSpecStalk (p ⁻¹ᵁ X).ι]

/-- Two partial maps with the same rational map into a separated scheme agree at points of both
domains. -/
private theorem hom_apply_eq_of_toRationalMap_eq {A B : Scheme.{u}} [IrreducibleSpace A]
    [IsReduced A] [B.IsSeparated] {f g : A.PartialMap B}
    (h : f.toRationalMap = g.toRationalMap) {x : A} (hf : x ∈ f.domain) (hg : x ∈ g.domain) :
    f.hom ⟨x, hf⟩ = g.hom ⟨x, hg⟩ := by
  have key := homOfLE_comp_eq_of_toRationalMap_eq h (inf_le_left : f.domain ⊓ g.domain ≤ f.domain)
    inf_le_right
  have hxm : x ∈ (f.domain ⊓ g.domain : A.Opens) := ⟨hf, hg⟩
  have this := congrArg (fun φ => φ (⟨x, hxm⟩ : (f.domain ⊓ g.domain : A.Opens))) key
  change f.hom (A.homOfLE (inf_le_left : f.domain ⊓ g.domain ≤ f.domain) ⟨x, hxm⟩) =
    g.hom (A.homOfLE (inf_le_right : f.domain ⊓ g.domain ≤ g.domain) ⟨x, hxm⟩) at this
  have e1 : A.homOfLE (inf_le_left : f.domain ⊓ g.domain ≤ f.domain) ⟨x, hxm⟩ = ⟨x, hf⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  have e2 : A.homOfLE (inf_le_right : f.domain ⊓ g.domain ≤ g.domain) ⟨x, hxm⟩ = ⟨x, hg⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  rw [e1, e2] at this
  exact this

/-- If a representative `g'` of `φ` is defined at the generic point of a prime divisor `P`, the
transform of `P` under `φ` is the closure of the image of that generic point. -/
private theorem coe_transform_eq_closure_singleton {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IsReduced X] [Y.IsSeparated] {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : MMP.Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    (MMP.Mori.RationalMap.transform φ P.idealSheaf.support : Set Y) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hη : P.genericPoint ∈ (P.idealSheaf.support : Set X) := by
    change P.genericPoint ∈ P.support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  refine le_antisymm ?_ ?_
  · have : MMP.Mori.RationalMap.transform φ P.idealSheaf.support ≤
        ⟨closure {g'.hom ⟨P.genericPoint, hP⟩}, isClosed_closure⟩ := by
      refine MMP.Mori.RationalMap.transform_le_iff.mpr fun g hg => ?_
      rintro _ ⟨q, hq, rfl⟩
      have hq' : P.genericPoint ⤳ g.domain.ι q := by
        have : g.domain.ι q ∈ P.support := hq
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
        exact specializes_iff_mem_closure.mpr this
      have hηg : P.genericPoint ∈ g.domain := hq'.mem_open g.domain.isOpen q.2
      have h1 := (g.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
        (x := ⟨P.genericPoint, hηg⟩)).mp (by rw [Scheme.Opens.ι_apply]; exact hq')
      have h2 := h1.map g.hom.continuous
      have h3 : g.hom ⟨P.genericPoint, hηg⟩ = g'.hom ⟨P.genericPoint, hP⟩ :=
        hom_apply_eq_of_toRationalMap_eq (hg.trans hg'.symm) hηg hP
      rw [h3] at h2
      exact specializes_iff_mem_closure.mp h2
    exact this
  · refine closure_minimal ?_ (MMP.Mori.RationalMap.transform φ P.idealSheaf.support).isClosed
    rw [Set.singleton_subset_iff]
    exact MMP.Mori.RationalMap.image_subset_transform g' hg' _ ⟨⟨P.genericPoint, hP⟩, hη, rfl⟩

/-- A prime divisor is `φ`-exceptional iff the image of its generic point has coheight at least
two. -/
private theorem isExceptional_iff_coheight {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IsReduced X] [Y.IsSeparated] {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : MMP.Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    MMP.Mori.RationalMap.IsExceptional φ P ↔ 2 ≤ Order.coheight (g'.hom ⟨P.genericPoint, hP⟩) := by
  have hdef : MMP.Mori.RationalMap.DefinedAt φ P.genericPoint :=
    Scheme.RationalMap.mem_domain.mpr ⟨g', hP, hg'⟩
  rw [MMP.Mori.RationalMap.isExceptional_iff]
  have hc := coe_transform_eq_closure_singleton g' hg' P hP
  constructor
  · intro H
    exact (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp (H hdef)) _
      (by rw [hc]; exact subset_closure rfl)
  · intro H _
    refine MMP.Flips.le_closedsCodimension_iff_le_coheight.mpr fun x hx => ?_
    rw [hc] at hx
    exact H.trans (Order.coheight_anti (specializes_iff_mem_closure.mpr hx))

/-- An open subscheme of a separated scheme is separated. -/
private theorem scheme_isSeparated_opens {Y : Scheme.{u}} [Y.IsSeparated] (V : Y.Opens) :
    V.toScheme.IsSeparated := by
  refine ⟨?_⟩
  have e : Limits.terminal.from V.toScheme = V.ι ≫ Limits.terminal.from Y :=
    Limits.terminal.hom_ext _ _
  rw [e]
  infer_instance

/-- Exceptionality over `Y` of a prime divisor of an open subscheme of the source of a birational
morphism, compared to the ambient prime divisor. -/
private theorem isExceptionalPrimeDivisor_restrict_iff {k : Type u} [Field k]
    {Wbar Ybar : Scheme.{u}} {sYbar : Ybar ⟶ Spec (.of k)} (hY : IsNormalVariety k sYbar)
    (V : Ybar.Opens) (hVn : IsNormalVariety k (V.ι ≫ sYbar)) {q : Wbar ⟶ Ybar} [IsProper q]
    (hWq : IsNormalVariety k (q ≫ sYbar)) (hqb : IsBirationalMorphism q) (A : Wbar.Opens)
    (q' : A.toScheme ⟶ V.toScheme) [IsProper q'] (hq' : q' ≫ V.ι = A.ι ≫ q)
    (hW'q' : IsNormalVariety k (q' ≫ V.ι ≫ sYbar)) (hq'b : IsBirationalMorphism q')
    (G : MMP.Mori.PrimeDivisor A.toScheme) :
    IsExceptionalPrimeDivisor sYbar q (OpenWeilRestriction.primeDivisorMap A.ι G) ↔
      IsExceptionalPrimeDivisor (V.ι ≫ sYbar) q' G := by
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hY hWq
    hqb, Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hVn
    hW'q' hq'b]
  have hpt : q (OpenWeilRestriction.primeDivisorMap A.ι G).genericPoint =
      V.ι (q' G.genericPoint) := by
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
    exact (congrArg (fun f => f G.genericPoint) hq').symm
  rw [hpt, Helpers_lem_bqp_exceptional_contracted.coheight_openι]

/-- Exceptionality of a prime divisor for the restricted rational map. -/
private theorem isExceptional_restrict_iff {Xbar Ybar : Scheme.{u}} [IsIntegral Xbar]
    [Ybar.IsSeparated] (g : Xbar.PartialMap Ybar) (X : Xbar.Opens) [Nonempty X]
    (V : Ybar.Opens) (h : X.toScheme.PartialMap V.toScheme) (hdom : h.domain = X.ι ⁻¹ᵁ g.domain)
    (hcomm : X.ι.resLE g.domain h.domain hdom.le ≫ g.hom = h.hom ≫ V.ι)
    (P : MMP.Mori.PrimeDivisor X.toScheme) (hP : P.genericPoint ∈ h.domain) :
    MMP.Mori.RationalMap.IsExceptional h.toRationalMap P ↔
      MMP.Mori.RationalMap.IsExceptional g.toRationalMap
        (OpenWeilRestriction.primeDivisorMap X.ι P) := by
  haveI : IsIntegral X.toScheme := isIntegral_of_isOpenImmersion X.ι
  haveI : V.toScheme.IsSeparated := scheme_isSeparated_opens V
  have hPb : (OpenWeilRestriction.primeDivisorMap X.ι P).genericPoint ∈ g.domain := by
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
    have := hP
    rw [hdom] at this
    exact this
  rw [isExceptional_iff_coheight h rfl P hP, isExceptional_iff_coheight g rfl _ hPb]
  have key : g.hom ⟨(OpenWeilRestriction.primeDivisorMap X.ι P).genericPoint, hPb⟩ =
      V.ι (h.hom ⟨P.genericPoint, hP⟩) := by
    have h1 := congrArg (fun f => f (⟨P.genericPoint, hP⟩ : h.domain.toScheme)) hcomm
    have h2 : X.ι.resLE g.domain h.domain hdom.le ⟨P.genericPoint, hP⟩ =
        ⟨(OpenWeilRestriction.primeDivisorMap X.ι P).genericPoint, hPb⟩ := by
      apply g.domain.ι.isOpenEmbedding.injective
      have this : g.domain.ι (X.ι.resLE g.domain h.domain hdom.le ⟨P.genericPoint, hP⟩) =
          X.ι (h.domain.ι ⟨P.genericPoint, hP⟩) :=
        congrArg (fun f => f (⟨P.genericPoint, hP⟩ : h.domain.toScheme))
          (Scheme.Hom.resLE_comp_ι X.ι hdom.le)
      exact this.trans (OpenWeilRestriction.genericPoint_primeDivisorMap X.ι P).symm
    rw [← h2]
    exact h1
  rw [key, Helpers_lem_bqp_exceptional_contracted.coheight_openι]

/-- Pull-backs of `ℝ`-Cartier divisors restrict to open subschemes. -/
private theorem isRCartierPullback_restrict' {A B : Scheme.{u}} [IsIntegral A]
    [IsLocallyNoetherian A] [IsNormal A] [CompactSpace A] [IsIntegral B] [IsLocallyNoetherian B]
    [IsNormal B] [CompactSpace B] {f : A ⟶ B} [IsDominant f] {Θ : RDivisor B} {G : RDivisor A}
    (hf : IsRCartierPullback f Θ G) (a : A.Opens) [Nonempty a] [CompactSpace a] (b : B.Opens)
    [Nonempty b] [CompactSpace b] (f' : a.toScheme ⟶ b.toScheme) [IsDominant f']
    (hff : f' ≫ b.ι = a.ι ≫ f) :
    IsRCartierPullback f' (Θ.restrictOpen b) (G.restrictOpen a) := by
  haveI : IsDominant a.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty a
  haveI : IsDominant b.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty b
  haveI : IsIntegral a.toScheme := isIntegral_of_isOpenImmersion a.ι
  haveI : IsIntegral b.toScheme := isIntegral_of_isOpenImmersion b.ι
  obtain ⟨hΘ, hG⟩ := Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hf
  have hB := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen b hΘ
  have hA := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen a hG
  refine (IsRCartierPullback.comp_iff hB).mp ?_
  rw [hff]
  exact (IsRCartierPullback.comp_iff hf).mpr hA

/-- **Common resolutions restrict to the preimage of an open subset of the base.** -/
private theorem isCommonResolution_restrict {k : Type u} [Field k]
    {Xbar Wbar Ybar : Scheme.{u}} {sXbar : Xbar ⟶ Spec (.of k)} {sYbar : Ybar ⟶ Spec (.of k)}
    [IsIntegral Xbar] [IsIntegral Wbar] [IsIntegral Ybar] [Ybar.IsSeparated]
    {φbar : Xbar.RationalMap Ybar} {p : Wbar ⟶ Xbar} {q : Wbar ⟶ Ybar}
    (hres : IsCommonResolution sXbar sYbar φbar p q) (g : Xbar.PartialMap Ybar)
    (hg : g.toRationalMap = φbar) (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    [Nonempty (p ⁻¹ᵁ X)] [Nonempty (q ⁻¹ᵁ V)] (hXV : ∀ w : Wbar, p w ∈ X ↔ q w ∈ V)
    (h : X.toScheme.PartialMap V.toScheme) (hdom : h.domain = X.ι ⁻¹ᵁ g.domain)
    (hcomm : X.ι.resLE g.domain h.domain hdom.le ≫ g.hom = h.hom ≫ V.ι) :
    ∃ q' : (p ⁻¹ᵁ X).toScheme ⟶ V.toScheme, q' ≫ V.ι = (p ⁻¹ᵁ X).ι ≫ q ∧
      IsCommonResolution (X.ι ≫ sXbar) (V.ι ≫ sYbar) h.toRationalMap (p ∣_ X) q' := by
  have hOeq : p ⁻¹ᵁ X = q ⁻¹ᵁ V := TopologicalSpace.Opens.ext (Set.ext hXV)
  let e : (p ⁻¹ᵁ X).toScheme ≅ (q ⁻¹ᵁ V).toScheme := Scheme.isoOfEq Wbar hOeq
  have hq' : (e.hom ≫ (q ∣_ V)) ≫ V.ι = (p ⁻¹ᵁ X).ι ≫ q := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
    exact congrArg (· ≫ q) (Scheme.isoOfEq_hom_ι Wbar hOeq)
  refine ⟨e.hom ≫ (q ∣_ V), hq', ?_⟩
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : Nonempty V := ⟨⟨_, ((hXV (Classical.arbitrary (p ⁻¹ᵁ X)).1).1 (Classical.arbitrary
    (p ⁻¹ᵁ X)).2)⟩⟩
  haveI : IsIntegral X.toScheme := isIntegral_of_isOpenImmersion X.ι
  haveI : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  haveI : IsIntegral (p ⁻¹ᵁ X).toScheme := isIntegral_of_isOpenImmersion (p ⁻¹ᵁ X).ι
  have hp'b : IsBirationalMorphism (p ∣_ X) :=
    isBirationalMorphism_morphismRestrict hres.isBirationalMorphism_fst X
  have hq'b : IsBirationalMorphism (e.hom ≫ (q ∣_ V)) :=
    MMP.Fourfold.Crepant.isBirationalMorphism_comp (isBirationalMorphism_of_isIso e.hom)
      (isBirationalMorphism_morphismRestrict hres.isBirationalMorphism_snd V)
  refine ⟨?_, IsProjective.of_isPullback (isPullback_morphismRestrict p X)
    hres.isGrothendieckProjective_fst, hp'b,
    IsProjective.comp_iso e (IsProjective.of_isPullback (isPullback_morphismRestrict q V)
      hres.isGrothendieckProjective_snd), hq'b, ?_, ?_⟩
  · have := hres.isNormalVariety.restrictOpen (p ⁻¹ᵁ X)
    rwa [← Category.assoc, morphismRestrict_ι, Category.assoc]
  · have e1 : (e.hom ≫ (q ∣_ V)) ≫ V.ι ≫ sYbar = ((p ⁻¹ᵁ X).ι ≫ q) ≫ sYbar := by
      rw [← hq']; simp only [Category.assoc]
    rw [e1, Category.assoc, hres.comp_eq_comp, ← Category.assoc, ← morphismRestrict_ι p X,
      Category.assoc]
  · obtain ⟨hb, hinv, hcomp⟩ := hres.exists_isInverse_compHom
    have BI := Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      φbar p q hb hinv hcomp
    rw [← hg] at BI
    have GF := fromFunctionField_restrict_comp g p q BI X V h hdom hcomm (e.hom ≫ (q ∣_ V)) hq'
    exact hp'b.exists_isInverse_compHom_of_fromFunctionField hp'b.functionFieldMap_bijective
      (functionFieldMap_fromSpecStalk (p ∣_ X)) GF

/-- **Birational contractions restrict to the preimage of an open subset of the base.** -/
private theorem isBirationalContractionOver_restrict {Xbar Ybar Ubar : Scheme.{u}}
    [IsIntegral Xbar] [Xbar.IsSeparated] [IsIntegral Ybar] [IsLocallyNoetherian Ybar]
    [IsNormal Ybar] [Ybar.IsSeparated] [Ubar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} {φbar : Xbar.RationalMap Ybar}
    (hφ : MMP.BCHM.RationalMap.IsBirationalContractionOver πbar ψbar φbar)
    (U : Ubar.Opens) [Nonempty (πbar ⁻¹ᵁ U)]
    (h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme)
    (hdom : h.domain = (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ φbar.toPartialMap.domain)
    (hcomm : (πbar ⁻¹ᵁ U).ι.resLE φbar.toPartialMap.domain h.domain hdom.le ≫
      φbar.toPartialMap.hom = h.hom ≫ (ψbar ⁻¹ᵁ U).ι) :
    MMP.BCHM.RationalMap.IsBirationalContractionOver (πbar ∣_ U) (ψbar ∣_ U)
      h.toRationalMap := by
  classical
  set g := φbar.toPartialMap with hgdef
  have hg : g.toRationalMap = φbar := Scheme.RationalMap.toRationalMap_toPartialMap φbar
  have hE : g.hom ≫ ψbar = g.domain.ι ≫ πbar :=
    partialMap_comp_eq g (hg ▸ hφ.isOver)
  refine ⟨IsProjective.of_isPullback (isPullback_morphismRestrict πbar U)
    hφ.isGrothendieckProjective, IsProjective.of_isPullback (isPullback_morphismRestrict ψbar U)
    hφ.isGrothendieckProjective_target, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hφ.isBirational
    exact isBirational_restrict g e (he.trans hg.symm) (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U) h hdom hcomm
  · exact isOver_restrict g hE U h hdom hcomm
  · exact isMorphismInCodimOne_restrict hφ.isMorphismInCodimOne g (TopologicalSpace.Opens.ext rfl) U h hdom
  · intro F hF
    obtain ⟨P', hP'⟩ := exists_transformPrimeDivisor_restrict hφ U (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) h hdom hcomm F
    exact hF P' hP'

/-- **Negativity restricts to the preimage of an open subset of the base.** -/
private theorem isNegative_restrict {k : Type u} [Field k] {Xbar Ybar Ubar : Scheme.{u}}
    {sXbar : Xbar ⟶ Spec (.of k)} {sYbar : Ybar ⟶ Spec (.of k)} [Ubar.IsSeparated]
    [IsIntegral Xbar] [IsLocallyNoetherian Xbar] [IsNormal Xbar] [CompactSpace Xbar]
    [Xbar.IsSeparated] [IsIntegral Ybar] [IsLocallyNoetherian Ybar] [IsNormal Ybar]
    [CompactSpace Ybar] [Ybar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} {φbar : Xbar.RationalMap Ybar}
    {Dbar : RDivisor Xbar} (hneg : MMP.BCHM.RationalMap.IsNegative sXbar sYbar πbar ψbar φbar Dbar)
    (hYnv : IsNormalVariety k sYbar) (U : Ubar.Opens) [Nonempty (πbar ⁻¹ᵁ U)]
    [Nonempty (ψbar ⁻¹ᵁ U)] [CompactSpace (πbar ⁻¹ᵁ U)] [CompactSpace (ψbar ⁻¹ᵁ U)]
    (h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme)
    (hdom : h.domain = (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ φbar.toPartialMap.domain)
    (hcomm : (πbar ⁻¹ᵁ U).ι.resLE φbar.toPartialMap.domain h.domain hdom.le ≫
      φbar.toPartialMap.hom = h.hom ≫ (ψbar ⁻¹ᵁ U).ι) :
    MMP.BCHM.RationalMap.IsNegative ((πbar ⁻¹ᵁ U).ι ≫ sXbar) ((ψbar ⁻¹ᵁ U).ι ≫ sYbar)
      (πbar ∣_ U) (ψbar ∣_ U) h.toRationalMap (Dbar.restrictOpen (πbar ⁻¹ᵁ U)) := by
  classical
  set g := φbar.toPartialMap with hgdef
  have hg : g.toRationalMap = φbar := Scheme.RationalMap.toRationalMap_toPartialMap φbar
  have hbc := hneg.isBirationalContractionOver
  obtain ⟨W, p, q, hres, hWlN, hWN, pD, qD', hpD, hqD', h0, hexc, hlast⟩ :=
    hneg.exists_commonResolution
  haveI := hWlN
  haveI := hWN
  haveI hWint : IsIntegral W := hres.isNormalVariety.1.toIsIntegral
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace p
  have hpq : p ≫ πbar = q ≫ ψbar := hres.comp_eq_comp_of_isOver hbc.isOver
  have hXV : ∀ w : W, p w ∈ (πbar ⁻¹ᵁ U) ↔ q w ∈ (ψbar ⁻¹ᵁ U) := fun w => by
    change πbar (p w) ∈ U ↔ ψbar (q w) ∈ U
    have := congrArg (fun f => f w) hpq
    simp only [Scheme.Hom.comp_apply] at this
    rw [this]
  haveI : Nonempty (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (πbar ⁻¹ᵁ U))
    obtain ⟨w, hw⟩ := (inferInstance : IsDominant p).denseRange.exists_mem_open
      (πbar ⁻¹ᵁ U).isOpen ⟨x.1, x.2⟩
    exact ⟨⟨w, hw⟩⟩
  haveI : Nonempty (q ⁻¹ᵁ (ψbar ⁻¹ᵁ U)) := by
    obtain ⟨w, hw⟩ := (inferInstance : Nonempty (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)))
    exact ⟨⟨w, (hXV w).1 hw⟩⟩
  obtain ⟨q', hq', hres'⟩ := isCommonResolution_restrict hres g hg (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U) hXV
    h hdom hcomm
  haveI : IsDominant (p ∣_ (πbar ⁻¹ᵁ U)) := IsDominant.morphismRestrict p _
  have hq'b := hres'.isBirationalMorphism_snd
  haveI : IsDominant q' := hq'b.isDominant
  haveI : IsProper q' := hres'.isGrothendieckProjective_snd.isProper
  haveI : IsProper (p ∣_ (πbar ⁻¹ᵁ U)) := hres'.isGrothendieckProjective_fst.isProper
  haveI : CompactSpace (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)) :=
    QuasiCompact.compactSpace_of_compactSpace (p ∣_ (πbar ⁻¹ᵁ U))
  have hpX : (p ∣_ (πbar ⁻¹ᵁ U)) ≫ (πbar ⁻¹ᵁ U).ι = (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)).ι ≫ p :=
    morphismRestrict_ι p _
  have htr := transformDivisor_restrictOpen_of_restrict hbc U (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) h hdom hcomm Dbar
  have hpD' := isRCartierPullback_restrict' hpD (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)) (πbar ⁻¹ᵁ U)
    (p ∣_ (πbar ⁻¹ᵁ U)) hpX
  have hqD'' := isRCartierPullback_restrict' hqD' (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)) (ψbar ⁻¹ᵁ U) q' hq'
  rw [← htr] at hqD''
  have hVn := hYnv.restrictOpen (ψbar ⁻¹ᵁ U)
  have hWq : IsNormalVariety k (q ≫ sYbar) := by
    rw [hres.comp_eq_comp]; exact hres.isNormalVariety
  have hW'q' : IsNormalVariety k (q' ≫ (ψbar ⁻¹ᵁ U).ι ≫ sYbar) := by
    rw [hres'.comp_eq_comp]; exact hres'.isNormalVariety
  haveI : (πbar ⁻¹ᵁ U).toScheme.IsSeparated := scheme_isSeparated_opens _
  haveI : IsSeparated ((πbar ⁻¹ᵁ U).toScheme ↘ ⊤_ Scheme) := inferInstance
  haveI : IsSeparated (Xbar ↘ ⊤_ Scheme) := inferInstance
  haveI : IsReduced W := inferInstance
  refine ⟨isBirationalContractionOver_restrict hbc U h hdom hcomm,
    (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)).toScheme, p ∣_ (πbar ⁻¹ᵁ U), q', hres', inferInstance, inferInstance,
    pD.restrictOpen (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)), qD'.restrictOpen (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)), hpD', hqD'', ?_,
    ?_, ?_⟩
  · rw [← Helpers_lem_bqp_exceptional_contracted.restrictOpen_sub']
    exact DivisorWithCoeffs.restrictOpen_nonneg _ h0
  · intro G hG
    rw [← Helpers_lem_bqp_exceptional_contracted.restrictOpen_sub',
      DivisorWithCoeffs.coeff_restrictOpen] at hG
    exact (isExceptionalPrimeDivisor_restrict_iff hYnv (ψbar ⁻¹ᵁ U) hVn hWq
      hres.isBirationalMorphism_snd (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)) q' hq' hW'q' hq'b G).mp (hexc _ hG)
  · intro G P hGP hexcP
    have hηP : P.genericPoint = (p ∣_ (πbar ⁻¹ᵁ U)) G.genericPoint :=
      MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hGP
        (p ∣_ (πbar ⁻¹ᵁ U)).toPartialMap rfl trivial
    have hηPb : (OpenWeilRestriction.primeDivisorMap (πbar ⁻¹ᵁ U).ι P).genericPoint =
        p (OpenWeilRestriction.primeDivisorMap (p ⁻¹ᵁ (πbar ⁻¹ᵁ U)).ι G).genericPoint := by
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap,
        OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact (congrArg (πbar ⁻¹ᵁ U).ι hηP).trans (congrArg (fun f => f G.genericPoint) hpX)
    have hGPb := MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq
      (φ := p.toRationalMap) p.toPartialMap rfl (trivial : _ ∈ (⊤ : W.Opens)) hηPb
    have hPb : (OpenWeilRestriction.primeDivisorMap (πbar ⁻¹ᵁ U).ι P).genericPoint ∈ g.domain := by
      by_contra hnot
      have hc := hbc.isMorphismInCodimOne
      unfold MMP.Flips.RationalMap.IsMorphismInCodimOne at hc
      rw [MMP.Flips.le_closedsCodimension_iff_le_coheight] at hc
      have := hc _ hnot
      rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at this
      norm_num at this
    have hPh : P.genericPoint ∈ h.domain := by
      rw [hdom]
      change (πbar ⁻¹ᵁ U).ι P.genericPoint ∈ g.domain
      rw [← OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact hPb
    have hex := (isExceptional_restrict_iff g (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U) h hdom hcomm P hPh).mp
      hexcP
    have := hlast _ _ hGPb (hg ▸ hex)
    rw [← Helpers_lem_bqp_exceptional_contracted.restrictOpen_sub',
      DivisorWithCoeffs.coeff_restrictOpen]
    exact this

/-- **Log terminal models restrict to open subsets of the base.** Let `φ̄ : X̄ ⤏ Ȳ` be a log
terminal model of `K̄ + Δ̄` over `Ū` (with `π̄ : X̄ ⟶ Ū`, `ψ̄ : Ȳ ⟶ Ū`), and let `U ⊆ Ū` be an
open subset with `π̄⁻¹(U)` nonempty. Then there is a rational map `φ : π̄⁻¹(U) ⤏ ψ̄⁻¹(U)`
restricting `φ̄`, and it is a log terminal model of `K̄|_{π̄⁻¹(U)} + Δ̄|_{π̄⁻¹(U)}` over `U`. -/
@[mmp "lem_bqp_restrict_ltm"]
public theorem exists_isLogTerminalModel_restrict {k : Type u} [Field k] [PerfectField k]
    {Xbar Ybar Ubar : Scheme.{u}} {sXbar : Xbar ⟶ Spec (.of k)} {sYbar : Ybar ⟶ Spec (.of k)}
    [Ubar.IsSeparated]
    [IsIntegral Xbar] [IsLocallyNoetherian Xbar] [IsNormal Xbar] [CompactSpace Xbar]
    [LocallyOfFiniteType sXbar] [IsLocallyNoetherian Ybar] [IsNormal Ybar]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} {n : ℕ} {Kbar : Divisor Xbar}
    {Δbar : RDivisor Xbar} {φbar : Xbar.RationalMap Ybar}
    (hφbar : IsLogTerminalModel sXbar sYbar πbar ψbar n Kbar Δbar φbar)
    (U : Ubar.Opens) [Nonempty (πbar ⁻¹ᵁ U)] :
    haveI : IsNoetherian Xbar := {}
    haveI : CompactSpace (πbar ⁻¹ᵁ U) :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    ∃ φ : (πbar ⁻¹ᵁ U).toScheme.RationalMap (ψbar ⁻¹ᵁ U).toScheme,
      (∃ gbar : Xbar.PartialMap Ybar, gbar.toRationalMap = φbar ∧
        ∃ h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme, h.toRationalMap = φ ∧
          ∃ hle : h.domain ≤ (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ gbar.domain,
            (πbar ⁻¹ᵁ U).ι.resLE gbar.domain h.domain hle ≫ gbar.hom =
              h.hom ≫ (ψbar ⁻¹ᵁ U).ι) ∧
      IsLogTerminalModel ((πbar ⁻¹ᵁ U).ι ≫ sXbar) ((ψbar ⁻¹ᵁ U).ι ≫ sYbar) (πbar ∣_ U)
        (ψbar ∣_ U) n (Kbar.restrictOpen (πbar ⁻¹ᵁ U)) (Δbar.restrictOpen (πbar ⁻¹ᵁ U)) φ := by
  haveI : IsNoetherian Xbar := {}
  haveI : CompactSpace (πbar ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hbir := hφbar.isNegative.isBirationalContractionOver
  have hXnv : IsNormalVariety k sXbar := hφbar.isLogCanonical.1.isNormalVariety
  haveI hXsep : IsSeparated sXbar := hXnv.1.toIsSeparated
  haveI hYv := hφbar.isQuasiProjectiveVariety_target.toIsVariety
  haveI hYsep : IsSeparated sYbar := hYv.toIsSeparated
  haveI : Xbar.IsSeparated := by
    have e : (Xbar ↘ ⊤_ Scheme) = sXbar ≫ (Spec (.of k) ↘ ⊤_ Scheme) :=
      Limits.terminal.hom_ext _ _
    refine ⟨?_⟩
    have h' : IsSeparated (sXbar ≫ (Spec (.of k) ↘ ⊤_ Scheme)) := inferInstance
    rwa [← e] at h'
  haveI : Ybar.IsSeparated := by
    have e : (Ybar ↘ ⊤_ Scheme) = sYbar ≫ (Spec (.of k) ↘ ⊤_ Scheme) :=
      Limits.terminal.hom_ext _ _
    refine ⟨?_⟩
    have h' : IsSeparated (sYbar ≫ (Spec (.of k) ↘ ⊤_ Scheme)) := inferInstance
    rwa [← e] at h'
  set g := φbar.toPartialMap with hgdef
  have hg : g.toRationalMap = φbar := Scheme.RationalMap.toRationalMap_toPartialMap φbar
  have hover : g.toRationalMap.compHom ψbar = πbar.toRationalMap := hg ▸ hbir.isOver
  have hE := partialMap_comp_eq g hover
  obtain ⟨h, hdom, hcomm⟩ := exists_restrictPartialMap_full g hE U
  refine ⟨h.toRationalMap, ⟨g, hg, h, rfl, hdom.le, hcomm⟩, ?_⟩
  haveI : Nonempty (ψbar ⁻¹ᵁ U) := by
    haveI : Nonempty h.domain := h.dense_domain.nonempty.to_subtype
    exact ⟨⟨_, (h.hom (Classical.arbitrary _)).2⟩⟩
  haveI := hφbar.isQuasiProjectiveVariety_target.toIsVariety
  haveI : QuasiCompact sYbar := hφbar.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
  haveI : CompactSpace Ybar := QuasiCompact.compactSpace_of_compactSpace sYbar
  haveI : CompactSpace (ψbar ⁻¹ᵁ U) := by
    haveI : IsNoetherian Ybar := {}
    exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  refine ⟨?_, isQuasiProjectiveVariety_restrictOpen hφbar.isQuasiProjectiveVariety_target _,
    isQFactorial_restrictOpen hφbar.isQFactorial_target _, ?_, ?_, ?_⟩
  · exact isLogCanonical_restrictOpen hφbar.isLogCanonical (πbar ⁻¹ᵁ U)
  · have hres : DivisorWithCoeffs.restrictOpen (πbar ⁻¹ᵁ U) (Divisor.toRDivisor Kbar + Δbar) =
        Divisor.toRDivisor (Kbar.restrictOpen (πbar ⁻¹ᵁ U)) +
          Δbar.restrictOpen (πbar ⁻¹ᵁ U) := by
      ext P
      simp [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor]
    rw [← hres]
    exact isNegative_restrict hφbar.isNegative ⟨hYv, inferInstance⟩ U h hdom hcomm
  · have htr := transformDivisor_restrictOpen_of_restrict hbir U (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) h hdom hcomm Δbar
    rw [htr]
    exact isDivisoriallyLogTerminal_restrictOpen hφbar.isDivisoriallyLogTerminal (ψbar ⁻¹ᵁ U)
  · have hnef := hφbar.isRelativelyNef
    have htr := transformDivisor_restrictOpen_of_restrict hbir U (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) h hdom hcomm (Divisor.toRDivisor Kbar + Δbar)
    have hres : DivisorWithCoeffs.restrictOpen (πbar ⁻¹ᵁ U) (Divisor.toRDivisor Kbar + Δbar) =
        Divisor.toRDivisor (Kbar.restrictOpen (πbar ⁻¹ᵁ U)) +
          Δbar.restrictOpen (πbar ⁻¹ᵁ U) := by
      ext P
      simp [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor]
    rw [← hres, htr]
    exact isRelativelyNef_restrictOpen (ψbar ⁻¹ᵁ U) (morphismRestrict_ι ψbar U) hnef

end MMP.BCHM.RationalMap.IsLogTerminalModel

end
