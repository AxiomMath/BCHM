module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DeRham.RationalForms.TopFormDivisor
public import MMP.AlgebraicGeometry.DeRham.RationalForms.SmoothLocusStalks
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.DeRham.RationalForms.OpenSubscheme

/-!
# The divisor of a rational top form is local

Let `X` be a normal integral scheme over a field `k` with function field `K = k(X)`, let
`θ ∈ Ω^n_{K/k}` and let `D` be a divisor on `X`. For a nonempty open `V ⊆ X`, the open subscheme
`V` is again normal and integral, with function field `k(V) ≅ K`, and `θ` corresponds to a
rational form `θ|_V ∈ Ω^n_{k(V)/k}`; the divisor `D` restricts to `D|_V`, whose coefficient at a
prime divisor `E ∩ V` of `V` is the coefficient of `D` at `E`. If `(V_i)_i` is an open cover of
`X` and `div(θ|_{V_i}) = D|_{V_i}` for every nonempty `V_i`, then `div(θ) = D`.

## Main results

* `Mori.RationalTopForms.hasDivisor_of_iSup_eq_top`: `div(θ) = D` follows from
  `div(θ|_{V_i}) = D|_{V_i}` for an open cover `(V_i)_i` of `X`.

## Implementation notes

In [AK00] the locality of `div(θ)` is stated over `ℂ` with `X` a normal variety of dimension `n`;
here it is stated over any field `k` and for any degree `n`, under the hypotheses of
`Mori.RationalTopForms.HasDivisor`.

The open subscheme `V_i` carries the structure morphism `V_i.ι ≫ s_X`. The form `θ|_{V_i}` is the
image of `θ` under `Mori.topFormsMap` along the isomorphism of function fields
`AlgebraicGeometry.functionFieldMap V_i.ι : k(X) → k(V_i)`, and `D|_{V_i}` is
`Mori.DivisorWithCoeffs.restrictOpen`.

In [AK00] the cover consists of nonempty opens; here the members of the cover may be empty, and
the hypothesis is only imposed on the nonempty ones (an empty scheme is not integral, so
`div(θ|_{V_i})` has no meaning there). The hypothesis `θ ≠ 0` of [AK00] is omitted: it follows
from `θ|_{V_i} ≠ 0` for any nonempty `V_i`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- A point of an open subscheme lies in its smooth locus exactly when its image lies in the
smooth locus of `X`. -/
private theorem mem_smoothLocus_opens_iff (V : X.Opens) (x : V.toScheme) :
    x ∈ smoothLocus (V.ι ≫ sX) ↔ V.ι x ∈ smoothLocus sX := by
  rw [mem_smoothLocus_iff, mem_smoothLocus_iff]
  constructor
  · rintro ⟨W, hxW, hW⟩
    let W₀ := (W.ι ≫ V.ι).opensRange
    have e : (W.ι ≫ V.ι).isoOpensRange.inv ≫ (W.ι ≫ V.ι) = W₀.ι := by
      rw [Iso.inv_comp_eq, Scheme.Hom.isoOpensRange_hom_ι]
    have hW₀ : Smooth (W₀.ι ≫ sX) := by
      rw [← e, Category.assoc, Category.assoc]; infer_instance
    exact ⟨W₀, ⟨⟨x, hxW⟩, rfl⟩, hW₀⟩
  · rintro ⟨W, hxW, hW⟩
    refine ⟨V.ι ⁻¹ᵁ W, hxW, ?_⟩
    rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι V.ι (le_refl (V.ι ⁻¹ᵁ W)), Category.assoc]
    infer_instance

/-- The map induced on top forms by an algebra map is `KaehlerDifferential.mapExteriorPower`. -/
private theorem topFormsMap_eq_mapExteriorPower' {k A B : Type u} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (d : ℕ)
    (x : ⋀[A]^d Ω[A⁄k]) :
    topFormsMap k A B d x = KaehlerDifferential.mapExteriorPower k A B d x := by
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A d (M := Ω[A⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [KaehlerDifferential.mapExteriorPower_ιMulti, topFormsMap_ιMulti]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]

/-- The germ map from the stalk of `Ω^n_{U/k}` to `Ω^n_{𝒪_{X,y}/k}` is surjective. -/
private theorem formsGerm_surjective' (U : X.Opens) (n : ℕ) (y : U.toScheme) :
    Function.Surjective (MMP.Positivity.formsGerm sX U n y) := by
  let := Stacks.RelativeDifferentialStalkMap.algebraStalkMap (U.ι ≫ sX) y
  let := MMP.Positivity.specStalkAlgebra ((U.ι ≫ sX) y)
  let := MMP.Positivity.opensStalkAlgebra sX U y
  let := MMP.Positivity.opensStalkIsoAlgebra U y
  let := stalkAlgebra sX y.1
  have := MMP.Positivity.isScalarTower_opensStalk_base sX U y
  have := MMP.Positivity.isScalarTower_opensStalk sX U y
  have hbij : Function.Bijective (algebraMap
      (ToType (U.toScheme.sheaf.presheaf.stalk y)) (X.presheaf.stalk y.1)) :=
    (ConcreteCategory.isIso_iff_bijective (U.stalkIso y).hom).1 inferInstance
  have hsurj : Function.Surjective (topFormsMap k (ToType (U.toScheme.sheaf.presheaf.stalk y))
      (X.presheaf.stalk y.1) n) := by
    intro α
    obtain ⟨β, hβ⟩ := (MMP.FourfoldProofs.FractionalLogComplexProof.mapExteriorPower_bijective k
      _ _ hbij n).2 α
    exact ⟨β, (topFormsMap_eq_mapExteriorPower' n β).trans hβ⟩
  have hbc : Function.Surjective (MMP.Positivity.formsBaseChange k
      (ToType ((Spec (.of k)).presheaf.stalk ((U.ι ≫ sX) y)))
      (ToType (U.toScheme.sheaf.presheaf.stalk y)) (X.presheaf.stalk y.1)
      (MMP.Positivity.surjective_algebraMap_stalk_Spec _) n) := by
    unfold MMP.Positivity.formsBaseChange
    exact hsurj.comp (LinearEquiv.surjective _)
  exact hbc.comp (AlgebraicGeometry.formsStalkEquiv (U.ι ≫ sX) n y).surjective

/-- The image of the germ map to `Ω^n_{k(X)/k}` is the image of `Ω^n_{𝒪_{X,y}/k}`. -/
private theorem range_formsGermFF_eq (U : X.Opens) (y : U.toScheme) :
    letI := stalkAlgebra sX y.1
    letI := functionFieldAlgebra sX
    haveI := isScalarTower_stalk_functionField sX y.1
    (MMP.Positivity.formsGermFF sX U n y).range =
      (topFormsMap k (X.presheaf.stalk y.1) X.functionField n).toAddMonoidHom.range := by
  letI := stalkAlgebra sX y.1
  letI := functionFieldAlgebra sX
  haveI := isScalarTower_stalk_functionField sX y.1
  ext z
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨MMP.Positivity.formsGerm sX U n y m, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨m, rfl⟩ := formsGerm_surjective' (sX := sX) U n y a
    exact ⟨m, rfl⟩

/-- The restriction `θ|_V` of a rational form to a nonempty open. -/
private noncomputable def restrictForm (V : X.Opens) [Nonempty V] [IsDominant V.ι]
    (θ : RationalTopForms sX n) : RationalTopForms (V.ι ≫ sX) n :=
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (V.ι ≫ sX)
  letI := functionFieldMapAlgebra V.ι
  haveI := isScalarTower_functionFieldMap sX V.ι
  topFormsMap k X.functionField V.toScheme.functionField n θ

private theorem functionFieldMap_bijective_opens (V : X.Opens) [Nonempty V] [IsDominant V.ι] :
    Function.Bijective (functionFieldMap V.ι) :=
  functionFieldMap_bijective_of_isOpenImmersion V.ι ⊤ ⟨Classical.arbitrary V, trivial⟩

private theorem restrictForm_bijective (V : X.Opens) [Nonempty V] [IsDominant V.ι] :
    Function.Bijective (restrictForm (sX := sX) (n := n) V) := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (V.ι ≫ sX)
  letI := functionFieldMapAlgebra V.ι
  haveI := isScalarTower_functionFieldMap sX V.ι
  have h := MMP.FourfoldProofs.FractionalLogComplexProof.mapExteriorPower_bijective k
    X.functionField V.toScheme.functionField (functionFieldMap_bijective_opens V) n
  have e : restrictForm (sX := sX) (n := n) V =
      ⇑(KaehlerDifferential.mapExteriorPower k X.functionField V.toScheme.functionField n) :=
    funext fun x => topFormsMap_eq_mapExteriorPower' n x
  rw [e]
  exact h

private theorem restrictForm_smul (V : X.Opens) [Nonempty V] [IsDominant V.ι]
    (f : X.functionField) (θ : RationalTopForms sX n) :
    restrictForm V (f • θ) = functionFieldMap V.ι f • restrictForm V θ := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (V.ι ≫ sX)
  letI := functionFieldMapAlgebra V.ι
  haveI := isScalarTower_functionFieldMap sX V.ι
  exact map_smul (topFormsMap k X.functionField V.toScheme.functionField n) f θ

private theorem restrictForm_zero (V : X.Opens) [Nonempty V] [IsDominant V.ι] :
    restrictForm (sX := sX) (n := n) V 0 = 0 := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (V.ι ≫ sX)
  letI := functionFieldMapAlgebra V.ι
  haveI := isScalarTower_functionFieldMap sX V.ι
  exact map_zero (topFormsMap k X.functionField V.toScheme.functionField n)

/-- Membership in the image of the stalk forms is compatible with restriction to an open. -/
private theorem mem_range_stalk_iff (V : X.Opens) [Nonempty V] [IsDominant V.ι] (y : V.toScheme)
    (σ : RationalTopForms sX n) :
    (σ ∈ (letI := stalkAlgebra sX (V.ι y)
      letI := functionFieldAlgebra sX
      haveI := isScalarTower_stalk_functionField sX (V.ι y)
      (topFormsMap k (X.presheaf.stalk (V.ι y)) X.functionField n).toAddMonoidHom.range)) ↔
    restrictForm V σ ∈ (letI := stalkAlgebra (V.ι ≫ sX) y
      letI := functionFieldAlgebra (V.ι ≫ sX)
      haveI := isScalarTower_stalk_functionField (V.ι ≫ sX) y
      (topFormsMap k (V.toScheme.presheaf.stalk y) V.toScheme.functionField n).toAddMonoidHom.range)
    := by
  letI := stalkAlgebra sX (V.ι y)
  letI := stalkAlgebra (V.ι ≫ sX) y
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (V.ι ≫ sX)
  letI := functionFieldMapAlgebra V.ι
  haveI := isScalarTower_functionFieldMap sX V.ι
  haveI := isScalarTower_stalk_functionField sX (V.ι y)
  haveI := isScalarTower_stalk_functionField (V.ι ≫ sX) y
  letI : Algebra (X.presheaf.stalk (V.ι y)) (V.toScheme.presheaf.stalk y) :=
    (V.ι.stalkMap y).hom.toAlgebra
  haveI : IsScalarTower k (X.presheaf.stalk (V.ι y)) (V.toScheme.presheaf.stalk y) :=
    MMP.Threefold.Resolution.isScalarTower_stalkMap sX V.ι y
  have hbij : Function.Bijective
      (algebraMap (X.presheaf.stalk (V.ι y)) (V.toScheme.presheaf.stalk y)) := by
    have : IsIso (V.ι.stalkMap y) := IsOpenImmersion.instIsIsoCommRingCatStalkMap V.ι y
    exact (ConcreteCategory.isIso_iff_bijective (V.ι.stalkMap y)).1 this
  letI : Algebra (X.presheaf.stalk (V.ι y)) V.toScheme.functionField :=
    ((algebraMap X.functionField V.toScheme.functionField).comp
      (algebraMap (X.presheaf.stalk (V.ι y)) X.functionField)).toAlgebra
  haveI : IsScalarTower (X.presheaf.stalk (V.ι y)) X.functionField V.toScheme.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (X.presheaf.stalk (V.ι y)) (V.toScheme.presheaf.stalk y)
      V.toScheme.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (functionFieldMap_algebraMap_stalk V.ι y a)
  haveI : IsScalarTower k (X.presheaf.stalk (V.ι y)) V.toScheme.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap k V.toScheme.functionField c =
        algebraMap X.functionField V.toScheme.functionField
          (algebraMap (X.presheaf.stalk (V.ι y)) X.functionField
            (algebraMap k (X.presheaf.stalk (V.ι y)) c))
      rw [← IsScalarTower.algebraMap_apply k (X.presheaf.stalk (V.ι y)) X.functionField,
        ← IsScalarTower.algebraMap_apply k X.functionField V.toScheme.functionField]
  have hcomm1 := KaehlerDifferential.mapExteriorPower_comp k (X.presheaf.stalk (V.ι y))
    X.functionField V.toScheme.functionField n
  have hcomm2 := KaehlerDifferential.mapExteriorPower_comp k (X.presheaf.stalk (V.ι y))
    (V.toScheme.presheaf.stalk y) V.toScheme.functionField n
  have hinj := (restrictForm_bijective (sX := sX) (n := n) V).1
  have hrf : ∀ x, restrictForm (sX := sX) (n := n) V x =
      KaehlerDifferential.mapExteriorPower k X.functionField V.toScheme.functionField n x :=
    fun x => topFormsMap_eq_mapExteriorPower' n x
  have key : ∀ α : ⋀[X.presheaf.stalk (V.ι y)]^n Ω[X.presheaf.stalk (V.ι y)⁄k],
      restrictForm (sX := sX) (n := n) V
          (topFormsMap k (X.presheaf.stalk (V.ι y)) X.functionField n α) =
        topFormsMap k (V.toScheme.presheaf.stalk y) V.toScheme.functionField n
          (KaehlerDifferential.mapExteriorPower k (X.presheaf.stalk (V.ι y))
            (V.toScheme.presheaf.stalk y) n α) := by
    intro α
    refine (hrf _).trans ?_
    rw [topFormsMap_eq_mapExteriorPower', topFormsMap_eq_mapExteriorPower']
    have h1 := LinearMap.congr_fun hcomm1 α
    have h2 := LinearMap.congr_fun hcomm2 α
    exact h1.trans h2.symm
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨KaehlerDifferential.mapExteriorPower k (X.presheaf.stalk (V.ι y))
      (V.toScheme.presheaf.stalk y) n α, (key α).symm⟩
  · rintro ⟨β, hβ⟩
    obtain ⟨α, rfl⟩ := (MMP.FourfoldProofs.FractionalLogComplexProof.mapExteriorPower_bijective k
      (X.presheaf.stalk (V.ι y)) (V.toScheme.presheaf.stalk y) hbij n).2 β
    exact ⟨α, hinj ((key α).trans hβ)⟩

/-- A rational form lies in the image `S_E` of the stalk forms at a point of the smooth locus if
and only if its restriction to a nonempty open does so at the corresponding point of the open. -/
private theorem mem_range_formsGermFF_iff (V : X.Opens) [Nonempty V] [IsDominant V.ι]
    (x : (smoothLocus sX).toScheme) (y : (smoothLocus (V.ι ≫ sX)).toScheme)
    (hxy : x.1 = V.ι y.1) (σ : RationalTopForms sX n) :
    σ ∈ (MMP.Positivity.formsGermFF sX (smoothLocus sX) n x).range ↔
      restrictForm V σ ∈
        (MMP.Positivity.formsGermFF (V.ι ≫ sX) (smoothLocus (V.ι ≫ sX)) n y).range := by
  obtain ⟨x₀, hx₀⟩ := x
  change x₀ = V.ι y.1 at hxy
  subst hxy
  have h1 := range_formsGermFF_eq (sX := sX) (n := n) (smoothLocus sX) ⟨V.ι y.1, hx₀⟩
  have h2 := range_formsGermFF_eq (sX := V.ι ≫ sX) (n := n) (smoothLocus (V.ι ≫ sX)) y
  have h3 := mem_range_stalk_iff (sX := sX) (n := n) V y.1 σ
  rw [h1, h2]
  exact h3

/-- The open of the smooth locus of `V` consisting of the points lying over the open `U` of the
smooth locus of `X`. -/
private noncomputable def localOpen (V : X.Opens) (U : (smoothLocus sX).toScheme.Opens) :
    (smoothLocus (V.ι ≫ sX)).toScheme.Opens :=
  ((smoothLocus (V.ι ≫ sX)).ι ≫ V.ι) ⁻¹ᵁ ((smoothLocus sX).ι ''ᵁ U)

/-- A point of `V` lies in the image of `localOpen V U` exactly when its image in `X` lies in the
image of `U`. -/
private theorem mem_image_localOpen_iff (V : X.Opens) (U : (smoothLocus sX).toScheme.Opens)
    (p : V.toScheme) :
    p ∈ (smoothLocus (V.ι ≫ sX)).ι ''ᵁ localOpen V U ↔ V.ι p ∈ (smoothLocus sX).ι ''ᵁ U := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    have hp : p ∈ smoothLocus (V.ι ≫ sX) := by
      rw [mem_smoothLocus_opens_iff]
      obtain ⟨w, -, hw⟩ := h
      rw [← hw]
      exact w.2
    exact ⟨⟨p, hp⟩, h, rfl⟩

/-- The order of vanishing along a prime divisor of `V` of the restriction of a rational function
is the order along the closure in `X`. -/
private theorem cond_restrict_iff (V : X.Opens) [Nonempty V]
    [IsDominant V.ι] (D : Divisor X) (E' : PrimeDivisor V.toScheme) (f : X.functionField) :
    (functionFieldMap V.ι f = 0 ∨
      -(D.restrictOpen V).coeff E' ≤ V.toScheme.ord (functionFieldMap V.ι f) E'.genericPoint) ↔
    (f = 0 ∨ -D.coeff (OpenWeilRestriction.primeDivisorMap V.ι E') ≤
      X.ord f (OpenWeilRestriction.primeDivisorMap V.ι E').genericPoint) := by
  rw [map_eq_zero_iff _ (functionFieldMap_bijective_opens V).1, DivisorWithCoeffs.coeff_restrictOpen,
    MMP.Positivity.ord_functionFieldMap_of_isIso V.ι E'
      (OpenWeilRestriction.primeDivisorMap V.ι E')
      (OpenWeilRestriction.genericPoint_primeDivisorMap V.ι E').symm f]

/-- The local conditions on a rational function of `V` and of `X` agree. -/
private theorem forall_cond_localOpen_iff (V : X.Opens)
    [Nonempty V] [IsDominant V.ι] (D : Divisor X) (U : (smoothLocus sX).toScheme.Opens)
    (f : X.functionField) :
    (∀ E' : PrimeDivisor V.toScheme,
      E'.genericPoint ∈ (smoothLocus (V.ι ≫ sX)).ι ''ᵁ localOpen V U →
        functionFieldMap V.ι f = 0 ∨
          -(D.restrictOpen V).coeff E' ≤ V.toScheme.ord (functionFieldMap V.ι f)
            E'.genericPoint) ↔
    (∀ E : PrimeDivisor X, E.genericPoint ∈ V → E.genericPoint ∈ (smoothLocus sX).ι ''ᵁ U →
      f = 0 ∨ -D.coeff E ≤ X.ord f E.genericPoint) := by
  constructor
  · intro h E hEV hEU
    obtain ⟨E', rfl⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff V.ι E).2
      (by rwa [Scheme.Opens.range_ι])
    have := h E' ((mem_image_localOpen_iff V U _).2
      (by rwa [← OpenWeilRestriction.genericPoint_primeDivisorMap V.ι E']))
    exact (cond_restrict_iff V D E' f).1 this
  · intro h E' hE'
    rw [cond_restrict_iff]
    have hg : PrimeDivisor.genericPoint (OpenWeilRestriction.primeDivisorMap V.ι E') =
        V.ι E'.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap V.ι E'
    refine h _ ?_ ?_
    · rw [hg]
      have : V.ι E'.genericPoint ∈ Set.range V.ι := ⟨_, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    · rw [hg]
      exact (mem_image_localOpen_iff V U _).1 hE'

/-- The conditions `σ ∈ S_E` on a rational form of `X` and on its restriction to `V` agree. -/
private theorem forall_stalk_localOpen_iff (V : X.Opens) [Nonempty V] [IsDominant V.ι]
    (U : (smoothLocus sX).toScheme.Opens) (σ : RationalTopForms sX n) :
    (∀ (E' : PrimeDivisor V.toScheme) (hE' : E'.genericPoint ∈ smoothLocus (V.ι ≫ sX)),
      (⟨E'.genericPoint, hE'⟩ : (smoothLocus (V.ι ≫ sX)).toScheme) ∈ localOpen V U →
        restrictForm V σ ∈ E'.stalkFormsImage (V.ι ≫ sX) n hE') ↔
    (∀ (E : PrimeDivisor X) (hE : E.genericPoint ∈ smoothLocus sX), E.genericPoint ∈ V →
      (⟨E.genericPoint, hE⟩ : (smoothLocus sX).toScheme) ∈ U →
        σ ∈ E.stalkFormsImage sX n hE) := by
  constructor
  · intro h E hE hEV hEU
    obtain ⟨E', rfl⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff V.ι E).2
      (by rwa [Scheme.Opens.range_ι])
    have hg : PrimeDivisor.genericPoint (OpenWeilRestriction.primeDivisorMap V.ι E') =
        V.ι E'.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap V.ι E'
    have hE' : E'.genericPoint ∈ smoothLocus (V.ι ≫ sX) :=
      (mem_smoothLocus_opens_iff V _).2 (hg ▸ hE)
    have hmem : (⟨E'.genericPoint, hE'⟩ : (smoothLocus (V.ι ≫ sX)).toScheme) ∈ localOpen V U :=
      ⟨⟨_, hE⟩, hEU, hg⟩
    exact (mem_range_formsGermFF_iff V ⟨_, hE⟩ ⟨E'.genericPoint, hE'⟩ hg σ).2 (h E' hE' hmem)
  · intro h E' hE' hmem
    obtain ⟨E, hEdef⟩ : ∃ E : PrimeDivisor X, E = OpenWeilRestriction.primeDivisorMap V.ι E' :=
      ⟨_, rfl⟩
    have hg : E.genericPoint = V.ι E'.genericPoint := by
      subst hEdef
      exact OpenWeilRestriction.genericPoint_primeDivisorMap V.ι E'
    have hE : E.genericPoint ∈ smoothLocus sX :=
      hg ▸ (mem_smoothLocus_opens_iff V _).1 hE'
    have hEV : E.genericPoint ∈ V := by
      rw [hg]
      have : V.ι E'.genericPoint ∈ Set.range V.ι := ⟨_, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    obtain ⟨w, hwU, hw⟩ := hmem
    have hwe : w = ⟨E.genericPoint, hE⟩ := Subtype.ext (hw.trans hg.symm)
    subst hwe
    have hE2 := (mem_range_formsGermFF_iff V ⟨_, hE⟩ ⟨E'.genericPoint, hE'⟩ hg σ).1
    exact hE2 (h E hE hEV hwU)

/-- A rational function is a section of `𝒪_Y(D)` over `W` exactly when `ord_E g ≥ -d_E` for every
prime divisor whose generic point lies in `W`. -/
private theorem mem_divisorialSubmodule_iff_genericPoint {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (D : Divisor Y) (W : Y.Opens) (g : Y.functionField) :
    (rationalFunctionsPresheaf Y).map (homOfLE le_top : W ⟶ ⊤).op
        ((rationalFunctionsPresheafTopEquiv Y).symm
          ((rationalFunctionsEquivFunctionField Y).symm g)) ∈ D.divisorialSubmodule W ↔
      ∀ E : PrimeDivisor Y, E.genericPoint ∈ W → g = 0 ∨ -D.coeff E ≤ Y.ord g E.genericPoint := by
  rw [Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff']
  exact forall_congr' fun E => by rw [PrimeDivisor.genericPoint_mem_iff]

/-- **The local comparison.** If the divisor of the restriction of `θ` to a nonempty open `V` is
`D|_V`, then, for forms `σ`, being of the form `f θ` with `f` satisfying the divisorial conditions
at the prime divisors through `V` is equivalent to lying in `S_E` for those prime divisors. -/
private theorem local_iff (V : X.Opens) [Nonempty V] [IsDominant V.ι]
    {θ : RationalTopForms sX n} {D : Divisor X}
    (hh : letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra (V.ι ≫ sX)
      letI := functionFieldMapAlgebra V.ι
      haveI := isScalarTower_functionFieldMap sX V.ι
      RationalTopForms.HasDivisor (sX := V.ι ≫ sX)
        (topFormsMap k X.functionField V.toScheme.functionField n θ) (D.restrictOpen V))
    (U : (smoothLocus sX).toScheme.Opens) (z : (smoothLocus sX).toScheme) (hzU : z ∈ U)
    (hzV : z.1 ∈ V) (σ : RationalTopForms sX n) :
    (∃ f : X.functionField, (∀ E : PrimeDivisor X, E.genericPoint ∈ V →
        E.genericPoint ∈ (smoothLocus sX).ι ''ᵁ U → f = 0 ∨ -D.coeff E ≤ X.ord f E.genericPoint) ∧
      σ = f • θ) ↔
    (∀ (E : PrimeDivisor X) (hE : E.genericPoint ∈ smoothLocus sX), E.genericPoint ∈ V →
      (⟨E.genericPoint, hE⟩ : (smoothLocus sX).toScheme) ∈ U → σ ∈ E.stalkFormsImage sX n hE) := by
  rw [← forall_stalk_localOpen_iff V U σ]
  obtain ⟨-, hset⟩ := hh
  let z' : V.toScheme := ⟨z.1, hzV⟩
  have hz'T : z' ∈ smoothLocus (V.ι ≫ sX) := (mem_smoothLocus_opens_iff V z').2 z.2
  have hηT : genericPoint V.toScheme ∈ smoothLocus (V.ι ≫ sX) :=
    ((genericPoint_spec V.toScheme).specializes (Set.mem_univ z')).mem_open
      (smoothLocus (V.ι ≫ sX)).isOpen hz'T
  have hηX : genericPoint X ∈ (smoothLocus sX).ι ''ᵁ U :=
    ((genericPoint_spec X).specializes (Set.mem_univ z.1)).mem_open
      ((smoothLocus sX).ι ''ᵁ U).isOpen ⟨z, hzU, rfl⟩
  let y' : (smoothLocus (V.ι ≫ sX)).toScheme := ⟨genericPoint V.toScheme, hηT⟩
  have hy' : y' ∈ localOpen V U := by
    change V.ι (genericPoint V.toScheme) ∈ (smoothLocus sX).ι ''ᵁ U
    rwa [map_genericPoint_of_isDominant]
  have H := hset (localOpen V U) y' hy' rfl
  rw [range_formsGermFF_germ_eq (sX := V.ι ≫ sX) (localOpen V U) hy'] at H
  have H' := Set.ext_iff.1 H (restrictForm V σ)
  refine Iff.trans ?_ H'
  show _ ↔ ∃ f', _ ∧ _
  simp only [mem_divisorialSubmodule_iff_genericPoint]
  constructor
  · rintro ⟨f, hc, rfl⟩
    exact ⟨functionFieldMap V.ι f, (forall_cond_localOpen_iff V D U f).2 hc,
      restrictForm_smul V f θ⟩
  · rintro ⟨f', hmem, he⟩
    obtain ⟨f, rfl⟩ := (functionFieldMap_bijective_opens V).2 f'
    refine ⟨f, (forall_cond_localOpen_iff V D U f).1 hmem, ?_⟩
    refine (restrictForm_bijective (sX := sX) (n := n) V).1 ?_
    rw [restrictForm_smul]
    exact he

/-- **The divisor of a top form is local.** Let `(V_i)_i` be an open cover of `X`. If for every
nonempty `V_i` the restriction `θ|_{V_i}` of the rational `n`-form `θ` (its image in
`Ω^n_{k(V_i)/k}` along `k(X) ≅ k(V_i)`) has divisor `D|_{V_i}` on `V_i`, then `θ` has divisor
`D` on `X`. -/
@[mmp "lem_tsr_res_form_divisor_local"]
public theorem RationalTopForms.hasDivisor_of_iSup_eq_top {ι : Type*} (V : ι → X.Opens)
    (hV : ⨆ i, V i = ⊤) {θ : RationalTopForms sX n} {D : Divisor X}
    (h : ∀ i, ∀ [Nonempty (V i)] [IsDominant (V i).ι],
      letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra ((V i).ι ≫ sX)
      letI := functionFieldMapAlgebra (V i).ι
      haveI := isScalarTower_functionFieldMap sX (V i).ι
      RationalTopForms.HasDivisor (sX := (V i).ι ≫ sX)
        (topFormsMap k X.functionField (V i).toScheme.functionField n θ)
        (D.restrictOpen (V i))) :
    θ.HasDivisor D := by
  have hηV : ∀ x : X, ∃ i, x ∈ V i := fun x => by
    have hx : x ∈ (⨆ i, V i) := by rw [hV]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 hx
  have L : ∀ (i : ι) (U : (smoothLocus sX).toScheme.Opens) (z : (smoothLocus sX).toScheme),
      z ∈ U → z.1 ∈ V i → ∀ σ : RationalTopForms sX n,
      ((∃ f : X.functionField, (∀ E : PrimeDivisor X, E.genericPoint ∈ V i →
          E.genericPoint ∈ (smoothLocus sX).ι ''ᵁ U →
            f = 0 ∨ -D.coeff E ≤ X.ord f E.genericPoint) ∧ σ = f • θ) ↔
        (∀ (E : PrimeDivisor X) (hE : E.genericPoint ∈ smoothLocus sX), E.genericPoint ∈ V i →
          (⟨E.genericPoint, hE⟩ : (smoothLocus sX).toScheme) ∈ U →
            σ ∈ E.stalkFormsImage sX n hE)) := by
    intro i U z hzU hzV σ
    haveI : Nonempty (V i) := ⟨⟨z.1, hzV⟩⟩
    haveI : IsDominant (V i).ι :=
      ⟨(V i).ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
    exact local_iff (V i) (h i) U z hzU hzV σ
  have hθ : θ ≠ 0 := by
    obtain ⟨i, hi⟩ := hηV (genericPoint X)
    haveI : Nonempty (V i) := ⟨⟨genericPoint X, hi⟩⟩
    haveI : IsDominant (V i).ι :=
      ⟨(V i).ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
    rintro rfl
    exact (h i).1 (restrictForm_zero (sX := sX) (n := n) (V i))
  refine ⟨hθ, fun U y hy _ => ?_⟩
  refine Eq.trans ?_ (range_formsGermFF_germ_eq U hy).symm
  ext σ
  simp only [Set.mem_setOf_eq, mem_divisorialSubmodule_iff_genericPoint]
  constructor
  · rintro ⟨f, hf, rfl⟩ E hE hEU
    obtain ⟨i, hi⟩ := hηV E.genericPoint
    exact (L i U ⟨E.genericPoint, hE⟩ hEU hi (f • θ)).1
      ⟨f, fun E' _ hE'U => hf E' hE'U, rfl⟩ E hE hi hEU
  · intro hσ
    obtain ⟨i₀, hi₀⟩ := hηV y.1
    obtain ⟨f, -, hσf⟩ := (L i₀ U y hy hi₀ σ).2 fun E hE _ hEU => hσ E hE hEU
    refine ⟨f, fun E hEU => ?_, hσf⟩
    obtain ⟨i, hi⟩ := hηV E.genericPoint
    obtain ⟨w, hwU, hw⟩ := hEU
    obtain ⟨f₁, hf₁, hσf₁⟩ := (L i U w hwU (by rw [show w.1 = E.genericPoint from hw]; exact hi)
      σ).2 fun E' hE' _ hE'U => hσ E' hE' hE'U
    have hff : f₁ = f := smul_left_injective X.functionField hθ (hσf₁.symm.trans hσf)
    subst hff
    exact hf₁ E hi ⟨w, hwU, hw⟩

end MMP.Mori
