module
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPrimeDivisor
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp

/-!
# Agreement of birational contractions transports push-forwards of divisors

Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be birational contractions over `U` of normal varieties, and let
`χ : Z ⤏ Z'` be the birational map with `χ ∘ ψ = ψ'`. Suppose `χ` restricts to an isomorphism
`ι : O ≅ O'` between opens `O ⊆ Z` and `O' ⊆ Z'`, as in `BCHM.RationalMap.AgreesNear`. Then for
every divisor `D` on `X`, `ι_*((ψ_* D)|_O) = (ψ'_* D)|_{O'}`.

Identify the function fields of `X`, `Z` and `Z'` through `ψ` and `ψ'`. A prime divisor `Q` of
`O` and its image `ι(Q)` in `O'` define the same valuation. As no prime divisor of `Z` is
`ψ⁻¹`-exceptional, the closure of `Q` in `Z` is `ψ_* P` for exactly one prime divisor `P` of `X`,
and the coefficient of `ψ_* D` at `ψ_* P` is the coefficient of `D` at `P`. The closure of `ι(Q)`
in `Z'` is likewise `ψ'_* P'` for exactly one prime divisor `P'` of `X`; since `P'` and `ι(Q)`
define the same valuation, and so do `ι(Q)` and `Q`, `P' = P`.

## Main results

* `BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq`:
  `ι_*((ψ_* D)|_O) = (ψ'_* D)|_{O'}`.

## Implementation notes

The push-forward `ψ_*` is `Mori.RationalMap.transformDivisor`, the restriction `D|_O` to an open is
`Mori.DivisorWithCoeffs.restrictOpen`, and the push-forward `ι_*` along the isomorphism `ι` is the
transform under the rational map `ι.hom.toRationalMap`.

The restriction of `χ` to an isomorphism `ι : O ≅ O'` is given, as in
`BCHM.RationalMap.AgreesNear`, by a representative `g : O ⟶ Z'` of `χ` equal to the composite of
`ι` with the inclusion `O' ⟶ Z'`. For a divisor `S` on `X`, the conditions `Supp (ψ_* S) ⊆ O` and
`Supp (ψ'_* S) ⊆ O'` in `AgreesNear ψ ψ' S` play no role and are omitted, so
`transformDivisor_restrictOpen_transformDivisor_of_comp_eq` applies to the opens `O`, `O'`, the
isomorphism `ι` and the representative `g` provided by any `AgreesNear ψ ψ' S`.

Instead of normal varieties, `X` is assumed integral and separated, and `Z`, `Z'` integral,
separated, locally Noetherian and normal. The coefficients of `D` lie in any additive commutative
monoid rather than `ℝ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

/-- An isomorphism of schemes preserves the coheight of points. -/
private theorem coheight_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (x : A) :
    Order.coheight (f x) = Order.coheight x := by
  haveI : IsOpenImmersion f := inferInstance
  haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
  have h1 : ringKrullDim (A.presheaf.stalk x) = ringKrullDim (B.presheaf.stalk (f x)) :=
    (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1.symm

/-- A birational map of integral schemes identifies their function fields: there is a ring map
`θ : k(Y) → k(X)` whose `Spec` followed by the generic point of `Y` is the restriction of the map
to the generic point of `X`. -/
private theorem exists_functionField_hom {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {h : X.RationalMap Y} (hh : Mori.RationalMap.IsBirational h) :
    ∃ θ : Y.functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
        h.fromFunctionField := by
  obtain ⟨g, hg⟩ := h.exists_rep
  obtain ⟨W, hWg, hWne, hoi⟩ := hh.exists_isOpenImmersion_homOfLE_comp g hg
  haveI : Nonempty W := ⟨⟨hWne.some, hWne.some_mem⟩⟩
  haveI : IsDominant (X.homOfLE hWg ≫ g.hom) := by
    constructor
    obtain ⟨x⟩ := ‹Nonempty W›
    exact (X.homOfLE hWg ≫ g.hom).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨x, rfl⟩⟩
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

/-- **Agreement transports push-forwards.** Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be birational
contractions over `U`, and let `χ : Z ⤏ Z'` satisfy `χ ∘ ψ = ψ'`. If `χ` restricts to an
isomorphism `ι : O ≅ O'` between opens `O ⊆ Z` and `O' ⊆ Z'`, then
`ι_*((ψ_* D)|_O) = (ψ'_* D)|_{O'}` for every divisor `D` on `X`. -/
@[mmp "lem_bnv_agree_divisors"]
public theorem transformDivisor_restrictOpen_transformDivisor_of_comp_eq
    {X Z Z' U : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    [IsIntegral Z] [Z.IsSeparated] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral Z'] [Z'.IsSeparated] [IsLocallyNoetherian Z'] [IsNormal Z']
    {π : X ⟶ U} {πZ : Z ⟶ U} {πZ' : Z' ⟶ U}
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    (hψ : IsBirationalContractionOver π πZ ψ) (hψ' : IsBirationalContractionOver π πZ' ψ')
    {χ : Z.RationalMap Z'} (hχ : ψ.comp χ = ψ')
    {O : Z.Opens} {O' : Z'.Opens} (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor ι.hom.toRationalMap
        (DivisorWithCoeffs.restrictOpen O (Mori.RationalMap.transformDivisor ψ D)) =
      DivisorWithCoeffs.restrictOpen O' (Mori.RationalMap.transformDivisor ψ' D) := by
  classical
  obtain ⟨g, hg, hO, hcomm⟩ := hι
  haveI : IsSeparated (O'.toScheme ↘ ⊤_ Scheme) := by
    rw [show (O'.toScheme ↘ ⊤_ Scheme) = O'.ι ≫ (Z' ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := inferInstance
  haveI : IsSeparated (Z' ↘ ⊤_ Scheme) := inferInstance
  obtain ⟨θ, hθ⟩ := exists_functionField_hom hψ.isBirational
  obtain ⟨θ', hθ'⟩ := exists_functionField_hom hψ'.isBirational
  refine Finsupp.ext fun Q' => ?_
  obtain ⟨x, hx⟩ : ∃ x : O.toScheme, ι.hom x = Q'.genericPoint :=
    ⟨ι.inv Q'.genericPoint, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
  have hco : Order.coheight x = 1 := by
    rw [← coheight_of_isIso ι.hom x, hx, Q'.coheight_genericPoint]
  have hP0 : (PrimeDivisor.ofCoheightOne x hco).genericPoint = x :=
    PrimeDivisor.genericPoint_ofCoheightOne x hco
  generalize PrimeDivisor.ofCoheightOne x hco = P0 at hP0
  have hιP0 : ι.hom P0.genericPoint = Q'.genericPoint := by rw [hP0, hx]
  have hR : Mori.RationalMap.transformDivisor ι.hom.toRationalMap
      (DivisorWithCoeffs.restrictOpen O (Mori.RationalMap.transformDivisor ψ D)) Q' =
      DivisorWithCoeffs.restrictOpen O (Mori.RationalMap.transformDivisor ψ D) P0 :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
      ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ι.hom P0 Q').mpr hιP0)
      (fun E' hE' => by
        have h := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ι.hom E' Q').mp
          hE'
        exact PrimeDivisor.genericPoint_injective
          (ι.hom.isOpenEmbedding.injective (h.trans hιP0.symm))) _
  set Q := OpenWeilRestriction.primeDivisorMap O.ι P0 with hQdef
  set Q'' := OpenWeilRestriction.primeDivisorMap O'.ι Q' with hQ''def
  have hQg : Mori.PrimeDivisor.genericPoint Q = O.ι P0.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hQ''g : Mori.PrimeDivisor.genericPoint Q'' = O'.ι Q'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  obtain ⟨P, hP, -, hPu⟩ := hψ.exists_transformPrimeDivisor_eq_some θ hθ Q
  have hP' : Mori.RationalMap.transformPrimeDivisor ψ' P = some Q'' := by
    obtain ⟨g₁, hPd, hg₁⟩ := Mori.RationalMap.definedAt_iff.mp
      (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hP).1
    have hQeq := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP g₁ hg₁ hPd
    haveI : IsDominant g₁.hom :=
      (Scheme.PartialMap.isDominant_toRationalMap_iff g₁).mp (hg₁ ▸ inferInstance)
    have hy : g₁.hom ⟨P.genericPoint, hPd⟩ ∈ g.domain := by
      rw [← hQeq, hQg]
      exact hO P0.genericPoint.2
    obtain ⟨hd, hh⟩ := g₁.exists_comp_hom_apply g _ hPd hy
    have hcomp : (g₁.comp g).toRationalMap = ψ' := by
      subst hg₁ hg
      exact (Scheme.RationalMap.toRationalMap_comp g₁ g).symm.trans hχ
    refine MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (g₁.comp g) hcomp hd ?_
    have h1 : (Z.homOfLE hO ≫ g.hom) P0.genericPoint = (ι.hom ≫ O'.ι) P0.genericPoint := by
      rw [hcomm]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hιP0] at h1
    have hpt : (⟨g₁.hom ⟨P.genericPoint, hPd⟩, hy⟩ : g.domain) = Z.homOfLE hO P0.genericPoint :=
      Subtype.ext ((hQeq.symm.trans hQg).trans (Scheme.homOfLE_apply hO P0.genericPoint).symm)
    rw [hh, hpt, h1, hQ''g]
  obtain ⟨P2, hP2, -, hP2u⟩ := hψ'.exists_transformPrimeDivisor_eq_some θ' hθ' Q''
  have hPP2 : P = P2 := hP2u P hP'
  have hL : Mori.RationalMap.transformDivisor ψ D Q = D P :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hP (fun E' hE' => hPu E' hE') D
  have hL' : Mori.RationalMap.transformDivisor ψ' D Q'' = D P :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hP'
      (fun E' hE' => (hP2u E' hE').trans hPP2.symm) D
  exact hR.trans (hL.trans hL'.symm)

end MMP.BCHM.RationalMap
