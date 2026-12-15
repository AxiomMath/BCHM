module
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.DivisorOver
public import MMP.AlgebraicGeometry.Morphisms.OpenSubschemeFunctionField

/-!
# Transport of centres along a local isomorphism

Let `φ : X ⤏ Y` be a rational map of integral schemes, `Y` separated over a field `k`, and
identify the function fields through `φ`. Let `O ⊆ X` and `O' ⊆ Y` be open subsets such that
`φ` is defined on `O` and restricts to an isomorphism `ι : O ≅ O'`, and let `ν` be a divisor of
`k(X)` with nonempty centre on `X` and on `Y`. If the generic point `x` of `Center_X(ν)` lies in
`O`, then `ι(x)` is the generic point of `Center_Y(ν)`.

Indeed `ι` identifies `𝒪_{Y,ι(x)}` with `𝒪_{X,x}` inside the common function field, so the
valuation ring of `ν`, which dominates `𝒪_{X,x}`, dominates `𝒪_{Y,ι(x)}`; the generic point of
`Center_Y(ν)` is the only point of the separated `Y` whose local ring it dominates.

## Main results

* `ProperDivisorOver.isGenericPoint_center_of_restrict_eq_iso`: `ι(x)` is the generic point of
  `Center_Y(ν)`.

## Implementation notes

The identification of function fields is a ring map `θ : k(Y) → k(X)` such that `Spec θ`,
followed by the generic point `Spec k(Y) ⟶ Y`, is the restriction of `φ` to the generic point of
`X`. That `φ` is defined on `O` and restricts there to `ι` is the existence of a representative of
`φ` whose domain contains `O` and whose restriction to `O` is `ι` followed by the inclusion of
`O'`.

A divisor `ν` of `k(X)` with nonempty centre on `X` and on `Y` is given by divisors `D` over `X`
and `E` over `Y` (`ProperDivisorOver`) with `ord_D = ν` and `ord_E = ν ∘ θ`; the centres are
`D.center` and `E.center`. The centre of a valuation does not depend on the divisor realizing it,
so the statement is for any such `D` and `E`.

In [BCHM] `φ` is birational and `X`, `Y` are normal varieties. The argument only uses that `X`
and `Y` are integral and that `Y` is separated over `k`; birationality of `φ` follows from the
isomorphism `ι` on the nonempty open `O`. The statement is made under these hypotheses.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.ProperDivisorOver

/-- **Transport of centres along a local isomorphism.** Let `φ : X ⤏ Y` be a rational map of
integral `k`-schemes with `Y` separated over `k`, with `θ : k(Y) → k(X)` the induced map of
function fields, and suppose a representative of `φ` is defined on an open `O ⊆ X` and restricts
there to an isomorphism `ι : O ≅ O'` onto an open `O' ⊆ Y`. Let `D` be a divisor over `X` and `E`
a divisor over `Y` realizing the same divisor `ν = ord_D` of the function field, `ord_E = ν ∘ θ`.
If the generic point `x` of `Center_X(ν)` lies in `O`, then `ι(x)` is the generic point of
`Center_Y(ν)`. -/
@[mmp "lem_bcv_scaling_centre_transport"]
public theorem isGenericPoint_center_of_restrict_eq_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y]
    [IsSeparated sY] {φ : X.RationalMap Y} (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {O : X.Opens} {O' : Y.Opens} (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    (D : ProperDivisorOver k sX) (E : ProperDivisorOver k sY)
    (hDE : E.valuation = D.valuation.comap θ)
    {x : X} (hx : IsGenericPoint x (D.center : Set X)) (hxO : x ∈ O) :
    IsGenericPoint (O'.ι (ι.hom ⟨x, hxO⟩)) (E.center : Set Y) := by
  obtain ⟨g, hg, hO, hgO⟩ := hι
  have hηO : genericPoint X ∈ O := (genericPoint_specializes x).mem_open O.2 hxO
  have hηg : genericPoint X ∈ g.domain := hO hηO
  haveI : Nonempty O := ⟨⟨x, hxO⟩⟩
  haveI : IsDominant O.ι := Opens.isDominant_ι_of_nonempty O
  haveI : IsDominant (ι.hom ≫ O'.ι) :=
    ⟨(ι.hom ≫ O'.ι).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨⟨x, hxO⟩, rfl⟩⟩⟩
  have hθf : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      O.fromSpecStalkOfMem (genericPoint X) hηO ≫ (ι.hom ≫ O'.ι) := by
    rw [hθ, ← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
    have h1 : O.fromSpecStalkOfMem (genericPoint X) hηO ≫ X.homOfLE hO =
        g.domain.fromSpecStalkOfMem (genericPoint X) hηg := by
      rw [← cancel_mono g.domain.ι]
      simp
    rw [← hgO, ← Category.assoc, h1]
    rfl
  have hbW := functionFieldMap_ι_comp_eq θ O hηO (ι.hom ≫ O'.ι) hθf
  set x₀ : O.toScheme := ⟨x, hxO⟩
  have key : ∀ a : Y.presheaf.stalk ((ι.hom ≫ O'.ι) x₀), ∃ c : X.presheaf.stalk (O.ι x₀),
      θ (algebraMap _ Y.functionField a) = algebraMap _ X.functionField c ∧
        (a ∈ IsLocalRing.maximalIdeal _ → c ∈ IsLocalRing.maximalIdeal _) := by
    intro a
    obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (O.ι.stalkMap x₀)).2
      ((((ι.hom ≫ O'.ι).stalkMap x₀).hom) a)
    refine ⟨c, ?_, fun ha => ?_⟩
    · apply (functionFieldMap O.ι).injective
      have h1 := congrArg (fun φ => φ (algebraMap _ Y.functionField a)) hbW
      simp only [RingHom.comp_apply] at h1
      rw [h1, MMP.Mori.functionFieldMap_algebraMap_stalk (ι.hom ≫ O'.ι) x₀ a,
        MMP.Mori.functionFieldMap_algebraMap_stalk O.ι x₀ c, hc]
    · have hb : (((ι.hom ≫ O'.ι).stalkMap x₀).hom) a ∈
          IsLocalRing.maximalIdeal (O.toScheme.presheaf.stalk x₀) :=
        (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
          (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_of_map_unit _ _ hu)
      exact (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
        (IsLocalRing.mem_maximalIdeal _).1 hb (hc ▸ hu.map (O.ι.stalkMap x₀).hom)
  have hD : (D.center : Set X) = closure {D.f D.E.genericPoint} := by
    rw [center_eq_toDivisorOver_center]
    exact D.toDivisorOver.center_eq_closure_genericPoint
  have hE : (E.center : Set Y) = closure {E.f E.E.genericPoint} := by
    rw [center_eq_toDivisorOver_center]
    exact E.toDivisorOver.center_eq_closure_genericPoint
  have hxD : x = D.f D.E.genericPoint :=
    hx.eq (by rw [hD]; exact isGenericPoint_closure)
  have hy : O'.ι (ι.hom x₀) = E.f E.E.genericPoint := by
    refine MMP.Positivity.DivisorOver.eq_of_dominates sY E.valuation
      (x := O'.ι (ι.hom x₀)) (x' := E.f E.E.genericPoint) (fun a => ?_) (fun a ha => ?_)
      (MMP.Positivity.DivisorOver.valuation_algebraMap_le_one E.toDivisorOver _ rfl)
      (MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one E.toDivisorOver _ rfl)
    · obtain ⟨c, hc, -⟩ := key a
      rw [hDE, Valuation.comap_apply]
      exact (congrArg D.valuation hc).trans_le
        (MMP.Positivity.DivisorOver.valuation_algebraMap_le_one D.toDivisorOver (O.ι x₀) hxD c)
    · obtain ⟨c, hc, hcm⟩ := key a
      rw [hDE, Valuation.comap_apply]
      exact (congrArg D.valuation hc).trans_lt
        (MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one D.toDivisorOver (O.ι x₀) hxD c
          (hcm ha))
  rw [hy, hE]
  exact isGenericPoint_closure

end MMP.Flips.ProperDivisorOver
