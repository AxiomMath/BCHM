module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.Representatives

/-!
# Local rings along divisors not contracted by a birational contraction

Let `ψ : X ⤏ Z` be a birational contraction over a scheme `U`, and let `θ : k(Z) → k(X)` be the
isomorphism of function fields induced by `ψ`. For a prime divisor `P` of `X`, write `𝒪_{X,P}` for
the local ring of `X` at the generic point of `P`, a subring of `k(X)`. If the push-forward `ψ_* P`
is a prime divisor `Q` of `Z` (rather than zero), then `θ` restricts to an isomorphism
`𝒪_{Z,Q} ≅ 𝒪_{X,P}`.

The rational map `ψ` is defined at the generic point of `P` and sends it to the generic point of
`Q`, so `θ` maps `𝒪_{Z,Q}` into `𝒪_{X,P}`. Since `𝒪_{Z,Q}` is a discrete valuation ring of `k(Z)`
and `θ` is an isomorphism, the image `θ(𝒪_{Z,Q})` is a valuation ring of `k(X)`; it lies in the
proper subring `𝒪_{X,P}` of `k(X)`, so the two are equal.

## Main results

* `RationalMap.IsBirationalContractionOver.exists_ringEquiv_localRing`: if `ψ_* P = Q`, there is a
  ring isomorphism `𝒪_{Z,Q} ≃+* 𝒪_{X,P}` which agrees with `θ : k(Z) → k(X)` after embedding both
  local rings in their function fields.

## Implementation notes

The push-forward `ψ_* P` of a prime divisor is `Mori.RationalMap.transformPrimeDivisor ψ P`, an
element of `Option (PrimeDivisor Z)`; the condition `ψ_* P ≠ 0` with `ψ_* P = Q` is
`transformPrimeDivisor ψ P = some Q`.

The isomorphism `θ : k(Z) → k(X)` induced by `ψ` is encoded by requiring that `Spec θ`, followed by
the generic point `Spec k(Z) ⟶ Z`, is the restriction `Spec k(X) ⟶ Z` of `ψ` to the generic point;
at most one ring map `θ` has this property. The local rings `𝒪_{X,P}` and `𝒪_{Z,Q}` are the stalks
`Mori.PrimeDivisor.localRing`, embedded in their function fields by `algebraMap`.

[BCHM], §6 takes `X` and `Z` to be normal varieties. `exists_ringEquiv_localRing` assumes only that
`X` is integral and that `Z` is integral, locally Noetherian and normal, so that `𝒪_{Z,Q}` is a
discrete valuation ring.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §6
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsBirationalContractionOver

section Helpers

open MMP.Mori TopologicalSpace

/-- If `φ_* P = Q`, then `θ(𝒪_{Y,Q}) ⊆ 𝒪_{X,P}` inside `k(X)`. -/
private theorem map_range_le {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {φ : X.RationalMap Y} (hh : RationalMap.IsBirational φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hPQ : Mori.RationalMap.transformPrimeDivisor φ P = some Q) :
    (algebraMap Q.localRing Y.functionField).range.map θ ≤
      (algebraMap P.localRing X.functionField).range := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨N, hηN, s, rfl⟩ := Y.presheaf.germ_exist (x := Q.genericPoint) a
  have hsupp := Mori.RationalMap.support_transformPrimeDivisor hPQ
  have hηQ : Q.genericPoint ∈
      ((Mori.RationalMap.transform φ P.idealSheaf.support : Closeds Y) : Set Y) := by
    rw [← hsupp, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hcl : (N : Set Y) ∩ (⋃ g : {g : X.PartialMap Y // g.toRationalMap = φ},
      g.1.hom '' (g.1.domain.ι ⁻¹' (P.idealSheaf.support : Set X))) |>.Nonempty := by
    have := hηQ
    unfold Mori.RationalMap.transform at this
    rw [TopologicalSpace.Closeds.coe_closure, mem_closure_iff] at this
    exact this N N.2 hηN
  obtain ⟨y, hyN, hyU⟩ := hcl
  rw [Set.mem_iUnion] at hyU
  obtain ⟨⟨g, hg⟩, p, hp, rfl⟩ := hyU
  haveI : IsDominant g.hom := hh.isDominant_hom g hg
  have hspP : P.genericPoint ⤳ p.1 := by
    have : p.1 ∈ P.support := hp
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
    exact specializes_iff_mem_closure.mpr this
  have hP : P.genericPoint ∈ g.domain := hspP.mem_open g.domain.2 p.2
  let x : g.domain.toScheme := ⟨P.genericPoint, hP⟩
  have h1 : x ⤳ p :=
    (g.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := p) (x := x)).mp hspP
  have hx : x ∈ g.domain.ι ⁻¹' (P.idealSheaf.support : Set X) := by
    change g.domain.ι x ∈ P.support
    rw [Scheme.Opens.ι_apply, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hηz : Q.genericPoint ⤳ g.hom x := by
    have := Mori.RationalMap.image_subset_transform g hg P.idealSheaf.support ⟨x, hx, rfl⟩
    rw [← hsupp, AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
    exact specializes_iff_mem_closure.mpr this
  have hzN : g.hom x ∈ N := (h1.map g.hom.continuous).mem_open N.2 (show g.hom p ∈ N from hyN)
  have ha : (Y.presheaf.germ N Q.genericPoint hηN).hom s =
      (Y.presheaf.stalkSpecializes hηz).hom ((Y.presheaf.germ N (g.hom x) hzN).hom s) := by
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  rw [ha, Mori.algebraMap_stalkSpecializes]
  haveI : Nonempty g.domain := ⟨x⟩
  haveI : IsDominant g.domain.ι := Scheme.Opens.isDominant_ι_of_nonempty _
  have hbij : Function.Bijective (functionFieldMap g.domain.ι) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion g.domain.ι ⊤ ⟨⟨_, hP⟩, trivial⟩
  haveI : IsIso (g.domain.ι.stalkMap x) := inferInstance
  have core : ∀ y : X, g.domain.ι x = y →
      θ (algebraMap (Y.presheaf.stalk (g.hom x)) Y.functionField
        ((Y.presheaf.germ N (g.hom x) hzN).hom s)) ∈
        (algebraMap (X.presheaf.stalk y) X.functionField).range := by
    intro y hy
    subst hy
    refine ⟨(inv (g.domain.ι.stalkMap x)).hom
      ((g.hom.stalkMap x).hom ((Y.presheaf.germ N (g.hom x) hzN).hom s)), hbij.1 ?_⟩
    rw [MMP.Mori.functionFieldMap_algebraMap_stalk g.domain.ι x,
      MMP.Mori.RationalMap.functionFieldMap_domain_ι_apply θ hθ g hg,
      MMP.Mori.functionFieldMap_algebraMap_stalk g.hom x]
    congr 1
    change (inv (g.domain.ι.stalkMap x) ≫ g.domain.ι.stalkMap x).hom _ = _
    simp
  exact core P.genericPoint rfl

/-- The image of the local ring at the generic point of a prime divisor in the function field is a
proper subring. -/
private theorem exists_not_mem_range_localRing {X : Scheme.{u}} [IsIntegral X]
    (P : Mori.PrimeDivisor X) :
    ∃ z : X.functionField, z ∉ (algebraMap P.localRing X.functionField).range := by
  by_contra! h
  have hfield : IsField P.localRing := by
    refine ⟨exists_pair_ne _, mul_comm, fun {a} ha => ?_⟩
    obtain ⟨b, hb⟩ := h ((algebraMap P.localRing X.functionField a)⁻¹)
    refine ⟨b, ?_⟩
    apply IsFractionRing.injective P.localRing X.functionField
    rw [map_mul, hb, map_one]
    exact mul_inv_cancel₀
      ((map_ne_zero_iff _ (IsFractionRing.injective P.localRing X.functionField)).mpr ha)
  have h0 := ringKrullDim_eq_zero_of_isField hfield
  have h1 : ringKrullDim P.localRing = 1 := by
    change ringKrullDim (X.presheaf.stalk P.genericPoint) = 1
    rw [ringKrullDim_stalk_eq_coheight, P.coheight_genericPoint]
    rfl
  rw [h0] at h1
  exact absurd h1 (by norm_num)

/-- If `φ_* P = Q`, then `θ` maps `𝒪_{Y,Q} ⊆ k(Y)` onto `𝒪_{X,P} ⊆ k(X)`. -/
private theorem map_range_eq {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] {φ : X.RationalMap Y}
    (hh : RationalMap.IsBirational φ) (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hPQ : Mori.RationalMap.transformPrimeDivisor φ P = some Q) :
    (algebraMap Q.localRing Y.functionField).range.map θ =
      (algebraMap P.localRing X.functionField).range := by
  refine le_antisymm (map_range_le hh θ hθ hPQ) ?_
  haveI := Q.isDiscreteValuationRing_localRing
  exact IsDiscreteValuationRing.subring_le_map_range_algebraMap (O := Q.localRing) θ
    (hh.surjective_of_fromFunctionField_eq θ hθ) _
    (fun a => map_range_le hh θ hθ hPQ ⟨_, ⟨a, rfl⟩, rfl⟩) (exists_not_mem_range_localRing P)

end Helpers

/-- **Local rings along a non-contracted divisor.** Let `ψ : X ⤏ Z` be a birational contraction
over `U`, with `X` integral and `Z` integral, locally Noetherian and normal, and let
`θ : k(Z) → k(X)` be the identification of function fields induced by `ψ`. If a prime divisor `P`
of `X` has push-forward `ψ_* P = Q` a prime divisor of `Z`, then there is a ring isomorphism
`𝒪_{Z,Q} ≃+* 𝒪_{X,P}` compatible with `θ`. -/
@[mmp "lem_bnv_model_local_ring"]
public theorem exists_ringEquiv_localRing {X Z U : Scheme.{u}}
    [IsIntegral X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    {π : X ⟶ U} {πZ : Z ⟶ U} {ψ : X.RationalMap Z} (hψ : IsBirationalContractionOver π πZ ψ)
    (θ : Z.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) =
      ψ.fromFunctionField)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Z}
    (hPQ : Mori.RationalMap.transformPrimeDivisor ψ P = some Q) :
    ∃ e : Q.localRing ≃+* P.localRing, ∀ a : Q.localRing,
      algebraMap P.localRing X.functionField (e a) =
        θ (algebraMap Q.localRing Z.functionField a) := by
  have hr := map_range_eq hψ.isBirational θ hθ hPQ
  have hinjP : Function.Injective (algebraMap P.localRing X.functionField) :=
    IsFractionRing.injective _ _
  have hinjQ : Function.Injective (algebraMap Q.localRing Z.functionField) :=
    IsFractionRing.injective _ _
  have hmem : ∀ a : Q.localRing, ∃ b : P.localRing,
      algebraMap P.localRing X.functionField b = θ (algebraMap Q.localRing Z.functionField a) := by
    intro a
    have : θ (algebraMap Q.localRing Z.functionField a) ∈
        (algebraMap P.localRing X.functionField).range := by
      rw [← hr]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
    exact this
  choose g hg using hmem
  let f : Q.localRing →+* P.localRing :=
    { toFun := g
      map_one' := hinjP (by rw [hg, map_one, map_one, map_one])
      map_mul' := fun a b => hinjP (by rw [hg, map_mul, map_mul, map_mul, hg, hg])
      map_zero' := hinjP (by rw [hg, map_zero, map_zero, map_zero])
      map_add' := fun a b => hinjP (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  have hf : ∀ a, algebraMap P.localRing X.functionField (f a) =
      θ (algebraMap Q.localRing Z.functionField a) := hg
  refine ⟨RingEquiv.ofBijective f ⟨fun a b hab => ?_, fun b => ?_⟩, hf⟩
  · apply hinjQ
    apply θ.injective
    rw [← hf, ← hf, hab]
  · have : algebraMap P.localRing X.functionField b ∈
        (algebraMap Q.localRing Z.functionField).range.map θ := by
      rw [hr]; exact ⟨b, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := this
    exact ⟨a, hinjP (by rw [hf, ha])⟩

end MMP.BCHM.RationalMap.IsBirationalContractionOver
