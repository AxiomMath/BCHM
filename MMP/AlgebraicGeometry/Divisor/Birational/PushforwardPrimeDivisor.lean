module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.Representatives

/-!
# Prime divisors under a birational contraction

Let `φ : X ⤏ Y` be a birational contraction over `U` and `Q` a prime divisor of `Y`. Since `Q` is
not `φ⁻¹`-exceptional, `Q = φ_* P` for a prime divisor `P` of `X`. The map `φ` is defined at the
generic point of `P` and sends it to the generic point of `Q`, so it induces a local homomorphism
`𝒪_{Y,Q} → 𝒪_{X,P}` compatible with the identification `k(Y) ≅ k(X)`; as `𝒪_{Y,Q}` is a valuation
ring of the common function field, the two local rings coincide. Finally `P` is the only prime
divisor of `X` with `φ_* P = Q`: the local ring of any such `P'` is the same valuation ring
`𝒪_{Y,Q}`, which dominates the local rings of `X` at the generic points of `P` and `P'`, and by the
valuative criterion of separatedness these generic points agree.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.exists_transformPrimeDivisor_eq_some`: every
  prime divisor `Q` of `Y` is `φ_* P` for a unique prime divisor `P` of `X`, and
  `𝒪_{X,P} = 𝒪_{Y,Q}` inside the common function field.

## Implementation notes

The push-forward `φ_* P` of a prime divisor is `Mori.RationalMap.transformPrimeDivisor φ P`, an
element of `Option (PrimeDivisor Y)`; `φ_* P = Q` is `transformPrimeDivisor φ P = some Q`.

The identification `k(Y) ≅ k(X)` through `φ` is a ring map `θ : k(Y) → k(X)` such that `Spec θ`,
followed by the generic point `Spec k(Y) ⟶ Y`, is the restriction `Spec k(X) ⟶ Y` of `φ` to the
generic point; this determines `θ`. The local rings are the stalks `Mori.PrimeDivisor.localRing`,
embedded in the function fields by `algebraMap`, and their equality is the equality of the image of
`𝒪_{Y,Q}` under `θ` with `𝒪_{X,P}`.

In [BCHM], §3, `X` and `Y` are normal varieties. Here `X` is only assumed integral and separated
(for the uniqueness of `P`), and `Y` integral, locally Noetherian and normal (so that `𝒪_{Y,Q}` is
a discrete valuation ring). The target `Y` is not assumed separated, so a representative of `φ`
need not be determined by its value at the generic point of `P`. The inclusion
`θ(𝒪_{Y,Q}) ⊆ 𝒪_{X,P}` is instead obtained from the definition of `φ_* P` as the closure of the
images of `P` under all representatives: every neighbourhood of the generic point of `Q` contains
the image of the generic point of `P` under some representative. A local ring of `X` which is not a
field and contains the discrete valuation ring `θ(𝒪_{Y,Q})` of the field `k(X)` is equal to it.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsBirationalContractionOver

section Helpers

open MMP.Mori TopologicalSpace

/-- If `φ_* P = Q`, then `θ(𝒪_{Y,Q}) ⊆ 𝒪_{X,P}` inside `k(X)`. Every neighbourhood of the generic
point of `Q` contains the image of the generic point of `P` under some representative of `φ`. -/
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

/-- The local ring at the generic point of a prime divisor is not a field, so its image in the
function field is a proper subring. -/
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

/-- **Local rings at a divisor and at its push-forward.** If `φ_* P = Q`, then `θ` maps
`𝒪_{Y,Q} ⊆ K(Y)` onto `𝒪_{X,P} ⊆ K(X)`. -/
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

/-- **Prime divisors under a birational contraction.** Let `φ : X ⤏ Y` be a birational
contraction over `U`, with `X` integral and separated and `Y` integral, locally Noetherian and
normal, and let `θ : k(Y) → k(X)` be the identification of function fields induced by `φ`. Every
prime divisor `Q` of `Y` is the push-forward `φ_* P` of a prime divisor `P` of `X` with
`𝒪_{X,P} = θ(𝒪_{Y,Q})`, and `P` is the only prime divisor of `X` with `φ_* P = Q`. -/
@[mmp "lem_bcv_poly_pushforward_prime"]
public theorem exists_transformPrimeDivisor_eq_some {X Y U : Scheme.{u}}
    [IsIntegral X] [X.IsSeparated] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (Q : Mori.PrimeDivisor Y) :
    ∃ P : Mori.PrimeDivisor X, Mori.RationalMap.transformPrimeDivisor φ P = some Q ∧
      (algebraMap Q.localRing Y.functionField).range.map θ =
        (algebraMap P.localRing X.functionField).range ∧
      ∀ P' : Mori.PrimeDivisor X, Mori.RationalMap.transformPrimeDivisor φ P' = some Q →
        P' = P := by
  obtain ⟨P, hP⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
    by_contra hcon
    exact hφ.not_isInverseExceptional Q fun P hP => hcon ⟨P, hP⟩
  refine ⟨P, hP, map_range_eq hφ.isBirational θ hθ hP, fun P' hP' => ?_⟩
  haveI := Q.isDiscreteValuationRing_localRing
  have hsurj := hφ.isBirational.surjective_of_fromFunctionField_eq θ hθ
  let R : ValuationSubring X.functionField :=
    { toSubring := (algebraMap Q.localRing Y.functionField).range.map θ
      mem_or_inv_mem' := fun z => by
        obtain ⟨y, rfl⟩ := hsurj z
        rcases ValuationRing.isInteger_or_isInteger Q.localRing y with h | h
        · exact Or.inl ⟨y, h, rfl⟩
        · exact Or.inr ⟨y⁻¹, h, by rw [map_inv₀]⟩ }
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (MMP.Flips.eq_of_range_algebraMap_stalk_eq R (map_range_eq hφ.isBirational θ hθ hP').symm
      (map_range_eq hφ.isBirational θ hθ hP).symm)

end MMP.BCHM.RationalMap.IsBirationalContractionOver
