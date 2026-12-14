module

public import MMP.AlgebraicGeometry.Divisor.OrderFieldExtension

/-!
# Orders along prime divisors over an open where a morphism is an isomorphism

Let `μ : X' ⟶ X` be a morphism of schemes and `W ⊆ X` an open over which `μ` is an isomorphism,
that is, `μ ∣_ W : μ⁻¹(W) ⟶ W` is an isomorphism. Then `μ` maps `μ⁻¹(W)` onto `W`, the
composite `μ⁻¹(W) ⟶ X' ⟶ X` is an open immersion, and the stalk maps of `μ` at the points of
`μ⁻¹(W)` are isomorphisms. Consequently every prime divisor `Γ` of `X` whose generic point lies
in `W` has a strict transform: a prime divisor `Γ'` of `X'` whose generic point lies over that
of `Γ`.

When `X` and `X'` are integral, locally Noetherian and normal and `μ` is dominant, the local rings
along prime divisors are discrete valuation rings. If the stalk map of `μ` at the generic point of
a prime divisor `P` of `X'` is an isomorphism, then it carries a uniformizer to a uniformizer, so
`ord_P (μ^* g) = ord_Q g` for every rational function `g`, where `Q` is the prime divisor of `X`
whose generic point is the image of that of `P`. Along any prime divisor `Γ` of a normal scheme a
uniformizer of `𝒪_{X,Γ}` has order one.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_mem_preimage`: the stalk maps of `μ` at the
  points of `μ⁻¹(W)` are isomorphisms.
* `AlgebraicGeometry.Scheme.Hom.exists_primeDivisor_genericPoint_of_isIso_morphismRestrict`: the
  strict transform of a prime divisor whose generic point lies in `W`.
* `AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_isIso_stalkMap`: orders along a prime
  divisor at whose generic point `μ` is a local isomorphism are computed on the target.
* `AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_mem_preimage`: the same for prime divisors
  whose generic point lies over `W`.
* `MMP.Mori.PrimeDivisor.ord_algebraMap_of_irreducible`: a uniformizer has order one.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X' X : Scheme.{u}}

/-- If `μ` is an isomorphism over `W`, then `μ⁻¹(W) ⟶ X' ⟶ X` is an open immersion. -/
theorem isOpenImmersion_preimage_ι_comp (μ : X' ⟶ X) (W : X.Opens) [IsIso (μ ∣_ W)] :
    IsOpenImmersion ((μ ⁻¹ᵁ W).ι ≫ μ) := by
  rw [← morphismRestrict_ι]
  infer_instance

/-- If `μ` is an isomorphism over `W`, then every point of `W` is the image of a point of
`μ⁻¹(W)`. -/
theorem exists_mem_preimage_eq_of_isIso_morphismRestrict (μ : X' ⟶ X) (W : X.Opens)
    [IsIso (μ ∣_ W)] {y : X} (hy : y ∈ W) : ∃ a ∈ μ ⁻¹ᵁ W, μ a = y := by
  let y' : W.toScheme := ⟨y, hy⟩
  have hb : (μ ∣_ W) (inv (μ ∣_ W) y') = y' := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  refine ⟨(μ ⁻¹ᵁ W).ι (inv (μ ∣_ W) y'), (inv (μ ∣_ W) y').2, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hb]
  rfl

/-- If `μ` is an isomorphism over `W`, then the stalk maps of `μ` at the points of `μ⁻¹(W)` are
isomorphisms. -/
theorem isIso_stalkMap_of_mem_preimage (μ : X' ⟶ X) (W : X.Opens) [IsIso (μ ∣_ W)] {x : X'}
    (hx : x ∈ μ ⁻¹ᵁ W) : IsIso (μ.stalkMap x) := by
  have := μ.isOpenImmersion_preimage_ι_comp W
  let x' : (μ ⁻¹ᵁ W).toScheme := ⟨x, hx⟩
  have hι := IsOpenImmersion.instIsIsoCommRingCatStalkMap (μ ⁻¹ᵁ W).ι x'
  have hcomp : IsIso (μ.stalkMap ((μ ⁻¹ᵁ W).ι x') ≫ (μ ⁻¹ᵁ W).ι.stalkMap x') := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact IsOpenImmersion.instIsIsoCommRingCatStalkMap _ x'
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((μ ⁻¹ᵁ W).ι.stalkMap x') hι hcomp

/-- **Strict transform over an isomorphism locus.** If `μ` is an isomorphism over `W` and the
generic point of the prime divisor `Γ` of `X` lies in `W`, then some prime divisor `Γ'` of `X'`
has its generic point in `μ⁻¹(W)`, mapped by `μ` to the generic point of `Γ`. -/
theorem exists_primeDivisor_genericPoint_of_isIso_morphismRestrict (μ : X' ⟶ X) (W : X.Opens)
    [IsIso (μ ∣_ W)] (Γ : MMP.Mori.PrimeDivisor X) (hΓ : Γ.genericPoint ∈ W) :
    ∃ Γ' : MMP.Mori.PrimeDivisor X', Γ'.genericPoint ∈ μ ⁻¹ᵁ W ∧
      μ Γ'.genericPoint = Γ.genericPoint := by
  obtain ⟨a, haW, hμa⟩ := μ.exists_mem_preimage_eq_of_isIso_morphismRestrict W hΓ
  have := μ.isOpenImmersion_preimage_ι_comp W
  let x : (μ ⁻¹ᵁ W).toScheme := ⟨a, haW⟩
  have hcoh : Order.coheight a = 1 := by
    have h1 := coheight_eq_of_isOpenImmersion (x := x) ((μ ⁻¹ᵁ W).ι ≫ μ)
    have h2 := coheight_eq_of_isOpenImmersion (x := x) (μ ⁻¹ᵁ W).ι
    change Order.coheight (μ a) = _ at h1
    change Order.coheight a = _ at h2
    rw [h2, ← h1, hμa, Γ.coheight_genericPoint]
  have hg : MMP.Mori.PrimeDivisor.genericPoint (PrimeDivisor.ofCoheightOne a hcoh) = a :=
    PrimeDivisor.genericPoint_ofCoheightOne a hcoh
  exact ⟨.ofCoheightOne a hcoh, hg.symm ▸ haW, hg.symm ▸ hμa⟩

/-- A stalk map which is an isomorphism, precomposed with the identity specialization map, sends
irreducible elements to irreducible elements. -/
private theorem irreducible_stalkMap_stalkSpecializes (μ : X' ⟶ X) {a : X'}
    [IsIso (μ.stalkMap a)] {y : X} (hy : μ a = y) (hsp : μ a ⤳ y) {t : X.presheaf.stalk y}
    (ht : Irreducible t) :
    Irreducible ((μ.stalkMap a).hom ((X.presheaf.stalkSpecializes hsp).hom t)) := by
  subst hy
  have h1 : X.presheaf.stalkSpecializes hsp = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  rw [h1]
  exact (MulEquiv.irreducible_iff
    (asIso (μ.stalkMap a)).commRingCatIsoToRingEquiv.toMulEquiv).mpr ht

/-- **Orders along a local isomorphism.** Let `μ : X' ⟶ X` be a dominant morphism of integral,
locally Noetherian, normal schemes, `P` a prime divisor of `X'` at whose generic point the stalk
map of `μ` is an isomorphism, and `Q` the prime divisor of `X` with generic point
`μ(ξ_P)`. Then `ord_P (μ^* g) = ord_Q g` for every rational function `g` on `X`. -/
theorem ord_functionFieldMap_of_isIso_stalkMap [IsIntegral X] [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X']
    [AlgebraicGeometry.IsNormal X'] (μ : X' ⟶ X)
    [IsDominant μ] (P : MMP.Mori.PrimeDivisor X') [IsIso (μ.stalkMap P.genericPoint)]
    (Q : MMP.Mori.PrimeDivisor X) (hQ : Q.genericPoint = μ P.genericPoint)
    (g : X.functionField) :
    X'.ord (AlgebraicGeometry.functionFieldMap μ g) P.genericPoint = X.ord g Q.genericPoint :=
  have hsp : μ P.genericPoint ⤳ Q.genericPoint := hQ ▸ specializes_rfl
  μ.ord_functionFieldMap_of_irreducible P Q hsp
    (fun _ => irreducible_stalkMap_stalkSpecializes μ hQ.symm hsp) g

/-- **Orders over an isomorphism locus.** Let `μ : X' ⟶ X` be a dominant morphism of integral,
locally Noetherian, normal schemes which is an isomorphism over `W`, `P` a prime divisor of `X'`
with generic point in `μ⁻¹(W)` and `Q` the prime divisor of `X` with generic point `μ(ξ_P)`. Then
`ord_P (μ^* g) = ord_Q g` for every rational function `g` on `X`. -/
theorem ord_functionFieldMap_of_mem_preimage [IsIntegral X] [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X']
    [AlgebraicGeometry.IsNormal X'] (μ : X' ⟶ X) [IsDominant μ]
    (W : X.Opens) [IsIso (μ ∣_ W)] (P : MMP.Mori.PrimeDivisor X')
    (hP : P.genericPoint ∈ μ ⁻¹ᵁ W) (Q : MMP.Mori.PrimeDivisor X)
    (hQ : Q.genericPoint = μ P.genericPoint) (g : X.functionField) :
    X'.ord (AlgebraicGeometry.functionFieldMap μ g) P.genericPoint = X.ord g Q.genericPoint :=
  have := μ.isIso_stalkMap_of_mem_preimage W hP
  μ.ord_functionFieldMap_of_isIso_stalkMap P Q hQ g

end AlgebraicGeometry.Scheme.Hom

namespace MMP.Mori.PrimeDivisor

open AlgebraicGeometry

/-- On a locally Noetherian normal integral scheme, a uniformizer of the discrete valuation ring
`𝒪_{X,Γ}` has order one along the prime divisor `Γ`. -/
theorem ord_algebraMap_of_irreducible {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (Γ : PrimeDivisor X) {ϖ : Γ.localRing} (hϖ : Irreducible ϖ) :
    X.ord (algebraMap Γ.localRing X.functionField ϖ) Γ.genericPoint = 1 := by
  have := Γ.isDiscreteValuationRing_localRing
  rw [Scheme.ord_eq_iff Γ.coheight_genericPoint
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖ.ne_zero)]
  exact Ring.ordFrac_irreducible hϖ

end MMP.Mori.PrimeDivisor
