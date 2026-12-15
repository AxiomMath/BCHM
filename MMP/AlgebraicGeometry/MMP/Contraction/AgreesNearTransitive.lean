module
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearStrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialIsoOfOpens

/-!
# Agreement of birational contractions near a divisor is transitive

Let `ψ : X.RationalMap Z`, `ψ₁ : X.RationalMap Z₁` and `ψ₂ : X.RationalMap Z₂` be birational
contractions over `U` of normal varieties, and `D` a divisor on `X`. If `ψ₁` and `ψ₂` both agree
with `ψ` near `D`, in the sense of `BCHM.RationalMap.AgreesNear`, then `ψ₂` agrees with `ψ₁` near
`D`.

## Main results

* `BCHM.RationalMap.AgreesNear.symm_trans`: if `ψ₁` and `ψ₂` agree with `ψ` near `D`, then `ψ₂`
  agrees with `ψ₁` near `D`.

## Implementation notes

The divisor `D : DivisorWithCoeffs R X` has coefficients in an arbitrary additive commutative
monoid `R`; agreement near a prime divisor `S : Mori.PrimeDivisor X` is the case
`D = Finsupp.single S 1`. The scheme `X` is integral and separated, and `Z`, `Z₁` and `Z₂` are
integral, separated, locally Noetherian and normal.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

/-- If `ψ'` agrees with `ψ` near `D`, every point of `Supp (ψ'_* D)` is the image under `ι` of a
point of `O` lying over `Supp (ψ_* D)`. -/
private theorem exists_mem_supp_of_mem_supp
    {X Z Z' U : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    [IsIntegral Z] [Z.IsSeparated] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral Z'] [Z'.IsSeparated] [IsLocallyNoetherian Z'] [IsNormal Z']
    {π : X ⟶ U} {πZ : Z ⟶ U} {πZ' : Z' ⟶ U}
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    (hψ : IsBirationalContractionOver π πZ ψ) (hψ' : IsBirationalContractionOver π πZ' ψ')
    {χ : Z.RationalMap Z'} (hχ : ψ.comp χ = ψ')
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {O : Z.Opens} {O' : Z'.Opens}
    (hO : ((Mori.RationalMap.transformDivisor ψ D).supp : Set Z) ⊆ O)
    (hO' : ((Mori.RationalMap.transformDivisor ψ' D).supp : Set Z') ⊆ O')
    (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    (y : Z') (hy : y ∈ (Mori.RationalMap.transformDivisor ψ' D).supp) :
    ∃ x : O.toScheme, O.ι x ∈ (Mori.RationalMap.transformDivisor ψ D).supp ∧
      O'.ι (ι.hom x) = y := by
  obtain ⟨τ, j, j', hj, hj', hτ⟩ :=
    exists_iso_suppScheme_transformDivisor_of_comp_eq hψ hψ' hχ D hO hO' ι hι
  have hy' : y ∈ Set.range (DivisorWithCoeffs.suppIdeal
      (Mori.RationalMap.transformDivisor ψ' D)).subschemeι := by
    rwa [DivisorWithCoeffs.range_suppIdeal_subschemeι]
  obtain ⟨b, rfl⟩ := hy'
  refine ⟨j (τ.inv b), ?_, ?_⟩
  · have : O.ι (j (τ.inv b)) = (DivisorWithCoeffs.suppIdeal
        (Mori.RationalMap.transformDivisor ψ D)).subschemeι (τ.inv b) := by
      rw [← hj]; rfl
    rw [this, ← SetLike.mem_coe, ← DivisorWithCoeffs.range_suppIdeal_subschemeι]
    exact Set.mem_range_self _
  · have h1 : ι.hom (j (τ.inv b)) = j' b := by
      have := congrArg (fun f => f (τ.inv b)) hτ
      simp only [Scheme.Hom.comp_apply] at this
      rw [← this]
      have : τ.hom (τ.inv b) = b := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      rw [this]
    rw [h1, ← hj']; rfl

private theorem isDominant_of_isInverse_left {X Y : Scheme.{u}} {f : X.RationalMap Y}
    {h : Y.RationalMap X} (H : Mori.RationalMap.IsInverse f h) : f.IsDominant := by
  obtain ⟨e, rfl, -⟩ := H
  exact e.isDominant_toRationalMap

private theorem comp_eq_id_of_isInverse {X Y : Scheme.{u}} [IsIntegral X] [Nonempty Y]
    {f : X.RationalMap Y} {h : Y.RationalMap X} [f.IsDominant]
    (H : Mori.RationalMap.IsInverse f h) : f.comp h = Scheme.RationalMap.id X := by
  obtain ⟨e, rfl, rfl⟩ := H
  exact e.toRationalMap_comp_symm_toRationalMap

/-- **Agreement is transitive.** Let `ψ : X.RationalMap Z`, `ψ₁ : X.RationalMap Z₁` and
`ψ₂ : X.RationalMap Z₂` be birational contractions over `U`. If `ψ₁` and `ψ₂` agree with `ψ` near a
divisor `D`, then `ψ₂` agrees with `ψ₁` near `D`. -/
@[mmp "lem_bnv_agree_transitive"]
public theorem AgreesNear.symm_trans
    {X Z Z₁ Z₂ U : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    [IsIntegral Z] [Z.IsSeparated] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral Z₁] [Z₁.IsSeparated] [IsLocallyNoetherian Z₁] [IsNormal Z₁]
    [IsIntegral Z₂] [Z₂.IsSeparated] [IsLocallyNoetherian Z₂] [IsNormal Z₂]
    {π : X ⟶ U} {πZ : Z ⟶ U} {πZ₁ : Z₁ ⟶ U} {πZ₂ : Z₂ ⟶ U}
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ₁ : X.RationalMap Z₁} [ψ₁.IsDominant]
    {ψ₂ : X.RationalMap Z₂}
    (hψ : IsBirationalContractionOver π πZ ψ) (hψ₁ : IsBirationalContractionOver π πZ₁ ψ₁)
    (hψ₂ : IsBirationalContractionOver π πZ₂ ψ₂)
    {R : Type*} [AddCommMonoid R] {D : DivisorWithCoeffs R X}
    (h₁ : AgreesNear ψ ψ₁ D) (h₂ : AgreesNear ψ ψ₂ D) :
    AgreesNear ψ₁ ψ₂ D := by
  classical
  obtain ⟨χ₁, hχ₁, O₁, O₁', hS₁, hS₁', ι₁, g₁, hg₁, hO₁, hc₁⟩ := h₁
  obtain ⟨χ₂, hχ₂, O₂, O₂', hS₂, hS₂', ι₂, g₂, hg₂, hO₂, hc₂⟩ := h₂
  have hpt₁ := exists_mem_supp_of_mem_supp hψ hψ₁ hχ₁ D hS₁ hS₁' ι₁ ⟨g₁, hg₁, hO₁, hc₁⟩
  have hpt₂ := exists_mem_supp_of_mem_supp hψ hψ₂ hχ₂ D hS₂ hS₂' ι₂ ⟨g₂, hg₂, hO₂, hc₂⟩
  by_cases hS : ((Mori.RationalMap.transformDivisor ψ D).supp : Set Z).Nonempty
  · obtain ⟨s, hs⟩ := hS
    have hne₁ : (O₁ : Set Z).Nonempty := ⟨s, hS₁ hs⟩
    have hne₂ : (O₂ : Set Z).Nonempty := ⟨s, hS₂ hs⟩
    let e₁ := Scheme.PartialIso.ofOpensIso O₁ O₁' ι₁ hne₁
    let e₂ := Scheme.PartialIso.ofOpensIso O₂ O₂' ι₂ hne₂
    have he₁ : e₁.toRationalMap = χ₁ :=
      (Scheme.PartialIso.toRationalMap_ofOpensIso O₁ O₁' ι₁ hne₁ g₁ hO₁ hc₁).trans hg₁
    have he₂ : e₂.toRationalMap = χ₂ :=
      (Scheme.PartialIso.toRationalMap_ofOpensIso O₂ O₂' ι₂ hne₂ g₂ hO₂ hc₂).trans hg₂
    have hE : ψ₁.comp (e₁.symm.trans e₂).toRationalMap = ψ₂ :=
      e₁.comp_toRationalMap_symm_trans_eq e₂ (he₁ ▸ hχ₁) (he₂ ▸ hχ₂)
    refine ⟨(e₁.symm.trans e₂).toRationalMap, hE, (e₁.symm.trans e₂).source,
      (e₁.symm.trans e₂).target, ?_, ?_, (e₁.symm.trans e₂).iso,
      (e₁.symm.trans e₂).toPartialMap, rfl, le_rfl, ?_⟩
    · intro y hy
      obtain ⟨x, hxS, rfl⟩ := hpt₁ y hy
      exact e₁.mem_symm_trans_source e₂ x (hS₂ hxS)
    · intro y hy
      obtain ⟨x, hxS, rfl⟩ := hpt₂ y hy
      exact e₁.mem_symm_trans_target e₂ x (hS₁ hxS)
    · simp [Scheme.PartialIso.toPartialMap]
  · have hb₁ := hψ₁.isBirational
    have hinv := hb₁.isInverse_inverse
    haveI := isDominant_of_isInverse_left hinv
    haveI : hb₁.inverse.IsDominant := isDominant_of_isInverse_left hinv.symm
    have key : (ψ₁.comp hb₁.inverse).comp ψ₂ = ψ₂ :=
      Scheme.RationalMap.comp_eq_self_of_eq_id _ (comp_eq_id_of_isInverse hinv)
    have hcomp : ψ₁.comp (hb₁.inverse.comp ψ₂) = ψ₂ := by
      rw [← Scheme.RationalMap.comp_assoc, key]
    obtain ⟨g, hg⟩ := (hb₁.inverse.comp ψ₂).exists_rep
    haveI : IsEmpty (⊥ : Z₁.Opens).toScheme := ⟨fun ⟨_, hx⟩ => hx⟩
    haveI : IsEmpty (⊥ : Z₂.Opens).toScheme := ⟨fun ⟨_, hx⟩ => hx⟩
    have hno : ∀ z, z ∉ ((Mori.RationalMap.transformDivisor ψ D).supp : Set Z) :=
      fun z hz => hS ⟨z, hz⟩
    refine ⟨hb₁.inverse.comp ψ₂, hcomp, ⊥, ⊥, ?_, ?_,
      (isInitialOfIsEmpty (X := (⊥ : Z₁.Opens).toScheme)).uniqueUpToIso
        (isInitialOfIsEmpty (X := (⊥ : Z₂.Opens).toScheme)), g, hg, bot_le, ?_⟩
    · intro y hy
      obtain ⟨x, hxS, -⟩ := hpt₁ y hy
      exact absurd hxS (hno _)
    · intro y hy
      obtain ⟨x, hxS, -⟩ := hpt₂ y hy
      exact absurd hxS (hno _)
    · exact (isInitialOfIsEmpty (X := (⊥ : Z₁.Opens).toScheme)).hom_ext _ _

end MMP.BCHM.RationalMap
