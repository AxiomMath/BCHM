module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearStrictTransform

/-!
# Isomorphisms near a strict transform compose

Let `π : X ⟶ U`, `π_0 : Y_0 ⟶ U` and `π_1 : Y_1 ⟶ U` be projective morphisms, `φ_0 : X ⤏ Y_0` and
`φ_1 : X ⤏ Y_1` birational contractions over `U`, `φ_2 : X ⤏ Y_2` a rational map, and `T` a prime
divisor of `X` whose transforms `T_0 = φ_{0*} T` and `T_1 = φ_{1*} T` are prime divisors. If
`χ_1 = φ_1 ∘ φ_0⁻¹` and `χ_2 = φ_2 ∘ φ_0⁻¹` are isomorphisms near `T_0`, then `χ = φ_2 ∘ φ_1⁻¹` is
an isomorphism near `T_1`.

## Main results

* `isIsoNear_support_of_comp_eq`: `φ_2 ∘ φ_1⁻¹` is an isomorphism near `φ_{1*} T` when
  `φ_1 ∘ φ_0⁻¹` and `φ_2 ∘ φ_0⁻¹` are isomorphisms near `φ_{0*} T`.

## Implementation notes

The composites `φ_k ∘ φ_0⁻¹ : Y_0 ⤏ Y_k` and `φ_2 ∘ φ_1⁻¹ : Y_1 ⤏ Y_2` are given as rational maps
`χ_1`, `χ_2`, `χ` characterized by `χ_k ∘ φ_0 = φ_k` and `χ ∘ φ_1 = φ_2`, where composition is
Mathlib's `AlgebraicGeometry.Scheme.RationalMap.comp` (in diagrammatic order). Since `φ_0` and
`φ_1` are birational, these equations determine `χ_1`, `χ_2` and `χ`, and are equivalent to
`χ_k = φ_k ∘ φ_0⁻¹` and `χ = φ_2 ∘ φ_1⁻¹`. Forming the composites needs `φ_0` and `φ_1` dominant,
`X` irreducible and `Y_0`, `Y_1` nonempty; these are instance arguments.

That `T_k = φ_{k*} T ≠ 0` is a prime divisor is expressed as
`Mori.RationalMap.transformPrimeDivisor φ_k T = some T_k`.

No normality of `X`, `Y_0`, `Y_1`, `Y_2`, no projectivity of `U`, and neither that `φ_2` is a
birational contraction nor that `φ_{2*} T ≠ 0` is assumed. The hypotheses are that `X` and `Y_0`
are integral, that `U` is separated (so that `Y_1` is separated and morphisms to `U` agreeing on a
dense open agree), and that `φ_0`, `φ_1` are birational contractions over `U` (projectivity of `π`
makes the image of `T_0` under `χ_1` closed in `Y_1`). Nothing is required of `φ_2` or `Y_2`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §§4–5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

section Helpers

variable {X Y Z : Scheme.{u}}

/-- The partial map underlying a partial isomorphism is dominant. -/
private theorem isDominant_toPartialMap_hom (e : X.PartialIso Y) :
    IsDominant e.toPartialMap.hom := by
  change IsDominant (e.iso.hom ≫ e.target.ι)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  infer_instance

/-- A representative of a composite: if `f` maps a dense open `O ⊆ dom f` into `dom g` through
`β`, then `g ∘ f` is represented on `O` by `β` followed by `g`. -/
private theorem comp_toRationalMap_eq [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) {O : X.Opens}
    (hO : Dense (O : Set X)) (hOf : O ≤ f.domain) (β : O.toScheme ⟶ g.domain.toScheme)
    (hβ : β ≫ g.domain.ι = X.homOfLE hOf ≫ f.hom) :
    f.toRationalMap.comp g.toRationalMap =
      (⟨O, hO, β ≫ g.hom⟩ : X.PartialMap Z).toRationalMap := by
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
  have hOc : O ≤ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain := by
    intro x hx
    let y : O.toScheme := ⟨x, hx⟩
    have h1 : f.hom (X.homOfLE hOf y) = g.domain.ι (β y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hβ]
    refine ⟨X.homOfLE hOf y, ?_, ?_⟩
    · show f.hom (X.homOfLE hOf y) ∈ g.domain
      rw [h1]; exact (β y).2
    · show f.domain.ι (X.homOfLE hOf y) = x
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl
  have key2 : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      (f.hom ⁻¹ᵁ g.domain).ι = X.homOfLE hOf := by
    rw [← cancel_mono f.domain.ι]
    simp only [Category.assoc]
    rw [← Scheme.Hom.isoImage_hom_ι, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have key : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      f.hom ∣_ g.domain = β := by
    rw [← cancel_mono g.domain.ι, hβ, ← key2]
    simp only [Category.assoc, morphismRestrict_ι]
  refine ⟨O, hO, hOc, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.comp_hom, Scheme.homOfLE_rfl,
    Category.id_comp]
  rw [← key]
  rfl

/-- The partial map given by the inclusion of a dense open `U`, composed with `q`, represents
`q`. -/
private theorem toRationalMap_ι_comp {U : X.Opens} (hU : Dense (U : Set X)) (q : X ⟶ Z) :
    (⟨U, hU, U.ι ≫ q⟩ : X.PartialMap Z).toRationalMap = q.toRationalMap := by
  change _ = q.toPartialMap.toRationalMap
  rw [← Scheme.PartialMap.restrict_toRationalMap q.toPartialMap U hU le_top]
  congr 1
  refine Scheme.PartialMap.ext _ _ rfl ?_
  change U.ι ≫ q = (X.isoOfEq rfl).hom ≫ (X.homOfLE (le_top : U ≤ ⊤) ≫ X.topIso.hom ≫ q)
  simp [Scheme.topIso_hom]

/-- A birational map followed by its inverse is the identity. -/
private theorem comp_eq_id_of_isInverse [IrreducibleSpace X] [Nonempty Y]
    {f : X.RationalMap Y} [f.IsDominant] {h : Y.RationalMap X}
    (H : Mori.RationalMap.IsInverse f h) : f.comp h = Scheme.RationalMap.id X := by
  obtain ⟨e, rfl, rfl⟩ := H
  have := isDominant_toPartialMap_hom e
  rw [comp_toRationalMap_eq e.toPartialMap e.symm.toPartialMap (O := e.source) e.dense_source le_rfl
    e.iso.hom (by
      change e.iso.hom ≫ e.target.ι = X.homOfLE le_rfl ≫ e.iso.hom ≫ e.target.ι
      rw [Scheme.homOfLE_rfl, Category.id_comp])]
  have : (⟨e.source, e.dense_source, e.iso.hom ≫ e.symm.toPartialMap.hom⟩ : X.PartialMap X) =
      ⟨e.source, e.dense_source, e.source.ι ≫ 𝟙 X⟩ := by
    congr 1
    change e.iso.hom ≫ e.iso.inv ≫ e.source.ι = _
    simp
  exact (congrArg Scheme.PartialMap.toRationalMap this).trans (toRationalMap_ι_comp _ (𝟙 X))

/-- The target of a birational map from an irreducible scheme is irreducible. -/
private theorem irreducibleSpace_of_isBirational [IrreducibleSpace X] [Nonempty Y]
    {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ) : IrreducibleSpace Y := by
  obtain ⟨e, -⟩ := hφ
  obtain ⟨y, hy⟩ := e.dense_target.nonempty
  haveI : Nonempty e.target.toScheme := ⟨⟨y, hy⟩⟩
  haveI : Nonempty e.source.toScheme := ⟨e.iso.inv ⟨y, hy⟩⟩
  haveI : IrreducibleSpace e.source.toScheme :=
    e.source.ι.isOpenEmbedding.irreducibleSpace
  haveI : IrreducibleSpace e.target.toScheme :=
    Function.Surjective.irreducibleSpace (f := e.iso.hom) e.iso.hom.continuous (by
      intro b
      exact ⟨e.iso.inv b, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have h1 : IsIrreducible (Set.range e.target.ι) := by
    have := (IrreducibleSpace.isIrreducible_univ e.target.toScheme).image e.target.ι
      e.target.ι.continuous.continuousOn
    rwa [Set.image_univ] at this
  have h2 : IsIrreducible (Set.univ : Set Y) := by
    have := h1.closure
    rwa [(e.target.ι.denseRange).closure_range] at this
  exact (irreducibleSpace_def Y).mpr h2

/-- Composition on the left respects equality of the first map. -/
private theorem comp_eq_comp_of_eq [PreirreducibleSpace X] [Nonempty Y]
    {f f' : X.RationalMap Y} [f.IsDominant] [f'.IsDominant] (h : f = f') (g : Y.RationalMap Z) :
    f.comp g = f'.comp g := by
  subst h; rfl

/-- **Cancelling a birational map on the left.** If `g` is birational, two rational maps `ψ₁`,
`ψ₂` with `g ∘ ψ₁ = g ∘ ψ₂` are equal. -/
private theorem eq_of_comp_eq_comp [IsIntegral X] [IrreducibleSpace Y] [Nonempty Y]
    {g : X.RationalMap Y} [g.IsDominant] (hg : Mori.RationalMap.IsBirational g)
    {ψ₁ ψ₂ : Y.RationalMap Z} (h : g.comp ψ₁ = g.comp ψ₂) : ψ₁ = ψ₂ := by
  obtain ⟨e, rfl⟩ := hg
  haveI : (e.symm.toRationalMap).IsDominant := by
    have := isDominant_toPartialMap_hom e.symm
    infer_instance
  have h1 : e.symm.toRationalMap.comp e.toRationalMap = Scheme.RationalMap.id Y :=
    comp_eq_id_of_isInverse ⟨e.symm, rfl, rfl⟩
  calc ψ₁ = (Scheme.RationalMap.id Y).comp ψ₁ := (Scheme.RationalMap.id_comp ψ₁).symm
    _ = (e.symm.toRationalMap.comp e.toRationalMap).comp ψ₁ :=
        comp_eq_comp_of_eq h1.symm ψ₁
    _ = e.symm.toRationalMap.comp (e.toRationalMap.comp ψ₁) := Scheme.RationalMap.comp_assoc _ _ _
    _ = e.symm.toRationalMap.comp (e.toRationalMap.comp ψ₂) := by rw [h]
    _ = (e.symm.toRationalMap.comp e.toRationalMap).comp ψ₂ :=
        (Scheme.RationalMap.comp_assoc _ _ _).symm
    _ = (Scheme.RationalMap.id Y).comp ψ₂ := comp_eq_comp_of_eq h1 ψ₂
    _ = ψ₂ := Scheme.RationalMap.id_comp ψ₂

/-- Two open immersions `j₁ : W ⟶ Y₁` and `j₂ : W ⟶ Y₂` from a nonempty scheme, with `Y₁`
irreducible, define a partial map `Y₁ ⤏ Y₂` on the image of `j₁`, which is an isomorphism near
every subset of that image. -/
private theorem exists_partialMap_of_isOpenImmersion {W Y₁ Y₂ : Scheme.{u}} [IrreducibleSpace Y₁]
    [Nonempty W] (j₁ : W ⟶ Y₁) (j₂ : W ⟶ Y₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂] :
    ∃ g : Y₁.PartialMap Y₂, ∃ β : W ⟶ g.domain.toScheme, β ≫ g.domain.ι = j₁ ∧ β ≫ g.hom = j₂ ∧
      ∀ S : Set Y₁, S ⊆ Set.range j₁ → Mori.RationalMap.IsIsoNear g.toRationalMap S := by
  have hd : Dense (j₁.opensRange : Set Y₁) :=
    j₁.opensRange.2.dense ⟨_, Classical.arbitrary W, rfl⟩
  refine ⟨⟨j₁.opensRange, hd, j₁.isoOpensRange.inv ≫ j₂⟩, j₁.isoOpensRange.hom,
    Scheme.Hom.isoOpensRange_hom_ι j₁, by simp, fun S hS => ?_⟩
  refine ⟨j₁.opensRange, j₂.opensRange, hS, j₁.isoOpensRange.symm ≪≫ j₂.isoOpensRange,
    ⟨j₁.opensRange, hd, j₁.isoOpensRange.inv ≫ j₂⟩, rfl, le_rfl, ?_⟩
  rw [Scheme.homOfLE_rfl, Category.id_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]

end Helpers

/-- **Isomorphisms near a strict transform compose.** Let `φ_0 : X ⤏ Y_0` and `φ_1 : X ⤏ Y_1` be
birational contractions over a separated `U`, `φ_2 : X ⤏ Y_2` a rational map, and `T` a prime
divisor of `X` with transforms `φ_{0*} T = T_0` and `φ_{1*} T = T_1` prime divisors. Let
`χ_1 : Y_0 ⤏ Y_1`, `χ_2 : Y_0 ⤏ Y_2` and `χ : Y_1 ⤏ Y_2` satisfy `χ_1 ∘ φ_0 = φ_1`,
`χ_2 ∘ φ_0 = φ_2` and `χ ∘ φ_1 = φ_2`, i.e. `χ_k = φ_k ∘ φ_0⁻¹` and `χ = φ_2 ∘ φ_1⁻¹`. If `χ_1` and
`χ_2` are isomorphisms near `T_0`, then `χ` is an isomorphism near `T_1`. -/
@[mmp "lem_bsl_iso_near_compose"]
public theorem isIsoNear_support_of_comp_eq {X Y₀ Y₁ Y₂ U : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y₀] [Nonempty Y₁] [U.IsSeparated]
    {π : X ⟶ U} {π₀ : Y₀ ⟶ U} {π₁ : Y₁ ⟶ U}
    {φ₀ : X.RationalMap Y₀} [φ₀.IsDominant] {φ₁ : X.RationalMap Y₁} [φ₁.IsDominant]
    {φ₂ : X.RationalMap Y₂}
    (hφ₀ : IsBirationalContractionOver π π₀ φ₀) (hφ₁ : IsBirationalContractionOver π π₁ φ₁)
    {T : Mori.PrimeDivisor X} {T₀ : Mori.PrimeDivisor Y₀} {T₁ : Mori.PrimeDivisor Y₁}
    (hT₀ : Mori.RationalMap.transformPrimeDivisor φ₀ T = some T₀)
    (hT₁ : Mori.RationalMap.transformPrimeDivisor φ₁ T = some T₁)
    {χ₁ : Y₀.RationalMap Y₁} {χ₂ : Y₀.RationalMap Y₂} {χ : Y₁.RationalMap Y₂}
    (hχ₁φ : φ₀.comp χ₁ = φ₁) (hχ₂φ : φ₀.comp χ₂ = φ₂) (hχφ : φ₁.comp χ = φ₂)
    (hχ₁ : Mori.RationalMap.IsIsoNear χ₁ T₀.support)
    (hχ₂ : Mori.RationalMap.IsIsoNear χ₂ T₀.support) :
    Mori.RationalMap.IsIsoNear χ T₁.support := by
  obtain ⟨A₁, B₁, hTA₁, ι₁, g₁, hg₁, hA₁, hι₁⟩ := hχ₁
  obtain ⟨A₂, B₂, hTA₂, ι₂, g₂, hg₂, hA₂, hι₂⟩ := hχ₂
  haveI : IrreducibleSpace Y₁ := irreducibleSpace_of_isBirational hφ₁.isBirational
  have himg := IsBirationalContractionOver.image_support_eq_of_restrict_eq_iso hφ₀ hφ₁ hT₀ hT₁
    hχ₁φ hTA₁ ι₁ ⟨g₁, hg₁, hA₁, hι₁⟩
  have hT₀eq : (T₀.support : Set Y₀) = closure {T₀.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure T₀
  have hη : T₀.genericPoint ∈ (T₀.support : Set Y₀) := by
    rw [hT₀eq]; exact subset_closure rfl
  let W : Y₀.Opens := A₁ ⊓ A₂
  have hW₁ : W ≤ A₁ := inf_le_left
  have hW₂ : W ≤ A₂ := inf_le_right
  have hηW : T₀.genericPoint ∈ W := ⟨hTA₁ hη, hTA₂ hη⟩
  haveI : Nonempty W.toScheme := ⟨⟨T₀.genericPoint, hηW⟩⟩
  have hWd : Dense (W : Set Y₀) := W.2.dense ⟨_, hηW⟩
  let j₁ : W.toScheme ⟶ Y₁ := Y₀.homOfLE hW₁ ≫ ι₁.hom ≫ B₁.ι
  let j₂ : W.toScheme ⟶ Y₂ := Y₀.homOfLE hW₂ ≫ ι₂.hom ≫ B₂.ι
  haveI : IsOpenImmersion j₁ := inferInstance
  haveI : IsOpenImmersion j₂ := inferInstance
  obtain ⟨g, β, hβ₁, hβ₂, hiso⟩ := exists_partialMap_of_isOpenImmersion j₁ j₂
  have hrange : (T₁.support : Set Y₁) ⊆ Set.range j₁ := by
    rw [← himg]
    rintro _ ⟨p, hp, rfl⟩
    have hp' : A₁.ι p ∈ A₂ := hTA₂ hp
    refine ⟨⟨A₁.ι p, p.2, hp'⟩, ?_⟩
    have : Y₀.homOfLE hW₁ ⟨A₁.ι p, p.2, hp'⟩ = p := Subtype.ext (Scheme.homOfLE_apply _ _)
    show (ι₁.hom ≫ B₁.ι) (Y₀.homOfLE hW₁ ⟨A₁.ι p, p.2, hp'⟩) = _
    rw [this]
  have hO'ne : (B₁ : Set Y₁).Nonempty :=
    ⟨B₁.ι (ι₁.hom (Y₀.homOfLE hW₁ ⟨T₀.genericPoint, hηW⟩)), (ι₁.hom _).2⟩
  haveI : IsDominant B₁.ι := Opens.isDominant_ι (B₁.2.dense hO'ne)
  haveI : IsDominant g₁.hom := by
    have h1 : IsDominant (Y₀.homOfLE hA₁ ≫ g₁.hom) := by
      rw [hι₁]; infer_instance
    refine ⟨h1.denseRange.mono ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  have hhom₁ : Y₀.homOfLE (hW₁.trans hA₁) ≫ g₁.hom = j₁ := by
    rw [← Scheme.homOfLE_homOfLE Y₀ hW₁ hA₁, Category.assoc, hι₁]
  have hhom₂ : Y₀.homOfLE (hW₂.trans hA₂) ≫ g₂.hom = j₂ := by
    rw [← Scheme.homOfLE_homOfLE Y₀ hW₂ hA₂, Category.assoc, hι₂]
  have hcomp : g₁.toRationalMap.comp g.toRationalMap = g₂.toRationalMap := by
    rw [comp_toRationalMap_eq g₁ g (O := W) hWd (hW₁.trans hA₁) β (by rw [hβ₁, hhom₁]),
      hβ₂, ← Scheme.PartialMap.restrict_toRationalMap g₂ W hWd (hW₂.trans hA₂)]
    change (⟨W, hWd, j₂⟩ : Y₀.PartialMap Y₂).toRationalMap =
      (⟨W, hWd, _⟩ : Y₀.PartialMap Y₂).toRationalMap
    rw [hhom₂]
  have hφ₁c : φ₁.comp g.toRationalMap = φ₀.comp (g₁.toRationalMap.comp g.toRationalMap) := by
    subst hg₁
    rw [comp_eq_comp_of_eq hχ₁φ.symm g.toRationalMap]
    exact Scheme.RationalMap.comp_assoc _ _ _
  have hψ : g.toRationalMap = χ := by
    refine eq_of_comp_eq_comp hφ₁.isBirational ?_
    rw [hφ₁c, hcomp, hg₂, hχ₂φ, hχφ]
  rw [← hψ]
  exact hiso _ hrange

end MMP.BCHM.RationalMap
