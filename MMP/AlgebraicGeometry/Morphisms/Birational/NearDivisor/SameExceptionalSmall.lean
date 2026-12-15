module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.Morphisms.Birational.MorphismInCodimOne
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
# Birational contractions with the same exceptional divisors differ by a small map

Let `π : X ⟶ U`, `π₁ : Y₁ ⟶ U` and `π₂ : Y₂ ⟶ U` be projective morphisms of normal varieties
and `φ₁ : X ⤏ Y₁`, `φ₂ : X ⤏ Y₂` birational contractions over `U` such that a prime divisor of
`X` is `φ₁`-exceptional if and only if it is `φ₂`-exceptional. Then `χ = φ₂ ∘ φ₁⁻¹ : Y₁ ⤏ Y₂` is
a small birational map over `U`, and `χ_*(φ₁_* D) = φ₂_* D` for every `ℝ`-divisor `D` on `X`.

For `k = 1, 2` and a prime divisor `P` of `X` which is not exceptional, the local ring of `Y_k`
at the generic point of `φ_k_* P` is the local ring `𝒪_{X,P}` inside the function field shared
by `X`, `Y₁` and `Y₂`; so `χ` sends the generic point of `φ₁_* P` to that of `φ₂_* P`, and every
prime divisor of `Y₂` is reached.

## Main results

* `RationalMap.IsBirationalContractionOver.isSmallBirationalMapOver_of_isExceptional_iff`:
  `χ` is a small birational map over `U` and `χ_* ∘ φ₁_* = φ₂_*` on `ℝ`-divisors.

## Implementation notes

The map `χ = φ₂ ∘ φ₁⁻¹` is given as any rational map `χ : Y₁ ⤏ Y₂` with `χ ∘ φ₁ = φ₂`, the
composition being `AlgebraicGeometry.Scheme.RationalMap.comp` (diagrammatic order,
`φ₁.comp χ`). As `φ₁` is birational, this determines `χ`. The composition needs `X`
irreducible, `Y₁` nonempty and `φ₁` dominant; these are recorded as instance arguments
(`IsIntegral X`, `IsIntegral Y₁`, `φ₁.IsDominant`), and all of them hold for a birational map of
varieties.

No hypothesis is made on `U`: the projectivity of `π₁` and `π₂` (part of
`RationalMap.IsBirationalContractionOver`) is all that is needed for `χ` and `χ⁻¹` to be
morphisms in codimension one.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

section Helpers

open MMP.Mori

variable {X Y Z : Scheme.{u}}

/-- The composite of two birational maps is birational. -/
private theorem isBirational_comp [IsIntegral X] [Nonempty Y] {ϕ : X.RationalMap Y}
    [ϕ.IsDominant] {φ : Y.RationalMap Z} (h₁ : Mori.RationalMap.IsBirational ϕ)
    (h₂ : Mori.RationalMap.IsBirational φ) : Mori.RationalMap.IsBirational (ϕ.comp φ) := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, e₁.toRationalMap_trans e₂⟩

private theorem isDominant_of_isInverse_left {f : X.RationalMap Y} {h : Y.RationalMap X}
    (H : Mori.RationalMap.IsInverse f h) : f.IsDominant := by
  obtain ⟨e, rfl, -⟩ := H
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom

private theorem isDominant_of_isInverse_right {f : X.RationalMap Y} {h : Y.RationalMap X}
    (H : Mori.RationalMap.IsInverse f h) : h.IsDominant :=
  isDominant_of_isInverse_left H.symm

private theorem comp_eq_id_of_isInverse [IsIntegral X] [Nonempty Y] {f : X.RationalMap Y}
    {h : Y.RationalMap X} [f.IsDominant] (H : Mori.RationalMap.IsInverse f h) :
    f.comp h = Scheme.RationalMap.id X := by
  obtain ⟨e, rfl, rfl⟩ := H
  exact e.toRationalMap_comp_symm_toRationalMap

/-- A rational map with an inverse can be cancelled on the left in a composition. -/
private theorem comp_left_cancel [IsIntegral X] [IsIntegral Y] {f : X.RationalMap Y}
    {h : Y.RationalMap X} (H : Mori.RationalMap.IsInverse f h) (a b : Y.RationalMap Z)
    (hab : haveI := isDominant_of_isInverse_left H; f.comp a = f.comp b) : a = b := by
  haveI := isDominant_of_isInverse_left H
  haveI := isDominant_of_isInverse_right H
  have h1 : h.comp f = Scheme.RationalMap.id Y := comp_eq_id_of_isInverse H.symm
  have key : ∀ c : Y.RationalMap Z, c = h.comp (f.comp c) := fun c =>
    (Scheme.RationalMap.comp_eq_self_of_eq_id c h1).symm.trans
      (Scheme.RationalMap.comp_assoc h f c)
  rw [key a, key b, hab]

/-- The generic point of a prime divisor lies in its support. -/
private theorem genericPoint_mem_support (E : Mori.PrimeDivisor X) :
    E.genericPoint ∈ (E.support : Set X) := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

/-- An exceptional prime divisor has no transform. -/
private theorem transformPrimeDivisor_eq_none_of_isExceptional {φ : X.RationalMap Y}
    {P : Mori.PrimeDivisor X} (h : Mori.RationalMap.IsExceptional φ P) :
    Mori.RationalMap.transformPrimeDivisor φ P = none := by
  by_contra hne
  obtain ⟨E, hE⟩ := Option.ne_none_iff_exists'.mp hne
  have hdef := (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hE).1
  rcases h with h | ⟨-, h2⟩
  · exact h hdef
  · rw [MMP.Flips.le_closedsCodimension_iff_le_coheight] at h2
    have := h2 E.genericPoint (by
      rw [← Mori.RationalMap.support_transformPrimeDivisor hE]
      exact genericPoint_mem_support E)
    rw [E.coheight_genericPoint] at this
    exact absurd this (by norm_num)

/-- A representative of a birational map, defined at the generic point of a prime divisor, does
not send it to a point of coheight zero. -/
private theorem coheight_image_ne_zero [IsIntegral X] [IsIntegral Y] [X.IsSeparated]
    {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ) (g : X.PartialMap Y)
    (hg : g.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g.domain) :
    Order.coheight (g.hom ⟨P.genericPoint, hP⟩) ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ := hφ
  have hinv : Mori.RationalMap.IsInverse φ e.symm.toRationalMap := ⟨e, he, rfl⟩
  haveI := isDominant_of_isInverse_left hinv
  haveI : IsDominant g.hom :=
    (Scheme.PartialMap.isDominant_toRationalMap_iff g).mp (hg ▸ inferInstance)
  have hcomp := comp_eq_id_of_isInverse hinv
  subst hg
  set y := g.hom ⟨P.genericPoint, hP⟩ with hy
  have hyη : y = genericPoint Y := by
    have h1 : genericPoint Y ⤳ y := genericPoint_specializes y
    have h2 : y ⤳ genericPoint Y := Scheme.le_iff_specializes.mp
      ((Order.coheight_eq_zero.mp h0) (Scheme.le_iff_specializes.mpr h1))
    exact (h2.antisymm h1).eq
  have hηt : genericPoint Y ∈ e.target :=
    (genericPoint_specializes _).mem_open e.target.2 e.dense_target.nonempty.choose_spec
  have hyt : y ∈ e.target := hyη ▸ hηt
  obtain ⟨hd, hval⟩ := g.exists_comp_hom_apply e.symm.toPartialMap P.genericPoint hP hyt
  have hc : (g.comp e.symm.toPartialMap).toRationalMap = (Scheme.PartialMap.id X).toRationalMap :=
    (Scheme.RationalMap.toRationalMap_comp g e.symm.toPartialMap).symm.trans hcomp
  have hid := MMP.Positivity.PartialMap.hom_apply_eq_of_toRationalMap_eq hc hd
    (show P.genericPoint ∈ (Scheme.PartialMap.id X).domain from trivial)
  have hid' : (Scheme.PartialMap.id X).hom ⟨P.genericPoint, trivial⟩ = P.genericPoint := rfl
  rw [hval, hid'] at hid
  have h1 : Order.coheight (e.symm.toPartialMap.hom ⟨y, hyt⟩) = 0 := by
    let z : e.target.toScheme := ⟨y, hyt⟩
    change Order.coheight (e.source.ι (e.iso.inv z)) = 0
    rw [Topology.IsOpenEmbedding.coheight_eq _ e.source.ι.isOpenEmbedding,
      Topology.IsOpenEmbedding.coheight_eq _ e.iso.inv.isOpenEmbedding]
    have := Topology.IsOpenEmbedding.coheight_eq (x := z) _ e.target.ι.isOpenEmbedding
    rw [← h0]
    exact this.symm
  rw [hid, P.coheight_genericPoint] at h1
  exact absurd h1 (by norm_num)

/-- A non-exceptional prime divisor of a birational map between separated integral schemes has a
transform. -/
private theorem exists_transformPrimeDivisor_eq_some_of_not_isExceptional [IsIntegral X]
    [IsIntegral Y] [X.IsSeparated] [Y.IsSeparated] {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) {P : Mori.PrimeDivisor X}
    (h : ¬ Mori.RationalMap.IsExceptional φ P) :
    ∃ Q, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
  obtain ⟨hdef, hlt⟩ := not_imp.mp (mt Mori.RationalMap.isExceptional_iff.mpr h)
  obtain ⟨g, hP, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  have htr := MMP.Flips.coe_transform_eq_closure_singleton g hg P hP
  set y := g.hom ⟨P.genericPoint, hP⟩ with hy
  have hle : Order.coheight y ≤ 1 := by
    rw [MMP.Flips.le_closedsCodimension_iff_le_coheight] at hlt
    push Not at hlt
    obtain ⟨x, hx, hx2⟩ := hlt
    rw [htr] at hx
    have hxy : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hx)
    have h3 := Order.coheight_anti hxy
    have h4 : Order.coheight x ≤ 1 := by
      generalize Order.coheight x = t at hx2 ⊢
      induction t using ENat.recTopCoe with
      | top => exact absurd hx2 (by simp)
      | coe n =>
        have h6 : n < 2 := by exact_mod_cast hx2
        have h7 : n ≤ 1 := by omega
        exact_mod_cast h7
    exact h3.trans h4
  have hne := coheight_image_ne_zero hφ g hg P hP
  have h1 : Order.coheight y = 1 := le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)
  exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1,
    MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hP
      (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h1)⟩

/-- A morphism in codimension one is defined at the generic point of every prime divisor. -/
private theorem definedAt_genericPoint_of_isMorphismInCodimOne {χ : X.RationalMap Y}
    (h : Flips.RationalMap.IsMorphismInCodimOne χ) (Q : Mori.PrimeDivisor X) :
    Mori.RationalMap.DefinedAt χ Q.genericPoint := by
  by_contra hQ
  have h2 := (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp h) Q.genericPoint hQ
  rw [Q.coheight_genericPoint] at h2
  exact absurd h2 (by norm_num)

/-- If `φ₁_* P = Q₁` and `φ₂_* P = Q₂` for `φ₂ = φ₁ ∘ χ`, with `χ` a morphism in codimension one,
then `χ_* Q₁ = Q₂`. -/
private theorem transformPrimeDivisor_eq_some_of_comp [IsIntegral X] [IsIntegral Y]
    [IsIntegral Z] [Y.IsSeparated] [Z.IsSeparated] {φ₁ : X.RationalMap Y} [φ₁.IsDominant]
    {χ : Y.RationalMap Z} {φ₂ : X.RationalMap Z} (hχ : φ₁.comp χ = φ₂)
    (hcod : Flips.RationalMap.IsMorphismInCodimOne χ) {P : Mori.PrimeDivisor X}
    {Q₁ : Mori.PrimeDivisor Y} {Q₂ : Mori.PrimeDivisor Z}
    (h₁ : Mori.RationalMap.transformPrimeDivisor φ₁ P = some Q₁)
    (h₂ : Mori.RationalMap.transformPrimeDivisor φ₂ P = some Q₂) :
    Mori.RationalMap.transformPrimeDivisor χ Q₁ = some Q₂ := by
  obtain ⟨g₁, hP, hg₁⟩ := Mori.RationalMap.definedAt_iff.mp
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₁).1
  obtain ⟨c, hQ, hc⟩ := Mori.RationalMap.definedAt_iff.mp
    (definedAt_genericPoint_of_isMorphismInCodimOne hcod Q₁)
  have hQeq := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h₁ g₁ hg₁ hP
  haveI : IsDominant g₁.hom :=
    (Scheme.PartialMap.isDominant_toRationalMap_iff g₁).mp (hg₁ ▸ inferInstance)
  have hy : g₁.hom ⟨P.genericPoint, hP⟩ ∈ c.domain := by rw [← hQeq]; exact hQ
  obtain ⟨hd, hval⟩ := g₁.exists_comp_hom_apply c P.genericPoint hP hy
  have hcomp : (g₁.comp c).toRationalMap = φ₂ := by
    subst hg₁ hc
    exact (Scheme.RationalMap.toRationalMap_comp g₁ c).symm.trans hχ
  have h2eq := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h₂ (g₁.comp c) hcomp hd
  refine MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq c hc hQ ?_
  rw [h2eq, hval]
  exact congrArg c.hom (Subtype.ext hQeq.symm)

/-- A normal variety is separated over the terminal scheme. -/
private theorem isSeparated_of_isNormalVariety {k : Type u} [Field k] {W : Scheme.{u}}
    {s : W ⟶ Spec (.of k)} (h : Mori.IsNormalVariety k s) : W.IsSeparated := by
  haveI := h.1.toIsSeparated
  exact ⟨by
    have : IsSeparated (s ≫ Limits.terminal.from (Spec (.of k))) := inferInstance
    rwa [Limits.terminal.comp_from] at this⟩

/-- If `φ₂ = φ₁ ∘ χ` with `χ` a morphism in codimension one and `φ₁` and `φ₂` have the same
exceptional prime divisors, every prime divisor which is a transform under `φ₂` is a transform
under `χ`. -/
private theorem exists_transformPrimeDivisor_comp [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated] {φ₁ : X.RationalMap Y} [φ₁.IsDominant]
    {χ : Y.RationalMap Z} {φ₂ : X.RationalMap Z} (hb₁ : Mori.RationalMap.IsBirational φ₁)
    (hχ : φ₁.comp χ = φ₂) (hcod : Flips.RationalMap.IsMorphismInCodimOne χ)
    (hexc : ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.IsExceptional φ₁ P ↔ Mori.RationalMap.IsExceptional φ₂ P)
    {F : Mori.PrimeDivisor Z} (hF : ∃ P, Mori.RationalMap.transformPrimeDivisor φ₂ P = some F) :
    ∃ Q, Mori.RationalMap.transformPrimeDivisor χ Q = some F := by
  obtain ⟨P, hP⟩ := hF
  have hn2 : ¬ Mori.RationalMap.IsExceptional φ₂ P := fun h => by
    rw [transformPrimeDivisor_eq_none_of_isExceptional h] at hP
    exact absurd hP (by simp)
  obtain ⟨Q, hQ⟩ := exists_transformPrimeDivisor_eq_some_of_not_isExceptional hb₁
    ((hexc P).not.mpr hn2)
  exact ⟨Q, transformPrimeDivisor_eq_some_of_comp hχ hcod hQ hP⟩

end Helpers

/-- **Contractions with the same exceptional divisors differ by a small map.** Let
`π : X ⟶ U` and `π_k : Y_k ⟶ U` be morphisms from normal varieties and `φ_k : X ⤏ Y_k`
birational contractions over `U` (`k = 1, 2`) with the same exceptional prime divisors. If
`χ : Y₁ ⤏ Y₂` satisfies `χ ∘ φ₁ = φ₂`, then `χ` is a small birational map over `U` and
`χ_*(φ₁_* D) = φ₂_* D` for every `ℝ`-divisor `D` on `X`. -/
@[mmp "lem_bsl_same_exceptional_small"]
public theorem IsBirationalContractionOver.isSmallBirationalMapOver_of_isExceptional_iff
    {k : Type u} [Field k] {X Y₁ Y₂ U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sY₁ : Y₁ ⟶ Spec (.of k)} {sY₂ : Y₂ ⟶ Spec (.of k)} (hX : Mori.IsNormalVariety k sX)
    (hY₁ : Mori.IsNormalVariety k sY₁) (hY₂ : Mori.IsNormalVariety k sY₂)
    {π : X ⟶ U} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} {φ₁ : X.RationalMap Y₁} {φ₂ : X.RationalMap Y₂}
    (hφ₁ : IsBirationalContractionOver π π₁ φ₁) (hφ₂ : IsBirationalContractionOver π π₂ φ₂)
    (hexc : ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.IsExceptional φ₁ P ↔ Mori.RationalMap.IsExceptional φ₂ P)
    [IsIntegral X] [IsIntegral Y₁] [φ₁.IsDominant] {χ : Y₁.RationalMap Y₂}
    (hχ : φ₁.comp χ = φ₂) :
    IsSmallBirationalMapOver π₁ π₂ χ ∧
      ∀ D : Mori.RDivisor X,
        Mori.RationalMap.transformDivisor χ (Mori.RationalMap.transformDivisor φ₁ D) =
          Mori.RationalMap.transformDivisor φ₂ D := by
  classical
  haveI : IsIntegral Y₂ := hY₂.1.toIsIntegral
  haveI : X.IsSeparated := isSeparated_of_isNormalVariety hX
  haveI : Y₁.IsSeparated := isSeparated_of_isNormalVariety hY₁
  haveI : Y₂.IsSeparated := isSeparated_of_isNormalVariety hY₂
  have hb₁ := hφ₁.isBirational
  have hb₂ := hφ₂.isBirational
  have hinv₁ := hb₁.isInverse_inverse
  haveI : φ₂.IsDominant := isDominant_of_isInverse_left hb₂.isInverse_inverse
  haveI : hb₁.inverse.IsDominant := isDominant_of_isInverse_right hinv₁
  have hover : Flips.RationalMap.IsOver π₁ π₂ χ := by
    unfold Flips.RationalMap.IsOver
    refine comp_left_cancel hinv₁ _ _ ?_
    show φ₁.comp _ = φ₁.comp _
    calc φ₁.comp (χ.compHom π₂) = (φ₁.comp χ).compHom π₂ :=
          (Scheme.RationalMap.comp_compHom φ₁ χ π₂).symm
      _ = φ₂.compHom π₂ := by rw [hχ]
      _ = π.toRationalMap := hφ₂.isOver
      _ = φ₁.compHom π₁ := hφ₁.isOver.symm
      _ = φ₁.comp π₁.toRationalMap := (Scheme.RationalMap.comp_toRationalMap φ₁ π₁).symm
  have hcod := isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hY₁
    hφ₂.isGrothendieckProjective_target hover
  have hχb : Mori.RationalMap.IsBirational χ := by
    have h2 : (φ₁.comp hb₁.inverse).comp φ₂ = φ₂ :=
      Scheme.RationalMap.comp_eq_self_of_eq_id φ₂ (comp_eq_id_of_isInverse hinv₁)
    have hχeq : χ = hb₁.inverse.comp φ₂ := by
      refine comp_left_cancel hinv₁ _ _ ?_
      show φ₁.comp _ = φ₁.comp _
      rw [hχ, ← Scheme.RationalMap.comp_assoc, h2]
    rw [hχeq]
    exact isBirational_comp hb₁.isBirational_inverse hb₂
  have hsurj₂ : ∀ F : Mori.PrimeDivisor Y₂,
      ∃ P, Mori.RationalMap.transformPrimeDivisor φ₂ P = some F := fun F => by
    by_contra h
    exact hφ₂.not_isInverseExceptional F fun P hP => h ⟨P, hP⟩
  have hsurj₁ : ∀ F : Mori.PrimeDivisor Y₁,
      ∃ P, Mori.RationalMap.transformPrimeDivisor φ₁ P = some F := fun F => by
    by_contra h
    exact hφ₁.not_isInverseExceptional F fun P hP => h ⟨P, hP⟩
  have hbc : IsBirationalContractionOver π₁ π₂ χ :=
    ⟨hφ₁.isGrothendieckProjective_target, hφ₂.isGrothendieckProjective_target, hχb, hover, hcod,
      fun F hF => by
        obtain ⟨Q, hQ⟩ := exists_transformPrimeDivisor_comp hb₁ hχ hcod hexc (hsurj₂ F)
        exact hF Q hQ⟩
  refine ⟨⟨hbc, ?_⟩, ?_⟩
  · have hψ' : Mori.RationalMap.IsInverse χ hχb.inverse := hχb.isInverse_inverse
    haveI : χ.IsDominant := isDominant_of_isInverse_left hψ'
    haveI : hχb.inverse.IsDominant := isDominant_of_isInverse_right hψ'
    have hover' : Flips.RationalMap.IsOver π₂ π₁ hχb.inverse := by
      unfold Flips.RationalMap.IsOver
      refine comp_left_cancel hψ' _ _ ?_
      show χ.comp _ = χ.comp _
      calc χ.comp (hχb.inverse.compHom π₁) = (χ.comp hχb.inverse).compHom π₁ :=
            (Scheme.RationalMap.comp_compHom χ hχb.inverse π₁).symm
        _ = (Scheme.RationalMap.id Y₁).compHom π₁ := by rw [comp_eq_id_of_isInverse hψ']
        _ = π₁.toRationalMap := Scheme.RationalMap.id_compHom π₁
        _ = χ.compHom π₂ := hover.symm
        _ = χ.comp π₂.toRationalMap := (Scheme.RationalMap.comp_toRationalMap χ π₂).symm
    have hcod' := isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hY₂
      hφ₁.isGrothendieckProjective_target hover'
    have hχ' : φ₂.comp hχb.inverse = φ₁ := by
      have h3 : (φ₁.comp χ).comp hχb.inverse = φ₁ := by
        rw [Scheme.RationalMap.comp_assoc, comp_eq_id_of_isInverse hψ', Scheme.RationalMap.comp_id]
      subst hχ
      exact h3
    refine ⟨hχb.inverse, hψ', hφ₂.isGrothendieckProjective_target,
      hφ₁.isGrothendieckProjective_target,
      hχb.isBirational_inverse, hover', hcod', fun F hF => ?_⟩
    obtain ⟨Q, hQ⟩ := exists_transformPrimeDivisor_comp hb₂ hχ' hcod' (fun P => (hexc P).symm)
      (hsurj₁ F)
    exact hF Q hQ
  · intro D
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D D' h h' => rw [map_add, map_add, map_add, h, h']
    | single P r =>
      by_cases hP : Mori.RationalMap.IsExceptional φ₁ P
      · have e1 := transformPrimeDivisor_eq_none_of_isExceptional hP
        have e2 := transformPrimeDivisor_eq_none_of_isExceptional ((hexc P).mp hP)
        rw [Mori.RationalMap.transformDivisor_single_of_eq_none e1,
          Mori.RationalMap.transformDivisor_single_of_eq_none e2, map_zero]
      · obtain ⟨Q₁, hQ₁⟩ := exists_transformPrimeDivisor_eq_some_of_not_isExceptional hb₁ hP
        obtain ⟨Q₂, hQ₂⟩ := exists_transformPrimeDivisor_eq_some_of_not_isExceptional hb₂
          (fun h => hP ((hexc P).mpr h))
        have hχQ := transformPrimeDivisor_eq_some_of_comp hχ hcod hQ₁ hQ₂
        rw [Mori.RationalMap.transformDivisor_single_of_eq_some hQ₁,
          Mori.RationalMap.transformDivisor_single_of_eq_some hχQ,
          Mori.RationalMap.transformDivisor_single_of_eq_some hQ₂]

end MMP.BCHM.RationalMap
