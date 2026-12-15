module

public import MMP.AlgebraicGeometry.MMP.Basic

/-!
# A morphism representing a map near a divisor maps it onto the image divisor

Let `φ : Y₁ ⤏ Y₂` be a map of varieties over a field `k`, with `Y₁` proper, and let `T₁` be a
prime divisor of `Y₁` such that `φ` is defined at the generic point `η_{T₁}` of `T₁` and sends it
to the generic point `η_{T₂}` of a prime divisor `T₂` of `Y₂`. If `h : O ⟶ Y₂` is a morphism
representing `φ` on an open `O ⊇ T₁`, then `h(T₁) = T₂`.

Indeed `h` agrees with the morphism defined by `φ` on the overlap of their domains, so
`h(η_{T₁}) = η_{T₂}`; as `T₁` is proper over `k` and `Y₂` is separated, `h(T₁)` is closed, and
by continuity it is the closure of `η_{T₂}`, that is `T₂`.

## Main results

* `BCHM.RationalMap.image_support_eq_of_apply_genericPoint_eq`: `h(T₁) = T₂`.

## Implementation notes

A map of varieties is a rational map `φ` which is a map over `Spec k`,
`Flips.RationalMap.IsOver s₁ s₂ φ`. That `φ` is defined at `η_{T₁}` with value `η_{T₂}` is the
existence of a representative of `φ` whose domain contains `η_{T₁}` and which sends it to
`η_{T₂}`. That `h : O ⟶ Y₂` represents `φ` is the existence of a representative of `φ` whose
domain contains `O` and which restricts to `h` on `O`. The image `h(T₁)` is the image under `h`
of the preimage of `T₁` in `O`.

In [BCHM] the variety `Y₁` is projective; only its properness is used, and `Y₁` is assumed to be
a proper variety.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

/-- If `g` represents `φ` over a base and `h` restricts `g` to a dense open `O`, then `h` lies over
the base. -/
public theorem hom_comp_eq_of_isOver {Y₁ Y₂ Z : Scheme.{u}} [IsIntegral Y₁] [Y₂.IsSeparated]
    [Z.IsSeparated]
    {s₁ : Y₁ ⟶ Z} {s₂ : Y₂ ⟶ Z} {φ : Y₁.RationalMap Y₂} (hφ : Flips.RationalMap.IsOver s₁ s₂ φ)
    {g2 : Y₁.PartialMap Y₂} (hg2 : g2.toRationalMap = φ) {O : Y₁.Opens}
    (hOd : Dense (O : Set Y₁)) (hO : O ≤ g2.domain) {h : O.toScheme ⟶ Y₂}
    (hgh : Y₁.homOfLE hO ≫ g2.hom = h) : h ≫ s₂ = O.ι ≫ s₁ := by
  have h2 : (g2.compHom s₂).toRationalMap = s₁.toPartialMap.toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg2]; exact hφ
  obtain ⟨W₂, hW₂, hl, hr, hE⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp h2
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
    Scheme.Hom.toPartialMap_hom, Scheme.topIso_hom, Category.assoc] at hE
  have hPW : W₂ ⊓ O ≤ W₂ := inf_le_left
  have hPO : W₂ ⊓ O ≤ O := inf_le_right
  have hPd : Dense ((W₂ ⊓ O : Y₁.Opens) : Set Y₁) := hW₂.inter_of_isOpen_left hOd W₂.2
  haveI : IsDominant (Y₁.homOfLE hPO) := Opens.isDominant_homOfLE hPd hPO
  refine ext_of_isDominant (Y₁.homOfLE hPO) ?_
  have hl' : W₂ ≤ g2.domain := hl
  have hr' : W₂ ≤ ⊤ := hr
  have hE' : Y₁.homOfLE hl' ≫ g2.hom ≫ s₂ = Y₁.homOfLE hr' ≫ (⊤ : Y₁.Opens).ι ≫ s₁ := hE
  have e := congrArg (fun φ => Y₁.homOfLE hPW ≫ φ) hE'
  rw [← Category.assoc, ← Category.assoc, ← hgh]
  simp only [Category.assoc, Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE_assoc,
    Scheme.homOfLE_ι_assoc,
    Scheme.homOfLE_ι] at e ⊢
  exact e

/-- The image of a prime divisor inside an open `O ⊇ T₁` under a morphism `h` over `Spec k` from
`O` to a variety is closed when `Y₁` is proper. -/
public theorem isClosed_image_preimage_support {k : Type u} [Field k]
    {Y₁ Y₂ : Scheme.{u}} {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)}
    (hY₁ : Mori.IsProperVariety k s₁) (hY₂ : Mori.IsVariety k s₂)
    {T₁ : Mori.PrimeDivisor Y₁} {O : Y₁.Opens} {h : O.toScheme ⟶ Y₂}
    (hTO : (T₁.support : Set Y₁) ⊆ O) (hover : h ≫ s₂ = O.ι ≫ s₁) :
    IsClosed (h '' (O.ι ⁻¹' (T₁.support : Set Y₁))) := by
  haveI := hY₁
  haveI := hY₂
  let T := T₁.idealSheaf.subscheme
  let ιT : T ⟶ Y₁ := T₁.idealSheaf.subschemeι
  have hrange : Set.range ιT = (T₁.support : Set Y₁) := Scheme.IdealSheafData.range_subschemeι _
  have hrO : Set.range ιT ⊆ Set.range O.ι := by
    rw [hrange, Scheme.Opens.range_ι]; exact hTO
  let t : T ⟶ O.toScheme := IsOpenImmersion.lift O.ι ιT hrO
  have ht : t ≫ O.ι = ιT := IsOpenImmersion.lift_fac _ _ _
  haveI : IsProper (ιT ≫ s₁) := inferInstance
  have hfs : (t ≫ h) ≫ s₂ = ιT ≫ s₁ := by rw [Category.assoc, hover, ← Category.assoc, ht]
  haveI : IsProper ((t ≫ h) ≫ s₂) := by rw [hfs]; infer_instance
  haveI : IsProper (t ≫ h) := IsProper.of_comp (t ≫ h) s₂
  have hclosed : IsClosed (Set.range (t ≫ h)) := (t ≫ h).isClosedMap.isClosed_range
  have hS : Set.range (t ≫ h) = h '' (O.ι ⁻¹' (T₁.support : Set Y₁)) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨t y, Set.mem_preimage.mpr ?_, rfl⟩
      rw [← Scheme.Hom.comp_apply, ht, ← hrange]
      exact ⟨y, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hrange] at hx
      obtain ⟨y, hy⟩ := hx
      refine ⟨y, ?_⟩
      have : t y = x := by
        apply O.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, ht]; exact hy
      simp [this]
  exact hS ▸ hclosed

/-- **A morphism representing a map near a divisor maps it onto the image divisor.** Let
`φ : Y₁ ⤏ Y₂` be a map of varieties over `k` with `Y₁` proper, and `T₁`, `T₂` prime divisors of
`Y₁`, `Y₂` such that `φ` is defined at `η_{T₁}` with `φ(η_{T₁}) = η_{T₂}`. If `h : O ⟶ Y₂`
represents `φ` on an open `O ⊇ T₁`, then `h(T₁) = T₂`. -/
@[mmp "lem_bsl_morphism_near_divisor_image"]
public theorem image_support_eq_of_apply_genericPoint_eq {k : Type u} [Field k]
    {Y₁ Y₂ : Scheme.{u}} {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)}
    (hY₁ : Mori.IsProperVariety k s₁) (hY₂ : Mori.IsVariety k s₂)
    {φ : Y₁.RationalMap Y₂} (hφ : Flips.RationalMap.IsOver s₁ s₂ φ)
    {T₁ : Mori.PrimeDivisor Y₁} {T₂ : Mori.PrimeDivisor Y₂}
    (hη : ∃ g : Y₁.PartialMap Y₂, g.toRationalMap = φ ∧
      ∃ hT : T₁.genericPoint ∈ g.domain, g.hom ⟨T₁.genericPoint, hT⟩ = T₂.genericPoint)
    {O : Y₁.Opens} (hTO : (T₁.support : Set Y₁) ⊆ O) {h : O.toScheme ⟶ Y₂}
    (hh : ∃ g : Y₁.PartialMap Y₂, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, Y₁.homOfLE hO ≫ g.hom = h) :
    h '' (O.ι ⁻¹' (T₁.support : Set Y₁)) = (T₂.support : Set Y₂) := by
  haveI := hY₁
  haveI := hY₂
  obtain ⟨g1, hg1, hT, hg1η⟩ := hη
  obtain ⟨g2, hg2, hO, hgh⟩ := hh
  have hηsupp : T₁.genericPoint ∈ (T₁.support : Set Y₁) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hηO : T₁.genericPoint ∈ O := hTO hηsupp
  haveI : IsIntegral Y₁ := inferInstance
  haveI : (Spec (CommRingCat.of k)).IsSeparated := inferInstance
  haveI : Y₂.IsSeparated := by
    have : IsSeparated (s₂ ≫ Limits.terminal.from (Spec (CommRingCat.of k))) := inferInstance
    rw [Limits.terminal.comp_from] at this
    exact ⟨this⟩
  obtain ⟨W, hW, hWl, hWr, hWe⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp (hg1.trans hg2.symm)
  rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom] at hWe
  let D : Y₁.Opens := g1.domain ⊓ O
  have hηD : T₁.genericPoint ∈ D := ⟨hT, hηO⟩
  have hDd : Dense (D : Set Y₁) := D.2.dense ⟨_, hηD⟩
  have hD1 : D ≤ g1.domain := inf_le_left
  have hD2 : D ≤ g2.domain := inf_le_right.trans hO
  have hDO : D ≤ O := inf_le_right
  have hWD : W ⊓ D ≤ D := inf_le_right
  have hWDd : Dense ((W ⊓ D : Y₁.Opens) : Set Y₁) := hW.inter_of_isOpen_left hDd W.2
  haveI : IsDominant (Y₁.homOfLE hWD) := Opens.isDominant_homOfLE hWDd hWD
  have hab : Y₁.homOfLE hD1 ≫ g1.hom = Y₁.homOfLE hD2 ≫ g2.hom := by
    refine ext_of_isDominant (Y₁.homOfLE hWD) ?_
    have := congrArg (fun φ => Y₁.homOfLE (inf_le_left : W ⊓ D ≤ W) ≫ φ) hWe
    simpa [← Category.assoc, Scheme.homOfLE_homOfLE] using this
  have hDh : Y₁.homOfLE hDO ≫ h = Y₁.homOfLE hD2 ≫ g2.hom := by
    rw [← hgh, ← Category.assoc, Scheme.homOfLE_homOfLE]
  have hηh : h ⟨T₁.genericPoint, hηO⟩ = T₂.genericPoint := by
    let x : D.toScheme := ⟨T₁.genericPoint, hηD⟩
    have e1 : Y₁.homOfLE hDO x = ⟨T₁.genericPoint, hηO⟩ :=
      Subtype.ext (Scheme.homOfLE_apply hDO x)
    have e2 : Y₁.homOfLE hD1 x = ⟨T₁.genericPoint, hT⟩ :=
      Subtype.ext (Scheme.homOfLE_apply hD1 x)
    rw [← e1, ← Scheme.Hom.comp_apply, hDh, ← hab, Scheme.Hom.comp_apply, e2]
    exact hg1η
  have hover : h ≫ s₂ = O.ι ≫ s₁ :=
    hom_comp_eq_of_isOver hφ hg2 (O.2.dense ⟨_, hηO⟩) hO hgh
  have hclosed' := isClosed_image_preimage_support (T₁ := T₁) hY₁ hY₂ hTO hover
  let η' : O.toScheme := ⟨T₁.genericPoint, hηO⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hx ⊢
    have hx' : x ∈ closure {η'} := by
      rw [O.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
      exact hx
    have := image_closure_subset_closure_image h.continuous ⟨x, hx', rfl⟩
    rwa [Set.image_singleton, hηh] at this
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    refine closure_minimal (Set.singleton_subset_iff.mpr ⟨η', ?_, hηh⟩) hclosed'
    exact hηsupp

end MMP.BCHM.RationalMap
