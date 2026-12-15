module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Morphisms.Birational.TransformBasics
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp

/-!
# Push-forward of divisors along a composite of birational contractions

Let `X`, `Y`, `Z` be normal varieties with projective morphisms `π : X ⟶ U`, `π_Y : Y ⟶ U` and
`π_Z : Z ⟶ U`, and let `φ : X ⤏ Y` and `ψ : Y ⤏ Z` be birational contractions over `U`. Then
push-forward of divisors along `ψ ∘ φ` is push-forward along `φ` followed by push-forward along
`ψ`: `(ψ ∘ φ)_* B = ψ_* (φ_* B)` for every divisor `B` on `X`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_comp`:
  `(ψ ∘ φ)_* B = ψ_* (φ_* B)`.

## Implementation notes

The composite `ψ ∘ φ` is `AlgebraicGeometry.Scheme.RationalMap.comp φ ψ`, defined when `φ` is
dominant, `X` is irreducible and `Y` is nonempty, so `transformDivisor_comp` takes the instance
arguments `[φ.IsDominant]`, `[IsIntegral X]` and `[IsIntegral Y]`, satisfied by every birational
map `φ : X ⤏ Y` between normal varieties. Push-forward of divisors is the birational transform
`Mori.RationalMap.transformDivisor`, defined for divisors with coefficients in an arbitrary
additive commutative monoid `R`, and `transformDivisor_comp` holds for arbitrary `R`; `ℝ`-divisors
are the case `R = ℝ`. In `transformDivisor_comp` the varieties `X`, `Y`, `Z` are normal but not
assumed quasi-projective, and the base `U` is an arbitrary scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

section Helpers

variable {X Y Z : Scheme.{u}}

/-- If a representative `g'` of `φ` is defined at the generic point `η_P` of a prime divisor `P`,
the transform of `P` under `φ` is the closure of `{g' η_P}`. -/
private theorem coe_transform_eq_closure_singleton' [Y.IsSeparated]
    {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    (Mori.RationalMap.transform φ P.idealSheaf.support : Set Y) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hη : P.genericPoint ∈ (P.idealSheaf.support : Set X) := by
    change P.genericPoint ∈ P.support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  refine le_antisymm ?_ ?_
  · have : Mori.RationalMap.transform φ P.idealSheaf.support ≤
        ⟨closure {g'.hom ⟨P.genericPoint, hP⟩}, isClosed_closure⟩ := by
      refine Mori.RationalMap.transform_le_iff.mpr fun g hg => ?_
      rintro _ ⟨q, hq, rfl⟩
      have hq' : P.genericPoint ⤳ g.domain.ι q := by
        have : g.domain.ι q ∈ P.support := hq
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
        exact specializes_iff_mem_closure.mpr this
      have hηg : P.genericPoint ∈ g.domain := hq'.mem_open g.domain.isOpen q.2
      have h1 := (g.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
        (x := ⟨P.genericPoint, hηg⟩)).mp (by rw [Scheme.Opens.ι_apply]; exact hq')
      have h2 := h1.map g.hom.continuous
      have h3 : g.hom ⟨P.genericPoint, hηg⟩ = g'.hom ⟨P.genericPoint, hP⟩ :=
        (Scheme.PartialMap.toRationalMap_eq_iff.mp (hg.trans hg'.symm)).hom_apply_eq hηg hP
      rw [h3] at h2
      exact specializes_iff_mem_closure.mp h2
    exact this
  · refine closure_minimal ?_ (Mori.RationalMap.transform φ P.idealSheaf.support).isClosed
    rw [Set.singleton_subset_iff]
    exact Mori.RationalMap.image_subset_transform g' hg' _ ⟨⟨P.genericPoint, hP⟩, hη, rfl⟩

/-- If the transform of a prime divisor `P` under `φ` is the prime divisor `E`, then the generic
point of `E` is the image of `η_P` under any representative of `φ` defined at `η_P`. -/
private theorem genericPoint_eq_of_transformPrimeDivisor_eq_some' [Y.IsSeparated]
    {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (h : Mori.RationalMap.transformPrimeDivisor φ P = some E)
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain) :
    E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩ := by
  have h1 := Mori.RationalMap.support_transformPrimeDivisor h
  rw [coe_transform_eq_closure_singleton' g' hg' P hP,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  exact (inseparable_iff_closure_eq.2 h1).eq

/-- If a representative `g'` of `φ` defined at `η_P` sends `η_P` to the generic point of the prime
divisor `E`, the transform of `P` under `φ` is `E`. -/
private theorem transformPrimeDivisor_eq_some_of_genericPoint_eq' [Y.IsSeparated]
    {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ)
    (hP : P.genericPoint ∈ g'.domain) (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [coe_transform_eq_closure_singleton' g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

/-- The transform of a prime divisor under a composite of rational maps. -/
private theorem transformPrimeDivisor_comp_eq_some [IsIntegral X] [Nonempty Y]
    [Y.IsSeparated] [Z.IsSeparated]
    {ϕ : X.RationalMap Y} [ϕ.IsDominant] {φ : Y.RationalMap Z}
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y} {F : Mori.PrimeDivisor Z}
    (h₁ : Mori.RationalMap.transformPrimeDivisor ϕ P = some Q)
    (h₂ : Mori.RationalMap.transformPrimeDivisor φ Q = some F) :
    Mori.RationalMap.transformPrimeDivisor (ϕ.comp φ) P = some F := by
  obtain ⟨g₁, hP, hg₁⟩ := Mori.RationalMap.definedAt_iff.mp
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₁).1
  obtain ⟨g₂, hQ, hg₂⟩ := Mori.RationalMap.definedAt_iff.mp
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₂).1
  have hQeq := genericPoint_eq_of_transformPrimeDivisor_eq_some' h₁ g₁ hg₁ hP
  have hFeq := genericPoint_eq_of_transformPrimeDivisor_eq_some' h₂ g₂ hg₂ hQ
  subst hg₁ hg₂
  haveI : IsDominant g₁.hom := by
    have := (Scheme.RationalMap.isDominant_iff g₁.toRationalMap).mp inferInstance
    exact this
  have hy : g₁.hom ⟨P.genericPoint, hP⟩ ∈ g₂.domain := by rw [← hQeq]; exact hQ
  obtain ⟨hd, hh⟩ := g₁.exists_comp_hom_apply g₂ _ hP hy
  rw [Scheme.RationalMap.toRationalMap_comp]
  refine transformPrimeDivisor_eq_some_of_genericPoint_eq' (g' := g₁.comp g₂) rfl hd ?_
  rw [hh, hFeq]
  exact congrArg g₂.hom (Subtype.ext hQeq)

/-- The composite of two birational maps is birational. -/
private theorem isBirational_comp [IsIntegral X] [Nonempty Y] {ϕ : X.RationalMap Y}
    [ϕ.IsDominant] {φ : Y.RationalMap Z} (h₁ : Mori.RationalMap.IsBirational ϕ)
    (h₂ : Mori.RationalMap.IsBirational φ) : Mori.RationalMap.IsBirational (ϕ.comp φ) := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, e₁.toRationalMap_trans e₂⟩

/-- For a birational map `φ : X ⤏ Y` between integral separated schemes with `Y` normal, two
prime divisors of `X` whose transforms under `φ` are the same prime divisor `E` are equal. -/
private theorem eq_of_transformPrimeDivisor_eq_some [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [Scheme.IsSeparated X] [Scheme.IsSeparated Y]
    {φ : X.RationalMap Y} {ψ : Y.RationalMap X} (hψ : Mori.RationalMap.IsInverse φ ψ)
    {D₁ D₂ : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (h₁ : Mori.RationalMap.transformPrimeDivisor φ D₁ = some E)
    (h₂ : Mori.RationalMap.transformPrimeDivisor φ D₂ = some E) : D₁ = D₂ := by
  obtain ⟨e, he, -⟩ := hψ
  set g := φ.toPartialMap with hg
  have hgφ : g.toRationalMap = φ := Scheme.RationalMap.toRationalMap_toPartialMap φ
  have hd₁ : D₁.genericPoint ∈ g.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₁).1
  have hd₂ : D₂.genericPoint ∈ g.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₂).1
  have hx₁ := genericPoint_eq_of_transformPrimeDivisor_eq_some' h₁ g hgφ hd₁
  have hx₂ := genericPoint_eq_of_transformPrimeDivisor_eq_some' h₂ g hgφ hd₂
  haveI : Nonempty g.domain := ⟨⟨_, hd₁⟩⟩
  obtain ⟨W, hW, hWe, hWg, hres⟩ :=
    Scheme.PartialMap.toRationalMap_eq_iff.mp (he.trans hgφ.symm)
  simp only [Scheme.PartialMap.restrict_hom] at hres
  have hWne : (W : Set X).Nonempty := hW.nonempty
  haveI : Nonempty W := hWne.to_subtype
  let W' : g.domain.toScheme.Opens := (X.homOfLE hWg).opensRange
  have hW'ι : W'.ι = (X.homOfLE hWg).isoOpensRange.inv ≫ X.homOfLE hWg := by
    rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
  have hcomp : W'.ι ≫ g.hom =
      (X.homOfLE hWg).isoOpensRange.inv ≫ X.homOfLE hWe ≫ e.toPartialMap.hom := by
    rw [hW'ι, Category.assoc, ← hres]
  haveI he' : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  haveI : IsOpenImmersion (W'.ι ≫ g.hom) := by
    rw [hcomp]
    infer_instance
  haveI : Nonempty W' := ⟨(X.homOfLE hWg).isoOpensRange.hom (Classical.arbitrary W)⟩
  haveI : IsDominant (W'.ι ≫ g.hom) :=
    ⟨(W'.ι ≫ g.hom).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  haveI : IsDominant g.hom := IsDominant.of_comp W'.ι g.hom
  haveI : IsSeparated g.hom := by
    have : g.hom ≫ Limits.terminal.from Y = g.domain.ι ≫ Limits.terminal.from X :=
      Limits.terminal.hom_ext _ _
    haveI : IsSeparated (g.hom ≫ Limits.terminal.from Y) := by rw [this]; infer_instance
    exact IsSeparated.of_comp g.hom (Limits.terminal.from Y)
  have hμ : Function.Bijective (AlgebraicGeometry.functionFieldMap g.hom) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion g.hom W'
      ⟨_, (Classical.arbitrary W').2⟩
  have := E.isDiscreteValuationRing_localRing
  haveI : ValuationRing (Y.presheaf.stalk (g.hom ⟨_, hd₁⟩)) := by
    rw [← hx₁]; infer_instance
  haveI : ValuationRing (Y.presheaf.stalk (g.hom ⟨_, hd₂⟩)) := by
    rw [← hx₂]; infer_instance
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing g.hom hμ ⟨_, hd₁⟩
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing g.hom hμ ⟨_, hd₂⟩
  have h := MMP.Positivity.eq_of_isIso_stalkMap g.hom hμ (x₁ := ⟨_, hd₁⟩) (x₂ := ⟨_, hd₂⟩)
    (hx₂.symm.trans hx₁)
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (congrArg Subtype.val h)

/-- If the composite `ψ ∘ φ` of two birational contractions sends the prime divisor `P` to the
prime divisor `F`, then `φ` sends `P` to a prime divisor `Q` which `ψ` sends to `F`. -/
private theorem exists_of_comp_eq_some {U : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [X.IsSeparated] [Y.IsSeparated]
    [Z.IsSeparated] {π : X ⟶ U} {πY : Y ⟶ U} {πZ : Z ⟶ U}
    {φ : X.RationalMap Y} [φ.IsDominant] {ψ : Y.RationalMap Z}
    (hφ : IsBirationalContractionOver π πY φ) (hψ : IsBirationalContractionOver πY πZ ψ)
    {P : Mori.PrimeDivisor X} {F : Mori.PrimeDivisor Z}
    (h : Mori.RationalMap.transformPrimeDivisor (φ.comp ψ) P = some F) :
    ∃ Q, Mori.RationalMap.transformPrimeDivisor φ P = some Q ∧
      Mori.RationalMap.transformPrimeDivisor ψ Q = some F := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Mori.RationalMap.transformPrimeDivisor ψ Q = some F := by
    by_contra hne
    exact hψ.not_isInverseExceptional F fun Q hQ => hne ⟨Q, hQ⟩
  obtain ⟨P', hP'⟩ : ∃ P', Mori.RationalMap.transformPrimeDivisor φ P' = some Q := by
    by_contra hne
    exact hφ.not_isInverseExceptional Q fun P' hP' => hne ⟨P', hP'⟩
  have hη := transformPrimeDivisor_comp_eq_some hP' hQ
  obtain ⟨χ, hχ⟩ := (isBirational_comp hφ.isBirational hψ.isBirational).exists_isInverse
  obtain rfl := eq_of_transformPrimeDivisor_eq_some hχ h hη
  exact ⟨Q, hP', hQ⟩

/-- The transform of a prime divisor under a composite of birational contractions is the
transform of the transform. -/
private theorem transformPrimeDivisor_comp_eq_bind {U : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [X.IsSeparated]
    [Y.IsSeparated] [Z.IsSeparated] {π : X ⟶ U} {πY : Y ⟶ U} {πZ : Z ⟶ U}
    {φ : X.RationalMap Y} [φ.IsDominant] {ψ : Y.RationalMap Z}
    (hφ : IsBirationalContractionOver π πY φ) (hψ : IsBirationalContractionOver πY πZ ψ)
    (P : Mori.PrimeDivisor X) :
    Mori.RationalMap.transformPrimeDivisor (φ.comp ψ) P =
      (Mori.RationalMap.transformPrimeDivisor φ P).bind
        (Mori.RationalMap.transformPrimeDivisor ψ) := by
  cases hφP : Mori.RationalMap.transformPrimeDivisor φ P with
  | none =>
    rw [Option.bind_none]
    by_contra hne
    obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨Q, hQ, -⟩ := exists_of_comp_eq_some hφ hψ hF
    rw [hφP] at hQ
    exact absurd hQ (by simp)
  | some Q =>
    rw [Option.bind_some]
    cases hψQ : Mori.RationalMap.transformPrimeDivisor ψ Q with
    | some F => exact transformPrimeDivisor_comp_eq_some hφP hψQ
    | none =>
      by_contra hne
      obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨Q', hQ', hF'⟩ := exists_of_comp_eq_some hφ hψ hF
      rw [hφP, Option.some.injEq] at hQ'
      rw [← hQ', hψQ] at hF'
      exact absurd hF' (by simp)

end Helpers

/-- **Push-forward along a composite of birational contractions.** Let `X`, `Y`, `Z` be normal
varieties over `k` with morphisms to `U`, and let `φ : X ⤏ Y` and `ψ : Y ⤏ Z` be birational
contractions over `U`. Then for every divisor `B` on `X`, `(ψ ∘ φ)_* B = ψ_* (φ_* B)`. -/
@[mmp "lem_bcv_model_composition_pushforward"]
public theorem IsBirationalContractionOver.transformDivisor_comp
    {k : Type u} [Field k] {X Y Z U : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {π : X ⟶ U} {πY : Y ⟶ U} {πZ : Z ⟶ U}
    {φ : X.RationalMap Y} [φ.IsDominant] {ψ : Y.RationalMap Z}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY) (hZ : IsNormalVariety k sZ)
    (hφ : IsBirationalContractionOver π πY φ) (hψ : IsBirationalContractionOver πY πZ ψ)
    {R : Type*} [AddCommMonoid R] (B : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor (X := X) (Y := Z) (φ.comp ψ) B =
      Mori.RationalMap.transformDivisor (X := Y) ψ
        (Mori.RationalMap.transformDivisor (X := X) φ B) := by
  haveI : IsIntegral Z := hZ.1.toIsIntegral
  haveI : IsNormal Z := hZ.2
  haveI : IsLocallyNoetherian Z := by
    haveI := hZ.1
    exact LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : Scheme.IsSeparated X := by
    haveI := hX.1
    exact .of_isSeparated_hom sX
  haveI : Scheme.IsSeparated Y := by
    haveI := hY.1
    exact .of_isSeparated_hom sY
  haveI : Scheme.IsSeparated Z := by
    haveI := hZ.1
    exact .of_isSeparated_hom sZ
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add B B' h h' => rw [map_add, map_add, map_add, h, h']
  | single P r =>
    rw [Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single,
      transformPrimeDivisor_comp_eq_bind hφ hψ P]
    cases hφP : Mori.RationalMap.transformPrimeDivisor φ P with
    | none => simp
    | some Q => simp [Mori.RationalMap.transformDivisor_single]

end MMP.BCHM.RationalMap
