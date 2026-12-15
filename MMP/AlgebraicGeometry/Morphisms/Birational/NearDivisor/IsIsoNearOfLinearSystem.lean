module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.MorphismNearDivisor
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMapBirational
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapGerm
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Isomorphism near a divisor for small birational maps inducing an isomorphism of divisors

Let `U` be a normal projective variety, `π₁ : Y₁ ⟶ U` and `π₂ : Y₂ ⟶ U` projective morphisms of
`ℚ`-factorial normal varieties, and `χ : Y₁ ⤏ Y₂` a small birational map over `U`. Let `T₁` be a
normal prime divisor of `Y₁` whose transform `T₂ = χ_* T₁` is a normal prime divisor, and suppose
the induced map `σ = χ_{T₁} : T₁ ⤏ T₂` is an isomorphism. Suppose there are `ℝ`-divisors `Γ₂` on
`Y₂` and `Γ'₁` on `Y₁`, with coefficient `1` along `T₂` and `T₁`, such that `K_{Y₂} + Γ₂` and
`K_{Y₁} + Γ'₁` are ample over `U`, and such that the differents match under `σ`:
`σ^* Diff_{T₂}(Γ₂ - T₂) = Diff_{T₁}((χ⁻¹)_* Γ₂ - T₁)` and
`(σ⁻¹)^* Diff_{T₁}(Γ'₁ - T₁) = Diff_{T₂}(χ_* Γ'₁ - T₂)`. Then `χ` is an isomorphism near `T₁`.

Ampleness of `K_{Y₂} + Γ₂` together with the equality of differents along `σ` makes `χ` a
morphism `h₁` on an open neighbourhood of `T₁` with `h₁(T₁) = T₂`; ampleness of `K_{Y₁} + Γ'₁`
together with the equality of differents along `σ⁻¹` makes `χ⁻¹` a morphism `h₂` on an open
neighbourhood of `T₂` with `h₂(T₂) = T₁`. The composites `h₂ ∘ h₁` and `h₁ ∘ h₂` agree with the
identity on dense opens, hence on their whole domains, so `h₁` and `h₂` restrict to inverse
isomorphisms between open neighbourhoods of `T₁` and `T₂`.

## Main results

* `BCHM.RationalMap.IsSmallBirationalMapOver.isIsoNear_support`: `χ` is an isomorphism near `T₁`.

## Implementation notes

As in [BCHM], the varieties are schemes over `ℂ`, with structure morphisms `sU`, `sY₁`, `sY₂`, and
`π₁`, `π₂` are morphisms over `ℂ`; the proof rests on a smooth common resolution of `χ` along `T₁`,
that is, on resolution of singularities. The prime divisors `T₁`, `T₂` are prime divisors `P₁`,
`P₂` regarded as schemes through their reduced closed subscheme structures, with inclusions
`P₁.idealSheaf.subschemeι` and `P₂.idealSheaf.subschemeι`; the instance arguments on these
subschemes other than normality hold for every prime divisor of a variety. The condition
`T₂ = χ_* T₁` is `Mori.RationalMap.transformPrimeDivisor χ P₁ = some P₂`.

That the induced map `BCHM.RationalMap.inducedMap` is an isomorphism is the existence of an
isomorphism `e : T₁ ≅ T₂` of schemes representing `σ`. For an isomorphism `σ`, `σ^* D = (σ⁻¹)_* D`
is the birational transform `Mori.RationalMap.transformDivisor` along `σ⁻¹`. The inverse `χ⁻¹` is a
rational map `ψ` with `Mori.RationalMap.IsInverse χ ψ`; such a `ψ` is unique.

Canonical divisors `K₁`, `K₂` of `Y₁`, `Y₂` of dimension `n + 1` are explicit arguments; ampleness
and the differents do not depend on the choice of `K₁`, `K₂`. The different is the predicate
`Mori.RDivisor.IsFormIndependentDifferent`, computed with forms of degree `n + 1` on `Yᵢ` and `n`
on `Tᵢ`; an equality `σ^* Diff_{T₂}(B₂) = Diff_{T₁}(B₁)` of differents is the existence of a
divisor `Θ₂ = Diff_{T₂}(B₂)` with `σ^* Θ₂ = Diff_{T₁}(B₁)`. Ampleness of an `ℝ`-divisor over `U` is
`Flips.IsRelativelyAmple`, `ℚ`-factoriality (which contains being a normal variety) is
`Fourfold.IsQFactorial`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsSmallBirationalMapOver

open MMP.Mori

section Glue

/-- An inverse of a rational map is dominant on the left. -/
private theorem isDominant_of_isInverse_left' {X Y : Scheme.{0}} {f : X.RationalMap Y}
    {h : Y.RationalMap X} (H : Mori.RationalMap.IsInverse f h) : f.IsDominant := by
  obtain ⟨e, rfl, -⟩ := H
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
    e.isDominant_toPartialMap_hom

/-- A rational map followed by its inverse is the identity. -/
private theorem comp_eq_id_of_isInverse' {X Y : Scheme.{0}} [IsIntegral X] [Nonempty Y]
    {f : X.RationalMap Y} {h : Y.RationalMap X} [f.IsDominant]
    (H : Mori.RationalMap.IsInverse f h) : f.comp h = Scheme.RationalMap.id X := by
  obtain ⟨e, rfl, rfl⟩ := H
  haveI := e.isDominant_toPartialMap_hom
  have h := Scheme.PartialMap.toRationalMap_comp_eq_of_lift e.toPartialMap
    e.symm.toPartialMap (O := e.source) e.dense_source le_rfl e.iso.hom (by
      change e.iso.hom ≫ e.target.ι = (X.homOfLE (le_refl e.source)) ≫ e.iso.hom ≫ e.target.ι
      rw [Scheme.homOfLE_rfl, Category.id_comp])
  refine h.trans ?_
  change _ = (Scheme.PartialMap.id X).toRationalMap
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨e.source, e.dense_source, (le_refl e.source),
    (le_top : e.source ≤ (Scheme.PartialMap.id X).domain), ?_⟩
  simp [Scheme.PartialMap.restrict, Scheme.PartialMap.id]
  change e.iso.hom ≫ e.iso.inv ≫ e.source.ι = _
  rw [Iso.hom_inv_id_assoc]
  exact (Scheme.homOfLE_ι _ _).symm

/-- If a representative of `χ` followed by a representative of `ψ` is the identity, then `ψ ∘ χ`
is the identity on points where both are defined. -/
private theorem apply_comp_eq_self {Y₁ Y₂ : Scheme.{0}} [IsIntegral Y₁] [Nonempty Y₂]
    [Y₁.IsSeparated] (p : Y₁.PartialMap Y₂) [IsDominant p.hom] (q : Y₂.PartialMap Y₁)
    (h : p.toRationalMap.comp q.toRationalMap = Scheme.RationalMap.id Y₁)
    {x : Y₁} (hx : x ∈ p.domain) (hy : p.hom ⟨x, hx⟩ ∈ q.domain) :
    q.hom ⟨p.hom ⟨x, hx⟩, hy⟩ = x := by
  obtain ⟨hd, hh⟩ := p.exists_comp_hom_apply q x hx hy
  rw [← hh]
  have h1 : (p.comp q).toRationalMap = (Scheme.PartialMap.id Y₁).toRationalMap := by
    rw [← Scheme.RationalMap.toRationalMap_comp]; exact h
  have h2 := (Scheme.PartialMap.toRationalMap_eq_iff.mp h1).hom_apply_eq hd
    (trivial : x ∈ (Scheme.PartialMap.id Y₁).domain)
  rw [h2]; rfl

/-- The composite of a representative of `χ` and one of `ψ` is the inclusion where defined. -/
private theorem comp_hom_eq_ι {Y₁ Y₂ : Scheme.{0}} [IsIntegral Y₁] [Nonempty Y₂]
    [Y₁.IsSeparated] (p : Y₁.PartialMap Y₂) [IsDominant p.hom] (q : Y₂.PartialMap Y₁)
    (h : p.toRationalMap.comp q.toRationalMap = Scheme.RationalMap.id Y₁)
    {V : Y₁.Opens} (hV : Dense (V : Set Y₁)) (hVp : V ≤ p.domain)
    (β : V.toScheme ⟶ q.domain.toScheme) (hβ : β ≫ q.domain.ι = Y₁.homOfLE hVp ≫ p.hom) :
    β ≫ q.hom = V.ι := by
  have h1 := p.toRationalMap_comp_eq_of_lift q hV hVp β hβ
  rw [h] at h1
  have h2 := Scheme.PartialMap.toRationalMap_eq_iff.mp h1.symm
  have h3 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)
    (f := (⟨V, hV, β ≫ q.hom⟩ : Y₁.PartialMap Y₁)) (g := 𝟙 Y₁)).mp h2
  simpa using h3

/-- The open subset of `Y₁` of points of `O₁` at which `p` is defined and which `p` maps into
`O₂`. -/
private def nbhd {Y₁ Y₂ : Scheme.{0}} (p : Y₁.PartialMap Y₂) (O₁ : Y₁.Opens) (O₂ : Y₂.Opens) :
    Y₁.Opens :=
  O₁ ⊓ p.domain.ι ''ᵁ (p.hom ⁻¹ᵁ O₂)

private theorem mem_nbhd_iff {Y₁ Y₂ : Scheme.{0}} (p : Y₁.PartialMap Y₂) (O₁ : Y₁.Opens)
    (O₂ : Y₂.Opens) (x : Y₁) :
    x ∈ nbhd p O₁ O₂ ↔ x ∈ O₁ ∧ ∃ hx : x ∈ p.domain, p.hom ⟨x, hx⟩ ∈ O₂ := by
  constructor
  · rintro ⟨h1, z, hz, hzx⟩
    have hx : x ∈ p.domain := by rw [← hzx]; exact z.2
    refine ⟨h1, hx, ?_⟩
    have hz' : (⟨x, hx⟩ : p.domain.toScheme) = z := Subtype.ext hzx.symm
    rw [hz']; exact hz
  · rintro ⟨h1, hx, hO⟩
    exact ⟨h1, ⟨x, hx⟩, hO, rfl⟩

private theorem apply_mem_nbhd {Y₁ Y₂ : Scheme.{0}} [IsIntegral Y₁] [Nonempty Y₂]
    [Y₁.IsSeparated] (p : Y₁.PartialMap Y₂) [IsDominant p.hom] (q : Y₂.PartialMap Y₁)
    (h : p.toRationalMap.comp q.toRationalMap = Scheme.RationalMap.id Y₁)
    {O₁ : Y₁.Opens} {O₂ : Y₂.Opens} (hO₂ : O₂ ≤ q.domain) {x : Y₁} (hx : x ∈ nbhd p O₁ O₂) :
    ∃ hx' : x ∈ p.domain, p.hom ⟨x, hx'⟩ ∈ nbhd q O₂ O₁ := by
  obtain ⟨hxO, hx', hy⟩ := (mem_nbhd_iff p O₁ O₂ x).mp hx
  refine ⟨hx', (mem_nbhd_iff q O₂ O₁ _).mpr ⟨hy, hO₂ hy, ?_⟩⟩
  rw [apply_comp_eq_self p q h hx' (hO₂ hy)]
  exact hxO

/-- If `g₁` represents `χ` and `g₂` represents its inverse, and both are defined on opens `O₁`,
`O₂`, then `χ` is an isomorphism near any nonempty set `S ⊆ O₁` which `g₁` maps into `O₂`. -/
private theorem isIsoNear_of_isInverse {Y₁ Y₂ : Scheme.{0}} [IsIntegral Y₁] [IsIntegral Y₂]
    [Y₁.IsSeparated] [Y₂.IsSeparated] {χ : Y₁.RationalMap Y₂} {ψ : Y₂.RationalMap Y₁}
    (hψ : Mori.RationalMap.IsInverse χ ψ)
    {O₁ : Y₁.Opens} {O₂ : Y₂.Opens} {g₁ : Y₁.PartialMap Y₂} {g₂ : Y₂.PartialMap Y₁}
    (hg₁ : g₁.toRationalMap = χ) (hg₂ : g₂.toRationalMap = ψ)
    (hO₁ : O₁ ≤ g₁.domain) (hO₂ : O₂ ≤ g₂.domain) {S : Set Y₁} (hSne : S.Nonempty)
    (hS : S ⊆ O₁) (hS₂ : ∀ x (hx : x ∈ S), g₁.hom ⟨x, hO₁ (hS hx)⟩ ∈ O₂) :
    Mori.RationalMap.IsIsoNear χ S := by
  have hbir := hψ.isBirational
  have hbir' := hψ.isBirational_inverse
  haveI : IsDominant g₁.hom := hbir.isDominant_hom g₁ hg₁
  haveI : IsDominant g₂.hom := hbir'.isDominant_hom g₂ hg₂
  haveI : Nonempty Y₁ := inferInstance
  haveI : Nonempty Y₂ := inferInstance
  haveI : χ.IsDominant := isDominant_of_isInverse_left' hψ
  haveI : ψ.IsDominant := isDominant_of_isInverse_left' hψ.symm
  have h12 : g₁.toRationalMap.comp g₂.toRationalMap = Scheme.RationalMap.id Y₁ := by
    subst hg₁ hg₂; exact comp_eq_id_of_isInverse' hψ
  have h21 : g₂.toRationalMap.comp g₁.toRationalMap = Scheme.RationalMap.id Y₂ := by
    subst hg₁ hg₂; exact comp_eq_id_of_isInverse' hψ.symm
  let N₁ : Y₁.Opens := nbhd g₁ O₁ O₂
  let N₂ : Y₂.Opens := nbhd g₂ O₂ O₁
  have hSN₁ : S ⊆ N₁ := fun x hx =>
    (mem_nbhd_iff g₁ O₁ O₂ x).mpr ⟨hS hx, hO₁ (hS hx), hS₂ x hx⟩
  have hN₁g : N₁ ≤ g₁.domain := fun x hx => ((mem_nbhd_iff g₁ O₁ O₂ x).mp hx).2.choose
  have hN₂g : N₂ ≤ g₂.domain := fun x hx => ((mem_nbhd_iff g₂ O₂ O₁ x).mp hx).2.choose
  have hN₁ne : (N₁ : Set Y₁).Nonempty := hSne.mono hSN₁
  have hN₁d : Dense (N₁ : Set Y₁) := N₁.isOpen.dense hN₁ne
  -- the map `N₁ ⟶ N₂`
  have hrange₁ : Set.range (Y₁.homOfLE hN₁g ≫ g₁.hom) ⊆ Set.range N₂.ι := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨hx', hy⟩ := apply_mem_nbhd g₁ g₂ h12 hO₂ z.2
    refine ⟨⟨g₁.hom ⟨z.1, hx'⟩, hy⟩, ?_⟩
    have : Y₁.homOfLE hN₁g z = ⟨z.1, hx'⟩ := Subtype.ext (Scheme.homOfLE_apply _ _)
    rw [Scheme.Hom.comp_apply, this]
    rfl
  have hrange₂ : Set.range (Y₂.homOfLE hN₂g ≫ g₂.hom) ⊆ Set.range N₁.ι := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨hx', hy⟩ := apply_mem_nbhd g₂ g₁ h21 hO₁ z.2
    refine ⟨⟨g₂.hom ⟨z.1, hx'⟩, hy⟩, ?_⟩
    have : Y₂.homOfLE hN₂g z = ⟨z.1, hx'⟩ := Subtype.ext (Scheme.homOfLE_apply _ _)
    rw [Scheme.Hom.comp_apply, this]
    rfl
  let α : N₁.toScheme ⟶ N₂.toScheme := IsOpenImmersion.lift N₂.ι _ hrange₁
  let β : N₂.toScheme ⟶ N₁.toScheme := IsOpenImmersion.lift N₁.ι _ hrange₂
  have hα : α ≫ N₂.ι = Y₁.homOfLE hN₁g ≫ g₁.hom := IsOpenImmersion.lift_fac _ _ _
  have hβ : β ≫ N₁.ι = Y₂.homOfLE hN₂g ≫ g₂.hom := IsOpenImmersion.lift_fac _ _ _
  have hN₂ne : (N₂ : Set Y₂).Nonempty := by
    obtain ⟨x, hx⟩ := hN₁ne
    exact ⟨N₂.ι (α ⟨x, hx⟩), (α ⟨x, hx⟩).2⟩
  have hN₂d : Dense (N₂ : Set Y₂) := N₂.isOpen.dense hN₂ne
  have hαβ : α ≫ β = 𝟙 _ := by
    rw [← cancel_mono N₁.ι, Category.assoc, hβ, Category.id_comp]
    refine comp_hom_eq_ι g₁ g₂ h12 hN₁d hN₁g (α ≫ Y₂.homOfLE hN₂g) ?_
    rw [Category.assoc, Scheme.homOfLE_ι, hα]
  have hβα : β ≫ α = 𝟙 _ := by
    rw [← cancel_mono N₂.ι, Category.assoc, hα, Category.id_comp]
    refine comp_hom_eq_ι g₂ g₁ h21 hN₂d hN₂g (β ≫ Y₁.homOfLE hN₁g) ?_
    rw [Category.assoc, Scheme.homOfLE_ι, hβ]
  exact ⟨N₁, N₂, hSN₁, ⟨α, β, hαβ, hβα⟩, g₁, hg₁, hN₁g, hα.symm⟩

end Glue

section InverseSide

open TopologicalSpace

/-- The inverse of a small birational map over `U` is a small birational map over `U`. -/
private theorem isSmallBirationalMapOver_inverse {U Y₁ Y₂ : Scheme.{0}} {π₁ : Y₁ ⟶ U}
    {π₂ : Y₂ ⟶ U} {χ : Y₁.RationalMap Y₂} (hχ : IsSmallBirationalMapOver π₁ π₂ χ)
    {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ) :
    IsSmallBirationalMapOver π₂ π₁ ψ := by
  obtain ⟨ψ₀, hψ₀, hc⟩ := hχ.exists_isInverse
  have := (MMP.Positivity.IsBirational.existsUnique_isInverse
    hχ.isBirationalContractionOver.isBirational).unique hψ₀ hψ
  subst this
  exact ⟨hc, χ, hψ.symm, hχ.isBirationalContractionOver⟩

/-- The generic point of a prime divisor lies in an open whose complement has codimension at least
two. -/
private theorem genericPoint_mem_of_two_le {X : Scheme.{0}} {O : X.Opens}
    (hO : 2 ≤ closedsCodimension O.compl) (P : Mori.PrimeDivisor X) : P.genericPoint ∈ O := by
  by_contra h
  have := le_closedsCodimension_iff.mp hO (IrreducibleCloseds.closureSingleton P.genericPoint)
    (closure_minimal (Set.singleton_subset_iff.mpr h) O.compl.isClosed)
  rw [P.codimension_closure_genericPoint] at this
  exact absurd this (by norm_num)

/-- If `χ` sends the prime divisor `P₁` to `P₂` and its inverse `ψ` is a morphism in codimension
one, then `ψ` sends `P₂` to `P₁`. -/
private theorem transformPrimeDivisor_inverse {Y₁ Y₂ : Scheme.{0}} [IsIntegral Y₁]
    [IsIntegral Y₂] [Y₁.IsSeparated] [Y₂.IsSeparated] {χ : Y₁.RationalMap Y₂}
    {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ)
    (hcod : Flips.RationalMap.IsMorphismInCodimOne ψ)
    {P₁ : Mori.PrimeDivisor Y₁} {P₂ : Mori.PrimeDivisor Y₂}
    (hP : Mori.RationalMap.transformPrimeDivisor χ P₁ = some P₂) :
    Mori.RationalMap.transformPrimeDivisor ψ P₂ = some P₁ := by
  haveI : χ.IsDominant := isDominant_of_isInverse_left' hψ
  set p := χ.toPartialMap with hpdef
  have hp : p.toRationalMap = χ := Scheme.RationalMap.toRationalMap_toPartialMap χ
  haveI : IsDominant p.hom := hψ.isBirational.isDominant_hom p hp
  set q := ψ.toPartialMap with hqdef
  have hq : q.toRationalMap = ψ := Scheme.RationalMap.toRationalMap_toPartialMap ψ
  have hη₁ : P₁.genericPoint ∈ p.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hP).1
  have hη₂ : P₂.genericPoint = p.hom ⟨P₁.genericPoint, hη₁⟩ :=
    MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP p hp hη₁
  have hη₂q : P₂.genericPoint ∈ q.domain := genericPoint_mem_of_two_le hcod P₂
  have hy : p.hom ⟨P₁.genericPoint, hη₁⟩ ∈ q.domain := hη₂ ▸ hη₂q
  have h12 : p.toRationalMap.comp q.toRationalMap = Scheme.RationalMap.id Y₁ :=
    (Scheme.RationalMap.comp_congr hp hq).trans
      (comp_eq_id_of_isInverse' hψ)
  have key := apply_comp_eq_self p q h12 hη₁ hy
  refine MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq q hq hη₂q ?_
  have : (⟨P₂.genericPoint, hη₂q⟩ : q.domain.toScheme) = ⟨p.hom ⟨P₁.genericPoint, hη₁⟩, hy⟩ :=
    Subtype.ext hη₂
  rw [this]
  exact key.symm

/-- The identity rational map sends a prime divisor to itself. -/
private theorem transformPrimeDivisor_id {X : Scheme.{0}} [IsReduced X] [X.IsSeparated]
    (P : Mori.PrimeDivisor X) :
    Mori.RationalMap.transformPrimeDivisor (Scheme.RationalMap.id X) P = some P :=
  MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (Scheme.PartialMap.id X) rfl trivial
    rfl

/-- The map induced by the identity on a prime divisor is the identity. -/
private theorem inducedMap_id {X : Scheme.{0}} [IsReduced X] [X.IsSeparated]
    (P : Mori.PrimeDivisor X) {φ : X.RationalMap X} (hφ : φ = Scheme.RationalMap.id X)
    (h : Mori.RationalMap.transformPrimeDivisor φ P = some P) :
    inducedMap φ h = Scheme.RationalMap.id P.idealSheaf.subscheme := by
  subst hφ
  haveI := P.integral
  haveI : P.idealSheaf.subscheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from P.idealSheaf.subschemeι]; infer_instance⟩
  set p := (Scheme.RationalMap.id X).toPartialMap with hpdef
  have hp : p.toRationalMap = Scheme.RationalMap.id X :=
    Scheme.RationalMap.toRationalMap_toPartialMap _
  have hpι : p.hom = p.domain.ι := by
    have := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)
      (f := p) (g := 𝟙 X)).mp (Scheme.PartialMap.toRationalMap_eq_iff.mp hp)
    simpa using this
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ?_
  refine (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)
    (g := 𝟙 P.idealSheaf.subscheme)).mpr ?_
  rw [← cancel_mono P.idealSheaf.subschemeι]
  refine (IsClosedImmersion.lift_fac _ _ _).trans ?_
  show Scheme.Hom.resLE P.idealSheaf.subschemeι p.domain
      (P.idealSheaf.subschemeι ⁻¹ᵁ p.domain) le_rfl ≫ p.hom =
    ((P.idealSheaf.subschemeι ⁻¹ᵁ p.domain).ι ≫ 𝟙 _) ≫ P.idealSheaf.subschemeι
  rw [hpι]
  simp

/-- An isomorphism followed by its inverse is the identity rational map. -/
private theorem iso_inv_comp_hom {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B] (e : A ≅ B) :
    e.inv.toRationalMap.comp e.hom.toRationalMap = Scheme.RationalMap.id B := by
  rw [Scheme.RationalMap.comp_toRationalMap]
  show (e.inv.toPartialMap.toRationalMap).compHom e.hom = _
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.Hom.toPartialMap_compHom,
    Iso.inv_hom_id]

/-- A map over `U` is a map over the base field when the structure morphisms factor through `U`. -/
private theorem isOver_comp_aux' {X Y U S : Scheme.{0}} [IsIntegral X] {χ : X.RationalMap Y}
    {π₁ : X ⟶ U} {π₂ : Y ⟶ U} (hχ : Flips.RationalMap.IsOver π₁ π₂ χ) (sU : U ⟶ S) :
    Flips.RationalMap.IsOver (π₁ ≫ sU) (π₂ ≫ sU) χ := by
  unfold Flips.RationalMap.IsOver at hχ ⊢
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  have h := congrArg Scheme.RationalMap.fromFunctionField hχ
  rw [MMP.Flips.RationalMap.fromFunctionField_compHom,
    Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at h ⊢
  rw [← Category.assoc, h, Category.assoc]

/-- The map induced on `P₂` by the inverse `ψ` of `χ` is the inverse of the isomorphism induced
by `χ` on `P₁`. -/
private theorem inducedMap_inverse_eq {Y₁ Y₂ : Scheme.{0}} {sY₁ : Y₁ ⟶ Spec (.of ℂ)}
    {sY₂ : Y₂ ⟶ Spec (.of ℂ)} [IsIntegral Y₁] [IsIntegral Y₂] [Y₁.IsSeparated]
    [Y₂.IsSeparated] (hX : Mori.IsVariety ℂ sY₁) (hY : Mori.IsNormalVariety ℂ sY₂)
    {χ : Y₁.RationalMap Y₂} {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ)
    (hχk : Flips.RationalMap.IsOver sY₁ sY₂ χ)
    {P₁ : Mori.PrimeDivisor Y₁} {P₂ : Mori.PrimeDivisor Y₂}
    (hP : Mori.RationalMap.transformPrimeDivisor χ P₁ = some P₂)
    (hP' : Mori.RationalMap.transformPrimeDivisor ψ P₂ = some P₁)
    {e : P₁.idealSheaf.subscheme ≅ P₂.idealSheaf.subscheme}
    (he : inducedMap χ hP = e.hom.toRationalMap) :
    inducedMap ψ hP' = e.inv.toRationalMap := by
  haveI := P₁.integral
  haveI := P₂.integral
  haveI : χ.IsDominant := isDominant_of_isInverse_left' hψ
  have hid : χ.comp ψ = Scheme.RationalMap.id Y₁ := comp_eq_id_of_isInverse' hψ
  have h'' : Mori.RationalMap.transformPrimeDivisor (χ.comp ψ) P₁ = some P₁ := by
    rw [hid]; exact transformPrimeDivisor_id P₁
  obtain ⟨hdom, hcomp⟩ :=
    (isBirational_inducedMap hX hY hψ.isBirational hχk hP).2 hP' h''
  rw [inducedMap_id P₁ hid h''] at hcomp
  have hc : e.inv.toRationalMap.comp (inducedMap χ hP) =
      Scheme.RationalMap.id P₂.idealSheaf.subscheme := by
    rw [he]; exact iso_inv_comp_hom e
  calc inducedMap ψ hP' = (Scheme.RationalMap.id _).comp (inducedMap ψ hP') :=
        (Scheme.RationalMap.id_comp _).symm
    _ = (e.inv.toRationalMap.comp (inducedMap χ hP)).comp (inducedMap ψ hP') :=
        (Scheme.RationalMap.comp_congr hc.symm rfl)
    _ = e.inv.toRationalMap.comp ((inducedMap χ hP).comp (inducedMap ψ hP')) :=
        Scheme.RationalMap.comp_assoc _ _ _
    _ = e.inv.toRationalMap.comp (Scheme.RationalMap.id _) :=
        congrArg (fun m => e.inv.toRationalMap.comp m) hcomp.symm
    _ = e.inv.toRationalMap := Scheme.RationalMap.comp_id _

end InverseSide

/-- Let `U` be a normal projective variety over `ℂ`, `π₁ : Y₁ ⟶ U` and `π₂ : Y₂ ⟶ U` projective
morphisms of `ℚ`-factorial normal varieties of dimension `n + 1` with canonical divisors `K₁`,
`K₂`, and `χ : Y₁ ⤏ Y₂` a small birational map over `U` with inverse `ψ`. Let `P₁` be a prime
divisor of `Y₁` with `χ_* P₁ = P₂` a prime divisor, both normal, such that the induced map
`σ : P₁ ⤏ P₂` is an isomorphism `e`. Let `Γ₂` be an `ℝ`-divisor on `Y₂` with `coeff_{P₂} Γ₂ = 1`,
`K₂ + Γ₂` ample over `U` and `σ^* Diff_{P₂}(Γ₂ - P₂) = Diff_{P₁}(ψ_* Γ₂ - P₁)`, and `Γ'₁` an
`ℝ`-divisor on `Y₁` with `coeff_{P₁} Γ'₁ = 1`, `K₁ + Γ'₁` ample over `U` and
`(σ⁻¹)^* Diff_{P₁}(Γ'₁ - P₁) = Diff_{P₂}(χ_* Γ'₁ - P₂)`. Then `χ` is an isomorphism near `P₁`. -/
@[mmp "lem_bsl_linear_system"]
public theorem isIsoNear_support {U Y₁ Y₂ : Scheme.{0}}
    {sU : U ⟶ Spec (.of ℂ)} (hU : Mori.IsProjectiveVariety ℂ sU) (hUn : IsNormalVariety ℂ sU)
    {sY₁ : Y₁ ⟶ Spec (.of ℂ)} {sY₂ : Y₂ ⟶ Spec (.of ℂ)}
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [CompactSpace Y₁] [IsNormal Y₁]
    [LocallyOfFiniteType sY₁]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [CompactSpace Y₂] [IsNormal Y₂]
    [LocallyOfFiniteType sY₂] [Y₂.IsSeparated]
    (hY₁ : Fourfold.IsQFactorial sY₁) (hY₂ : Fourfold.IsQFactorial sY₂)
    {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} (hπ₁ : IsGrothendieckProjective π₁)
    (hπ₂ : IsGrothendieckProjective π₂) (hπ₁U : π₁ ≫ sU = sY₁) (hπ₂U : π₂ ≫ sU = sY₂)
    {χ : Y₁.RationalMap Y₂} (hχ : IsSmallBirationalMapOver π₁ π₂ χ)
    {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ)
    {P₁ : Mori.PrimeDivisor Y₁} {P₂ : Mori.PrimeDivisor Y₂}
    (hP : Mori.RationalMap.transformPrimeDivisor χ P₁ = some P₂)
    [IsIntegral P₁.idealSheaf.subscheme] [IsLocallyNoetherian P₁.idealSheaf.subscheme]
    [CompactSpace P₁.idealSheaf.subscheme] [IsNormal P₁.idealSheaf.subscheme]
    [IsIntegral P₂.idealSheaf.subscheme] [IsLocallyNoetherian P₂.idealSheaf.subscheme]
    [CompactSpace P₂.idealSheaf.subscheme] [IsNormal P₂.idealSheaf.subscheme]
    {e : P₁.idealSheaf.subscheme ≅ P₂.idealSheaf.subscheme}
    (he : inducedMap χ hP = e.hom.toRationalMap)
    {n : ℕ} {K₁ : Divisor Y₁} {K₂ : Divisor Y₂}
    (hK₁ : K₁.IsCanonicalDivisor sY₁ (n + 1)) (hK₂ : K₂.IsCanonicalDivisor sY₂ (n + 1))
    {Γ₂ : RDivisor Y₂} (hΓ₂ : Γ₂ P₂ = 1)
    (hΓ₂a : Flips.IsRelativelyAmple π₂ (Divisor.toRDivisor K₂ + Γ₂))
    (hΓ₂d : ∃ Θ₂ : RDivisor P₂.idealSheaf.subscheme,
      RDivisor.IsFormIndependentDifferent sY₂ P₂.idealSheaf.subschemeι P₂ n
        (Γ₂ - Finsupp.single P₂ 1) Θ₂ ∧
      RDivisor.IsFormIndependentDifferent sY₁ P₁.idealSheaf.subschemeι P₁ n
        (Mori.RationalMap.transformDivisor ψ Γ₂ - Finsupp.single P₁ 1)
        (Mori.RationalMap.transformDivisor e.inv.toRationalMap Θ₂))
    {Γ'₁ : RDivisor Y₁} (hΓ'₁ : Γ'₁ P₁ = 1)
    (hΓ'₁a : Flips.IsRelativelyAmple π₁ (Divisor.toRDivisor K₁ + Γ'₁))
    (hΓ'₁d : ∃ Θ₁ : RDivisor P₁.idealSheaf.subscheme,
      RDivisor.IsFormIndependentDifferent sY₁ P₁.idealSheaf.subschemeι P₁ n
        (Γ'₁ - Finsupp.single P₁ 1) Θ₁ ∧
      RDivisor.IsFormIndependentDifferent sY₂ P₂.idealSheaf.subschemeι P₂ n
        (Mori.RationalMap.transformDivisor χ Γ'₁ - Finsupp.single P₂ 1)
        (Mori.RationalMap.transformDivisor e.hom.toRationalMap Θ₁)) :
    Mori.RationalMap.IsIsoNear χ (P₁.support : Set Y₁) := by
  classical
  haveI : IsSeparated sU := hUn.1.toIsSeparated
  haveI : QuasiCompact sU := hUn.1.toQuasiCompact
  haveI : IsProper π₁ := hπ₁.isProper
  haveI : IsProper π₂ := hπ₂.isProper
  haveI hsep₁ : Y₁.IsSeparated :=
    ⟨by
      rw [show Limits.terminal.from Y₁ = π₁ ≫ sU ≫ Limits.terminal.from (Spec (.of ℂ)) from
        Limits.terminal.hom_ext _ _]
      infer_instance⟩
  have hX₁ : IsNormalVariety ℂ sY₁ := by
    refine ⟨(MMP.Mori.isVariety_iff ℂ sY₁).2 ⟨inferInstance, ?_, inferInstance, ?_⟩,
      inferInstance⟩
    · rw [← hπ₁U]; infer_instance
    · rw [← hπ₁U]; infer_instance
  have hX₂ : IsNormalVariety ℂ sY₂ := by
    refine ⟨(MMP.Mori.isVariety_iff ℂ sY₂).2 ⟨inferInstance, ?_, inferInstance, ?_⟩,
      inferInstance⟩
    · rw [← hπ₂U]; infer_instance
    · rw [← hπ₂U]; infer_instance
  have hχU : Flips.RationalMap.IsOver π₁ π₂ χ := hχ.isBirationalContractionOver.isOver
  have hχk : Flips.RationalMap.IsOver sY₁ sY₂ χ := by
    rw [← hπ₁U, ← hπ₂U]; exact isOver_comp_aux' hχU sU
  -- the inverse is a small birational map, sending `P₂` to `P₁`
  have hψ' : IsSmallBirationalMapOver π₂ π₁ ψ := isSmallBirationalMapOver_inverse hχ hψ
  have hP' : Mori.RationalMap.transformPrimeDivisor ψ P₂ = some P₁ :=
    transformPrimeDivisor_inverse hψ hψ'.isBirationalContractionOver.isMorphismInCodimOne hP
  have he' : e.symm.hom.toRationalMap = inducedMap ψ hP' :=
    (inducedMap_inverse_eq hX₁.1 hX₂ hψ hχk hP hP' he).symm
  -- the two applications of the morphism-near-divisor lemma
  obtain ⟨Θ₂, hΘ₂, hΘ₁⟩ := hΓ₂d
  obtain ⟨Θ₁, hΘ₁', hΘ₂'⟩ := hΓ'₁d
  obtain ⟨O₁, h₁, hTO₁, ⟨g₁, hg₁, hO₁g, hh₁⟩, himg₁⟩ :=
    exists_image_support_eq_of_isIso_inducedMap hUn hU hπ₁ hπ₂ hπ₁U hπ₂U hY₁ hY₂ hχ hψ hP e
      he.symm hK₂ hΓ₂ hΓ₂a (Θ₁ := Mori.RationalMap.transformDivisor e.inv.toRationalMap Θ₂)
      (Θ₂ := Θ₂) hΘ₂ hΘ₁ rfl
  obtain ⟨O₂, h₂, hTO₂, ⟨g₂, hg₂, hO₂g, hh₂⟩, -⟩ :=
    exists_image_support_eq_of_isIso_inducedMap hUn hU hπ₂ hπ₁ hπ₂U hπ₁U hY₂ hY₁ hψ'
      hψ.symm hP' e.symm he' hK₁ hΓ'₁ hΓ'₁a
      (Θ₁ := Mori.RationalMap.transformDivisor e.hom.toRationalMap Θ₁) (Θ₂ := Θ₁) hΘ₁' hΘ₂' rfl
  -- `g₁` maps `P₁` into `P₂ ⊆ O₂`
  have hSne : (P₁.support : Set Y₁).Nonempty :=
    ⟨P₁.genericPoint, by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl⟩
  refine isIsoNear_of_isInverse hψ hg₁ hg₂ hO₁g hO₂g hSne hTO₁ fun x hx => ?_
  have hxO : x ∈ O₁ := hTO₁ hx
  have hmem : h₁ ⟨x, hxO⟩ ∈ h₁ '' (O₁.ι ⁻¹' (P₁.support : Set Y₁)) := ⟨⟨x, hxO⟩, hx, rfl⟩
  rw [himg₁] at hmem
  have h2 := hTO₂ hmem
  rw [← hh₁] at h2
  have h3 : Y₁.homOfLE hO₁g ⟨x, hxO⟩ = ⟨x, hO₁g hxO⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  have h4 : g₁.hom (Y₁.homOfLE hO₁g ⟨x, hxO⟩) ∈ O₂ := h2
  rw [h3] at h4
  exact h4

end MMP.BCHM.RationalMap.IsSmallBirationalMapOver

end
