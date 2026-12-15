module
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.Morphisms.Birational.Representatives
public import MMP.AlgebraicGeometry.Singularities.DivisorOverValuationIso
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapGerm

/-!
# The map induced on a non-contracted prime divisor is birational

Let `φ : X ⤏ Y` be a birational map of varieties over a field `k`, with `Y` normal, and `S` a prime
divisor of `X` whose transform `T = φ_*S` is a prime divisor of `Y`. Then the induced map
`φ_S : S ⤏ T`, given by `inducedMap`, is birational: `φ` is defined at the generic point of `S`,
the local rings `𝒪_{Y,T}` and `𝒪_{X,S}` coincide inside the function field `k(X) ≅ k(Y)`, so
`φ_S` is a dominant map of varieties inducing an isomorphism `k(T) ≅ k(S)` of function fields.

Moreover the formation of induced maps is compatible with composition: if `φ' : Y ⤏ Y'` is a second
rational map with `φ'_*T = T'` and `(φ' ∘ φ)_*S = T'`, then `(φ' ∘ φ)_S = φ'_T ∘ φ_S`, both sides
being represented by the restriction of `φ' ∘ φ` to a dense open subset of `S`.

## Main results

* `isBirational_inducedMap`: `φ_S` is birational, and `(φ' ∘ φ)_S = φ'_T ∘ φ_S`.

## Implementation notes

Composition is `AlgebraicGeometry.Scheme.RationalMap.comp`, written in diagrammatic order:
`φ.comp φ'` is `φ' ∘ φ`, and it is formed only for dominant `φ`. In `isBirational_inducedMap` the
dominance of `φ` is an instance argument, while the dominance of `φ_S` is part of the conclusion,
as it follows from the birationality of `φ_S`.

Normality of `Y` makes `𝒪_{Y,T}` a discrete valuation ring, and finiteness of type over `k` lets
the isomorphism `k(T) ≅ k(S)` spread out to an isomorphism of dense open subsets of `S` and `T`.
The compatibility with composition requires `Y'` to be separated. The hypothesis `φ_*S = T`
includes that `φ` is defined at the generic point of `S`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

/-- The induced map `inducedMap φ h` is represented on `S ∩ O`, where `O` is the domain of
definition of `φ`, by the restriction of `φ`. -/
private theorem exists_rep_inducedMap {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated]
    (φ : X ⤏ Y) {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (h : Mori.RationalMap.transformPrimeDivisor φ S = some T) :
    ∃ (g : S.idealSheaf.subscheme.PartialMap T.idealSheaf.subscheme)
      (hle : g.domain ≤ S.idealSheaf.subschemeι ⁻¹ᵁ φ.toPartialMap.domain),
      inducedMap φ h = g.toRationalMap ∧
      g.domain = S.idealSheaf.subschemeι ⁻¹ᵁ φ.toPartialMap.domain ∧
      g.hom ≫ T.idealSheaf.subschemeι =
        S.idealSheaf.subschemeι.resLE _ g.domain hle ≫ φ.toPartialMap.hom :=
  ⟨_, le_rfl, rfl, rfl, IsClosedImmersion.lift_fac _ _ _⟩

/-- The underlying morphism of a representative of a birational map, defined on an integral
open subscheme, is bijective on function fields. -/
private theorem bijective_functionFieldMap_of_rep {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ)
    (p : X.PartialMap Y) (hp : p.toRationalMap = φ) [IsIntegral p.domain.toScheme]
    [IsDominant p.hom] : Function.Bijective (functionFieldMap p.hom) := by
  obtain ⟨W, hWg, hWne, hoi⟩ := hφ.exists_isOpenImmersion_homOfLE_comp p hp
  haveI : Nonempty W := ⟨⟨hWne.some, hWne.some_mem⟩⟩
  haveI : IsDominant (X.homOfLE hWg) := Opens.isDominant_homOfLE (W.isOpen.dense hWne) hWg
  have h1 : Function.Bijective (functionFieldMap (X.homOfLE hWg ≫ p.hom)) :=
    Mori.functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨⟨hWne.some, hWne.some_mem⟩, trivial⟩
  refine ⟨(functionFieldMap p.hom).injective, fun s ↦ ?_⟩
  obtain ⟨c, hc⟩ := h1.2 (functionFieldMap (X.homOfLE hWg) s)
  refine ⟨c, (functionFieldMap (X.homOfLE hWg)).injective ?_⟩
  rw [← hc]
  exact (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply (X.homOfLE hWg)
    p.hom c)

/-- A partial map which is an isomorphism between nonempty opens of its domain and of the target
represents a birational map. -/
private theorem isBirational_toRationalMap_of_isIso_resLE {X Y : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace Y] (g : X.PartialMap Y)
    (U : g.domain.toScheme.Opens) (V : Y.Opens)
    (hU : (U : Set g.domain.toScheme).Nonempty) (hV : (V : Set Y).Nonempty)
    (h : U ≤ g.hom ⁻¹ᵁ V) (hiso : IsIso (g.hom.resLE V U h)) :
    Mori.RationalMap.IsBirational g.toRationalMap := by
  let W : X.Opens := g.domain.ι ''ᵁ U
  have hWle : W ≤ g.domain := by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  have hWne : (W : Set X).Nonempty := by
    obtain ⟨u, hu⟩ := hU
    exact ⟨_, u, hu, rfl⟩
  have hW : Dense (W : Set X) := W.isOpen.dense hWne
  let ψ := g.domain.ι.isoImage U
  let e : X.PartialIso Y :=
    { source := W
      dense_source := hW
      target := V
      dense_target := V.isOpen.dense hV
      iso := ψ.symm ≪≫ asIso (g.hom.resLE V U h) }
  refine ⟨e, ?_⟩
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨W, hW, le_rfl, hWle, ?_⟩
  have h1 : ψ.hom ≫ X.homOfLE hWle = U.ι := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Scheme.homOfLE_ι]
    exact Scheme.Hom.isoImage_hom_ι _ _
  have h2 : X.homOfLE hWle = ψ.inv ≫ U.ι := by
    rw [← h1, Iso.inv_hom_id_assoc]
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom]
  rw [h2]
  simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Scheme.Hom.resLE_comp_ι,
    Category.id_comp]
  exact (congrArg (· ≫ _) (Scheme.homOfLE_rfl X W)).trans (Category.id_comp _)

/-- A partial map between integral schemes whose underlying morphism is dominant, locally of
finite type and surjective on function fields represents a birational map. -/
private theorem isBirational_toRationalMap_of_surjective_functionFieldMap {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (g : X.PartialMap Y)
    [IsIntegral g.domain.toScheme] [IsDominant g.hom] [LocallyOfFiniteType g.hom]
    (hs : Function.Surjective (functionFieldMap g.hom)) :
    Mori.RationalMap.IsBirational g.toRationalMap := by
  have hη : g.hom (genericPoint g.domain.toScheme) = genericPoint Y :=
    map_genericPoint_of_isDominant g.hom
  have hb : AlgebraicGeometry.IsBirational g.hom := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton, ← hη]
      exact Set.bijOn_singleton.mpr rfl
    · obtain rfl : x = genericPoint g.domain.toScheme := by
        rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      have : IsIso ((Y.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom ≫
          g.hom.stalkMap (genericPoint g.domain.toScheme)) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(functionFieldMap g.hom).injective, hs⟩
      exact IsIso.of_isIso_comp_left (Y.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom _
  haveI : Finite (irreducibleComponents g.domain.toScheme) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ :=
    exists_dense_opens_isIso_resLE_of_isBirational g.hom hb (Or.inl ⟨inferInstance, inferInstance⟩)
  exact isBirational_toRationalMap_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- A morphism hitting the generic point of an irreducible target is dominant. -/
private theorem isDominant_of_map_eq_genericPoint {X Y : Scheme.{u}} [IrreducibleSpace Y]
    (f : X ⟶ Y) (x : X) (hx : f x = genericPoint Y) : IsDominant f := by
  refine ⟨?_⟩
  have hd : Dense ({genericPoint Y} : Set Y) := by
    rw [dense_iff_closure_eq]
    exact (genericPoint_spec _).def
  exact Dense.mono (by rintro _ rfl; exact ⟨x, hx⟩) hd

/-- A morphism from an integral open subscheme which is surjective on the stalk at the generic
point of the ambient integral scheme is surjective on function fields. -/
private theorem surjective_functionFieldMap_of_stalkMap {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (O : X.Opens) [IsIntegral O.toScheme] {f : O.toScheme ⟶ Y} [IsDominant f]
    (hO : genericPoint X ∈ O)
    (hs : Function.Surjective (f.stalkMap ⟨genericPoint X, hO⟩)) :
    Function.Surjective (functionFieldMap f) := by
  have hgen : genericPoint O.toScheme = ⟨genericPoint X, hO⟩ := by
    apply O.ι.isOpenEmbedding.injective
    rw [genericPoint_eq_of_isOpenImmersion O.ι]
    rfl
  have : Function.Surjective (f.stalkMap (genericPoint O.toScheme)) := by
    rw [hgen]; exact hs
  exact this.comp (ConcreteCategory.bijective_of_isIso _).2

/-- A partial map over `Spec k` commutes with the structure morphisms. -/
private theorem hom_comp_eq_of_isOver {k : Type u} [Field k] {X Y : Scheme.{u}} [IsReduced X]
    [Y.IsSeparated] {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {φ : X.RationalMap Y}
    (hφk : Flips.RationalMap.IsOver sX sY φ) :
    φ.toPartialMap.hom ≫ sY = φ.toPartialMap.domain.ι ≫ sX := by
  have h1 : (φ.toPartialMap.compHom sY).toRationalMap = sX.toPartialMap.toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, Scheme.RationalMap.toRationalMap_toPartialMap]
    exact hφk
  exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)

/-- A morphism of subschemes compatible with a partial map over `K` is locally of finite type. -/
private theorem locallyOfFiniteType_hom_of_comp_eq {X Y K A C : Scheme.{u}} {ιS : A ⟶ X}
    {ιT : C ⟶ Y} {sX : X ⟶ K} {sY : Y ⟶ K} [LocallyOfFiniteType (ιS ≫ sX)]
    {p : X.PartialMap Y} {g : A.PartialMap C} (hle : g.domain ≤ ιS ⁻¹ᵁ p.domain)
    (hhom : g.hom ≫ ιT = ιS.resLE _ g.domain hle ≫ p.hom) (hover : p.hom ≫ sY = p.domain.ι ≫ sX) :
    LocallyOfFiniteType g.hom := by
  have : g.hom ≫ ιT ≫ sY = g.domain.ι ≫ ιS ≫ sX := by
    rw [← Category.assoc, hhom, Category.assoc, hover, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc]
  haveI : LocallyOfFiniteType (g.hom ≫ ιT ≫ sY) := by
    rw [this]
    infer_instance
  exact LocallyOfFiniteType.of_comp (f := g.hom) (g := ιT ≫ sY) ‹_›

/-- The germ at `x` of a partial map `g` compatible with a partial map `p` through `ι` is the germ
of `p` at `ι x`, precomposed with `Spec` of the stalk map of `ι`. -/
private theorem fromSpecStalkOfMem_comp_eq {A B C D : Scheme.{u}} {ιA : A ⟶ B} {ιC : C ⟶ D}
    {p : B.PartialMap D} {g : A.PartialMap C} (hle : g.domain ≤ ιA ⁻¹ᵁ p.domain)
    (hhom : g.hom ≫ ιC = ιA.resLE _ g.domain hle ≫ p.hom) {x : A} (hx : x ∈ g.domain)
    (hpx : ιA x ∈ p.domain) :
    g.fromSpecStalkOfMem hx ≫ ιC = Spec.map (ιA.stalkMap x) ≫ p.fromSpecStalkOfMem hpx := by
  change g.domain.fromSpecStalkOfMem _ hx ≫ g.hom ≫ ιC = _
  rw [hhom]
  exact Scheme.Hom.fromSpecStalkOfMem_resLE_assoc ιA p.domain g.domain hle _ hx hpx p.hom

/-- The germ of a composite of partial maps compatible with a composite of partial maps. -/
private theorem fromSpecStalkOfMem_comp_comp_eq {A B C D E F : Scheme.{u}} {ιA : A ⟶ B}
    {ιC : C ⟶ D} {ιE : E ⟶ F} [PreirreducibleSpace A] [PreirreducibleSpace B] [Nonempty C]
    [Nonempty D] {p₁ : B.PartialMap D} {p₂ : D.PartialMap F} {g₁ : A.PartialMap C}
    {g₂ : C.PartialMap E} [IsDominant g₁.hom] [IsDominant p₁.hom]
    (hle₁ : g₁.domain ≤ ιA ⁻¹ᵁ p₁.domain) (hhom₁ : g₁.hom ≫ ιC = ιA.resLE _ g₁.domain hle₁ ≫ p₁.hom)
    (hle₂ : g₂.domain ≤ ιC ⁻¹ᵁ p₂.domain) (hhom₂ : g₂.hom ≫ ιE = ιC.resLE _ g₂.domain hle₂ ≫ p₂.hom)
    {x : A} (hx₁ : x ∈ g₁.domain) (hxp₁ : ιA x ∈ p₁.domain) (hxc : x ∈ (g₁.comp g₂).domain)
    (hxpc : ιA x ∈ (p₁.comp p₂).domain) :
    (g₁.comp g₂).fromSpecStalkOfMem hxc ≫ ιE =
      Spec.map (ιA.stalkMap x) ≫ (p₁.comp p₂).fromSpecStalkOfMem hxpc := by
  obtain ⟨ℓ, hℓ₁, hℓ₂⟩ := g₁.exists_lift_fromSpecStalkOfMem_comp g₂ hx₁ hxc
  obtain ⟨ℓX, hℓX₁, hℓX₂⟩ := p₁.exists_lift_fromSpecStalkOfMem_comp p₂ hxp₁ hxpc
  have key : ℓ ≫ ιC.resLE _ g₂.domain hle₂ = Spec.map (ιA.stalkMap x) ≫ ℓX := by
    rw [← cancel_mono p₂.domain.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      hℓ₁, Category.assoc, hℓX₁]
    exact fromSpecStalkOfMem_comp_eq hle₁ hhom₁ hx₁ hxp₁
  rw [hℓ₂, Category.assoc, hhom₂, ← Category.assoc, key, Category.assoc]
  change _ = _ ≫ (p₁.comp p₂).fromSpecStalkOfMem hxpc
  rw [hℓX₂]

/-- The representative of `inducedMap φ h` on `S ∩ O`, where `O` is the domain of definition of
`φ`, is dominant and maps the generic point of `S` to that of `T`, and `inducedMap φ h` is
birational. -/
private theorem exists_rep_isDominant_isBirational {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [Y.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : Mori.IsVariety k sX) (hY : Mori.IsNormalVariety k sY)
    {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ)
    (hφk : Flips.RationalMap.IsOver sX sY φ)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (h : Mori.RationalMap.transformPrimeDivisor φ S = some T) :
    ∃ (g : S.idealSheaf.subscheme.PartialMap T.idealSheaf.subscheme)
      (hle : g.domain ≤ S.idealSheaf.subschemeι ⁻¹ᵁ φ.toPartialMap.domain),
      inducedMap φ h = g.toRationalMap ∧
      g.domain = S.idealSheaf.subschemeι ⁻¹ᵁ φ.toPartialMap.domain ∧
      g.hom ≫ T.idealSheaf.subschemeι =
        S.idealSheaf.subschemeι.resLE _ g.domain hle ≫ φ.toPartialMap.hom ∧
      IsDominant g.hom ∧
      (haveI := S.integral; haveI := T.integral
        ∃ hη : genericPoint S.idealSheaf.subscheme ∈ g.domain,
          g.hom ⟨genericPoint S.idealSheaf.subscheme, hη⟩ =
            genericPoint T.idealSheaf.subscheme) ∧
      Mori.RationalMap.IsBirational (inducedMap φ h) := by
  obtain ⟨g, hle, hg, hdom, hhom⟩ := exists_rep_inducedMap φ h
  refine ⟨g, hle, hg, hdom, hhom, ?_⟩
  haveI := S.integral
  haveI := T.integral
  haveI hYv : AlgebraicGeometry.IsVariety k sY := hY.1
  haveI : IsNormal Y := hY.2
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI hXv : AlgebraicGeometry.IsVariety k sX := hX
  set p := φ.toPartialMap with hp
  have hpφ : p.toRationalMap = φ := Scheme.RationalMap.toRationalMap_toPartialMap φ
  have hη : S.genericPoint ∈ p.domain := (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h).1
  have hηT : T.genericPoint = p.hom ⟨S.genericPoint, hη⟩ :=
    MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h p hpφ hη
  haveI : Nonempty p.domain := ⟨⟨S.genericPoint, hη⟩⟩
  haveI hpdom : IsDominant p.hom := hφ.isDominant_hom p hpφ
  have hν : Function.Bijective (functionFieldMap p.hom) :=
    bijective_functionFieldMap_of_rep hφ p hpφ
  have hηV : genericPoint S.idealSheaf.subscheme ∈ g.domain := by
    rwa [hdom]
  haveI : Nonempty g.domain := ⟨⟨_, hηV⟩⟩
  let ιS := S.idealSheaf.subschemeι
  let ιT := T.idealSheaf.subschemeι
  let r := ιS.resLE p.domain g.domain hle
  let x₀ : g.domain.toScheme := ⟨genericPoint S.idealSheaf.subscheme, hηV⟩
  have hrx : r x₀ = ⟨S.genericPoint, hη⟩ := Subtype.ext (Scheme.Hom.coe_resLE_apply _ _ _)
  have hpr : p.hom (r x₀) = T.genericPoint :=
    (congrArg p.hom hrx).trans hηT.symm
  haveI : ValuationRing (Y.presheaf.stalk (p.hom (r x₀))) := by
    have := T.isDiscreteValuationRing_localRing
    rw [hpr]
    infer_instance
  haveI : IsIso (p.hom.stalkMap (r x₀)) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing p.hom hν (r x₀)
  haveI : SurjectiveOnStalks r := by
    have : SurjectiveOnStalks (r ≫ p.domain.ι) := by
      rw [Scheme.Hom.resLE_comp_ι]; infer_instance
    exact SurjectiveOnStalks.of_comp r p.domain.ι
  have hsurj0 : Function.Surjective (g.hom.stalkMap x₀) :=
    Scheme.Hom.stalkMap_surjective_of_comp_eq hhom x₀ (r.stalkMap_surjective x₀)
      (ConcreteCategory.bijective_of_isIso (p.hom.stalkMap (r x₀))).2
  have hf0 : g.hom x₀ = genericPoint T.idealSheaf.subscheme := by
    have e1 : ιT (g.hom x₀) = p.hom (r x₀) := congrArg (fun m => m x₀) hhom
    exact ιT.isClosedEmbedding.injective (e1.trans hpr)
  haveI hgdom : IsDominant g.hom := isDominant_of_map_eq_genericPoint g.hom x₀ hf0
  have hs := surjective_functionFieldMap_of_stalkMap g.domain hηV hsurj0
  haveI : LocallyOfFiniteType g.hom :=
    locallyOfFiniteType_hom_of_comp_eq hle hhom (hom_comp_eq_of_isOver hφk)
  have hb := isBirational_toRationalMap_of_surjective_functionFieldMap g hs
  exact ⟨hgdom, ⟨hηV, hf0⟩, by rwa [hg]⟩

/-- **The induced map on a non-contracted prime divisor is birational.** Let `φ : X ⤏ Y` be a
birational map over a field `k` from a variety to a normal variety, and `S` a prime divisor of
`X` whose transform `φ_*S` is the prime divisor `T` of `Y`. Then the induced map `φ_S : S ⤏ T`
is birational. Moreover, if `φ' : Y ⤏ Y'` is a rational map to a separated scheme with
`φ'_*T = T'` and `(φ' ∘ φ)_*S = T'`, then `φ_S` is dominant and `(φ' ∘ φ)_S = φ'_T ∘ φ_S`. -/
@[mmp "lem_bsl_induced_map_birational"]
public theorem isBirational_inducedMap {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [Y.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : Mori.IsVariety k sX) (hY : Mori.IsNormalVariety k sY)
    {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ)
    (hφk : Flips.RationalMap.IsOver sX sY φ)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (h : Mori.RationalMap.transformPrimeDivisor φ S = some T) :
    Mori.RationalMap.IsBirational (inducedMap φ h) ∧
      ∀ {Y' : Scheme.{u}} [Y'.IsSeparated] [φ.IsDominant] {φ' : Y.RationalMap Y'}
        {T' : Mori.PrimeDivisor Y'}
        (h' : Mori.RationalMap.transformPrimeDivisor φ' T = some T')
        (h'' : Mori.RationalMap.transformPrimeDivisor (φ.comp φ') S = some T'),
        ∃ _ : (inducedMap φ h).IsDominant, haveI := S.integral; haveI := T.integral
          inducedMap (φ.comp φ') h'' = (inducedMap φ h).comp (inducedMap φ' h') := by
  obtain ⟨g1, hle1, hg1, hdom1, hhom1, hd1, ⟨hη1, hf1⟩, hb1⟩ :=
    exists_rep_isDominant_isBirational hX hY hφ hφk h
  refine ⟨hb1, ?_⟩
  intro Y' _ _ φ' T' h' h''
  haveI := S.integral
  haveI := T.integral
  haveI := T'.integral
  haveI : IsDominant g1.hom := hd1
  have hdomRM : (inducedMap φ h).IsDominant := by
    rw [hg1]; infer_instance
  refine ⟨hdomRM, ?_⟩
  obtain ⟨g2, hle2, hg2, hdom2, hhom2⟩ := exists_rep_inducedMap φ' h'
  obtain ⟨g3, hle3, hg3, hdom3, hhom3⟩ := exists_rep_inducedMap (φ.comp φ') h''
  show inducedMap (φ.comp φ') h'' = (inducedMap φ h).comp (inducedMap φ' h')
  rw [hg3]
  refine Eq.trans ?_ (Scheme.RationalMap.comp_congr hg1.symm hg2.symm)
  rw [Scheme.RationalMap.toRationalMap_comp g1 g2]
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap]
  rw [← cancel_mono T'.idealSheaf.subschemeι]
  set p1 := φ.toPartialMap with hp1
  set p2 := φ'.toPartialMap with hp2
  set p3 := (φ.comp φ').toPartialMap with hp3
  have hp1φ : p1.toRationalMap = φ := Scheme.RationalMap.toRationalMap_toPartialMap φ
  have hp2φ : p2.toRationalMap = φ' := Scheme.RationalMap.toRationalMap_toPartialMap φ'
  have hp3φ : p3.toRationalMap = φ.comp φ' := Scheme.RationalMap.toRationalMap_toPartialMap _
  haveI hp1dom : IsDominant p1.hom := hφ.isDominant_hom p1 hp1φ
  have hcompeq : φ.comp φ' = (p1.comp p2).toRationalMap := by
    rw [← Scheme.RationalMap.toRationalMap_comp p1 p2]
    exact Scheme.RationalMap.comp_congr hp1φ.symm hp2φ.symm
  have hηO1 : S.genericPoint ∈ p1.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h).1
  have hηT : T.genericPoint = p1.hom ⟨S.genericPoint, hηO1⟩ :=
    MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h p1 hp1φ hηO1
  have hTO2 : T.genericPoint ∈ p2.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h').1
  have hηO3 : S.genericPoint ∈ p3.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h'').1
  have hxc12 : S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme) ∈
      (p1.comp p2).domain :=
    ⟨⟨S.genericPoint, hηO1⟩, show p1.hom ⟨S.genericPoint, hηO1⟩ ∈ p2.domain by
      rwa [← hηT], rfl⟩
  have hη3 : genericPoint S.idealSheaf.subscheme ∈ g3.domain := by
    rwa [hdom3]
  have hTg2 : genericPoint T.idealSheaf.subscheme ∈ g2.domain := by
    rwa [hdom2]
  have hxc : genericPoint S.idealSheaf.subscheme ∈ (g1.comp g2).domain :=
    ⟨⟨_, hη1⟩, show g1.hom ⟨_, hη1⟩ ∈ g2.domain by rwa [hf1], rfl⟩
  have hL := fromSpecStalkOfMem_comp_eq hle3 hhom3 hη3 hηO3
  have hR := fromSpecStalkOfMem_comp_comp_eq hle1 hhom1 hle2 hhom2 hη1 hηO1 hxc hxc12
  have hp3eq : p3.fromSpecStalkOfMem hηO3 = (p1.comp p2).fromSpecStalkOfMem hxc12 :=
    Scheme.PartialMap.fromSpecStalkOfMem_eq_of_toRationalMap_eq (hp3φ.trans hcompeq) hηO3 hxc12
  exact hL.trans ((congrArg _ hp3eq).trans hR.symm)

end MMP.BCHM.RationalMap
