module
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Morphisms.OpenSubschemeFunctionField

/-!
# Local rings at a divisor and at its image under a birational map

Let `h : X ⤏ Y` be a birational map of integral schemes, `Y` normal and locally Noetherian, and
identify the function fields `K(Y) ≅ K(X)` through `h`. If `P` is a prime divisor of `X` at whose
generic point `η_P` the map `h` is defined, with `h(η_P)` the generic point `η_Q` of a prime
divisor `Q` of `Y`, then the local rings `𝒪_{Y,Q}` and `𝒪_{X,P}` are the same subring of the
function field.

The comorphism of `h` at `η_P` is a local homomorphism `𝒪_{Y,Q} → 𝒪_{X,P}` restricting the
identification of function fields; since `𝒪_{Y,Q}` is a valuation ring of `K(Y)`, a local ring
dominating it inside the same field is equal to it.

## Main results

* `Mori.RationalMap.IsBirational.map_range_algebraMap_localRing_eq`: the image of `𝒪_{Y,Q} ⊆ K(Y)`
  in `K(X)` is `𝒪_{X,P}`.

## Implementation notes

The identification `K(Y) ≅ K(X)` is a ring map `θ : K(Y) → K(X)` such that `Spec θ`, followed by
the generic point `Spec K(Y) ⟶ Y`, is the restriction `Spec K(X) ⟶ Y` of `h` to the generic
point; this determines `θ`, and it is bijective since `h` is birational. The local rings are the
stalks `Mori.PrimeDivisor.localRing`, embedded in the function fields by `algebraMap`.

That `h` is defined at `η_P` and sends it to `η_Q` is the existence of a representative of `h`
whose domain contains `η_P` and which sends `η_P` to `η_Q`. Only `Y` needs to be normal and
locally Noetherian: this is what makes `𝒪_{Y,Q}` a discrete valuation ring.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RationalMap.IsBirational

/-- If a representative `g` of a birational map is defined at the generic point of `X`, it is
dominant and the induced map `θ` of function fields is surjective. -/
public theorem isDominant_and_surjective_of_isBirational {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] {h : X.RationalMap Y} (hh : RationalMap.IsBirational h)
    (θ : Y.functionField →+* X.functionField) (g : X.PartialMap Y)
    (hg : g.toRationalMap = h) (hx : genericPoint X ∈ g.domain)
    (hθg : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      g.domain.fromSpecStalkOfMem (genericPoint X) hx ≫ g.hom) :
    IsDominant g.hom ∧ Function.Surjective θ := by
  haveI : Nonempty g.domain := ⟨⟨_, hx⟩⟩
  haveI : IsDominant g.domain.ι := Opens.isDominant_ι_of_nonempty _
  obtain ⟨e, he⟩ := hh
  obtain ⟨W, hW, hWg, hWe, hrest⟩ :=
    Scheme.PartialMap.toRationalMap_eq_iff.mp (hg.trans he.symm)
  simp only [Scheme.PartialMap.restrict_hom] at hrest
  have hWne : (W : Set X).Nonempty := hW.nonempty
  haveI : Nonempty W := ⟨⟨hWne.some, hWne.some_mem⟩⟩
  have hoi : IsOpenImmersion (X.homOfLE hWg ≫ g.hom) := by
    have hWe' : W ≤ e.source := hWe
    have : X.homOfLE hWg ≫ g.hom = X.homOfLE hWe' ≫ e.iso.hom ≫ e.target.ι := hrest
    rw [this]
    infer_instance
  haveI : IsDominant (X.homOfLE hWg ≫ g.hom) :=
    ⟨(X.homOfLE hWg ≫ g.hom).isOpenEmbedding.isOpen_range.dense
      ⟨_, ⟨Classical.arbitrary W, rfl⟩⟩⟩
  haveI : IsDominant (X.homOfLE hWg) :=
    ⟨(X.homOfLE hWg).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨Classical.arbitrary W, rfl⟩⟩⟩
  haveI : IsDominant g.hom := ⟨(IsDominant.denseRange (f := X.homOfLE hWg ≫ g.hom)).mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨X.homOfLE hWg x, rfl⟩⟩
  have hxW : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  have hθW : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      W.fromSpecStalkOfMem (genericPoint X) hxW ≫ (X.homOfLE hWg ≫ g.hom) := by
    rw [hθg, ← Category.assoc]
    congr 1
    rw [← cancel_mono g.domain.ι]
    simp
  haveI : IsDominant W.ι := Opens.isDominant_ι_of_nonempty W
  have hbW := functionFieldMap_ι_comp_eq θ W hxW (X.homOfLE hWg ≫ g.hom) hθW
  have hι : Function.Bijective (functionFieldMap W.ι) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion W.ι ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  have hq : Function.Bijective (functionFieldMap (X.homOfLE hWg ≫ g.hom)) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  have hθs : Function.Surjective θ := by
    intro t
    obtain ⟨c, hc⟩ := hq.2 (functionFieldMap W.ι t)
    refine ⟨c, hι.1 ?_⟩
    exact (congrArg (fun φ => φ c) hbW).trans hc
  exact ⟨inferInstance, hθs⟩

/-- If `g.hom` induces a bijection of function fields and `θ` is compatible with `g`, then `θ`
maps the local ring at the image `y` of `x` onto the local ring at `x`, when the former is a
valuation ring. -/
public theorem map_range_algebraMap_stalk_eq {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X.PartialMap Y) [Nonempty g.domain] [IsDominant g.domain.ι] [IsDominant g.hom]
    (θ : Y.functionField →+* X.functionField) (x : g.domain.toScheme)
    (hζ : Function.Bijective (functionFieldMap g.domain.ι))
    (hν : Function.Bijective (functionFieldMap g.hom))
    (h3 : ∀ s, functionFieldMap g.domain.ι (θ s) = functionFieldMap g.hom s)
    (y : Y) (hy : g.hom x = y) [ValuationRing (Y.presheaf.stalk y)] :
    (algebraMap (Y.presheaf.stalk y) Y.functionField).range.map θ =
      (algebraMap (X.presheaf.stalk (g.domain.ι x)) X.functionField).range := by
  subst hy
  haveI : IsIso (g.hom.stalkMap x) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing g.hom hν x
  haveI : IsIso (g.domain.ι.stalkMap x) := inferInstance
  ext t
  simp only [Subring.mem_map, RingHom.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨(inv (g.domain.ι.stalkMap x)).hom ((g.hom.stalkMap x).hom a), hζ.1 ?_⟩
    rw [MMP.Mori.functionFieldMap_algebraMap_stalk g.domain.ι x, h3,
      MMP.Mori.functionFieldMap_algebraMap_stalk g.hom x]
    congr 1
    change (inv (g.domain.ι.stalkMap x) ≫ g.domain.ι.stalkMap x).hom _ = _
    simp
  · rintro ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (g.hom.stalkMap x)).2
      ((g.domain.ι.stalkMap x).hom b)
    refine ⟨algebraMap _ Y.functionField a, ⟨a, rfl⟩, hζ.1 ?_⟩
    rw [h3, MMP.Mori.functionFieldMap_algebraMap_stalk g.hom x,
      MMP.Mori.functionFieldMap_algebraMap_stalk g.domain.ι x, ha]

/-- **Local rings at a divisor and at its image.** Let `h : X ⤏ Y` be a birational map of
integral schemes with `Y` normal and locally Noetherian, and let `θ : K(Y) → K(X)` be the
identification of function fields induced by `h`. If a representative of `h` is defined at the
generic point of a prime divisor `P` of `X` and sends it to the generic point of a prime divisor
`Q` of `Y`, then `θ` maps `𝒪_{Y,Q} ⊆ K(Y)` onto `𝒪_{X,P} ⊆ K(X)`. -/
@[mmp "lem_bcv_model_valuation_rings"]
public theorem map_range_algebraMap_localRing_eq {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {h : X.RationalMap Y}
    (hh : RationalMap.IsBirational h) (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      h.fromFunctionField)
    {P : PrimeDivisor X} {Q : PrimeDivisor Y}
    (hPQ : ∃ g : X.PartialMap Y, g.toRationalMap = h ∧
      ∃ hP : P.genericPoint ∈ g.domain, g.hom ⟨P.genericPoint, hP⟩ = Q.genericPoint) :
    (algebraMap Q.localRing Y.functionField).range.map θ =
      (algebraMap P.localRing X.functionField).range := by
  obtain ⟨g, hg, hP, hgP⟩ := hPQ
  have hx : genericPoint X ∈ g.domain :=
    (genericPoint_specializes P.genericPoint).mem_open g.domain.2 hP
  haveI : Nonempty g.domain := ⟨⟨P.genericPoint, hP⟩⟩
  haveI : IsDominant g.domain.ι := Opens.isDominant_ι_of_nonempty _
  have hθg : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      g.domain.fromSpecStalkOfMem (genericPoint X) hx ≫ g.hom := by
    rw [hθ, ← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  obtain ⟨hdom, hθs⟩ := isDominant_and_surjective_of_isBirational hh θ g hg hx hθg
  haveI := hdom
  have hbg := functionFieldMap_ι_comp_eq θ g.domain hx g.hom hθg
  have hζ : Function.Bijective (functionFieldMap g.domain.ι) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion g.domain.ι ⊤
      ⟨⟨genericPoint X, hx⟩, trivial⟩
  have hν : Function.Bijective (functionFieldMap g.hom) := by
    rw [← hbg]
    exact hζ.comp ⟨θ.injective, hθs⟩
  haveI : ValuationRing (Y.presheaf.stalk Q.genericPoint) := by
    have := Q.isDiscreteValuationRing_localRing
    infer_instance
  exact map_range_algebraMap_stalk_eq g θ ⟨P.genericPoint, hP⟩ hζ hν
    (fun s => by
      rw [← hbg]
      rfl) Q.genericPoint hgP

end MMP.Mori.RationalMap.IsBirational
