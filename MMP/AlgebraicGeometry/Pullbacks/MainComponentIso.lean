module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Pullbacks.MainComponent

/-!
# The main component over an open subset where the base change is an isomorphism

Let `g : Z ⟶ B` be a dominant morphism from an irreducible reduced scheme, and `β : B' ⟶ B` a
morphism from an irreducible scheme which is an isomorphism over a dense open subset
`B° ⊆ B`. Write `(Z ×_B B')°` for the preimage of `β⁻¹(B°)` in `Z ×_B B'`. Then the main
component `Z'` of `Z ×_B B'` (the closure of the fibre over the generic point of `B'`, with its
reduced structure) is the closure of `(Z ×_B B')°`, and the first projection restricts to an
isomorphism from `(Z ×_B B')°`, viewed both as an open subscheme of `Z ×_B B'` and as an open
subscheme of `Z'`, onto `g⁻¹(B°)`.

## Main results

* `genericFiberMainComponent_support_and_isIso`: the support of `genericFiberMainComponent g β`
  is the closure of `(Z ×_B B')°`, and the restrictions of `pullback.fst g β` and of
  `(genericFiberMainComponent g β).subschemeι ≫ pullback.fst g β` over `g⁻¹(B°)` are isomorphisms.

## Implementation notes

`genericFiberMainComponent_support_and_isIso` is the conjunction of three assertions: the
description of the support, the isomorphism `pullback.fst g β ∣_ g ⁻¹ᵁ U`, and the isomorphism
through the main component. The second concerns the fibre product alone; together with the
third, it says that `(Z ×_B B')°` has the same scheme structure as an open of `Z ×_B B'` and as
an open of `Z'`.

Abramovich and Karu work with varieties, a dominant `g` and a birational `β`. Here the
hypotheses are weaker: `Z` is irreducible and reduced, `B'` is irreducible, `g` is dominant,
and `β` restricts to an isomorphism `β⁻¹(B°) ⟶ B°` over a dense open `B°`.

The open `(Z ×_B B')°` is the preimage of `β⁻¹(B°)` under the second projection; since
`pullback.fst g β ≫ g = pullback.snd g β ≫ β`, it is also the preimage of `g⁻¹(B°)` under the
first projection, which is the source of the restriction `pullback.fst g β ∣_ g ⁻¹ᵁ U` (here
`U` is the open `B°`). Likewise the source of the restriction in the third assertion is the
preimage of `(Z ×_B B')°` in the main component, i.e. `(Z ×_B B')°` as an open subscheme of
`Z'`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

private lemma preimage_fst_eq_preimage_snd {Z B B' : Scheme.{u}} (g : Z ⟶ B) (β : B' ⟶ B)
    (U : B.Opens) :
    (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U : (pullback g β).Opens) = pullback.snd g β ⁻¹ᵁ β ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition]

/-- The base change of `β ∣_ U` along `g ∣_ U`, as the restriction of `fst` over `g ⁻¹ᵁ U`. -/
private lemma isPullback_fst_restrict {Z B B' : Scheme.{u}} (g : Z ⟶ B) (β : B' ⟶ B)
    (U : B.Opens) :
    ∃ ℓ : (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).toScheme ⟶ (β ⁻¹ᵁ U).toScheme,
      IsPullback (pullback.fst g β ∣_ g ⁻¹ᵁ U) ℓ (g ∣_ U) (β ∣_ U) ∧
        ℓ ≫ (β ⁻¹ᵁ U).ι = (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ pullback.snd g β := by
  have h1 := (isPullback_morphismRestrict (pullback.fst g β) (g ⁻¹ᵁ U)).paste_vert
    (IsPullback.of_hasPullback g β)
  have h2 := isPullback_morphismRestrict β U
  have h3 := isPullback_morphismRestrict g U
  have hw : ((pullback.fst g β ∣_ g ⁻¹ᵁ U) ≫ (g ∣_ U)) ≫ U.ι =
      ((pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ pullback.snd g β) ≫ β := by
    rw [Category.assoc, h3.w]
    exact h1.w
  refine ⟨h2.lift ((pullback.fst g β ∣_ g ⁻¹ᵁ U) ≫ (g ∣_ U))
    ((pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ pullback.snd g β) hw, ?_, h2.lift_snd _ _ _⟩
  refine IsPullback.of_bot ?_ (h2.lift_fst _ _ hw).symm h2
  rw [h2.lift_snd, h3.w]
  exact h1

private lemma isIso_restrict_subschemeι {X : Scheme.{u}} (I : X.IdealSheafData) (Q : X.Opens)
    [IsReduced Q.toScheme] (hQ : (Q : Set X) ⊆ I.support) : IsIso (I.subschemeι ∣_ Q) := by
  have : Surjective (I.subschemeι ∣_ Q) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, hx⟩ : Q.ι y ∈ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hQ y.2
    have hxQ : x ∈ I.subschemeι ⁻¹ᵁ Q := by
      show I.subschemeι x ∈ (Q : Set X)
      rw [hx]; exact y.2
    let a : (I.subschemeι ⁻¹ᵁ Q).toScheme := ⟨x, hxQ⟩
    have key : Q.ι ((I.subschemeι ∣_ Q) a) = I.subschemeι ((I.subschemeι ⁻¹ᵁ Q).ι a) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
    exact ⟨a, Q.ι.isOpenEmbedding.injective (key.trans hx)⟩
  exact isIso_of_isClosedImmersion_of_surjective _

private lemma injOn_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [IsIso (f ∣_ U)] {a b : X} (ha : a ∈ f ⁻¹ᵁ U) (hb : b ∈ f ⁻¹ᵁ U) (h : f a = f b) : a = b := by
  have key : ∀ w : (f ⁻¹ᵁ U).toScheme, f ((f ⁻¹ᵁ U).ι w) = U.ι ((f ∣_ U) w) := by
    intro w
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
  let a' : (f ⁻¹ᵁ U).toScheme := ⟨a, ha⟩
  let b' : (f ⁻¹ᵁ U).toScheme := ⟨b, hb⟩
  have h1 : U.ι ((f ∣_ U) a') = U.ι ((f ∣_ U) b') := by
    rw [← key, ← key]; exact h
  have h2 := (f ∣_ U).isOpenEmbedding.injective (U.ι.isOpenEmbedding.injective h1)
  exact congrArg Subtype.val h2

private lemma closure_fiber_eq {Z B B' : Scheme.{u}} (g : Z ⟶ B) (β : B' ⟶ B)
    [IrreducibleSpace Z] [IrreducibleSpace B'] [IsDominant g]
    (U : B.Opens) (hU : Dense (U : Set B)) (hβ : IsIso (β ∣_ U)) :
    closure ((pullback.snd g β).base ⁻¹' {genericPoint B'}) =
      closure ((pullback.snd g β ⁻¹ᵁ β ⁻¹ᵁ U : (pullback g β).Opens) : Set _) := by
  obtain ⟨ℓ, hℓ, -⟩ := isPullback_fst_restrict g β U
  haveI : IsIso (pullback.fst g β ∣_ g ⁻¹ᵁ U) := hℓ.isIso_fst_of_isIso
  set ζ : Z := genericPoint Z with hζdef
  set η' : B' := genericPoint B' with hη'def
  have hζ : ∀ z : Z, ζ ⤳ z := fun z => (genericPoint_spec Z).specializes trivial
  have hgζ : ∀ b : B, g ζ ⤳ b := by
    intro b
    rw [specializes_iff_mem_closure]
    have h1 : Set.range g ⊆ closure {g ζ} := by
      rintro _ ⟨z, rfl⟩
      exact specializes_iff_mem_closure.1 ((hζ z).map g.continuous)
    have h2 := closure_mono h1
    rw [closure_closure, (Scheme.Hom.denseRange g).closure_eq] at h2
    exact h2 (Set.mem_univ b)
  haveI : Nonempty B := ⟨g ζ⟩
  have hgU : g ζ ∈ U := by
    obtain ⟨u, hu⟩ := hU.nonempty
    exact (hgζ u).mem_open U.isOpen hu
  have hζV : ζ ∈ g ⁻¹ᵁ U := hgU
  have hη'W : η' ∈ β ⁻¹ᵁ U := by
    obtain ⟨w, hw⟩ := Surjective.surj (f := β ∣_ U) (⟨g ζ, hgU⟩ : U.toScheme)
    exact ((genericPoint_spec B').mem_open_set_iff (β ⁻¹ᵁ U).isOpen).2
      ⟨(β ⁻¹ᵁ U).ι w, trivial, w.2⟩
  set s : (g ⁻¹ᵁ U).toScheme ⟶ pullback g β :=
    inv (pullback.fst g β ∣_ g ⁻¹ᵁ U) ≫ (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι with hs
  have hs_fst' : s ≫ pullback.fst g β = (g ⁻¹ᵁ U).ι := by
    rw [hs, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, IsIso.inv_hom_id,
      Category.id_comp]
  have hs_inv' : (pullback.fst g β ∣_ g ⁻¹ᵁ U) ≫ s =
      (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι := by
    rw [hs, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hs_fst : ∀ v, pullback.fst g β (s v) = (g ⁻¹ᵁ U).ι v := by
    intro v
    rw [← Scheme.Hom.comp_apply, hs_fst']
  have hs_inv : ∀ a : (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).toScheme,
      s ((pullback.fst g β ∣_ g ⁻¹ᵁ U) a) = (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).ι a := by
    intro a
    rw [← Scheme.Hom.comp_apply, hs_inv']
  let ζV : (g ⁻¹ᵁ U).toScheme := ⟨ζ, hζV⟩
  set ξ := s ζV with hξ
  have hξfst : pullback.fst g β ξ = ζ := hs_fst ζV
  have hcond : ∀ x : ((pullback g β : Scheme.{u}) : Type u), β (pullback.snd g β x) = g (pullback.fst g β x) := by
    intro x
    calc β (pullback.snd g β x) = (pullback.snd g β ≫ β) x :=
          (Scheme.Hom.comp_apply _ _ _).symm
      _ = (pullback.fst g β ≫ g) x := by rw [pullback.condition]
      _ = g (pullback.fst g β x) := Scheme.Hom.comp_apply _ _ _
  have e : β (pullback.snd g β ξ) = g ζ := by rw [hcond, hξfst]
  have hβη : β η' = g ζ := by
    have h1 : η' ⤳ pullback.snd g β ξ := (genericPoint_spec B').specializes trivial
    have h2 := h1.map β.continuous
    rw [e] at h2
    exact (Specializes.antisymm h2 (hgζ _)).eq
  have hξsnd : pullback.snd g β ξ = η' := by
    refine injOn_of_isIso_restrict β U (a := pullback.snd g β ξ) (b := η') ?_ hη'W ?_
    · show β (pullback.snd g β ξ) ∈ U
      rw [e]; exact hgU
    · rw [hβη, e]
  have hξS : ξ ∈ (pullback.snd g β).base ⁻¹' {genericPoint B'} := hξsnd
  apply le_antisymm
  · refine closure_mono ?_
    intro x hx
    have : pullback.snd g β x = η' := hx
    show β (pullback.snd g β x) ∈ U
    rw [this]; exact hη'W
  · refine closure_minimal ?_ isClosed_closure
    intro q hq
    rw [← preimage_fst_eq_preimage_snd] at hq
    let a : (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).toScheme := ⟨q, hq⟩
    have hq' : s ((pullback.fst g β ∣_ g ⁻¹ᵁ U) a) = q := hs_inv a
    have hsp : ζV ⤳ (pullback.fst g β ∣_ g ⁻¹ᵁ U) a := by
      rw [← (g ⁻¹ᵁ U).ι.isOpenEmbedding.isInducing.specializes_iff]
      exact hζ _
    have := hsp.map s.continuous
    rw [hq'] at this
    exact closure_mono (Set.singleton_subset_iff.2 hξS) (specializes_iff_mem_closure.1 this)

/-- **The main component over an open where `β` is an isomorphism.** Let `g : Z ⟶ B` be
dominant with `Z` irreducible and reduced, and let `β : B' ⟶ B` with `B'` irreducible restrict
to an isomorphism over a dense open `B° ⊆ B`. Then the main component of `Z ×_B B'` is the
closure of the preimage `(Z ×_B B')°` of `β⁻¹(B°)`, and the first projection restricts to an
isomorphism from `(Z ×_B B')°`, both as an open subscheme of `Z ×_B B'` and as an open
subscheme of the main component, onto `g⁻¹(B°)`. -/
@[mmp "lem_tzn1_main_component_iso"]
public theorem genericFiberMainComponent_support_and_isIso {Z B B' : Scheme.{u}} (g : Z ⟶ B)
    (β : B' ⟶ B) [IrreducibleSpace Z] [IsReduced Z] [IrreducibleSpace B'] [IsDominant g]
    (U : B.Opens) (hU : Dense (U : Set B)) (hβ : IsIso (β ∣_ U)) :
    (genericFiberMainComponent g β).support =
        TopologicalSpace.Closeds.closure
          ((pullback.snd g β ⁻¹ᵁ β ⁻¹ᵁ U : (pullback g β).Opens) : Set _) ∧
      IsIso (pullback.fst g β ∣_ g ⁻¹ᵁ U) ∧
      IsIso (((genericFiberMainComponent g β).subschemeι ≫ pullback.fst g β) ∣_ g ⁻¹ᵁ U) := by
  obtain ⟨ℓ, hℓ, -⟩ := isPullback_fst_restrict g β U
  haveI hA : IsIso (pullback.fst g β ∣_ g ⁻¹ᵁ U) := by
    haveI := hβ
    exact hℓ.isIso_fst_of_isIso
  have hsupp : (((genericFiberMainComponent g β).support : TopologicalSpace.Closeds _) :
      Set ((pullback g β : Scheme.{u}) : Type u)) =
      closure ((pullback.snd g β ⁻¹ᵁ β ⁻¹ᵁ U : (pullback g β).Opens) :
        Set ((pullback g β : Scheme.{u}) : Type u)) := by
    rw [genericFiberMainComponent, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      TopologicalSpace.Closeds.coe_closure]
    exact closure_fiber_eq g β U hU hβ
  refine ⟨?_, hA, ?_⟩
  · refine TopologicalSpace.Closeds.ext ?_
    rw [hsupp, TopologicalSpace.Closeds.coe_closure]
  · haveI : IsReduced (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U).toScheme :=
      isReduced_of_isOpenImmersion (pullback.fst g β ∣_ g ⁻¹ᵁ U)
    have hι := isIso_restrict_subschemeι (genericFiberMainComponent g β)
      (pullback.fst g β ⁻¹ᵁ g ⁻¹ᵁ U) (by
        rw [preimage_fst_eq_preimage_snd, hsupp]
        exact subset_closure)
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hι hA

end MMP

end
