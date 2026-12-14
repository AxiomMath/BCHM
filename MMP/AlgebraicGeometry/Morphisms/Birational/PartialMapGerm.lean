module

public import Mathlib

/-!
# Partial maps on spectra of stalks

For a partial map `f : X.PartialMap Y` of schemes and a point `x` in its domain, the morphism
`f.fromSpecStalkOfMem hx : Spec 𝒪_{X,x} ⟶ Y` is the germ of `f` at `x`. This file collects how
these germs interact with composition of partial maps, with restriction of morphisms to opens and
with equivalence of partial maps, together with two elementary facts on stalk maps and on
composition of rational maps.

## Main results

* `AlgebraicGeometry.Scheme.Hom.stalkMap_surjective_of_comp_eq`: if `f ≫ ι = r ≫ q` with `r` and
  `q` surjective on the relevant stalks, then `f` is surjective on stalks.
* `AlgebraicGeometry.Scheme.Hom.fromSpecStalkOfMem_resLE`: the germ of `ι.resLE O V` at `a` is
  `Spec` of the stalk map of `ι` followed by the germ of `O` at `ι a`.
* `AlgebraicGeometry.Scheme.PartialMap.exists_lift_fromSpecStalkOfMem_comp`: the germ of
  `f.comp g` at `x` is the germ of `f` at `x`, lifted to the domain of `g`, followed by `g`.
* `AlgebraicGeometry.Scheme.PartialMap.fromSpecStalkOfMem_eq_of_toRationalMap_eq`: partial maps
  from a reduced scheme to a separated scheme defining the same rational map have the same germ
  at every point of both domains.
* `AlgebraicGeometry.Scheme.RationalMap.comp_congr`: composition of rational maps respects
  equality in both arguments, whatever the dominance instances.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- If `f ≫ ι = r ≫ q`, `r` is surjective on the stalk at `x` and `q` is surjective on the stalk
at `r x`, then `f` is surjective on the stalk at `x`. -/
theorem Scheme.Hom.stalkMap_surjective_of_comp_eq {A B O Y : Scheme.{u}} {f : A ⟶ B}
    {ι : B ⟶ Y} {r : A ⟶ O} {q : O ⟶ Y} (hcomm : f ≫ ι = r ≫ q) (x : A)
    (hr : Function.Surjective (r.stalkMap x)) (hq : Function.Surjective (q.stalkMap (r x))) :
    Function.Surjective (f.stalkMap x) := by
  have hrq : Function.Surjective ((r ≫ q).stalkMap x) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact hr.comp hq
  have h : Function.Surjective ((f ≫ ι).stalkMap x) := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ hcomm x]
    exact hrq.comp (ConcreteCategory.bijective_of_isIso _).2
  rw [Scheme.Hom.stalkMap_comp] at h
  exact Function.Surjective.of_comp h

/-- The germ at `a` of the restriction `ι.resLE O V` of `ι : A ⟶ X` is `Spec` of the stalk map
of `ι` at `a` followed by the germ of `O` at `ι a`. -/
@[reassoc]
theorem Scheme.Hom.fromSpecStalkOfMem_resLE {A X : Scheme.{u}} (ι : A ⟶ X) (O : X.Opens)
    (V : A.Opens) (hle : V ≤ ι ⁻¹ᵁ O) (a : A) (ha : a ∈ V) (hO : ι a ∈ O) :
    V.fromSpecStalkOfMem a ha ≫ ι.resLE O V hle =
      Spec.map (ι.stalkMap a) ≫ O.fromSpecStalkOfMem (ι a) hO := by
  rw [← cancel_mono O.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
    ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

namespace Scheme.PartialMap

/-- The germ of a composite `f.comp g` of partial maps at `x` factors as a lift `ℓ` of the germ
of `f` at `x` through the domain of `g`, followed by `g`. -/
theorem exists_lift_fromSpecStalkOfMem_comp {X Y Z : Scheme.{u}} [PreirreducibleSpace X]
    [Nonempty Y] (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) {x : X}
    (hx : x ∈ f.domain) (hxc : x ∈ (f.comp g).domain) :
    ∃ ℓ : Spec (X.presheaf.stalk x) ⟶ g.domain.toScheme,
      ℓ ≫ g.domain.ι = f.fromSpecStalkOfMem hx ∧
        (f.comp g).fromSpecStalkOfMem hxc = ℓ ≫ g.hom := by
  let P : f.domain.toScheme.Opens := f.hom ⁻¹ᵁ g.domain
  have hxc' : x ∈ f.domain.ι ''ᵁ P := hxc
  refine ⟨(f.domain.ι ''ᵁ P).fromSpecStalkOfMem x hxc' ≫ (f.domain.ι.isoImage P).inv ≫
    f.hom ∣_ g.domain, ?_, by simp only [Category.assoc]; rfl⟩
  have h1 : (f.domain.ι ''ᵁ P).fromSpecStalkOfMem x hxc' ≫ (f.domain.ι.isoImage P).inv ≫ P.ι =
      f.domain.fromSpecStalkOfMem x hx := by
    rw [← cancel_mono f.domain.ι, Category.assoc, Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι, ← Scheme.Hom.isoImage_hom_ι, Iso.inv_hom_id_assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  change _ ≫ g.domain.ι = f.domain.fromSpecStalkOfMem x hx ≫ f.hom
  rw [Category.assoc, Category.assoc, morphismRestrict_ι, ← h1]
  simp only [Category.assoc]
  rfl

/-- Partial maps from a reduced scheme to a separated scheme which define the same rational map
have the same germ at every point of both domains. -/
theorem fromSpecStalkOfMem_eq_of_toRationalMap_eq {X Y : Scheme.{u}} [IsReduced X]
    [Y.IsSeparated] {f g : X.PartialMap Y} (h : f.toRationalMap = g.toRationalMap) {x : X}
    (hf : x ∈ f.domain) (hg : x ∈ g.domain) :
    f.fromSpecStalkOfMem hf = g.fromSpecStalkOfMem hg := by
  have hfg := (equiv_iff_of_isSeparated (S := ⊤_ Scheme) (f := f) (g := g)).mp
    (toRationalMap_eq_iff.mp h)
  have hx : x ∈ f.domain ⊓ g.domain := ⟨hf, hg⟩
  have hd := f.2.inter_of_isOpen_left g.2 f.domain.2
  rw [← fromSpecStalkOfMem_restrict f hd inf_le_left hx,
    ← fromSpecStalkOfMem_restrict g hd inf_le_right hx]
  exact congrArg ((f.domain ⊓ g.domain).fromSpecStalkOfMem x hx ≫ ·) hfg

end Scheme.PartialMap

/-- Composition of rational maps respects equality in both arguments. The dominance instances of
the two first factors are arbitrary, so this applies where `rw` cannot rewrite the first
factor. -/
theorem Scheme.RationalMap.comp_congr {X Y Z : Scheme.{u}} [PreirreducibleSpace X] [Nonempty Y]
    {R R' : X ⤏ Y} (h : R = R') [R.IsDominant] [R'.IsDominant] {G G' : Y ⤏ Z} (hG : G = G') :
    R.comp G = R'.comp G' := by
  subst h hG
  rfl

end AlgebraicGeometry
