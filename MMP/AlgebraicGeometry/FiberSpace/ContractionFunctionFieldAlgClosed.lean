module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Normalization.Birational

/-!
# The function field of the base of a contraction is algebraically closed

Let `f : X ⟶ Y` be a dominant morphism of integral schemes with `X` normal, such that the natural
map `𝒪_Y ⟶ f_* 𝒪_X` is an isomorphism. Then the function field `K(Y)` is algebraically closed in
`K(X)`, along the extension `f^* : K(Y) → K(X)`.

If `a ∈ K(X)` is algebraic over `K(Y)`, its minimal polynomial has coefficients regular on a
nonempty affine open `V ⊆ Y`, with invertible leading coefficient there. So `a` is integral over
`𝒪_Y(V) = 𝒪_X(f⁻¹ V)`; as `X` is normal and `f⁻¹ V` is nonempty, `𝒪_X(f⁻¹ V)` is integrally
closed in `K(X)`, hence `a ∈ 𝒪_X(f⁻¹ V) = 𝒪_Y(V) ⊆ K(Y)`.

## Main results

* `algebraicClosure_functionField_eq_bot_of_isIso_app`: the algebraic closure of `K(Y)` in `K(X)`
  is `K(Y)`.

## Implementation notes

Only the integrality of `X` and `Y`, the normality of `X`, dominance of `f` and `f_* 𝒪_X = 𝒪_Y` are
assumed: neither properness, surjectivity, the normality of `Y` nor a base field is needed, so the
statement covers contractions of normal complex varieties. The condition `f_* 𝒪_X = 𝒪_Y` is that
`f.app U` is an isomorphism for every open `U ⊆ Y`, as in `Flips.IsContraction`. "Algebraically
closed in" is the equality `algebraicClosure K(Y) K(X) = ⊥` of intermediate fields, for the algebra
structure given by `AlgebraicGeometry.functionFieldMap f`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

section Aux

/-- Restriction of a section does not change its rational function. -/
private theorem germToFunctionField_map_aux {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens}
    (i : V ⟶ U) [Nonempty U] [Nonempty V] (s : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map i.op s) = X.germToFunctionField U s :=
  X.presheaf.germ_res_apply i _ _ s

/-- Regularity of a rational function is local. -/
private theorem exists_germToFunctionField_eq_of_local_aux {X : Scheme.{u}} [IsIntegral X]
    (U : X.Opens) [Nonempty U] (φ : X.functionField)
    (h : ∀ x ∈ U, ∃ (V : X.Opens) (hxV : x ∈ V), V ≤ U ∧
      ∃ t : Γ(X, V), X.germToFunctionField (h := ⟨⟨x, hxV⟩⟩) V t = φ) :
    ∃ t : Γ(X, U), X.germToFunctionField U t = φ := by
  choose V hxV hVU t htx using fun x : U => h x.1 x.2
  have hgen : ∀ x : U, genericPoint X ∈ V x := fun x =>
    ((genericPoint_spec X).mem_open_set_iff (V x).isOpen).mpr ⟨x.1, trivial, hxV x⟩
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.obj V t := by
    intro i j
    have : Nonempty (V i ⊓ V j : X.Opens) := ⟨⟨genericPoint X, hgen i, hgen j⟩⟩
    exact X.germToFunctionField_injective (V i ⊓ V j) <|
      (@germToFunctionField_map_aux X _ _ _ (TopologicalSpace.Opens.infLELeft _ _)
      ⟨⟨i.1, hxV i⟩⟩ this (t i)).trans ((htx i).trans ((htx j).symm.trans
      (@germToFunctionField_map_aux X _ _ _ (TopologicalSpace.Opens.infLERight _ _)
        ⟨⟨j.1, hxV j⟩⟩ this (t j)).symm))
  obtain ⟨g, hg, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x => homOfLE (hVU x))
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV _⟩) t hcomp
  obtain ⟨x⟩ := ‹Nonempty U›
  refine ⟨g, ?_⟩
  rw [← htx x, ← hg x]
  exact (@germToFunctionField_map_aux X _ _ _ (homOfLE (hVU x)) _ ⟨⟨x.1, hxV x⟩⟩ g).symm

/-- Finitely many rational functions are simultaneously regular on a nonempty open set. -/
private theorem exists_open_forall_mem_range_germ_aux {Y : Scheme.{u}} [IsIntegral Y]
    (S : Finset Y.functionField) :
    ∃ (U : Y.Opens) (hx : genericPoint Y ∈ U),
      ∀ x ∈ S, x ∈ Set.range (Y.presheaf.germ U (genericPoint Y) hx).hom := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤, TopologicalSpace.Opens.mem_top _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert b S hb ih =>
    obtain ⟨U₁, hx₁, h₁⟩ := ih
    obtain ⟨U₂, hx₂, s₂, hs₂⟩ := Y.presheaf.germ_exist (x := genericPoint Y) b
    have hx12 : genericPoint Y ∈ U₁ ⊓ U₂ := ⟨hx₁, hx₂⟩
    refine ⟨U₁ ⊓ U₂, hx12, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine ⟨Y.presheaf.map (TopologicalSpace.Opens.infLERight U₁ U₂).op s₂, ?_⟩
      exact (Y.presheaf.germ_res_apply (TopologicalSpace.Opens.infLERight U₁ U₂)
        (genericPoint Y) hx12 s₂).trans hs₂
    · obtain ⟨s, hs⟩ := h₁ x hx
      refine ⟨Y.presheaf.map (TopologicalSpace.Opens.infLELeft U₁ U₂).op s, ?_⟩
      exact (Y.presheaf.germ_res_apply (TopologicalSpace.Opens.infLELeft U₁ U₂)
        (genericPoint Y) hx12 s).trans hs

/-- An element of `K(X)` that is a root of a monic polynomial over `K(Y)` lies in `f^* K(Y)`. -/
private theorem exists_functionFieldMap_eq_of_monic_aux {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNormal X] (f : X ⟶ Y) [IsDominant f]
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) (a : X.functionField)
    (q : Polynomial Y.functionField) (hq : q.Monic)
    (hqa : q.eval₂ (functionFieldMap f) a = 0) :
    ∃ k, functionFieldMap f k = a := by
  classical
  obtain ⟨U, hxU, hU⟩ := exists_open_forall_mem_range_germ_aux (Y := Y)
    (q.support.image q.coeff)
  haveI : Nonempty U := ⟨⟨genericPoint Y, hxU⟩⟩
  have hlift : q ∈ Polynomial.lifts (Y.presheaf.germ U (genericPoint Y) hxU).hom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ q.support
    · exact hU _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact ⟨0, map_zero _⟩
  obtain ⟨q', hq'q, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hq
  have hgen : genericPoint X ∈ f ⁻¹ᵁ U := show f (genericPoint X) ∈ U by
    rw [map_genericPoint_of_isDominant f]
    exact hxU
  haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint X, hgen⟩⟩
  have hloc : ∀ x ∈ f ⁻¹ᵁ U, ∃ (V : X.Opens) (hxV : x ∈ V), V ≤ f ⁻¹ᵁ U ∧
      ∃ t : Γ(X, V), X.germToFunctionField (h := ⟨⟨x, hxV⟩⟩) V t = a := by
    intro x hx
    obtain ⟨W, hW, hxW, hWU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    haveI : Nonempty W := ⟨⟨x, hxW⟩⟩
    haveI : IsIntegrallyClosed Γ(X, W) :=
      (isNormal_iff_forall_affineOpen_normal X).mp ‹IsNormal X› ⟨W, hW⟩ ‹_›
    haveI := functionField_isFractionRing_of_isAffineOpen X W hW
    refine ⟨W, hxW, hWU, ?_⟩
    let r : Γ(Y, U) →+* Γ(X, W) :=
      (f.app U ≫ X.presheaf.map (homOfLE hWU).op).hom
    have hcomp : (algebraMap Γ(X, W) X.functionField).comp r =
        (functionFieldMap f).comp (Y.presheaf.germ U (genericPoint Y) hxU).hom := by
      refine RingHom.ext fun s => ?_
      refine (germToFunctionField_map_aux (homOfLE hWU) (f.app U s)).trans ?_
      exact germ_app_eq_functionFieldMap (X := Y) (Y := X) f U hgen s
    have hint : _root_.IsIntegral Γ(X, W) a := by
      refine ⟨q'.map r, hq'.map _, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, hq'q]
      exact hqa
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  obtain ⟨t, ht⟩ := exists_germToFunctionField_eq_of_local_aux (f ⁻¹ᵁ U) a hloc
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.app U)).2 t
  refine ⟨Y.germToFunctionField U s, ?_⟩
  rw [← ht]
  exact (germ_app_eq_functionFieldMap (X := Y) (Y := X) f U hgen s).symm

end Aux

/-- **The base of a contraction is algebraically closed.** Let `f : X ⟶ Y` be a dominant
morphism of integral schemes with `X` normal and `𝒪_Y ⟶ f_* 𝒪_X` an isomorphism. Then `K(Y)` is
algebraically closed in `K(X)`: every element of `K(X)` algebraic over `K(Y)` lies in
`f^* K(Y)`. -/
@[mmp "lem_msp_contraction_algebraically_closed"]
public theorem algebraicClosure_functionField_eq_bot_of_isIso_app {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNormal X] (f : X ⟶ Y) [IsDominant f]
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) :
    letI := (functionFieldMap f).toAlgebra
    algebraicClosure Y.functionField X.functionField = ⊥ := by
  letI := (functionFieldMap f).toAlgebra
  refine le_antisymm (fun a ha => ?_) bot_le
  rw [mem_algebraicClosure_iff] at ha
  obtain ⟨q, hq, hqa⟩ := ha.isIntegral
  rw [IntermediateField.mem_bot]
  exact exists_functionFieldMap_eq_of_monic_aux f hf a q hq hqa

end MMP
