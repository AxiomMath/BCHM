module
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.RelativeSectionAlgebra
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSections
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Section algebras under a non-positive birational contraction

Let `π : X ⟶ U` and `πY : Y ⟶ U` be projective morphisms of normal varieties over a field `k`,
let `D` be an `ℝ`-divisor on `X`, let `φ : X ⤏ Y` be a `D`-non-positive birational contraction
over `U` and let `D' = φ_* D`. Write `k(X)` and `k(Y)` for the function fields, identified through
`φ`, and `R(π, D)(V) = Mori.DivisorWithCoeffs.sectionAlgebra π D V` for the section algebra
over an open `V ⊆ U`. For every open `V ⊆ U` the section algebras `R(π, D)(V)` and
`R(πY, D')(V)` are the same subring of the polynomial ring `k(X)[T]`, and their
`𝒪_U(V)`-algebra structures agree: a regular function on `V` gives the same rational function
whether it is pulled back along `π` or along `πY`.

## Main results

* `BCHM.RationalMap.IsNonPositive.sectionAlgebra_transformDivisor`: the two section algebras
  over `V` agree, together with their `𝒪_U(V)`-algebra structures.

## Implementation notes

The identification `k(Y) ≅ k(X)` through `φ` is a ring map `t : k(Y) →+* k(X)` such that the
point `Spec k(X) ⟶ Y` of `φ` at the generic point of `X` is `Spec t` followed by the canonical
`Spec 𝒪_{Y,η_Y} ⟶ Y`, as in `BCHM.RationalMap.IsNonPositive.mem_divisorialSubmodule_roundDown_iff`.

The section algebra `Mori.DivisorWithCoeffs.sectionAlgebra π D V` lives in `𝒦_X(π⁻¹V)[T]`. A
polynomial over `k(Y)` is read in `𝒦_Y(πY⁻¹V)[T]` coefficientwise by restricting rational functions
from `Y` to `πY⁻¹V`, and in `𝒦_X(π⁻¹V)[T]` by applying `t` and then restricting from `X` to `π⁻¹V`.
These restrictions are bijective when the open is nonempty, and their targets are zero otherwise,
so the equivalence of memberships for every polynomial over `k(Y)` is the equality of the two
section algebras as subsets of `k(X)[T]`. Their ring structures are both the one of `k(X)[T]`.

The `𝒪_U(V)`-algebra structure of `R(π, D)(V)` is the restriction of scalars along
`π.app V`, so the agreement of the two algebra structures is the statement that for every
`r ∈ 𝒪_U(V)` some rational function `c ∈ k(Y)` represents both `πY^* r` on `πY⁻¹V` and,
through `t`, `π^* r` on `π⁻¹V`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori Helpers_lem_voc_sections_non_positive

/-- A dominant morphism of integral schemes maps the germ at the generic point of a section over
`O` to the germ at the generic point of its pull-back. -/
private theorem germ_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (O : Y.Opens) (hy : genericPoint Y ∈ O)
    (hx : genericPoint X ∈ f ⁻¹ᵁ O) (s : Γ(Y, O)) :
    functionFieldMap f (Y.presheaf.germ O _ hy s) =
      X.presheaf.germ (f ⁻¹ᵁ O) _ hx (f.app O s) := by
  have hfx : f (genericPoint X) ∈ O := hx
  have := congrArg (fun g => g.hom s) (Scheme.Hom.germ_stalkMap f O (genericPoint X) hfx)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [← this]
  unfold functionFieldMap
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  congr 1
  rw [TopCat.Presheaf.stalkCongr_hom]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

/-- The pull-back of a section along equal morphisms has the same germ. -/
private theorem germ_app_congr {W U : Scheme.{u}} (f g : W ⟶ U) (h : f = g) (V : U.Opens)
    (w : W) (hf : w ∈ f ⁻¹ᵁ V) (hg : w ∈ g ⁻¹ᵁ V) (r : Γ(U, V)) :
    W.presheaf.germ (f ⁻¹ᵁ V) w hf (f.app V r) = W.presheaf.germ (g ⁻¹ᵁ V) w hg (g.app V r) := by
  subst h
  rfl

/-- `𝒦_X(O)` is trivial when `O` misses the generic point. -/
private theorem subsingleton_rationalFunctionsPresheaf_obj {X : Scheme.{u}} [IsIntegral X]
    (O : X.Opens) (h : genericPoint X ∉ O) :
    Subsingleton ((rationalFunctionsPresheaf X).obj (op O)) :=
  ⟨fun a b => funext fun Z => absurd ((componentGenericPoint_eq Z.1) ▸ Z.2) h⟩

/-- **Section algebras under a non-positive birational contraction.** Let `π : X ⟶ U` and
`πY : Y ⟶ U` be morphisms of normal varieties over `k`, let `φ : X ⤏ Y` be a `D`-non-positive
birational contraction over `U`, and let `t : k(Y) →+* k(X)` be the identification of function
fields through `φ`. For every open `V ⊆ U`, a polynomial over `k(Y)` lies in
`R(πY, φ_* D)(V)` if and only if its image under `t` lies in `R(π, D)(V)`; and every regular
function on `V` is pulled back along `πY` and along `π` to the same rational function, so that
the two `𝒪_U(V)`-algebra structures agree. -/
@[mmp "lem_voc_section_algebra_non_positive"]
public theorem IsNonPositive.sectionAlgebra_transformDivisor {k : Type u} [Field k]
    {X Y U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D : RDivisor X}
    (hφ : IsNonPositive sX sY π πY φ D)
    (t : Y.functionField →+* X.functionField)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (V : U.Opens) :
    (∀ p : Polynomial Y.functionField,
      p.map (((rationalFunctionsPresheaf Y).map (homOfLE le_top : πY ⁻¹ᵁ V ⟶ ⊤).op).hom.comp
          ((rationalFunctionsPresheafTopEquiv Y).symm.toRingHom.comp
            (rationalFunctionsEquivFunctionField Y).symm.toRingHom)) ∈
          DivisorWithCoeffs.sectionAlgebra πY (Mori.RationalMap.transformDivisor φ D) V ↔
        p.map ((((rationalFunctionsPresheaf X).map (homOfLE le_top : π ⁻¹ᵁ V ⟶ ⊤).op).hom.comp
          ((rationalFunctionsPresheafTopEquiv X).symm.toRingHom.comp
            (rationalFunctionsEquivFunctionField X).symm.toRingHom)).comp t) ∈
          DivisorWithCoeffs.sectionAlgebra π D V) ∧
    ∀ r : Γ(U, V), ∃ c : Y.functionField,
      (rationalFunctionsPresheaf Y).map (homOfLE le_top : πY ⁻¹ᵁ V ⟶ ⊤).op
          ((rationalFunctionsPresheafTopEquiv Y).symm
            ((rationalFunctionsEquivFunctionField Y).symm c)) =
        algebraMap Γ(Y, πY ⁻¹ᵁ V) _ (πY.app V r) ∧
      (rationalFunctionsPresheaf X).map (homOfLE le_top : π ⁻¹ᵁ V ⟶ ⊤).op
          ((rationalFunctionsPresheafTopEquiv X).symm
            ((rationalFunctionsEquivFunctionField X).symm (t c))) =
        algebraMap Γ(X, π ⁻¹ᵁ V) _ (π.app V r) := by
  refine ⟨fun p => ?_, fun r => ?_⟩
  · have hm : ∀ m : ℕ, ∀ B : RDivisor Y, m • B = (m : ℝ) • B := fun m B =>
      (Nat.cast_smul_eq_nsmul ℝ m B).symm
    have hm' : ∀ m : ℕ, m • D = (m : ℝ) • D := fun m =>
      (Nat.cast_smul_eq_nsmul ℝ m D).symm
    change (∀ m : ℕ, (p.map _).coeff m ∈ _) ↔ ∀ m : ℕ, (p.map _).coeff m ∈ _
    refine forall_congr' fun m => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hm, hm']
    exact (IsNonPositive.mem_divisorialSubmodule_roundDown_iff hX hY hφ t ht m V
      (p.coeff m)).symm
  · obtain ⟨W, p, q, hres, hLN, hNW, pD, qD', hpD, hqD, hE, hexc⟩ := hφ.exists_commonResolution
    obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
    have hover := hφ.isBirationalContractionOver.isOver
    have hWp : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
    haveI : IsIntegral W := hWp.1.toIsIntegral
    haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
    haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
    have hpq : p ≫ π = q ≫ πY := comp_eq_comp_of_isOver φ p q h hinv hcomp hover
    have hpt : π (genericPoint X) = πY (genericPoint Y) := by
      have h1 : π (p (genericPoint W)) = πY (q (genericPoint W)) :=
        congrArg (fun f : W ⟶ U => f (genericPoint W)) hpq
      rwa [map_genericPoint_of_isDominant p, map_genericPoint_of_isDominant q] at h1
    by_cases hy : πY (genericPoint Y) ∈ V
    · have hx : π (genericPoint X) ∈ V := hpt ▸ hy
      have hy' : genericPoint Y ∈ πY ⁻¹ᵁ V := hy
      have hx' : genericPoint X ∈ π ⁻¹ᵁ V := hx
      have hwq : genericPoint W ∈ q ⁻¹ᵁ (πY ⁻¹ᵁ V) := by
        change q (genericPoint W) ∈ πY ⁻¹ᵁ V
        rwa [map_genericPoint_of_isDominant]
      have hwp : genericPoint W ∈ p ⁻¹ᵁ (π ⁻¹ᵁ V) := by
        change p (genericPoint W) ∈ π ⁻¹ᵁ V
        rwa [map_genericPoint_of_isDominant]
      have hc : t (Y.presheaf.germ (πY ⁻¹ᵁ V) _ hy' (πY.app V r)) =
          X.presheaf.germ (π ⁻¹ᵁ V) _ hx' (π.app V r) := by
        apply (functionFieldMap p).injective
        rw [functionFieldMap_apply_eq_of_ht φ p q h hinv hcomp t ht,
          germ_functionFieldMap q _ hy' hwq, germ_functionFieldMap p _ hx' hwp]
        exact germ_app_congr (q ≫ πY) (p ≫ π) hpq.symm V _ _ _ r
      refine ⟨Y.presheaf.germ (πY ⁻¹ᵁ V) _ hy' (πY.app V r), ?_, ?_⟩
      · funext Z
        exact germ_eq_rationalFunctionsEquivFunctionField_symm _ _ hy' Z.1 Z.2
      · rw [hc]
        funext Z
        exact germ_eq_rationalFunctionsEquivFunctionField_symm _ _ hx' Z.1 Z.2
    · have hx : π (genericPoint X) ∉ V := hpt ▸ hy
      haveI := subsingleton_rationalFunctionsPresheaf_obj (X := Y) (πY ⁻¹ᵁ V) hy
      haveI := subsingleton_rationalFunctionsPresheaf_obj (X := X) (π ⁻¹ᵁ V) hx
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end MMP.BCHM.RationalMap
