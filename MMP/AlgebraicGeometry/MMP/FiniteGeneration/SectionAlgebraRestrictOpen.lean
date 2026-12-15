module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.FiniteType
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.RelativeSectionAlgebra
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafRestrictOpen
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Finite generation of the section algebra restricts to an open of the base

Let `π : X ⟶ U` be a morphism from a locally Noetherian normal scheme, `D` a divisor on `X` with
real (or rational) coefficients, and `V ⊆ U` an open subset, with restriction
`π|_V : π⁻¹(V) ⟶ V`. If the section algebra `R(π, D) = ⨁_{m ≥ 0} π_* 𝒪_X(⌊mD⌋)` is finitely
generated over `U`, then `R(π|_V, D|_{π⁻¹(V)})` is finitely generated over `V`. Indeed an affine
open `W ⊆ V` is an affine open of `U`, and the sections of `R(π|_V, D|_{π⁻¹(V)})` over `W` are
those of `R(π, D)` over `W`, since `𝒪_{π⁻¹(V)}(⌊m D|_{π⁻¹(V)}⌋)` is the restriction of
`𝒪_X(⌊mD⌋)` to `π⁻¹(V)`.

## Main results

* `DivisorWithCoeffs.SectionAlgebraFiniteType.restrictOpen`: if `R(π, D)` is finitely generated
  over `U`, then `R(π|_V, D|_{π⁻¹(V)})` is finitely generated over `V`.

## Implementation notes

[BCHM] states this for a projective morphism `X̄ ⟶ Ū` of normal varieties and an `ℝ`-divisor. The
statement only compares sections over affine opens of `V`, which are affine opens of `U`, so
neither projectivity nor the variety hypotheses are used: `X` is a locally Noetherian normal
scheme, `π` is any morphism, and the coefficients lie in any ordered ring with a floor. The
restriction of `D` is `DivisorWithCoeffs.restrictOpen` and the restricted morphism is `π ∣_ V`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u v

namespace MMP.Mori.DivisorWithCoeffs

open MMP.FourfoldProofs.FractionalLogComplexProof

private theorem primeDivisorMap_eq_primeDivisorOfOpens {X : Scheme.{u}} (U : X.Opens)
    (E : PrimeDivisor U.toScheme) :
    OpenWeilRestriction.primeDivisorMap U.ι E = primeDivisorOfOpens U E :=
  PrimeDivisor.genericPoint_injective
    ((OpenWeilRestriction.genericPoint_primeDivisorMap U.ι E).trans
      (genericPoint_primeDivisorOfOpens U E).symm)

private theorem restrictOpen_roundDown {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R]
    [FloorRing R] {X : Scheme.{u}} (U : X.Opens) (m : ℕ) (D : DivisorWithCoeffs R X) :
    (m • D.restrictOpen U).roundDown = restrictDivisor U (m • D).roundDown := by
  refine Finsupp.ext fun E => ?_
  rw [restrictDivisor_apply]
  change (m • D.restrictOpen U).roundDown.coeff E = (m • D).roundDown.coeff _
  rw [coeff_roundDown, coeff_roundDown, coeff_smul, coeff_smul, coeff_restrictOpen,
    primeDivisorMap_eq_primeDivisorOfOpens]

private noncomputable def rfToOpens {X : Scheme.{u}} (U : X.Opens) {O : X.Opens}
    {O' : U.toScheme.Opens} (hO' : U.ι ⁻¹ᵁ O = O') :
    ToType ((rationalFunctionsPresheaf X).obj (op O)) →+*
      ToType ((rationalFunctionsPresheaf U.toScheme).obj (op O')) where
  toFun := rationalFunctionsToOpens U hO'
  map_one' := by funext Z'; exact map_one _
  map_mul' φ ψ := by funext Z'; exact map_mul _ _ _
  map_zero' := by funext Z'; exact map_zero _
  map_add' φ ψ := by funext Z'; exact map_add _ _ _

private theorem preimage_preimage_image {X U : Scheme.{u}} (π : X ⟶ U) (V : U.Opens)
    (W : V.toScheme.Opens) :
    (π ⁻¹ᵁ V).ι ⁻¹ᵁ (π ⁻¹ᵁ (V.ι ''ᵁ W)) = (π ∣_ V) ⁻¹ᵁ W := by
  ext x
  have h : V.ι ((π ∣_ V) x) = π ((π ⁻¹ᵁ V).ι x) := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl
  change π ((π ⁻¹ᵁ V).ι x) ∈ V.ι '' (W : Set V.toScheme) ↔ (π ∣_ V) x ∈ W
  rw [← h]
  exact V.ι.isOpenEmbedding.injective.mem_set_image

private theorem preimage_image_le {X U : Scheme.{u}} (π : X ⟶ U) (V : U.Opens)
    (W : V.toScheme.Opens) : π ⁻¹ᵁ (V.ι ''ᵁ W) ≤ π ⁻¹ᵁ V :=
  fun _ hx => Scheme.Opens.ι_image_le V W hx

private theorem presheaf_map_comp_apply_eq {X : Scheme.{u}} {A B C : X.Opens}
    (f : op A ⟶ op B) (g : op B ⟶ op C) (h : op A ⟶ op C) (x : Γ(X, A)) :
    (X.presheaf.map g).hom ((X.presheaf.map f).hom x) = (X.presheaf.map h).hom x := by
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp, Subsingleton.elim (f ≫ g) h]

private theorem mem_sectionAlgebra_iff_aux {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R]
    [FloorRing R] {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] (π : X ⟶ U)
    (D : DivisorWithCoeffs R X) (V : U.Opens) (W : V.toScheme.Opens)
    (p : Polynomial ((rationalFunctionsPresheaf X).obj (op (π ⁻¹ᵁ (V.ι ''ᵁ W))))) :
    p ∈ D.sectionAlgebra π (V.ι ''ᵁ W) ↔
      Polynomial.map (rfToOpens (π ⁻¹ᵁ V) (preimage_preimage_image π V W)) p ∈
        (D.restrictOpen (π ⁻¹ᵁ V)).sectionAlgebra (π ∣_ V) W := by
  refine forall_congr' fun m => ?_
  rw [Polynomial.coeff_map]
  change _ ∈ (m • D).roundDown.divisorialSubmodule _ ↔
    _ ∈ (m • D.restrictOpen _).roundDown.divisorialSubmodule _
  rw [restrictOpen_roundDown]
  exact (isDivisorialSection_rationalFunctionsToOpens_iff (π ⁻¹ᵁ V) _
    (preimage_image_le π V W) (preimage_preimage_image π V W) _).symm

/-- **Finite generation of the section algebra restricts to an open of the base.** Let
`π : X ⟶ U` be a morphism from a locally Noetherian normal scheme, `D` a divisor on `X`, and
`V ⊆ U` open. If `R(π, D)` is finitely generated over `U`, then `R(π|_V, D|_{π⁻¹(V)})` is finitely
generated over `V`. -/
@[mmp "lem_bqp_restrict_fg"]
public theorem SectionAlgebraFiniteType.restrictOpen
    {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
    {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] {π : X ⟶ U}
    {D : DivisorWithCoeffs R X} (hD : D.SectionAlgebraFiniteType π) (V : U.Opens) :
    (DivisorWithCoeffs.restrictOpen (π ⁻¹ᵁ V) D).SectionAlgebraFiniteType (π ∣_ V) := by
  intro W hW
  have hfin := hD _ (hW.image_of_isOpenImmersion V.ι)
  have hO' := preimage_preimage_image π V W
  have hbij : Function.Bijective (rfToOpens (π ⁻¹ᵁ V) hO') :=
    rationalFunctionsToOpens_bijective _ (preimage_image_le π V W) hO'
  let Φ := Polynomial.mapRingHom (rfToOpens (π ⁻¹ᵁ V) hO')
  have hΦ : Function.Bijective Φ :=
    ⟨Polynomial.map_injective _ hbij.1, Polynomial.map_surjective _ hbij.2⟩
  let e : D.sectionAlgebra π (V.ι ''ᵁ W) →+*
      (D.restrictOpen (π ⁻¹ᵁ V)).sectionAlgebra (π ∣_ V) W :=
    (Φ.comp (D.sectionAlgebra π (V.ι ''ᵁ W)).val.toRingHom).codRestrict _
      (fun p => (mem_sectionAlgebra_iff_aux π D V W p.1).1 p.2)
  have he : Function.Surjective e := by
    intro q
    obtain ⟨p, hp⟩ := hΦ.2 q.1
    have h : Polynomial.map (rfToOpens (π ⁻¹ᵁ V) hO') p = q.1 := hp
    exact ⟨⟨p, (mem_sectionAlgebra_iff_aux π D V W p).2 (by rw [h]; exact q.2)⟩, Subtype.ext hp⟩
  have hcomm : (algebraMap Γ(π ⁻¹ᵁ V, (π ∣_ V) ⁻¹ᵁ W)
      ((D.restrictOpen (π ⁻¹ᵁ V)).sectionAlgebra (π ∣_ V) W)).comp ((π ∣_ V).app W).hom =
      e.comp ((algebraMap Γ(X, π ⁻¹ᵁ (V.ι ''ᵁ W)) (D.sectionAlgebra π (V.ι ''ᵁ W))).comp
        (π.app (V.ι ''ᵁ W)).hom) := by
    refine RingHom.ext fun s => Subtype.ext ?_
    have key : ((π ∣_ V).app W).hom s =
        (π ⁻¹ᵁ V).toScheme.presheaf.map (homOfLE hO'.ge).op
          (((π ⁻¹ᵁ V).ι.app (π ⁻¹ᵁ (V.ι ''ᵁ W))).hom ((π.app (V.ι ''ᵁ W)).hom s)) := by
      rw [morphismRestrict_app, Scheme.Opens.ι_app]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      exact (presheaf_map_comp_apply_eq _ _ _ _).symm
    change algebraMap _ (Polynomial _) (((π ∣_ V).app W).hom s) =
      Φ (algebraMap _ (Polynomial _) ((π.app (V.ι ''ᵁ W)).hom s))
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, key]
    change _ = Polynomial.map _ _
    rw [Polynomial.map_C]
    congr 1
    exact (rationalFunctionsToOpens_toRationalFunctionsPresheaf _ hO' (homOfLE hO'.ge) _).symm
  rw [hcomm]
  exact hfin.comp_surjective he

end MMP.Mori.DivisorWithCoeffs
