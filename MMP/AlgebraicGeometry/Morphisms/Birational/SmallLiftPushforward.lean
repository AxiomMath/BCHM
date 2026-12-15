module
public import MMP.AlgebraicGeometry.Morphisms.Birational.ProperBirationalNormalIsoCodimOne
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp
import MMP.AlgebraicGeometry.Morphisms.Separated
import MMP.AlgebraicGeometry.MMP.Flip.FlipLocus
import MMP.AlgebraicGeometry.Morphisms.Birational.BiregularLocusCancel
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Push-forward along a lift to a small modification of the target

Let `ψ : X ⤏ Z` be a dominant rational map and `ν : Z' ⟶ Z` a proper birational morphism onto a
normal scheme such that `ν(Q')` is a prime divisor of `Z` for every prime divisor `Q'` of `Z'`.
Then the birational transform of divisors along the lift `ν⁻¹ ∘ ψ : X ⤏ Z'` is the composite of
the birational transforms along `ψ` and along `ν⁻¹`:
`(ν⁻¹ ∘ ψ)_* D = ν⁻¹_* (ψ_* D)` for every divisor `D` on `X`.

The map `ν` is an isomorphism over an open `Z° ⊆ Z` containing the generic point of every prime
divisor of `Z`. If `ψ_* P = Q` is a prime divisor, `ν⁻¹ ∘ ψ` maps the generic point of `P` to
`ν⁻¹` of the generic point of `Q`, so `(ν⁻¹ ∘ ψ)_* P = ν⁻¹_* Q`. If `ψ_* P = 0` but
`(ν⁻¹ ∘ ψ)_* P = Q'` is a prime divisor, then `ψ = ν ∘ (ν⁻¹ ∘ ψ)` maps the generic point of `P`
to the generic point of the prime divisor `ν(Q')`, so `ψ_* P = ν(Q') ≠ 0`, which is absurd.
The equality of divisors follows by linearity.

## Main results

* `transformDivisor_comp_inverse_eq_birationalInverseTransform`: `(ν⁻¹ ∘ ψ)_* D = ν⁻¹_* (ψ_* D)`.

## Implementation notes

The composite `ν⁻¹ ∘ ψ` is Mathlib's `AlgebraicGeometry.Scheme.RationalMap.comp` (in
diagrammatic order) of `ψ` with the chosen inverse `Mori.RationalMap.IsBirational.inverse` of `ν`;
forming it needs `ψ` dominant, which is an instance argument. The push-forward `ψ_*` is
`Mori.RationalMap.transformDivisor` and `ν⁻¹_*` is `Flips.birationalInverseTransform`.
That `ν(Q')` is a prime divisor is written as: the image under `ν` of the generic point of `Q'`
is the generic point of a prime divisor of `Z`.

In [BCHM], `X`, `Z`, `Z'` and `U` are normal projective varieties, `ψ` is a birational
contraction over `U`, `ν` is projective, and `D` is an `ℝ`-divisor. Here it is only assumed
that `X` is integral and `ψ` dominant, that `Z` is integral, normal, locally Noetherian and
separated (so that rational maps to `Z` and to `Z'` are determined by their values at points),
that `Z'` is integral and that `ν` is proper and birational; the base `U` plays no role. The
coefficients of `D` lie in an arbitrary additive commutative monoid.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

section Helpers

open MMP.Mori

/-- Extending a composite `φ₂ ∘ φ₁` of partial maps on prime divisors linearly is composing the
linear extensions. -/
private theorem mapPrimeDivisors_bind {X Y Z : Scheme.{u}} {R : Type*} [AddCommMonoid R]
    (φ₁ : Mori.PrimeDivisor X → Option (Mori.PrimeDivisor Y))
    (φ₂ : Mori.PrimeDivisor Y → Option (Mori.PrimeDivisor Z)) (D : DivisorWithCoeffs R X) :
    DivisorWithCoeffs.mapPrimeDivisors (fun P => (φ₁ P).bind φ₂) D =
      DivisorWithCoeffs.mapPrimeDivisors φ₂ (DivisorWithCoeffs.mapPrimeDivisors φ₁ D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single E r =>
    rw [DivisorWithCoeffs.mapPrimeDivisors_single, DivisorWithCoeffs.mapPrimeDivisors_single]
    cases φ₁ E with
    | none => simp
    | some E' => simp [DivisorWithCoeffs.mapPrimeDivisors_single]

section Inverse

variable {Z Z' : Scheme.{u}} {ν : Z' ⟶ Z}

/-- Every representative of the chosen inverse `ν⁻¹` of a birational morphism `ν` is a section
of `ν`. -/
private theorem hom_comp_eq_domain_ι [IsIntegral Z] [IsIntegral Z'] [Z.IsSeparated]
    (hν : Mori.IsBirationalMorphism ν) (c : Z.PartialMap Z')
    (hc : c.toRationalMap = Mori.RationalMap.IsBirational.inverse hν) :
    c.hom ≫ ν = c.domain.ι := by
  obtain ⟨e, he, he'⟩ := hν.isInverse_inverse
  have key : e.iso.hom ≫ e.target.ι = e.source.ι ≫ ν :=
    (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
      (Scheme.PartialMap.toRationalMap_eq_iff.mp he)
  have h1 : (c.compHom ν).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 Z)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hc, ← he', ←
      Scheme.RationalMap.compHom_toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff,
      Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)]
    change e.iso.inv ≫ e.source.ι ≫ ν = e.target.ι ≫ 𝟙 Z
    rw [← key, Iso.inv_hom_id_assoc, Category.comp_id]
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  have h3 : c.hom ≫ ν = c.domain.ι ≫ 𝟙 Z := h2
  rwa [Category.comp_id] at h3

/-- The chosen inverse `ν⁻¹` of a birational morphism `ν` has a representative defined on the
whole biregular locus of `ν` as soon as the latter is nonempty. -/
private theorem exists_rep_inverse [IsIntegral Z] [IsIntegral Z'] [Z.IsSeparated]
    (hν : Mori.IsBirationalMorphism ν) {q : Z} (hq : q ∈ biregularLocus ν) :
    ∃ c : Z.PartialMap Z', c.toRationalMap = Mori.RationalMap.IsBirational.inverse hν ∧
      q ∈ c.domain := by
  haveI : IsIso (ν ∣_ biregularLocus ν) := isBiregular_biregularLocus ν
  have hd : Dense (biregularLocus ν : Set Z) := (biregularLocus ν).2.dense ⟨q, hq⟩
  let c0 : Z.PartialMap Z' :=
    ⟨biregularLocus ν, hd, inv (ν ∣_ biregularLocus ν) ≫ (ν ⁻¹ᵁ biregularLocus ν).ι⟩
  have hc0 : c0.hom ≫ ν = c0.domain.ι := by
    change (inv (ν ∣_ biregularLocus ν) ≫ (ν ⁻¹ᵁ biregularLocus ν).ι) ≫ ν = _
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  obtain ⟨e, he, he'⟩ := hν.isInverse_inverse
  have key : e.iso.hom ≫ e.target.ι = e.source.ι ≫ ν :=
    (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
      (Scheme.PartialMap.toRationalMap_eq_iff.mp he)
  refine ⟨c0, ?_, hq⟩
  rw [← he']
  change c0.toRationalMap = e.symm.toPartialMap.toRationalMap
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨c0.domain ⊓ e.target, hd.inter_of_isOpen_left e.dense_target (biregularLocus ν).2,
    inf_le_left, inf_le_right, ?_⟩
  have ha : (Z.homOfLE (inf_le_left : c0.domain ⊓ e.target ≤ c0.domain) ≫ c0.hom) ≫ ν =
      (c0.domain ⊓ e.target).ι := by
    rw [Category.assoc, hc0, Scheme.homOfLE_ι]
  have hb : (Z.homOfLE (inf_le_right : c0.domain ⊓ e.target ≤ e.target) ≫
      e.iso.inv ≫ e.source.ι) ≫ ν = (c0.domain ⊓ e.target).ι := by
    rw [Category.assoc, Category.assoc, ← key, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]
  exact eq_of_comp_eq_of_mem_biregularLocus ν ha hb (fun w => w.2.1)

/-- A prime divisor of `Z` whose generic point lies in the biregular locus of `ν` has a
transform `ν⁻¹_* Q`, and `ν` restricts to an isomorphism near its generic point. -/
private theorem exists_transformPrimeDivisor_inverse [IsIntegral Z] [IsIntegral Z']
    [Z.IsSeparated] [IsProper ν] (hν : Mori.IsBirationalMorphism ν) (Q : Mori.PrimeDivisor Z)
    (hQ : Q.genericPoint ∈ biregularLocus ν) :
    ∃ (Q' : Mori.PrimeDivisor Z') (c : Z.PartialMap Z'),
      c.toRationalMap = Mori.RationalMap.IsBirational.inverse hν ∧
      ∃ h : Q.genericPoint ∈ c.domain, Q'.genericPoint = c.hom ⟨Q.genericPoint, h⟩ := by
  haveI : Z'.IsSeparated := Scheme.IsSeparated.of_hom ν
  obtain ⟨c, hc, h⟩ := exists_rep_inverse hν hQ
  have hνc : ν (c.hom ⟨Q.genericPoint, h⟩) = Q.genericPoint :=
    congrArg (fun k : c.domain.toScheme ⟶ Z => k ⟨Q.genericPoint, h⟩)
      (hom_comp_eq_domain_ι hν c hc)
  have hcoh : Order.coheight (c.hom ⟨Q.genericPoint, h⟩) = 1 := by
    have hmem : ν (c.hom ⟨Q.genericPoint, h⟩) ∈ biregularLocus ν := by rw [hνc]; exact hQ
    rw [← Positivity.coheight_map_of_mem_biregularLocus ν hmem, hνc]
    exact Q.coheight_genericPoint
  exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hcoh, c, hc, h,
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hcoh⟩

/-- `ν ∘ ν⁻¹` is the identity rational map. -/
private theorem compHom_inverse_eq_id [IsIntegral Z] [IsIntegral Z'] [Z.IsSeparated]
    (hν : Mori.IsBirationalMorphism ν) :
    (Mori.RationalMap.IsBirational.inverse hν).compHom ν = Scheme.RationalMap.id Z := by
  obtain ⟨c, hc⟩ := Scheme.PartialMap.toRationalMap_surjective
    (Mori.RationalMap.IsBirational.inverse hν)
  rw [← hc, ← Scheme.RationalMap.compHom_toRationalMap]
  change (c.compHom ν).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 Z)).toRationalMap
  rw [Scheme.PartialMap.toRationalMap_eq_iff,
    Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)]
  change c.hom ≫ ν = c.domain.ι ≫ 𝟙 Z
  rw [Category.comp_id]
  exact hom_comp_eq_domain_ι hν c hc

/-- **The transform of a prime divisor along `ν⁻¹ ∘ ψ`** is the transform along `ν⁻¹` of its
transform along `ψ`. -/
private theorem transformPrimeDivisor_comp_inverse {X : Scheme.{u}} [IsIntegral X]
    [IsIntegral Z] [IsIntegral Z'] [Z.IsSeparated] [IsProper ν]
    (ψ : X.RationalMap Z) [ψ.IsDominant] (hν : Mori.IsBirationalMorphism ν)
    (hV : ∀ Q : Mori.PrimeDivisor Z, Q.genericPoint ∈ biregularLocus ν)
    (hνQ : ∀ Q' : Mori.PrimeDivisor Z', ∃ Q : Mori.PrimeDivisor Z,
      Q.genericPoint = ν Q'.genericPoint) (P : Mori.PrimeDivisor X) :
    Mori.RationalMap.transformPrimeDivisor
        (ψ.comp (Mori.RationalMap.IsBirational.inverse hν)) P =
      (Mori.RationalMap.transformPrimeDivisor ψ P).bind
        (Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hν)) := by
  haveI : Z'.IsSeparated := Scheme.IsSeparated.of_hom ν
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ P with _ | Q
  · rw [Option.bind_none]
    by_contra hne
    obtain ⟨Q', hQ'⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨g', hP, hg'⟩ := Mori.RationalMap.definedAt_iff.mp
      (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hQ').1
    have hη := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hQ' g' hg' hP
    obtain ⟨Q, hQ⟩ := hνQ Q'
    have hL0 : (ψ.comp (Mori.RationalMap.IsBirational.inverse hν)).compHom ν = ψ := by
      rw [Scheme.RationalMap.comp_compHom ψ _ ν, compHom_inverse_eq_id hν,
        Scheme.RationalMap.comp_id]
    have hgψ : (g'.compHom ν).toRationalMap = ψ := by
      rw [Scheme.RationalMap.compHom_toRationalMap, hg', hL0]
    have := MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (g'.compHom ν) hgψ hP
      (E := Q) (by rw [hQ, hη]; rfl)
    rw [h] at this
    exact absurd this (by simp)
  · rw [Option.bind_some]
    obtain ⟨g, hP, hg⟩ := Mori.RationalMap.definedAt_iff.mp
      (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h).1
    have hη := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h g hg hP
    obtain ⟨Q', c, hc, hQc, hη'⟩ := exists_transformPrimeDivisor_inverse hν Q (hV Q)
    rw [MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq c hc hQc hη']
    haveI : IsDominant g.hom :=
      (Scheme.PartialMap.isDominant_toRationalMap_iff g).mp (hg ▸ inferInstance)
    have hy : g.hom ⟨P.genericPoint, hP⟩ ∈ c.domain := by rw [← hη]; exact hQc
    obtain ⟨hd, hval⟩ := g.exists_comp_hom_apply c P.genericPoint hP hy
    refine MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (g.comp c)
      (by subst hg; rw [← hc, Scheme.RationalMap.toRationalMap_comp]) hd ?_
    rw [hval, hη']
    exact congrArg c.hom (Subtype.ext hη)

end Inverse

end Helpers

/-- **Push-forward along a lift to a small modification of the target.** Let `ψ : X ⤏ Z` be a
dominant rational map from an integral scheme to a separated normal integral locally Noetherian
scheme, and `ν : Z' ⟶ Z` a proper birational morphism from an integral scheme such that `ν(Q')`
is a prime divisor of `Z` for every prime divisor `Q'` of `Z'`. Then
`(ν⁻¹ ∘ ψ)_* D = ν⁻¹_* (ψ_* D)` for every divisor `D` on `X`. -/
@[mmp "lem_bfm_small_lift_pushforward"]
public theorem transformDivisor_comp_inverse_eq_birationalInverseTransform
    {X Z Z' : Scheme.{u}} [IsIntegral X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [Z.IsSeparated] [IsIntegral Z']
    (ψ : X.RationalMap Z) [ψ.IsDominant] {ν : Z' ⟶ Z} [IsProper ν]
    (hν : Mori.IsBirationalMorphism ν)
    (hνQ : ∀ Q' : Mori.PrimeDivisor Z', ∃ Q : Mori.PrimeDivisor Z,
      Q.genericPoint = ν Q'.genericPoint)
    {R : Type*} [AddCommMonoid R] (D : Mori.DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor (ψ.comp (Mori.RationalMap.IsBirational.inverse hν)) D =
      Flips.birationalInverseTransform ν hν (Mori.RationalMap.transformDivisor ψ D) := by
  obtain ⟨U, hU, hiso⟩ := Mori.IsBirationalMorphism.exists_isIso_morphismRestrict_of_isProper hν
  have hV : ∀ Q : Mori.PrimeDivisor Z, Q.genericPoint ∈ Mori.biregularLocus ν := fun Q =>
    Mori.le_biregularLocus (f := ν) (V := U) hiso (hU Q)
  have hfun : Mori.RationalMap.transformPrimeDivisor
      (ψ.comp (Mori.RationalMap.IsBirational.inverse hν)) =
      fun P => (Mori.RationalMap.transformPrimeDivisor ψ P).bind
        (Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hν)) :=
    funext (transformPrimeDivisor_comp_inverse ψ hν hV hνQ)
  change Mori.DivisorWithCoeffs.mapPrimeDivisors _ D = Mori.DivisorWithCoeffs.mapPrimeDivisors
    (Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hν))
    (Mori.DivisorWithCoeffs.mapPrimeDivisors (Mori.RationalMap.transformPrimeDivisor ψ) D)
  rw [hfun, mapPrimeDivisors_bind]

end MMP.BCHM.RationalMap
