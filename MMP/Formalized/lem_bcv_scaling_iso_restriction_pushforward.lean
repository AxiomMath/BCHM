module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Push-forward of divisors on an open set where a rational map is an isomorphism

Let `φ : X ⤏ Y` be a rational map of schemes, with `X` reduced and `Y` separated, such that
every prime divisor `Q` of `Y` is the transform `φ_* P` of at most one prime divisor `P` of `X`.
Let `O ⊆ X` and `O' ⊆ Y` be opens such that `φ` is defined on `O` and restricts there to an
isomorphism `ι : O ≅ O'`. Then `(φ_* D)|_{O'} = ι_*(D|_O)` for every divisor `D` on `X`, with
coefficients in any additive monoid.

Indeed, let `Q'` be a prime divisor of `O'`, with closure `Q` in `Y`, and let `P` be the closure
in `X` of the prime divisor `ι⁻¹(Q')` of `O`. Every representative of `φ` agrees with `ι` near the
generic point of `P`, so `φ_* P` is the closure of `ι(η_P) = η_Q`, that is `φ_* P = Q`. As `P` is
the only prime divisor of `X` with transform `Q`, the coefficient of `φ_* D` at `Q` is that of `D`
at `P`, which is the coefficient of `D|_O` at `ι⁻¹(Q')`, that is, of `ι_*(D|_O)` at `Q'`.

## Main results

* `Mori.RationalMap.restrictOpen_transformDivisor_of_restrict_eq_iso`:
  `(φ_* D)|_{O'} = ι_*(D|_O)`.

## Implementation notes

That `φ` is defined on `O` and restricts there to `ι` is the existence of a representative of
`φ` whose domain contains `O` and whose restriction to `O` is `ι` followed by the inclusion of
`O'`. The push-forward `ι_*` is the birational transform under the rational map defined by the
morphism `ι`.

In [BCHM], `φ` is a birational map of normal varieties which is a morphism in codimension one,
the coefficients are in `ℝ`, and every prime divisor `Q` of `Y` is the transform of exactly one
prime divisor of `X`. The argument uses neither normality, birationality, nor that `φ`
is a morphism in codimension one, and only the uniqueness of `P`, not its existence. It does use
that `Y` is separated and `X` reduced, so that all representatives of `φ` agree where they are
defined: on the line with a doubled origin `Y`, with `X` the affine line, `O = O' ≅ X` one of the
two charts and `φ` the identity rational map, the transform of the origin of `X` is the two
origins, which is not a prime divisor, so `(φ_* D)|_{O'} = 0` for `D` the origin, while `ι_*(D|_O)`
is the origin of `O'`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RationalMap

/-- **Push-forward on an open isomorphism.** Let `φ : X ⤏ Y` be a rational map from a reduced
scheme to a separated scheme such that each prime divisor of `Y` is the transform of at most one
prime divisor of `X`. Suppose a representative of `φ` is defined on an open `O ⊆ X` and restricts
there to an isomorphism `ι : O ≅ O'` onto an open `O' ⊆ Y`. Then `(φ_* D)|_{O'} = ι_*(D|_O)` for
every divisor `D` on `X`. -/
@[mmp "lem_bcv_scaling_iso_restriction_pushforward"]
public theorem restrictOpen_transformDivisor_of_restrict_eq_iso
    {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated] {φ : RationalMap X Y}
    (hφ : ∀ Q : PrimeDivisor Y,
      {P : PrimeDivisor X | φ.transformPrimeDivisor P = some Q}.Subsingleton)
    {O : X.Opens} {O' : Y.Opens} (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    (φ.transformDivisor D).restrictOpen O' =
      transformDivisor ι.hom.toRationalMap (D.restrictOpen O) := by
  obtain ⟨g, hg, hO, hcomm⟩ := hι
  haveI : IsSeparated (O'.toScheme ↘ ⊤_ Scheme) := by
    rw [show (O'.toScheme ↘ ⊤_ Scheme) = O'.ι ≫ (Y ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
    infer_instance
  refine Finsupp.ext fun Q' => ?_
  obtain ⟨x, hx⟩ : ∃ x : O.toScheme, ι.hom x = Q'.genericPoint :=
    ⟨ι.inv Q'.genericPoint, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
  have hco : Order.coheight x = 1 := by
    rw [← coheight_eq_of_isOpenImmersion (x := x) ι.hom, hx, Q'.coheight_genericPoint]
  have hP0 : (PrimeDivisor.ofCoheightOne x hco).genericPoint = x :=
    PrimeDivisor.genericPoint_ofCoheightOne x hco
  generalize PrimeDivisor.ofCoheightOne x hco = P0 at hP0
  have hιP0 : ι.hom P0.genericPoint = Q'.genericPoint := by rw [hP0, hx]
  have hR : transformDivisor ι.hom.toRationalMap (D.restrictOpen O) Q' =
      D.restrictOpen O P0 :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
      ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ι.hom P0 Q').mpr hιP0)
      (fun E' hE' => by
        have h := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ι.hom E' Q').mp
          hE'
        exact PrimeDivisor.genericPoint_injective
          (ι.hom.isOpenEmbedding.injective (h.trans hιP0.symm))) _
  set P := OpenWeilRestriction.primeDivisorMap O.ι P0
  set Q := OpenWeilRestriction.primeDivisorMap O'.ι Q'
  have hPg : P.genericPoint = O.ι P0.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hQg : Q.genericPoint = O'.ι Q'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hPdom : P.genericPoint ∈ g.domain := by
    rw [hPg]; exact hO P0.genericPoint.2
  have hE : Q.genericPoint = g.hom ⟨P.genericPoint, hPdom⟩ := by
    have h1 : (X.homOfLE hO ≫ g.hom) P0.genericPoint = (ι.hom ≫ O'.ι) P0.genericPoint := by
      rw [hcomm]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hιP0] at h1
    have hpt : (⟨P.genericPoint, hPdom⟩ : g.domain) = X.homOfLE hO P0.genericPoint :=
      Subtype.ext (hPg.trans (Scheme.homOfLE_apply hO P0.genericPoint).symm)
    rw [hQg, ← h1, hpt]
  have hT : φ.transformPrimeDivisor P = some Q :=
    MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hPdom hE
  have hL : φ.transformDivisor D Q = D P :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hT
      (fun E' hE' => hφ Q hE' hT) D
  exact hL.trans hR.symm

end MMP.Mori.RationalMap
