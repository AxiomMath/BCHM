module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Resolution.Blowup
public import MMP.AlgebraicGeometry.Curves.DegreeEuler
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Curves.ProperCurveProjective

/-!
# Two intersection numbers of a Cartier divisor with a proper curve agree

Let `X` be a normal scheme over a field `k`, `C ⊆ X` a proper curve with its reduced structure and
`L` a Cartier divisor on `X`. There are two intersection numbers of `L` with `C`: the intersection
number `L · C = deg_{C̃} ν^* 𝒪_X(L)` of [KollarFlips], computed on a normalization `ν : C̃ ⟶ C`
(`Flips.IsCartierIntersectionNumber`), and Kollár's intersection number
`(𝒪_X(L) · C) = deg_C(𝒪_X(L)|_C)` (`Resolution.lineBundleCurveIntersection`), with the degree of a
line bundle computed from the multiplicities of a rational section. They agree: an integer `d` is
the intersection number `L · C` if and only if `d = (𝒪_X(L) · C)`.

## Main results

* `Flips.isCartierIntersectionNumber_iff_eq_lineBundleCurveIntersection`:
  `L · C = d ↔ d = (𝒪_X(L) · C)`.

## Implementation notes

In [KollarFlips], `X` is a normal variety over `ℂ`. The statement keeps only the hypotheses under
which both sides are defined: `X` is locally Noetherian and normal (so that divisors and the
Cartier condition make sense) and quasi-compact over an arbitrary field `k` (so that `𝒪_X(L)` is
invertible). The curve is a `Mori.ProperCurve`, an integral closed curve of `X` proper over `k`.
Kollár's multiplicities are `k`-dimensions, so the comparison holds over any field.

Since `L · C` is a relation between `L`, `C` and an integer, the equality
`L · C = (𝒪_X(L) · C)` is stated as an equivalence: it contains both that `(𝒪_X(L) · C)` is an
intersection number of `L` and `C`, and that every intersection number of `L` and `C` is
`(𝒪_X(L) · C)`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.11.2
* [J. Kollár, *Lectures on resolution of singularities*], 1.20, 2.1
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Flips

/-- **The two intersection numbers with a proper curve agree.** For a Cartier divisor `L` on a
normal scheme `X` over `k` and a proper curve `C ⊆ X`, an integer `d` is the intersection number
`L · C` (computed on a normalization of `C`) if and only if it is Kollár's intersection number
`(𝒪_X(L) · C) = deg_C(𝒪_X(L)|_C)`. -/
@[mmp "lem_bcv_model_curve_degree_agree"]
public theorem isCartierIntersectionNumber_iff_eq_lineBundleCurveIntersection {k : Type u}
    [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X]
    [IsNormal X] (C : ProperCurve sX) (L : Divisor X) (hL : L.IsCartier) (d : ℤ) :
    IsCartierIntersectionNumber k sX C L hL d ↔
      d = MMP.Resolution.lineBundleCurveIntersection L.divisorialSheaf C := by
  rw [isCartierIntersectionNumber_iff_eq_degreeOn]
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  have hinv := hL.isInvertibleModule_divisorialSheaf
  have hL' : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L.divisorialSheaf := hinv
  have hproj : IsProjectiveMorphism (C.ι ≫ sX) :=
    MMP.isProjectiveMorphism_of_isProper_of_dim_le_one (C.ι ≫ sX) C.dim_le
  have hcurve : AlgebraicGeometry.IsCurve k (C.ι ≫ sX) :=
    { toIsIntegral := inferInstance
      toIsSeparated := inferInstance
      toLocallyOfFiniteType := inferInstance
      toQuasiCompact := inferInstance
      topologicalKrullDim_eq_one := C.dim_eq }
  have : AlgebraicGeometry.IsProjectiveVariety k (C.ι ≫ sX) :=
    { toIsVariety := hcurve.toIsVariety
      isProjective := hproj }
  have : Stacks.Ample.IsInvertibleModule C.scheme
      ((Scheme.Modules.pullback C.ι).obj L.divisorialSheaf) :=
    MMP.Mori.isInvertible_pullback_obj C.ι _
  have h : MMP.Resolution.lineBundleCurveIntersection L.divisorialSheaf C =
      L.degreeOn k sX C.ι C.dim_le hL := by
    unfold MMP.Resolution.lineBundleCurveIntersection
    rw [MMP.Resolution.degree_eq_invertibleCurveDegree (C.ι ≫ sX) _ C.dim_le,
      ← MMP.Mori.degreeOn_eq_invertibleCurveDegree]
    rfl
  rw [h]

end MMP.Flips
