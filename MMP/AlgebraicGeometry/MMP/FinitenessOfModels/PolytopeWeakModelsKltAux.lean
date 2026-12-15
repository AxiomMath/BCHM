module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.Intersection.CartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion

/-!
Identity opens and klt implies log canonical, used for the finiteness of weak log canonical models
of a klt polytope (`MMP/AlgebraicGeometry/MMP/FinitenessOfModels/PolytopeWeakModelsKlt.lean`).
-/

@[expose] public section

namespace MMP.PolytopeWeakModelsKlt

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section KltTop






/-- The open subset `(𝟙 X).opensRange`, which is all of `X`. -/
abbrev idOpens (X : Scheme.{0}) : X.Opens := Scheme.Hom.opensRange (𝟙 X : X ⟶ X)



end KltTop

section SmallMod










end SmallMod

section Hull


end Hull

section AmpleBoundary

variable {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

theorem isLogCanonical_of_klt_kl {n : ℕ} {K : Divisor Y} {Δ : RDivisor Y}
    (h : IsKawamataLogTerminal sY n K Δ) : IsLogCanonical sY n K Δ :=
  (isLogCanonical_iff_logDiscrepancy sY n K Δ).2
    ⟨h.1, h.2.1, h.2.2.1, fun F hF b hb => (h.2.2.2 F hF b hb).le⟩








end AmpleBoundary

section RatMaps





end RatMaps

section Supported



end Supported

end MMP.PolytopeWeakModelsKlt
