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
Helpers of card `lem_bfm_polyope_klt`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_polyope_klt` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_polyope_klt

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

end Helpers_lem_bfm_polyope_klt
