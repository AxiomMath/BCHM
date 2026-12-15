module
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator

/-!
# Germs of differential forms in the function field are linear

For an integral scheme $X$ over a field $k$ and a natural number $n$, consider an open subset $U$
of the smooth locus `smoothLocus` of $X$ and a point $y \in U$. Sending a section of the sheaf of
$n$-forms `canonicalSheaf` over $U$ to the image of its germ at $y$ under `Positivity.formsGermFF`
in the $n$-th exterior power of the Kähler differentials of the function field $k(X)$ over $k$ is
additive. It sends the product of a function on $U$ and a form to the product of their images in
$k(X)$ and in this exterior power.

## Main results

* `formsGermFF_germ_add_and_smul`: the image in the $n$-th exterior power of the Kähler
  differentials of $k(X)$ over $k$ of the germ of a section of `canonicalSheaf` is additive in the
  section and compatible with multiplication by functions.

## Implementation notes

A section of the structure sheaf of the smooth locus over $U$ is definitionally a section of the
structure sheaf of $X$ over the image of $U$ in $X$, and its image in $k(X)$ is given by
`AlgebraicGeometry.Scheme.germToFunctionField`. The function field $k(X)$ carries the $k$-algebra
structure `functionFieldAlgebra`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- Let $X$ be an integral scheme over a field $k$, let $U$ be an open subset of its smooth locus,
and let $y \in U$. Sending a section of the sheaf of $n$-forms `canonicalSheaf` over $U$ to the
image of its germ at $y$ under `Positivity.formsGermFF`, in the $n$-th exterior power of the
Kähler differentials of the function field $k(X)$ over $k$, is additive. For a function $f$ on $U$
and an $n$-form $\omega$ on $U$, the image of $f \cdot \omega$ is the image of $f$ in $k(X)$ under
`AlgebraicGeometry.Scheme.germToFunctionField` times the image of $\omega$. -/
@[mmp "lem_tsr_form_germ_linear"]
public theorem formsGermFF_germ_add_and_smul (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) :
    haveI : Nonempty ((smoothLocus sX).ι ''ᵁ U) := ⟨⟨y.1, y, hy, rfl⟩⟩
    letI := functionFieldAlgebra sX
    (∀ ω ω' : Γ(canonicalSheaf sX n, U),
      MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
          (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
            ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
            U y hy (ω + ω')) =
        MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
            (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
              ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
              U y hy ω) +
          MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
            (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
              ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
              U y hy ω')) ∧
    ∀ (f : Γ((smoothLocus sX).toScheme, U)) (ω : Γ(canonicalSheaf sX n, U)),
      MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
          (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
            ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
            U y hy (f • ω)) =
        X.germToFunctionField ((smoothLocus sX).ι ''ᵁ U) f •
          MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
            (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
              ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
              U y hy ω) := by
  refine ⟨fun ω ω' => ?_, fun f ω => ?_⟩
  · exact ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _))
  · exact MMP.Positivity.formsGermFF_germ_smul sX (smoothLocus sX) n hy f ω

end MMP.Mori
