module
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator

/-!
# Germs of top forms are compatible with restriction

Let `X` be an integral scheme over a field `k` with function field `K = k(X)` and smooth locus
`X_sm`. For an open `U ⊆ X_sm`, the map `ε_U : Ω^n_{X_sm/k}(U) → Ω^n_{K/k}` of
`Mori.RationalTopForms.HasDivisor` sends a section to its germ at a point of `U`, followed by the
canonical map to `Ω^n_{K/k}`. For opens `W ⊆ U` of `X_sm` and `s ∈ Ω^n_{X_sm/k}(U)`, the
restriction `s|_W` has the same germ as `s` at every point of `W`, so `ε_W(s|_W) = ε_U(s)`.

## Main results

* `Mori.formsGermFF_germ_res`: `ε_W(s|_W) = ε_U(s)` for opens `W ≤ U` of `X_sm`.

## Implementation notes

Abramovich–Karu work over `ℂ` with `X` a normal variety of dimension `n`; only integrality of
`X` is needed, and `n` is any degree. The maps `ε_U` and `ε_W` are taken at an arbitrary point
`y ∈ W` rather than only at the point of `X_sm` over the generic point `η` of `X`; their statement
is the case `y.1 = genericPoint X`, and nonemptiness of `W` is the existence of `y`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- **Germs of top forms are compatible with restriction.** For opens `W ≤ U` of the smooth
locus `X_sm`, a section `s` of `Ω^n_{X_sm/k}` over `U` and a point `y ∈ W`, the image in
`Ω^n_{k(X)/k}` of the germ at `y` of `s|_W` equals that of the germ at `y` of `s`; that is,
`ε_W(s|_W) = ε_U(s)`. -/
@[mmp "lem_tsr_form_germ_restriction"]
public theorem formsGermFF_germ_res {U W : (smoothLocus sX).toScheme.Opens} (hWU : W ≤ U)
    (s : Γ(canonicalSheaf sX n, U)) {y : (smoothLocus sX).toScheme} (hy : y ∈ W) :
    MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
          W y hy
          (((Scheme.Hom.relativeDifferentials
            ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf.map
            (homOfLE hWU).op s)) =
      MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
          U y (hWU hy) s) :=
  congrArg _ (TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) y hy s)

end MMP.Mori
