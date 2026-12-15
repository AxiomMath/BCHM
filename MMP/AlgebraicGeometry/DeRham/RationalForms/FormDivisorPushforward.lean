module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible

/-!
# The push-forward of the divisor of a pulled-back top form

Let $f : Y \to X$ be a proper birational morphism of normal varieties of dimension $n$ over a
perfect field $k$, and $\omega$ a rational top form on $X$. The pull-back $f^*\omega$ is a rational
top form on $Y$, and the birational transform of its divisor is the divisor of $\omega$:
$f_* \operatorname{div}_Y(f^*\omega) = \operatorname{div}_X(\omega)$. For a divisor $D$ on $Y$, the
coefficient of $f_* D$ along a prime divisor $P$ of $X$ is the coefficient of $D$ along the strict
transform $E$ of $P$ in $Y$. At the generic point of $E$ the morphism $f$ induces an isomorphism of
local rings $\mathcal{O}_{X,P} \cong \mathcal{O}_{Y,E}$, so
$\operatorname{ord}_E(f^*\omega) = \operatorname{ord}_P(\omega)$.

## Main results

* `transformDivisor_divisorOfForm_pullbackRationalPluriForms`:
  $f_* \operatorname{div}_Y(f^*\omega) = \operatorname{div}_X(\omega)$.

## Implementation notes

The pull-back $f^*\omega$ is `pullbackRationalPluriForms` of $\omega$, regarded as a rational
$1$-canonical form (`RationalTopForms.toPluriForms`); its divisor on $Y$ is `divisorOfForm`, and
$\operatorname{div}_X(\omega)$ is `formDivisor`. The push-forward is the birational transform
`RationalMap.transformDivisor` of $f$. The form $\omega$ has degree $n$, the Krull dimension of the
underlying topological space of $X$.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Push-forward of the divisor of a pulled-back top form.** For a proper birational morphism
$f : Y \to X$ of normal varieties of dimension $n$ over a perfect field and a rational top form
$\omega$ on $X$, the birational transform $f_* \operatorname{div}_Y(f^*\omega)$ is
$\operatorname{div}_X(\omega)$. -/
@[mmp "lem_bpr_form_divisor_pushforward"]
public theorem transformDivisor_divisorOfForm_pullbackRationalPluriForms {k : Type u} [Field k]
    [PerfectField k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety k sX) {n : ℕ} (hn : topologicalKrullDim X = n)
    (f : Y ⟶ X) [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (ω : RationalTopForms sX n) :
    RationalMap.transformDivisor (X := Y) f.toRationalMap
      (divisorOfForm (pullbackRationalPluriForms sX f (ω.toPluriForms sX))) =
      formDivisor sX ω := by
  haveI : IsNormal X := hX.2
  haveI : IsNormal Y := hY.2
  refine Finsupp.ext fun P => ?_
  obtain ⟨E', hE', hiso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
  rw [htr]
  change E'.ordForm (pullbackRationalPluriForms sX f (ω.toPluriForms sX)) =
    P.ordForm (ω.toPluriForms sX)
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f
    hf.functionFieldMap_bijective (toNat_trdeg_functionField_of_topologicalKrullDim_eq hn) E' P
    hE' _

end MMP.Mori
