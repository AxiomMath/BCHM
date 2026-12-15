module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs

/-!
# Pull-backs of divisors to fibre powers

For a morphism $h \colon V \to T$ locally of finite presentation, write $V^{sm} \subseteq V$ for
the open subset on which $h$ is smooth, $V^{(s)} = V \times_T \cdots \times_T V$ ($s$ factors) for
the fibre power with projections $p_1, \ldots, p_s$, and
$V^{(s)}_\circ = p_1^{-1}(V^{sm}) \cap \cdots \cap p_s^{-1}(V^{sm})$. For a ℚ-divisor $E$ on $V$
and $1 \le i \le s$, the ℚ-divisor $E^{[i]}$ on $V^{(s)}$ is the closure in $V^{(s)}$ of the
pull-back $(p_i|_{V^{(s)}_\circ})^*(E|_{V^{sm}})$ of the ℚ-Cartier divisor $E|_{V^{sm}}$ along
$p_i|_{V^{(s)}_\circ} \colon V^{(s)}_\circ \to V^{sm}$.

## Main definitions

* `fibrePowerPullback`: the ℚ-divisor $E^{[i]}$ on $V^{(s)}$.

## Implementation notes

The fibre power is `CategoryTheory.Limits.widePullback` of the $s$ copies of $h$, with projections
$p_i$, $V^{sm}$ is `AlgebraicGeometry.Scheme.Hom.smoothLocus`, and $p_i|_{V^{(s)}_\circ}$ is
`AlgebraicGeometry.Scheme.Hom.resLE`. The restriction of $E$ to the open $V^{sm}$ is
`DivisorWithCoeffs.restrictOpen`, and the closure of a ℚ-divisor on the open $V^{(s)}_\circ$ is its
push-forward along the injective map sending each prime divisor of $V^{(s)}_\circ$ to its closure
in $V^{(s)}$.

The pull-back `QDivisor.pullback` is defined for a morphism $X \to Y$ of locally Noetherian normal
schemes with $X$ Noetherian, for a ℚ-Cartier divisor on $Y$ whose support contains the image of no
generic point of $X$. When $T$ is a smooth variety and $h$ is of finite type, the pull-back along
$p_i|_{V^{(s)}_\circ}$ is defined: $V^{sm}$ is a smooth variety, on which every divisor is Cartier,
and $V^{(s)}_\circ$ is smooth over $T$, with $p_i|_{V^{(s)}_\circ}$ flat, so that it maps generic
points to generic points. `fibrePowerPullback` takes an arbitrary $h$, and is $0$ when a hypothesis
of `QDivisor.pullback` fails.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

universe u

open Classical in
/-- The ℚ-divisor on the $s$-fold fibre power $V^{(s)} = V \times_T \cdots \times_T V$ of
$h \colon V \to T$ obtained from a ℚ-divisor $E$ on $V$ by pulling back along the $i$-th projection
over the smooth locus. Write $V^{sm}$ for the smooth locus
`AlgebraicGeometry.Scheme.Hom.smoothLocus` of $h$, $p_j$ for the $j$-th projection, and
$V^{(s)}_\circ = \bigcap_j p_j^{-1}(V^{sm})$. Then the divisor is the closure in $V^{(s)}$ of the
pull-back `QDivisor.pullback` of the restriction $E|_{V^{sm}}$ of $E$ to $V^{sm}$ along the
restriction $p_i|_{V^{(s)}_\circ} \colon V^{(s)}_\circ \to V^{sm}$ of $p_i$. It is $0$ unless
$V^{sm}$ and $V^{(s)}_\circ$ are locally Noetherian and normal, $V^{(s)}_\circ$ is Noetherian,
$E|_{V^{sm}}$ is ℚ-Cartier, and $p_i$ maps no generic point of $V^{(s)}_\circ$ into the support of
$E|_{V^{sm}}$. -/
@[mmp "def_msp_power_pullback"]
public noncomputable def fibrePowerPullback {T V : Scheme.{u}} (h : V ⟶ T)
    [LocallyOfFinitePresentation h] {s : ℕ} (i : Fin s) (E : QDivisor V) :
    QDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)) :=
  let V₀ : (widePullback T (fun _ : Fin s => V) (fun _ => h)).Opens :=
    ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus
  let q : V₀.toScheme ⟶ h.smoothLocus.toScheme :=
    (WidePullback.π (fun _ : Fin s => h) i).resLE h.smoothLocus V₀ (iInf_le _ i)
  let F : QDivisor h.smoothLocus.toScheme := E.restrictOpen h.smoothLocus
  Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap V₀.ι)
    (if hc : IsLocallyNoetherian V₀.toScheme ∧ IsNormal V₀.toScheme ∧
        CompactSpace V₀.toScheme ∧ IsLocallyNoetherian h.smoothLocus.toScheme ∧
        IsNormal h.smoothLocus.toScheme then
      haveI := hc.1
      haveI := hc.2.1
      haveI := hc.2.2.1
      haveI := hc.2.2.2.1
      haveI := hc.2.2.2.2
      if hF : F.IsQCartier ∧
          ∀ Z : irreducibleComponents V₀.toScheme, q (componentGenericPoint V₀.toScheme Z) ∉ F.supp
        then F.pullback (f := q) hF.1 hF.2 else 0
    else 0)

end MMP.Flips

end
