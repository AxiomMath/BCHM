module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialSaturation
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation

/-!
# Logarithmically clean ideal sheaves

Let $f : W \to B$ be a morphism of schemes, $D_W$ an ideal sheaf on $W$, and
$s_B : B \to \operatorname{Spec} k$ a morphism to the spectrum of a field $k$. An ideal sheaf
$\mathcal{I} \subseteq \mathcal{O}_W$ is *logarithmically clean* if its differential saturation
(`logDifferentialSaturation`) equals its monomial saturation (`monomialSaturation`):
$\mathcal{D}^\infty_{W/B}(\mathcal{I}) = \mathcal{M}(\mathcal{I})$.

## Main definitions

* `IsLogClean`: the ideal sheaf $\mathcal{I}$ is logarithmically clean.

## Implementation notes

* Abramovich, Temkin and Włodarczyk define logarithmic cleanness for coherent ideals on a log
  smooth $(W, D_W, f)$ only. Like `logDifferentialSaturation` and `monomialSaturation`,
  `IsLogClean` is defined for any ideal sheaf $\mathcal{I}$, any morphism $f$ and any ideal sheaf
  $D_W$, without coherence or log smoothness hypotheses.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- An ideal sheaf $\mathcal{I}$ on a $B$-scheme $(W, D_W, f)$, with $B$ lying over a field $k$, is
*logarithmically clean* if its differential saturation equals its monomial saturation:
$\mathcal{D}^\infty_{W/B}(\mathcal{I}) = \mathcal{M}(\mathcal{I})$. -/
@[expose, mmp "def_tzn1_or_log_clean"]
public def IsLogClean {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW I : W.IdealSheafData) : Prop :=
  logDifferentialSaturation f DW I = monomialSaturation sB f DW I

end MMP
