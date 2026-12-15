module
public import MMP.AlgebraicGeometry.Toroidal.RelativeParameters

/-!
# $B$-submanifolds of a scheme over a base $B$

Let $f : W \to B$ be a morphism of schemes over a field $k$, with a divisor $D_B$ on $B$ and a
closed subscheme $D_W$ of $W$; in the intended setting $(W, D_W, f)$ is log smooth over an SNC base
$(B, D_B)$. A closed subscheme $H \subseteq W$ with ideal sheaf $\mathcal{I}_H$ is a
*$B$-submanifold of codimension $n$* if every point $w \in H$ has relative parameters
$t_1, \dots, t_n$ at $w$ (`IsRelativeParameters`) which generate $\mathcal{I}_H$ on a
neighbourhood of $w$.

## Main definitions

* `IsSubmanifoldOverBase`: the closed subscheme of `W` cut out by the ideal sheaf `H` is a
  $B$-submanifold of codimension `n` of $(W, D_W, f)$.

## Implementation notes

* The closed subscheme is given by its ideal sheaf `H : W.IdealSheafData`, whose points are
  `H.support`.
* Generation of $\mathcal{I}_H$ by the $t_i$ near $w$ is stated on an affine open neighbourhood
  $U$ of $w$: there are sections $s_1, \dots, s_n \in \Gamma(W, U)$ whose germs at $w$ are
  relative parameters and with $\mathcal{I}_H(U) = (s_1, \dots, s_n)$. Since $\mathcal{I}_H$ is
  quasi-coherent, the restrictions of the $s_i$ then generate $\mathcal{I}_H$ on every affine open
  contained in $U$, and conversely every open neighbourhood of $w$ contains an affine one, so this
  is the same as generation near $w$.
* The codimension is written `n` because `k` names the ground field.
* Log smoothness of $(W, D_W, f)$ and the SNC hypothesis on $(B, D_B)$ are not needed to state
  the condition, so they are not assumed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- The closed subscheme of `W` with ideal sheaf `H` is a *$B$-submanifold of codimension `n`*
of $(W, D_W, f)$ over $(B, D_B)$: every point $w$ of `H` has an affine open neighbourhood $U$
and sections $s_1, \dots, s_n \in \Gamma(W, U)$ generating `H` on $U$ whose germs at $w$ are
relative parameters at $w$. -/
@[mmp "def_tzn1_submanifold"]
public def IsSubmanifoldOverBase {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (H : W.IdealSheafData) (n : ℕ) : Prop :=
  ∀ w ∈ H.support, ∃ (U : W.affineOpens) (hw : w ∈ U.1) (s : Fin n → Γ(W, U.1)),
    IsRelativeParameters sB DB f DW (fun i ↦ W.presheaf.germ U.1 w hw (s i)) ∧
      H.ideal U = Ideal.span (Set.range s)

end MMP
