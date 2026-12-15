module
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.Normal

/-!
# Log smooth schemes are normal

Let $B$ be a scheme over a field $k$ with a divisor $D_B$, let $f : W \to B$ be a morphism of
schemes, and let $D_W$ be a closed subscheme of $W$ such that $(W, D_W, f)$ is log smooth over $B$
(`IsLogSmoothOver`). Then $W$ is normal: every local ring $\mathcal{O}_{W,w}$ is an integrally
closed domain. Every point $w$ of $W$ has a toroidal chart (`ToroidalChartOverBase`): a scheme
$U$ with an étale morphism $\varphi : U \to W$ whose image contains $w$, a scheme $X$ smooth over a
normal affine toric variety, and an étale morphism $\psi : U \to X$. The scheme $X$ is normal,
hence so is $U$, and normality of $U$ descends to the local ring $\mathcal{O}_{W,w}$ along the flat
morphism $\varphi$.

## Main results

* `IsLogSmoothOver.isNormal`: if $(W, D_W, f)$ is log smooth over $B$, then $W$ is normal.

## Implementation notes

Normality of a scheme is `AlgebraicGeometry.IsNormal`: all stalks are integrally closed domains.
Abramovich and Karu state normality of log smooth schemes for an SNC base $(B, D_B)$
(`IsSNCBase`) and a reduced boundary $D_W$. Neither assumption is needed, and
`IsLogSmoothOver.isNormal` is stated for every triple satisfying `IsLogSmoothOver`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273
* [Stacks Project, Tag 033C](https://stacks.math.columbia.edu/tag/033C)
* [Stacks Project, Tag 034F](https://stacks.math.columbia.edu/tag/034F)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- **Log smooth `B`-schemes are normal.** If `(W, D_W, f)` is a log smooth `B`-scheme, then `W`
is a normal scheme. -/
@[mmp "lem_tzn1_log_smooth_normal"]
public theorem IsLogSmoothOver.isNormal {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (h : IsLogSmoothOver sB DB f DW) : IsNormal W := by
  refine isNormal_of_forall_exists_flat fun w ↦ ?_
  obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase w
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  haveI : IsNormal (𝔸(ULift.{u} (Fin c.m); pullback
    (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))) :=
    isNormal_affineSpace_pullback_of_smooth _ c.θ _
  haveI : IsNormal c.U := isNormal_of_etale c.ψ
  exact ⟨c.U, c.φ, inferInstance, inferInstance, c.mem_range⟩

end MMP
