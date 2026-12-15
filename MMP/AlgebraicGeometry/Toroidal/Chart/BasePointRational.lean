module
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap

/-!
# The base point of a toroidal chart is rational

Let `k` be an algebraically closed field, `(B, D_B)` an snc pair over `k`, `f : Y → B` a
morphism from a normal variety, `D` a reduced divisor on `Y`, `y ∈ Y` a closed point and `c` a
toroidal chart of `f` with respect to `(D, D_B)` at `y`, consisting of an étale morphism
`q : V → B`, an étale morphism `p : W → Y ×_B V` and a point `w ∈ W` with `p(w)` lying over `y`.
Then the residue field `κ(w)` of `w` is `k`.

The point `p(w)` lies over the closed point `y`, so `κ(p(w))` is finite over `k`; since `p` is
étale, so is `κ(w)`, and `k` is algebraically closed.

## Main results

* `ToroidalChart.bijective_residueFieldMap_w`: the residue field of the base point `c.w` of a
  toroidal chart `c` at a closed point is `k`.

## Implementation notes

* The field `k` is an arbitrary algebraically closed field in place of `ℂ`, and `W` is a
  `k`-scheme through the structure morphism `s := p ≫ pr_V ≫ q ≫ s_B`, as in `ToroidalChart`.
  The statement `κ(w) = k` is the bijectivity of the residue field map `κ(s(w)) ⟶ κ(w)`, the
  residue field of the unique point of `Spec k` being `k`, as in
  `closedPoints_of_locallyOfFiniteType_field`.
* Only finiteness is used: `Y` is assumed locally of finite type over `k` (through `f ≫ s_B`),
  while the hypotheses that `(B, D_B)` is an snc pair, that `Y` is normal and that `D` is reduced
  are omitted.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

private theorem bijective_residueFieldMap_of_etale {k : Type u} [Field k] [IsAlgClosed k]
    {W Y : Scheme.{u}} (g : W ⟶ Y) [Etale g] (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (w : W) (hw : IsClosed ({g w} : Set Y)) :
    Function.Bijective ((g ≫ t).residueFieldMap w) := by
  have hN : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian t
  have ha : Function.Bijective (t.residueFieldMap (g w)) :=
    (closedPoints_of_locallyOfFiniteType_field k).1 t (g w) |>.mp hw
  have hb : (g.residueFieldMap w).hom.Finite := (Etale.stalkMap_structure g w).2.2.2.1
  let e : k ≃+* Y.residueField (g w) :=
    ((Scheme.Spec.residueFieldIsoOfField (t (g w))).symm.commRingCatIsoToRingEquiv).trans
      (RingEquiv.ofBijective (t.residueFieldMap (g w)).hom ha)
  haveI : IsAlgClosed (Y.residueField (g w)) := IsAlgClosed.of_ringEquiv k _ e
  have hb' : Function.Bijective (g.residueFieldMap w) :=
    IsAlgClosed.ringHom_bijective_of_isIntegral _ hb.to_isIntegral
  rw [Scheme.residueFieldMap_comp]
  exact hb'.comp ha

/-- **The base point of a toroidal chart is rational.** Let `c` be a toroidal chart of
`f : Y ⟶ B` with respect to `(D, D_B)` at a closed point `y`, where `Y` is locally of finite type
over the algebraically closed field `k`. Then the residue field of the base point `c.w` of the
étale neighbourhood `c.W` is `k`: the residue field map of the structure morphism
`c.W ⟶ Spec k` at `c.w` is bijective. -/
@[mmp "lem_tsr_res2_chart_point_rational"]
public theorem ToroidalChart.bijective_residueFieldMap_w {k : Type u} [Field k] [IsAlgClosed k]
    {Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B}
    [LocallyOfFiniteType (f ≫ sB)] {D : Divisor Y} {y : Y} (hy : y ∈ closedPoints Y)
    (c : ToroidalChart sB DB f D y) :
    Function.Bijective ((c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB).residueFieldMap c.w) := by
  haveI : Etale c.q := c.isSNCChart.etale
  haveI : Etale c.p := c.etale_p
  have hs : c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB = (c.p ≫ pullback.fst f c.q) ≫ (f ≫ sB) := by
    simp only [Category.assoc, pullback.condition_assoc]
  rw [hs]
  refine bijective_residueFieldMap_of_etale (c.p ≫ pullback.fst f c.q) (f ≫ sB) c.w ?_
  have : (c.p ≫ pullback.fst f c.q) c.w = y := c.fst_apply
  rw [this]
  exact hy

end MMP
