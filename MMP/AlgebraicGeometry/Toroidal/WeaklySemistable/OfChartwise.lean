module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Equidimensional
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.ReducedFibres
public import MMP.AlgebraicGeometry.Geometrically.ReducedFibresOpen
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.ToroidalEmbedding
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularParametersCharZero

/-!
# Chart-wise weak semistability gives weak semistability with reduced fibres

Let `(T, Σ_T)` be an snc pair (`IsSNCPair`) over a perfect field `k` and `h : V → T` a projective
surjective morphism from a normal variety `V` which is weakly semistable over `(T, Σ_T)` in the
chart sense (`IsWeaklySemistable`). Then `h` is weakly semistable with respect to `Σ_T`
(`IsWeaklySemistableWithReducedFibres`): `h⁻¹(T ∖ Supp Σ_T) ⊆ V` is a toroidal embedding, every
irreducible component of a closed fibre has dimension `dim V - dim T`, and every scheme-theoretic
fibre, over closed and non-closed points alike, is reduced.

The fibres over non-closed points are handled as follows: `h` is flat, proper and of finite
presentation, so the set of points of `T` with geometrically reduced fibre is open; it contains
every closed point, since a reduced scheme over the perfect field `κ(t)` is geometrically reduced;
and an open subset of the Jacobson scheme `T` containing all closed points is all of `T`.

## Main results

* `IsWeaklySemistable.isWeaklySemistableWithReducedFibres`: a projective surjective morphism from a
  normal variety which is weakly semistable over an snc pair `(T, Σ_T)` is weakly semistable with
  respect to `Σ_T`.

## Implementation notes

Abramovich and Karu [AK00] work over `ℂ`. The statement is made over an arbitrary perfect field `k`
(for instance any field of characteristic zero): perfectness of `k` makes the residue fields of
closed points of `T`, which are finite over `k`, perfect, so that reduced closed fibres are
geometrically reduced.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

open CategoryTheory.Limits in
/-- A scheme geometrically reduced over a field is reduced. -/
private theorem isReduced_of_geometricallyReduced_aux {X : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [GeometricallyReduced f] : IsReduced X := by
  have := GeometricallyReduced.geometrically_isReduced (f := f)
  have h2 : IsReduced (pullback f (𝟙 _)) := this _ _ _ (IsPullback.of_hasPullback f (𝟙 _))
  exact isReduced_of_isOpenImmersion (inv (pullback.fst f (𝟙 (Spec (.of K)))))

/-- **Weak semistability in the chart sense gives all the conditions.** Let `(T, Σ_T)` be an snc
pair over a perfect field `k` and `h : V ⟶ T` a projective surjective morphism from a normal
variety `V` which is weakly semistable over `(T, Σ_T)`. Then `h` is weakly semistable with respect
to `Σ_T`: in addition, `h⁻¹(T ∖ Supp Σ_T)` is a toroidal embedding, closed fibres are
equidimensional of dimension `dim V - dim T`, and all fibres are reduced. -/
@[mmp "lem_tzn2_weakly_semistable_of_tsr"]
public theorem IsWeaklySemistable.isWeaklySemistableWithReducedFibres {k : Type u} [Field k]
    [PerfectField k] {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hT : IsSNCPair sT DT) (hV : IsNormalVariety k (h ≫ sT)) (hp : IsGrothendieckProjective h)
    (hs : Surjective h) (hh : IsWeaklySemistable sT DT h) :
    IsWeaklySemistableWithReducedFibres sT DT h := by
  classical
  have hVvar := hV.1
  haveI : LocallyOfFiniteType (h ≫ sT) := hVvar.toLocallyOfFiniteType
  haveI hTvar := hT.isVariety
  haveI : LocallyOfFiniteType sT := hTvar.toLocallyOfFiniteType
  haveI : IsIntegral V := by
    have := hVvar
    infer_instance
  haveI : IsIntegral T := by
    have := hTvar
    infer_instance
  haveI : LocallyOfFiniteType h := locallyOfFiniteType_of_comp h sT
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  haveI : LocallyOfFinitePresentation h := inferInstance
  haveI : Flat h := hh.flat
  haveI : IsProper h := IsProjective.isProper hp
  have hopen := isOpen_setOf_geometricallyReduced_fiberToSpecResidueField h
  have hclosed : ∀ t ∈ closedPoints T, GeometricallyReduced (h.fiberToSpecResidueField t) := by
    intro t ht
    haveI : IsReduced (h.fiber t) := hh.isReduced_fiber ht
    haveI : PerfectField (IsLocalRing.ResidueField (T.presheaf.stalk t)) := by
      letI := MMP.Mori.stalkAlgebra sT t
      haveI : Module.Finite k (IsLocalRing.ResidueField (T.presheaf.stalk t)) :=
        MMP.Flips.ResolutionInputs.finite_residueField_of_isClosed sT t ht
      haveI : Algebra.IsAlgebraic k (IsLocalRing.ResidueField (T.presheaf.stalk t)) :=
        Algebra.IsAlgebraic.of_finite k _
      exact Algebra.IsAlgebraic.perfectField k
    exact geometricallyReduced_of_isReduced (k := IsLocalRing.ResidueField (T.presheaf.stalk t))
      (h.fiberToSpecResidueField t)
  have hall : ∀ t : T, GeometricallyReduced (h.fiberToSpecResidueField t) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₀, ht₀⟩ := hcon
    have hCclosed : IsClosed {y : T | GeometricallyReduced (h.fiberToSpecResidueField y)}ᶜ :=
      hopen.isClosed_compl
    obtain ⟨y, hyC, hy⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 sT _ hCclosed
      ⟨t₀, ht₀⟩
    exact hyC (hclosed y hy)
  exact
    { isSNCPair := hT
      isNormalVariety := hV
      isGrothendieckProjective := hp
      surjective := hs
      isWeaklySemistable := hh
      isToroidalEmbedding := (IsWeaklySemistable.isToroidalEmbedding hT hV hh).1
      dim_irreducibleComponent_fiber := fun t ht Z hZ =>
        hh.topologicalKrullDim_add_eq_of_mem_irreducibleComponents_fiber ht hZ
      isReduced_fiber := fun t =>
        @isReduced_of_geometricallyReduced_aux _ (IsLocalRing.ResidueField (T.presheaf.stalk t))
          _ (h.fiberToSpecResidueField t) (hall t) }

end MMP
