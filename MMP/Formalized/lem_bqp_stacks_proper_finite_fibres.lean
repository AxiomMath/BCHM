module
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import MMP.Attr

/-!
# Proper morphisms with finite closed fibres are finite

Let `f : X ⟶ Y` be a proper morphism of schemes whose fibres over the closed points of `Y` are
finite. If `Y` is quasi-compact, then `f` is finite.

The proof uses `AlgebraicGeometry.exists_isFinite_morphismRestrict_of_finite_preimage_singleton`,
a form of Zariski's main theorem: every point `y` of `Y` whose fibre `f ⁻¹' {y}` is finite has an
open neighbourhood `V` such that the restriction `f ∣_ V` is finite. Let `U` be the union of all
open subsets `V` of `Y` such that `f ∣_ V` is finite. Then `U` contains every closed point of `Y`,
so its complement is a closed subset of the quasi-compact space `Y` without closed points, hence
empty. Since finiteness is local on the target and `U = Y`, the morphism `f` is finite.

## Main results

* `isFinite_of_isProper_of_finite_preimage_closedPoints`: a proper morphism to a
  quasi-compact scheme whose fibres over closed points are finite is finite.

## Implementation notes

The statement in [The Stacks project, Tag 02OG][stacks-project] is for a proper morphism of
varieties over a field. `isFinite_of_isProper_of_finite_preimage_closedPoints` assumes instead
that `f` is a proper morphism of schemes and that `Y` is quasi-compact; a variety is
quasi-compact, so the statement for varieties is a special case. The quasi-compactness of `Y`
cannot simply be dropped: if `Y` has no closed points, the condition that the fibres over closed
points are finite is vacuous.

## References

* [The Stacks project][stacks-project], Tag 02OG
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **Proper morphisms with finite closed fibres are finite.** A proper morphism `f : X ⟶ Y`
to a quasi-compact scheme, all of whose fibres over closed points of `Y` are finite, is finite. -/
@[mmp "lem_bqp_stacks_proper_finite_fibres"]
public theorem isFinite_of_isProper_of_finite_preimage_closedPoints {X Y : Scheme.{u}}
    [CompactSpace Y] (f : X ⟶ Y) [IsProper f]
    (hf : ∀ y ∈ closedPoints Y, (f ⁻¹' {y}).Finite) : IsFinite f := by
  let ι := {V : Y.Opens // IsFinite (f ∣_ V)}
  have htop : iSup (fun V : ι => V.1) = ⊤ := by
    by_contra hne
    set W : Y.Opens := iSup (fun V : ι => V.1)
    let Z : Set Y := (W : Set Y)ᶜ
    have hZ : IsClosed Z := W.2.isClosed_compl
    have hne' : Z.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      exact hne (TopologicalSpace.Opens.ext h)
    haveI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
    haveI : Nonempty Z := hne'.to_subtype
    obtain ⟨z, -, hz⟩ := (isClosed_univ (X := Z)).exists_closed_singleton Set.univ_nonempty
    have hz' : IsClosed {z.1} := by
      have := hZ.isClosedEmbedding_subtypeVal.isClosedMap _ hz
      simpa using this
    obtain ⟨V, hzV, hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f z.1
      (hf _ (mem_closedPoints_iff.mpr hz'))
    exact z.2 (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hzV⟩)
  haveI : IsZariskiLocalAtTarget @IsFinite :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) (f := f)
    (fun V : ι => V.1) htop).mpr (fun V => V.2)

end MMP
