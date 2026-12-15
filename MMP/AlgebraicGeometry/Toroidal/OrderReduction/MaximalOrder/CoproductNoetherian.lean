module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductCover

/-!
# Noetherianity of the coproduct of a maximal contact datum

Let `k` be a field, `B` a scheme with structure morphism `sB : B ⟶ Spec k` and a divisor `DB`,
`f : W ⟶ B` a morphism of schemes and `DW` an ideal sheaf on `W`, where the underlying space of
`W` is noetherian. Let `𝔞` be a marked ideal on `W`, and let `𝔡 = (U_α, H_α)_α` and
`𝔡' = (U'_β, H'_β)_β` be maximal contact data of `𝔞` with respect to `sB`, `DB`, `f` and `DW`
(`MarkedIdeal.MaximalContactDatum`), with coproducts `W̃_𝔡 = ∐_α U_α`, `W̃_𝔡' = ∐_β U'_β` and
maps `p_𝔡 : W̃_𝔡 ⟶ W`, `p_𝔡' : W̃_𝔡' ⟶ W` restricting to the inclusions on every summand, and
suppose that the index sets of `𝔡` and `𝔡'` are finite. Then `W̃_𝔡` is a finite union of open
subspaces homeomorphic to the open subspaces `U_α` of `W`, hence noetherian; and any fibre product
`Y` of `p_𝔡` and `p_𝔡'`, with projections `q : Y ⟶ W̃_𝔡` and `q' : Y ⟶ W̃_𝔡'`, is covered by the
finitely many opens `q⁻¹(U_α)`, each mapped by `q'` homeomorphically onto an open subspace of the
noetherian `W̃_𝔡'`, hence is noetherian as well.

## Main results

* `MarkedIdeal.MaximalContactDatum.noetherianSpace_coproduct_and_pullback`: the underlying spaces
  of `W̃_𝔡` and of `Y` are noetherian.

## Implementation notes

* `W̃_𝔡` is `∐ fun α ↦ (𝔡.U α).toScheme` and `p_𝔡` is `Limits.Sigma.desc fun α ↦ (𝔡.U α).ι`.
  The fibre product is any cartesian square `IsPullback q q' p_𝔡 p_𝔡'`, not a chosen
  `Limits.pullback`.
* Abramovich–Temkin–Włodarczyk take `f` log smooth with respect to `DB` and `DW`; that
  hypothesis is not needed here, and is not assumed.
* Maximal contact data have arbitrary index sets (`MarkedIdeal.MaximalContactDatum`); the
  finiteness of the two index sets is the hypothesis `[Finite 𝔡.ι] [Finite 𝔡'.ι]`. Without it the
  statement is false: an infinite coproduct of nonempty opens is not noetherian.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case A
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

namespace MaximalContactDatum

/-- A scheme covered by finitely many opens, each mapped by a fixed morphism `g` to a noetherian
scheme by an open immersion, is noetherian. -/
private lemma noetherianSpace_of_openImmersion_cover {X Z : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace Z] {ι : Type*} [Finite ι] (V : ι → X.Opens)
    (hV : ⨆ i, V i = ⊤) (g : X ⟶ Z) (hg : ∀ i, IsOpenImmersion ((V i).ι ≫ g)) :
    TopologicalSpace.NoetherianSpace X := by
  have hi : ∀ i, TopologicalSpace.NoetherianSpace ((V i : Set X)) := fun i ↦
    ((V i).ι ≫ g).isOpenEmbedding.isInducing.noetherianSpace
  have hU := TopologicalSpace.NoetherianSpace.iUnion fun i ↦ (V i : Set X)
  refine TopologicalSpace.noetherianSpace_of_surjective
    (Subtype.val : (⋃ i, (V i : Set X)) → X) continuous_subtype_val fun x ↦ ?_
  have hx : x ∈ (⨆ i, V i : X.Opens) := by rw [hV]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨⟨x, Set.mem_iUnion.mpr ⟨i, hi⟩⟩, rfl⟩

/-- For open immersions `g i : X i ⟶ W`, the image of the summand `X i` in `∐ X` is mapped by
`Sigma.desc g` to `W` by an open immersion. -/
private lemma isOpenImmersion_opensRange_ι_sigmaDesc {ι : Type u} [Finite ι]
    {X : ι → Scheme.{u}} {W : Scheme.{u}} (g : ∀ i, X i ⟶ W) [∀ i, IsOpenImmersion (g i)]
    (i : ι) :
    IsOpenImmersion ((Limits.Sigma.ι X i).opensRange.ι ≫ Limits.Sigma.desc g) := by
  have e : (Limits.Sigma.ι X i).opensRange.ι ≫ Limits.Sigma.desc g =
      (Limits.Sigma.ι X i).isoOpensRange.inv ≫ g i := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    exact Limits.Sigma.ι_desc _ i
  rw [e]
  infer_instance

/-- A finite coproduct of schemes admitting open immersions into a noetherian scheme is
noetherian. -/
private lemma noetherianSpace_sigma {ι : Type u} [Finite ι] {X : ι → Scheme.{u}}
    {W : Scheme.{u}} [TopologicalSpace.NoetherianSpace W] (g : ∀ i, X i ⟶ W)
    [∀ i, IsOpenImmersion (g i)] :
    TopologicalSpace.NoetherianSpace ↥(∐ X : Scheme.{u}) :=
  noetherianSpace_of_openImmersion_cover (fun i ↦ (Limits.Sigma.ι X i).opensRange)
    (sigmaOpenCover X).iSup_opensRange (Limits.Sigma.desc g)
    (isOpenImmersion_opensRange_ι_sigmaDesc g)

/-- **Coproducts of maximal contact data and their fibre products are noetherian.** If the
underlying space of `W` is noetherian, then for maximal contact data `𝔡`, `𝔡'` with finite index
sets of a marked ideal on `W`, with opens `U_α = 𝔡.U α` and `U'_β = 𝔡'.U β`, and a fibre product
`Y` (with projections `q`, `q'`) of `p_𝔡 : ∐ U_α ⟶ W` and `p_𝔡' : ∐ U'_β ⟶ W`, the underlying
spaces of `∐ U_α` and of `Y` are noetherian. -/
@[mmp "lem_tzn1_al_maximal_order_value_coproduct_noetherian"]
public theorem noetherianSpace_coproduct_and_pullback {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {𝔞 : MarkedIdeal W} [TopologicalSpace.NoetherianSpace W]
    (𝔡 𝔡' : MaximalContactDatum sB DB f DW 𝔞) [Finite 𝔡.ι] [Finite 𝔡'.ι] {Y : Scheme.{u}}
    {q : Y ⟶ ∐ fun α ↦ (𝔡.U α).toScheme} {q' : Y ⟶ ∐ fun β ↦ (𝔡'.U β).toScheme}
    (h : IsPullback q q' (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι)
      (Limits.Sigma.desc fun β ↦ (𝔡'.U β).ι)) :
    TopologicalSpace.NoetherianSpace ↥(∐ fun α ↦ (𝔡.U α).toScheme : Scheme.{u}) ∧
      TopologicalSpace.NoetherianSpace Y := by
  have h₂ := noetherianSpace_sigma fun β ↦ (𝔡'.U β).ι
  refine ⟨noetherianSpace_sigma fun α ↦ (𝔡.U α).ι, ?_⟩
  set O : 𝔡.ι → (∐ fun α ↦ (𝔡.U α).toScheme : Scheme.{u}).Opens := fun α ↦
    (Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α).opensRange
  have hO : ⨆ α, O α = ⊤ := (sigmaOpenCover fun α ↦ (𝔡.U α).toScheme).iSup_opensRange
  refine noetherianSpace_of_openImmersion_cover (fun α ↦ q ⁻¹ᵁ O α) ?_ q' fun α ↦ ?_
  · rw [← Scheme.Hom.preimage_iSup, hO, Scheme.Hom.preimage_top]
  · have hP := ((isPullback_morphismRestrict q (O α)).flip.paste_horiz h.flip).flip
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hP
      (isOpenImmersion_opensRange_ι_sigmaDesc _ α)

end MaximalContactDatum

end MarkedIdeal

end MMP

end
