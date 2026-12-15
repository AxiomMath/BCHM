module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealCompare
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealBaseChange
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreEtaleDescent

/-!
# A cobordant blow-up depends only on the ideals of sections of its centre

Let `X` be a scheme, `K ⊆ 𝒪_X` an ideal sheaf, `d ≥ 1`, and let `K̄ = J_d(K, d)` be the ideal of
sections of weight `d` of `K^{1/d}` (`weightedSectionIdeal`). Then `K^{1/d}` and `K̄^{1/d}` have
the same ideals of sections: `J_e(K̄, d) = J_e(K, d)` for every `e ∈ ℤ`. Everything built from the
ideals of sections therefore agrees for `K` and `K̄`: `(K̄, d)` is a centre on a log smooth
`B`-scheme iff `(K, d)` is (`IsToroidalCentre`), the Rees algebras `A(K̄^{1/d}) = A(K^{1/d})`
(`weightedReesAlgebra`) and the ideals of the vertices (`weightedReesVertexIdeal`) coincide, and a
morphism `σ : X' ⟶ X` with a section `s` and an action of `𝔾ₘ` is the cobordant blow-up along
`K̄^{1/d}` iff it is the cobordant blow-up along `K^{1/d}` (`IsCobordantBlowup`).

## Main results

* `weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff`: the ideals of sections,
  the centre condition, the Rees algebra, the vertex and the cobordant blow-up of `J_d(K, d)^{1/d}`
  are those of `K^{1/d}`.

## Implementation notes

* Włodarczyk assumes `K` coherent and `X` a log smooth `B`-scheme. Neither hypothesis is used:
  the equalities of ideals of sections hold on any scheme, and the centre condition involves `K`
  only through `V(K)` and the ideals `J_e(K 𝒪_U, d)` on the charts `U`, which agree for `K` and
  `K̄`. So `X` is an arbitrary scheme, `K` an arbitrary `AlgebraicGeometry.Scheme.IdealSheafData`,
  and `(sB, DB, f, DX)` arbitrary data of the kind `IsToroidalCentre` takes.
* The Rees algebra and the vertex are given by their sections over the affine opens of `X`, and
  their equality is stated over every affine open.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private theorem isCobordantBlowup_congr_aux {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) {K₁ K₂ : W.IdealSheafData} {d : ℕ} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hR : ∀ U : W.affineOpens, weightedReesAlgebra K₁ d U = weightedReesAlgebra K₂ d U)
    (hV : ∀ U : W.affineOpens, weightedReesVertexIdeal K₁ d U = weightedReesVertexIdeal K₂ d U) :
    IsCobordantBlowup p K₁ d σ s → IsCobordantBlowup p K₂ d σ s := by
  intro h
  refine ⟨h.smul_comp, fun U => ?_⟩
  have := h.exists_chart U
  rw [hR U, hV U] at this
  exact this

/-- For `d ≥ 1`, `K̄ = J_d(K, d)` has the same ideals of sections `J_e(K̄, d) = J_e(K, d)` as `K`;
hence `(K̄, d)` is a centre iff `(K, d)` is, `A(K̄^{1/d}) = A(K^{1/d})`, the two vertices coincide,
and the cobordant blow-ups along `K̄^{1/d}` and along `K^{1/d}` are the same. -/
@[mmp "lem_tzn1_al_equivariant_concatenation_sections_only"]
public theorem weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff
    {k : Type u} [Field k] {B X : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B)
    (f : X ⟶ B) (DX : X.IdealSheafData) (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d) :
    (∀ e : ℤ, weightedSectionIdeal (weightedSectionIdeal K d d) d e =
      weightedSectionIdeal K d e) ∧
    (IsToroidalCentre sB DB f DX (weightedSectionIdeal K d d) d ↔
      IsToroidalCentre sB DB f DX K d) ∧
    (∀ U : X.affineOpens,
      weightedReesAlgebra (weightedSectionIdeal K d d) d U = weightedReesAlgebra K d U) ∧
    (∀ U : X.affineOpens,
      weightedReesVertexIdeal (weightedSectionIdeal K d d) d U = weightedReesVertexIdeal K d U) ∧
    ∀ {X' : Scheme.{u}} (p : X ⟶ Spec (.of k)) (σ : X' ⟶ X) (s : Γ(X', ⊤))
      [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))],
      IsCobordantBlowup p (weightedSectionIdeal K d d) d σ s ↔ IsCobordantBlowup p K d σ s := by
  have h1 : ∀ e : ℤ, weightedSectionIdeal (weightedSectionIdeal K d d) d e =
      weightedSectionIdeal K d e :=
    fun e => PushforwardDescentAux.weightedSectionIdeal_weightedSectionIdeal K hd e
  have hR : ∀ U : X.affineOpens,
      weightedReesAlgebra (weightedSectionIdeal K d d) d U = weightedReesAlgebra K d U := by
    intro U
    refine Submodule.ext fun g => ?_
    change (∀ e : ℤ, _ ∈ _) ↔ (∀ e : ℤ, _ ∈ _)
    simp only [h1]
  have hV : ∀ U : X.affineOpens,
      weightedReesVertexIdeal (weightedSectionIdeal K d d) d U = weightedReesVertexIdeal K d U := by
    intro U
    unfold weightedReesVertexIdeal
    rw [hR U]
  have hKK : K ≤ weightedSectionIdeal K d d :=
    CenterBaseChangeAux.le_weightedSectionIdeal K le_rfl
  refine ⟨h1, ⟨fun h => ?_, fun h => ?_⟩, hR, hV, fun p σ s _ => ⟨?_, ?_⟩⟩
  · refine ⟨hd, fun w hw => ?_⟩
    have hw' : w ∈ (weightedSectionIdeal K d d).support :=
      CenterBaseChangeAux.support_subset_of_weightedSectionIdeal_one_eq hd
        (h1 1).symm hw
    obtain ⟨c, n, hn, r, q, hq, hJ⟩ := h.exists_adapted w hw'
    refine ⟨c, n, hn, r, q, hq, fun e => ?_⟩
    exact (PushforwardDescentAux.weightedSectionIdeal_comap_weightedSectionIdeal c.φ K hd e).symm.trans
      (hJ e)
  · refine ⟨hd, fun w hw => ?_⟩
    have hw' : w ∈ K.support := Scheme.IdealSheafData.support_antitone hKK hw
    obtain ⟨c, n, hn, r, q, hq, hJ⟩ := h.exists_adapted w hw'
    refine ⟨c, n, hn, r, q, hq, fun e => ?_⟩
    exact (PushforwardDescentAux.weightedSectionIdeal_comap_weightedSectionIdeal c.φ K hd e).trans
      (hJ e)
  · exact isCobordantBlowup_congr_aux p σ s hR hV
  · exact isCobordantBlowup_congr_aux p σ s (fun U => (hR U).symm) (fun U => (hV U).symm)

end MMP

end
