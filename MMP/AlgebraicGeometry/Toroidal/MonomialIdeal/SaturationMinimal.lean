module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.DerivationStableCriterion

/-!
# The monomial saturation is the least monomial ideal containing an ideal

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) over a base `(B, D_B)` lying over
an algebraically closed field `k` of characteristic zero, and let `ℐ ⊆ 𝒪_W` be an ideal sheaf. If
`𝒩 ⊇ ℐ` is a monomial ideal (`IsMonomialIdeal`), then the monomial saturation `ℳ(ℐ)`
(`monomialSaturation`) is contained in `𝒩`.

A monomial ideal is stable under every local section `δ` of the sheaf `𝒟_W` of absolute
logarithmic derivations, so by induction on the length of a composite `P = δ₁ ∘ ⋯ ∘ δⱼ`, every
generator `P(g)` of `ℳ(ℐ)`, with `g` a local section of `ℐ ⊆ 𝒩`, lies in `𝒩`.

## Main results

* `IsLogSmoothOver.monomialSaturation_le`: if `ℐ ≤ 𝒩` and `𝒩` is monomial, then `ℳ(ℐ) ≤ 𝒩`.

## Implementation notes

* The ideal `ℐ` is an ideal sheaf `ℐ : W.IdealSheafData`, hence quasi-coherent; no coherence
  hypothesis on `ℐ` is needed for the inclusion.
* The ground field is an algebraically closed field `k` of characteristic zero rather than `ℂ`,
  the setting in which monomial ideals are characterised by stability under `𝒟_W`
  (`IsLogSmoothOver.isMonomialIdeal_iff`).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Minimality of the monomial saturation.** On a log smooth `B`-scheme `(W, D_W, f)` over an
algebraically closed field of characteristic zero, the monomial saturation `ℳ(ℐ)` of an ideal
sheaf `ℐ` is contained in every monomial ideal `𝒩` containing `ℐ`. -/
@[mmp "lem_tzn1_or_monomial_saturation_minimal"]
public theorem IsLogSmoothOver.monomialSaturation_le {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {I N : W.IdealSheafData}
    (hN : IsMonomialIdeal sB DB f DW N) (hIN : I ≤ N) :
    monomialSaturation sB f DW I ≤ N := by
  have hstab := (hW.isMonomialIdeal_iff N).1 hN
  refine sInf_le ?_
  intro V
  letI := MMP.Mori.sectionAlgebra (f ≫ sB) V.1
  intro l hl
  induction l with
  | nil =>
    intro g hg
    exact Scheme.IdealSheafData.ideal_mono hIN V hg
  | cons δ l ih =>
    intro g hg
    have h1 := ih (fun δ' h => hl δ' (List.mem_cons_of_mem _ h)) g hg
    exact hstab V δ (hl δ List.mem_cons_self) _ h1

end MMP
