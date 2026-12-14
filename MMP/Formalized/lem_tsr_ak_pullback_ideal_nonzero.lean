module
public import Mathlib
public import MMP.Attr

/-!
# The pull-back of a nonzero ideal sheaf along a dominant morphism is nonzero

Let `g : Y ⟶ Z` be a dominant morphism of schemes with `Z` reduced, and let `I ≠ 0` be a
quasi-coherent ideal sheaf on `Z`. Then the inverse image ideal sheaf `g⁻¹I · 𝒪_Y` is nonzero.

## Main results

* `Scheme.IdealSheafData.comap_ne_bot`: for a dominant `g : Y ⟶ Z` with `Z` reduced and `I ≠ ⊥`
  an ideal sheaf on `Z`, the pull-back `I.comap g` is not `⊥`.

## Implementation notes

* Abramovich and Karu state the result for a dominant morphism of varieties and a coherent
  ideal. The statement only needs that `Z` is reduced and that `g` is dominant; nothing is
  required of `Y`. Reducedness of `Z` cannot be dropped: the closed point
  `Spec k ⟶ Spec k[ε]/(ε²)` is dominant, yet it pulls the nonzero ideal `(ε)` back to `0`.
* Ideal sheaves are `AlgebraicGeometry.Scheme.IdealSheafData`; the inverse image ideal sheaf
  `g⁻¹I · 𝒪_Y` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`, the ideal sheaf of the
  scheme-theoretic preimage `Y ×_Z V(I)`, and the zero ideal sheaf is `⊥`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Scheme.IdealSheafData

/-- **The pull-back of a nonzero ideal sheaf along a dominant morphism is nonzero.** If
`g : Y ⟶ Z` is dominant, `Z` is reduced and `I ≠ ⊥` is an ideal sheaf on `Z`, then the inverse
image ideal sheaf `g⁻¹I · 𝒪_Y = I.comap g` is not the zero ideal sheaf. -/
@[mmp "lem_tsr_ak_pullback_ideal_nonzero"]
public theorem comap_ne_bot {Y Z : Scheme.{u}} [IsReduced Z] (g : Y ⟶ Z) [IsDominant g]
    (I : Z.IdealSheafData) (hI : I ≠ ⊥) : I.comap g ≠ ⊥ := by
  intro h
  apply hI
  have h1 : (I.comap g).support = ⊤ := by
    rw [h]; exact Scheme.IdealSheafData.support_bot
  rw [Scheme.IdealSheafData.support_comap] at h1
  rw [← Scheme.IdealSheafData.support_eq_top_iff]
  by_contra hne
  obtain ⟨x, hx⟩ : ((I.support : Set Z)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro e
    apply hne
    exact_mod_cast (SetLike.coe_injective (by simpa using e) : I.support = ⊤)
  obtain ⟨_, hz, y, rfl⟩ := (IsDominant.denseRange (f := g)).inter_open_nonempty
    ((I.support : Set Z)ᶜ) I.support.isClosed.isOpen_compl ⟨x, hx⟩
  have : y ∈ (I.support.preimage g.continuous : Set Y) := by
    rw [h1]; trivial
  exact hz this

end MMP.Scheme.IdealSheafData
