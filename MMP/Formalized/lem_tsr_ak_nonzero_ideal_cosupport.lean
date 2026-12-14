module
public import Mathlib
public import MMP.Attr

/-!
# A nonzero ideal sheaf on a reduced scheme has nonempty cosupport

For a reduced scheme `X` and a nonzero ideal sheaf `I` on `X` with support `V(I)`, the open
complement `U = X ∖ V(I)` is nonempty, and `I` restricts to the unit ideal on `U`: `I|_U = 𝒪_U`.

## Main results

* `Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top`: for `I ≠ ⊥` on a reduced scheme,
  `V(I)ᶜ` is nonempty and `I.comap U.ι = ⊤` for `U = V(I)ᶜ`.

## Implementation notes

* In [abramovich_karu_2000], `X` is a variety and `I` a coherent ideal sheaf; here `X` is any
  reduced scheme. Ideal sheaves are `AlgebraicGeometry.Scheme.IdealSheafData`, whose support is
  closed by construction, so coherence is not needed for `V(I)` to be closed.
* The restriction `I|_U` is `I.comap U.ι`, the ideal sheaf pulled back along the open immersion
  `U.ι : U ⟶ X`, and `𝒪_U` is the top ideal sheaf `⊤` of `U`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][abramovich_karu_2000]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Scheme.IdealSheafData

/-- **A nonzero ideal sheaf on a reduced scheme has nonempty cosupport.** If `I ≠ ⊥` is an ideal
sheaf on a reduced scheme `X`, then the complement of its support is nonempty, and the
restriction of `I` to that open complement is the unit ideal sheaf. -/
@[mmp "lem_tsr_ak_nonzero_ideal_cosupport"]
public theorem compl_support_nonempty_and_comap_eq_top {X : Scheme.{u}} [IsReduced X]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    ((I.support : Set X)ᶜ).Nonempty ∧ I.comap (Scheme.Opens.ι I.support.compl) = ⊤ := by
  constructor
  · rw [Set.nonempty_compl]
    intro h
    apply hI
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    exact SetLike.coe_injective (by simpa using h)
  · rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    refine SetLike.coe_injective (Set.eq_empty_of_forall_notMem fun x hx => ?_)
    have : x.1 ∈ (I.support.compl : Set X) := x.2
    exact this hx

end MMP.Scheme.IdealSheafData
