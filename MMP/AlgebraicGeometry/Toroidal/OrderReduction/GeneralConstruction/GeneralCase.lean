module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.EmptySupport
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunsEndInOrderReduction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.EtaleCover

/-!
# The general case of order reduction

Let `n ≥ 0` and let `𝓜'` be an order reduction functor on the class `𝒞_n^max` of triples of
maximal order (`IsLogOrderReductionFunctor k n true`). Then the general construction `𝓖(𝓜')`
(`generalConstruction`) — initial cleaning of the monomial part, repeated reduction of the maximal
logarithmic order of the clean part by the equivariant values of `𝓜'`, and final cleaning — is an
order reduction functor in relative logarithmic dimension `≤ n`, that is, on the class `𝒞_n`
(`IsLogOrderReductionFunctor k n false`).

## Main results

* `IsLogOrderReductionFunctor.generalConstruction`: if `𝓜'` is an order reduction functor on
  `𝒞_n^max` and `n ≥ 0`, then `𝓖(𝓜')` is an order reduction functor on `𝒞_n`.

## Implementation notes

* The base field `k` is an arbitrary algebraically closed field of characteristic zero, rather
  than `k = ℂ` as in the references.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case B
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A value `some v` of a chosen witness, or `none` if there is none, satisfies the predicate. -/
private theorem gcase_spec_of_dite_choose_eq_some {α : Type*} {P : α → Prop} {v : α}
    (h : (@dite _ (∃ a, P a) (Classical.propDecidable _) (fun h ↦ some (Classical.choose h))
      fun _ ↦ none) = some v) : P v := by
  by_cases hP : ∃ a, P a
  · rw [dif_pos hP] at h
    exact Option.some.inj h ▸ Classical.choose_spec hP
  · rw [dif_neg hP] at h
    exact absurd h (by simp)

/-- **The general case.** If `n ≥ 0` and `M'` is an order reduction functor on the class
`𝒞_n^max` of triples of maximal order, then the general construction `𝓖(M')` is an order
reduction functor in relative logarithmic dimension `≤ n` (on `𝒞_n`). -/
@[mmp "prop_tzn1_al_general_case"]
public theorem IsLogOrderReductionFunctor.generalConstruction {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') :
    IsLogOrderReductionFunctor k n false (MMP.generalConstruction k n M') := by
  unfold IsLogOrderReductionFunctor
  intro C
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B W sB DB f DW 𝔞 h𝔞 hsupp
    exact (generalConstruction_eq_nil_of_logSupport_eq_empty n M' h𝔞.1 h𝔞.2.1 h𝔞.2.2.1
      h𝔞.2.2.2.1 hsupp).2.2.2
  · intro B W sB DB f DW 𝔞 h𝔞 m X fX DX act s S l hl hσ
    obtain ⟨_, hclean, N, σs, h1, h2, h3, h4, h5, h6, h7⟩ :=
      gcase_spec_of_dite_choose_eq_some hσ
    exact IsLogOrderReductionFunctor.isOrderReduction_of_generalConstructionRun hM' h𝔞.2.1
      h𝔞.2.2.2.1 hclean N σs ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
  · intro B W sB DB f DW 𝔞 h𝔞 B' Y sB' DB' fY DY g hg hY m X fX DX act s S l hl hσ
    obtain ⟨mT, Z, fZ, DZ, actZ, t, T, lT, h, hRP, m', Z', fZ', DZ', actZ', t', S', l', hl',
        heq, ψ, -, hrec⟩ :=
      IsTestMorphism.exists_generalConstruction_eq_some_equalThrough_isReducedPullback hn hM'
        h𝔞.1 h𝔞.2.1 h𝔞.2.2.1 h𝔞.2.2.2.1 hg hY.1 hY.2.1 hY.2.2.1 hσ
    exact ⟨mT, Z, fZ, DZ, actZ, t, T, lT, h, hRP, m', Z', fZ', DZ', actZ', t', S', l', hl', ψ,
      heq, hrec⟩
  · intro B W sB DB f DW 𝔞 h𝔞 r Y g hg hsurj hCY hYne
    exact IsLogOrderReductionFunctor.generalConstruction_ne_none_of_etale hn hM' sB DB f DW 𝔞
      ⟨h𝔞.1, h𝔞.2.1, h𝔞.2.2.1, h𝔞.2.2.2.1⟩ r Y g hg hsurj
      (fun j ↦ ⟨(hCY j).2.1, (hCY j).2.2.1⟩) hYne

end MMP

end
