module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Descent.IdealSheafFpqcDescent

/-!
# Descent of ideal sheaves along fppf coverings

Let `p : X' → X` be flat, surjective and locally of finite presentation (for instance a surjective
étale morphism), and let `pr₁, pr₂ : X' ×_X X' → X'` be the two projections. An ideal sheaf
`I ⊆ 𝒪_{X'}` whose two pull-backs to `X' ×_X X'` agree, `pr₁* I = pr₂* I`, is the pull-back of an
ideal sheaf `L ⊆ 𝒪_X`: `p* L = I`. This is faithfully flat descent of quasi-coherent ideals; the
equality `pr₁* I = pr₂* I` of subsheaves of `𝒪_{X' ×_X X'}` is a descent datum, its cocycle
condition holding automatically.

## Main results

* `exists_comap_eq_of_comap_fst_eq_comap_snd`: an ideal sheaf on `X'` with equal pull-backs to
  `X' ×_X X'` descends along a flat surjective morphism `X' → X` locally of finite presentation.

## Implementation notes

* Ideal sheaves are `AlgebraicGeometry.Scheme.IdealSheafData`, and the pull-back `p* I` is
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`, the ideal of the scheme-theoretic preimage of
  the closed subscheme cut out by `I`. Along a flat morphism this is the module pull-back `p* I`
  itself, since `p* I → 𝒪_{X'}` is then injective.
* Włodarczyk states the result for a surjective étale morphism of schemes of finite type over `ℂ`
  and a coherent ideal. The argument is fppf descent, so the result is stated for an arbitrary
  flat surjective morphism locally of finite presentation between arbitrary schemes (a surjective
  étale morphism is one) and an arbitrary quasi-coherent ideal sheaf. Over a noetherian base every
  quasi-coherent ideal sheaf is coherent, so coherence of `L` is automatic in that setting.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MMP

/-- **Descent of ideal sheaves.** Let `p : X' → X` be flat, surjective and locally of finite
presentation (e.g. surjective étale). An ideal sheaf `I` on `X'` with `pr₁* I = pr₂* I` on
`X' ×_X X'` is the pull-back `p* L` of an ideal sheaf `L` on `X`. -/
@[mmp "lem_tzn1_al_ideal_descent"]
public theorem exists_comap_eq_of_comap_fst_eq_comap_snd {X X' : Scheme.{u}} (p : X' ⟶ X)
    [Flat p] [Surjective p] [LocallyOfFinitePresentation p] (I : X'.IdealSheafData)
    (hI : I.comap (pullback.fst p p) = I.comap (pullback.snd p p)) :
    ∃ L : X.IdealSheafData, L.comap p = I := by
  have key : ∀ {P : Scheme.{u}} {p₁ p₂ : P ⟶ X'}, IsPullback p₁ p₂ p p →
      I.comap p₁ = I.comap p₂ → ∃ L : X.IdealSheafData, L.comap p = I := by
    intro P p₁ p₂ hP h
    have hcov : Presieve.ofArrows (fun _ : PUnit.{u + 1} => X') (fun _ => p) ∈
        Scheme.fpqcPrecoverage X := by
      rw [Presieve.ofArrows_pUnit]
      exact Scheme.fppfPrecoverage_le_fpqcPrecoverage _ p.singleton_mem_fppfPrecoverage
    obtain ⟨K, hK⟩ := Scheme.IdealSheafData.exists_comap_eq_of_fpqc _ hcov (fun _ => I)
      (fun _ _ => by
        rw [← hP.isoPullback_inv_fst, ← hP.isoPullback_inv_snd,
          Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h])
    exact ⟨K, hK ⟨⟩⟩
  exact key (IsPullback.of_hasPullback p p) hI

end MMP

end
