module
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.VeryAmpleMultiple

/-!
# Very ample divisors are ample

Let `X` be a scheme over a field `k` and `H` a Cartier divisor on `X` whose sheaf `𝒪_X(H)` is
very ample, i.e. `𝒪_X(H) ≅ ι^* 𝒪(1)` for a closed immersion `ι : X ↪ ℙᴺ_k` over `k`. Then `H` is
ample over `Spec k`.

## Main results

* `isRelativelyAmpleCartier_of_isVeryAmple`: a Cartier divisor whose sheaf is very ample over a
  field `k` is ample over `Spec k`.

## Implementation notes

The field `k` is arbitrary and `X` is not assumed projective: the closed immersion `ι` already
makes `X ⟶ Spec k` of finite type. The scheme `X` is assumed locally Noetherian, normal and
quasi-compact, as required for relative ampleness of a Cartier divisor.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Very ample divisors are ample.** If `H` is a Cartier divisor on a scheme `X` over a field
`k` and `𝒪_X(H)` is very ample, then `H` is ample over `Spec k`. -/
@[mmp "lem_bfm_stacks_very_ample"]
public theorem isRelativelyAmpleCartier_of_isVeryAmple {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (sX : X ⟶ Spec (.of k))
    {H : Divisor X} (hH : H.IsCartier)
    (hva : letI : X.Over (Spec (.of k)) := ⟨sX⟩
      MMP.Intersection.IsVeryAmple k H.divisorialSheaf) :
    IsRelativelyAmpleCartier sX H := by
  letI : X.Over (Spec (.of k)) := ⟨sX⟩
  have := hH.isInvertibleModule_divisorialSheaf
  have hT : ∃ d : ℕ, 1 ≤ d ∧ Stacks.AmpleProjectiveImmersion.HasImmersionTwistOver
      (X ↘ Spec (.of k)) (Stacks.Ample.tensorPowModule X H.divisorialSheaf (d : ℤ)) :=
    ⟨1, le_rfl, MMP.Resolution.Bridges.hasImmersionTwistOver_of_isVeryAmple k _ _ hva
      (Stacks.Ample.tensorPowModuleOneIso X _)⟩
  haveI : LocallyOfFiniteType (X ↘ Spec (.of k)) := by
    obtain ⟨_, _, n, ι, hι, hover, _⟩ := hT
    rw [← hover]
    infer_instance
  have h := (Stacks.AmpleRelativeFiniteType.tfae_six (X ↘ Spec (.of k))
    H.divisorialSheaf).out 5 2
  exact ⟨hH, (h.1 hT).2⟩

end MMP.Flips
