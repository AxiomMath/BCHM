module

public import MMP.AlgebraicGeometry.Positivity.SemiampleDescent

/-!
# A local criterion for relative freeness

Let `X` be a normal integral quasi-compact locally Noetherian scheme, `π : X ⟶ U` a morphism and
`M` a Cartier divisor on `X`. Then `M` is `π`-free, i.e. the counit `π^* π_* 𝒪_X(M) → 𝒪_X(M)` is
surjective, if and only if every point `x ∈ X` has an open neighbourhood `V ∋ π x` and a unit
`ψ` of `K(X)` such that `M + div ψ` has coefficient `≥ 0` along every prime divisor meeting
`π⁻¹ V` and coefficient `0` along every prime divisor through `x`.

## Main results

* `Fourfold.isRelativelyFreeDivisor_iff_forall_exists`: a Cartier divisor `M` is `π`-free if
  and only if every `x ∈ X` admits an open `V ∋ π x` and a unit `ψ` of `K(X)` such that
  `M + div ψ` is effective along every prime divisor meeting `π⁻¹ V` and has coefficient `0`
  along every prime divisor through `x`.

## Implementation notes

The morphism `π` is arbitrary: it need not be proper, and `X` and `U` need not be varieties. A
Cartier divisor `M` is a Weil divisor which is locally principal (`Mori.Divisor.IsCartier`), and
`π`-freeness is surjectivity of the counit on its divisorial sheaf `𝒪_X(M)`
(`Fourfold.IsRelativelyFreeDivisor`).
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Fourfold

open MMP.Mori

/-- **Local criterion for relative freeness.** A Cartier divisor `M` on a normal integral
quasi-compact locally Noetherian scheme `X` is free relative to `π : X ⟶ U` if and only if every
`x ∈ X` has an open `V ∋ π x` and a unit `ψ` of `K(X)` with `M + div ψ` of coefficient `≥ 0`
along every prime divisor meeting `π⁻¹ V` and of coefficient `0` along every prime divisor
through `x`. -/
@[mmp "lem_voc_relatively_free_local"]
public theorem isRelativelyFreeDivisor_iff_forall_exists {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (π : X ⟶ U) {M : Divisor X}
    (hM : M.IsCartier) :
    IsRelativelyFreeDivisor π M ↔
      ∀ x : X, ∃ (V : U.Opens) (_ : π x ∈ V) (ψ : (RationalFunctions X)ˣ),
        (∀ P : MMP.Mori.PrimeDivisor X, (P.support ∩ π ⁻¹ᵁ V).Nonempty →
          0 ≤ M.coeff P + P.ord ψ) ∧
        ∀ P : MMP.Mori.PrimeDivisor X, x ∈ P.support → M.coeff P + P.ord ψ = 0 :=
  ⟨fun h x => exists_coeff_add_ord_eq_zero_of_isRelativelyFree π hM h x,
    isRelativelyFreeDivisor_of_forall_exists π⟩

end MMP.Fourfold
