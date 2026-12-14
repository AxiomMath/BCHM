module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# A divisor whose sheaf is pulled back is a pulled-back divisor up to a principal one

Let `f : X ⟶ Z` be a dominant morphism from a normal integral Noetherian scheme `X` to a normal
Noetherian scheme `Z`, let `N` be a divisor on `X` and `𝓛` an invertible `𝒪_Z`-module with
`𝒪_X(N) ≅ f^*𝓛`. Then `𝓛 ≅ 𝒪_Z(M)` for a Cartier divisor `M` on `Z`, and `N` differs from the
pull-back `f^*M` by a principal divisor: `N = f^*M + div(ψ)` for a unit `ψ` of `K(X)`.

## Main results

* `Mori.Divisor.exists_eq_pullback_add_principalDivisor_of_divisorialSheaf_iso`:
  `N = f^*M + div(ψ)` with `M` Cartier and `𝒪_Z(M) ≅ 𝓛`.

## Implementation notes

A variety is read as a quasi-compact, locally Noetherian scheme; the base field plays no role.
The target `Z` is not assumed integral: it is irreducible because it receives a dominant morphism
from the irreducible scheme `X`, and reduced because it is normal. The divisor `N` is not assumed
Cartier: this follows from `𝒪_X(N)` being invertible, and is not needed for the conclusion.
The pull-back of `M` requires that `f` map the generic point of `X` outside the support of `M`;
this holds because `f` is dominant.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4(5)
* [R. Hartshorne, *Algebraic geometry*][Har77], II.6.13, II.6.15
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

/-- **A divisor with pulled-back sheaf is a pulled-back Cartier divisor up to a principal
divisor.** Let `f : X ⟶ Z` be a dominant morphism from a normal integral Noetherian scheme to a
normal Noetherian scheme, `N` a divisor on `X` and `𝓛` an invertible `𝒪_Z`-module with
`𝒪_X(N) ≅ f^*𝓛`. Then there are a Cartier divisor `M` on `Z` with `𝒪_Z(M) ≅ 𝓛` and a unit `ψ`
of `K(X)` with `N = f^*M + div(ψ)`. -/
@[mmp "lem_bcv_scaling_line_bundle_divisor"]
public theorem exists_eq_pullback_add_principalDivisor_of_divisorialSheaf_iso
    {X Z : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (f : X ⟶ Z) [IsDominant f] (N : Divisor X) (L : Z.Modules)
    [Stacks.Ample.IsInvertibleModule Z L]
    (e : N.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj L) :
    ∃ (M : Divisor Z) (hM : M.IsCartier), Nonempty (M.divisorialSheaf ≅ L) ∧
      ∃ ψ : (RationalFunctions X)ˣ,
        N = M.pullback hM (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f M) +
          principalDivisor ψ := by
  haveI : IrreducibleSpace Z :=
    have h : IsIrreducible (Set.univ : Set Z) := by
      have h := (IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn
      have h2 := h.closure
      rwa [Set.image_univ, (IsDominant.denseRange (f := f)).closure_range] at h2
    { isPreirreducible_univ := h.isPreirreducible
      toNonempty := ⟨h.nonempty.some⟩ }
  haveI : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  obtain ⟨M, hMc, ⟨eM⟩⟩ := exists_isCartier_divisorialSheaf_iso L
  have hgen := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f M
  obtain ⟨ePb⟩ := nonempty_divisorialSheaf_pullback_iso hMc f hgen
  have e1 : N.divisorialSheaf ≅ (M.pullback hMc hgen).divisorialSheaf :=
    e ≪≫ (Scheme.Modules.pullback f).mapIso eM.symm ≪≫ ePb.symm
  obtain ⟨ψ, hψ⟩ := MMP.Flips.linearlyEquivalent_of_divisorialSheaf_iso e1
  exact ⟨M, hMc, ⟨eM⟩, ψ, by rw [← hψ]; abel⟩

end MMP.Mori.Divisor
