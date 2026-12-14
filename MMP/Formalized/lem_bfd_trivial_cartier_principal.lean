module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso

/-!
# Divisors with trivial divisorial sheaf are principal

Let `X` be an integral, Noetherian, normal scheme and `L` a divisor on `X`. If the divisorial
sheaf `𝒪_X(L)` is isomorphic to the structure sheaf `𝒪_X`, then `L = div(ψ)` for some unit `ψ`
of the ring of rational functions `K(X)`.

## Main results

* `Divisor.exists_eq_principalDivisor_of_divisorialSheaf_iso`: a divisor whose divisorial sheaf
  is isomorphic to the structure sheaf is principal.

## Implementation notes

Noetherianity of `X` is expressed as `IsLocallyNoetherian X` together with `CompactSpace X`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

/-- On an integral Noetherian normal scheme, a divisor `L` with `𝒪_X(L) ≅ 𝒪_X` is principal:
`L = div(ψ)` for some unit `ψ` of `K(X)`. -/
@[mmp "lem_bfd_trivial_cartier_principal"]
public theorem exists_eq_principalDivisor_of_divisorialSheaf_iso {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] (L : Divisor X)
    (e : L.divisorialSheaf ≅ structureSheafModule X) :
    ∃ ψ : (RationalFunctions X)ˣ, L = principalDivisor ψ := by
  obtain ⟨ψ, hψ⟩ := MMP.Flips.linearlyEquivalent_of_divisorialSheaf_iso
    (e ≪≫ Divisor.divisorialSheafZeroIso.symm)
  exact ⟨ψ, by simpa using hψ⟩

end MMP.Mori.Divisor
