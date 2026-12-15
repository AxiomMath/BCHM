module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tsr_ak_smooth_pullback_uniformizer`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_ak_smooth_pullback_uniformizer` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_ak_smooth_pullback_uniformizer

universe u

open CategoryTheory AlgebraicGeometry





/-- The localization of a ring at a minimal prime, when it is a domain, has zero maximal ideal. -/
theorem maximalIdeal_localization_eq_bot {F : Type*} [CommRing F] (Q : Ideal F)
    [Q.IsPrime] [IsDomain (Localization.AtPrime Q)]
    (hmin : ∀ Q' : Ideal F, Q'.IsPrime → Q' ≤ Q → Q' = Q) :
    IsLocalRing.maximalIdeal (Localization.AtPrime Q) = ⊥ := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)]
  rw [Ideal.map_eq_bot_iff_le_ker]
  set Q₀ : Ideal F := RingHom.ker (algebraMap F (Localization.AtPrime Q)) with hQ₀
  have hprime : Q₀.IsPrime := RingHom.ker_isPrime _
  have hle : Q₀ ≤ Q := by
    intro x hx
    rw [hQ₀, RingHom.mem_ker, IsLocalization.map_eq_zero_iff Q.primeCompl] at hx
    obtain ⟨⟨s, hs⟩, hsx⟩ := hx
    have : s * x ∈ Q := by rw [show s * x = 0 from hsx]; exact Q.zero_mem
    exact (‹Q.IsPrime›.mem_or_mem this).resolve_left hs
  rw [← hmin Q₀ hprime hle]




theorem fromSpec_comap_eq {X Y : Scheme.{u}} (h : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ U)
    (P : PrimeSpectrum Γ(X, V)) :
    h.base (hV.fromSpec P) = hU.fromSpec (PrimeSpectrum.comap (h.appLE U V e).hom P) := by
  have key := IsAffineOpen.SpecMap_appLE_fromSpec h hU hV e
  have := congrArg (fun f => f.base P) key
  exact this.symm

/-- On affine charts, the prime `q` of `ζ` lies over the prime `p` of `h(ζ)` and is minimal among
the primes over `p`, provided `ζ` has no proper generalization in its fibre. -/
theorem comap_eq_and_minimal {X Y : Scheme.{u}} (h : X ⟶ Y) {ζ : X}
    (Hpt : ∀ ζ' : X, ζ' ⤳ ζ → h.base ζ' = h.base ζ → ζ' = ζ)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ U)
    (p : PrimeSpectrum Γ(Y, U)) (q : PrimeSpectrum Γ(X, V)) (hq : hV.fromSpec q = ζ)
    (hp : hU.fromSpec p = h.base ζ) :
    PrimeSpectrum.comap (h.appLE U V e).hom q = p ∧
      ∀ P : PrimeSpectrum Γ(X, V), P ≤ q → PrimeSpectrum.comap (h.appLE U V e).hom P = p →
        P = q := by
  have hinj : Function.Injective hU.fromSpec := hU.isOpenImmersion_fromSpec.base_open.injective
  have hinjV : Function.Injective hV.fromSpec := hV.isOpenImmersion_fromSpec.base_open.injective
  refine ⟨?_, fun P hPq hPp => ?_⟩
  · apply hinj
    rw [hp, ← hq, fromSpec_comap_eq h hU hV e]
  · apply hinjV
    rw [hq]
    apply Hpt
    · rw [← hq]
      exact ((PrimeSpectrum.le_iff_specializes _ _).1 hPq).map hV.fromSpec.continuous
    · rw [fromSpec_comap_eq h hU hV e, hPp, hp]


end Helpers_lem_tsr_ak_smooth_pullback_uniformizer
