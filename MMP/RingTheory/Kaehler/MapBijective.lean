module

public import Mathlib.RingTheory.Etale.Kaehler

/-!
# Kähler differentials along a bijective algebra map

Let `k → R → S` be a tower of commutative rings. If `R → S` is bijective, then the induced map of
Kähler differentials `Ω_{R/k} → Ω_{S/k}` is bijective. Indeed `S` is then the localization of `R`
at the trivial submonoid `⊥`, Kähler differentials commute with localization, and localizing a
module at `⊥` changes nothing.

## Main results

* `KaehlerDifferential.map_bijective_of_bijective`: `Ω_{R/k} → Ω_{S/k}` is bijective when
  `algebraMap R S` is.
-/

public section

namespace KaehlerDifferential

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]

/-- Along a bijective algebra map `R → S`, the map `Ω_{R/k} → Ω_{S/k}` is bijective. -/
theorem map_bijective_of_bijective (h : Function.Bijective (algebraMap R S)) :
    Function.Bijective (map k k R S) := by
  have : IsLocalization (⊥ : Submonoid R) S :=
    (IsLocalization.isLocalization_iff_of_algEquiv ⊥ (AlgEquiv.ofBijective (Algebra.ofId R S) h)).1
      (IsLocalization.self fun _ hx => by rw [Submonoid.mem_bot.1 hx]; exact isUnit_one)
  refine ⟨fun m m' hm => ?_, map_surjective_of_surjective k k R S h.2⟩
  obtain ⟨⟨c, hc⟩, hcm⟩ := (IsLocalizedModule.eq_iff_exists ⊥ (map k k R S)).1 hm
  obtain rfl := Submonoid.mem_bot.1 hc
  simpa using hcm

end KaehlerDifferential
