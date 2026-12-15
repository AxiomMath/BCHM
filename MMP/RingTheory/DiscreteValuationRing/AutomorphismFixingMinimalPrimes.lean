module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.DiscreteValuationRing.LocalizationHeightOne
public import MMP.RingTheory.DiscreteValuationRing.NormalHeightOneLocalizationsInf

/-!
# Automorphisms of a noetherian normal domain fixing minimal primes

Let `R` be a noetherian integrally closed domain, `𝔡 ⊆ R` a nonzero ideal and `ρ` a ring
automorphism of `R` with `ρ(𝔭) = 𝔭` for every minimal prime `𝔭` of `𝔡`. Let `g ∈ R` and write
`gR` for the principal ideal it generates. If `𝔡 ⊆ √(gR)`, then `ρ(g) ∈ gR`.

Suppose `g ≠ 0`. For each height-one prime `𝔮` of `R`, the localization `R_𝔮` is a discrete
valuation ring, and `R` is the intersection of the `R_𝔮` over all height-one primes `𝔮`, so it
suffices to show `ρ(g)/g ∈ R_𝔮` for every height-one prime `𝔮`. If `g ∉ 𝔮`, then `g` is a unit of
`R_𝔮`. If `g ∈ 𝔮`, then `𝔡 ⊆ √(gR) ⊆ 𝔮`, so `𝔮` contains a minimal prime `𝔭` of `𝔡`; since `𝔡 ≠ 0`,
`𝔭` is nonzero, so `𝔭 = 𝔮` and `ρ(𝔮) = 𝔮`. Then `ρ` induces a local automorphism of `R_𝔮`, which
preserves the valuation, and comparing the valuations of `g` and `ρ(g)` gives `ρ(g)/g ∈ R_𝔮`.

## Main results

* `RingEquiv.apply_mem_span_singleton_of_le_radical`: if `ρ` fixes every minimal prime of a nonzero
  ideal `𝔡 ≤ √(gR)`, then `ρ g ∈ Ideal.span {g}`.

## Implementation notes

`RingEquiv.apply_mem_span_singleton_of_le_radical` assumes neither that `R` is local nor that
`g ≠ 0`; for `g = 0` its conclusion `ρ 0 ∈ Ideal.span {0}` holds trivially. Its hypothesis `𝔡 ≠ ⊥`
cannot be dropped: the only minimal prime of `⊥` is `⊥`, which every automorphism fixes, and
`ρ g ∈ Ideal.span {g}` fails for general `ρ` and `g`. A normal domain is a domain with
`IsIntegrallyClosed`, and `ρ(𝔭)` is the image ideal `Ideal.map ρ 𝔭`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

namespace MMP.RingEquiv

/-- A local endomorphism of a discrete valuation ring maps every element into the principal
ideal it generates. -/
private theorem apply_mem_span_singleton_of_isDVR {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (σ : S →+* S)
    (hσ : ∀ x ∈ IsLocalRing.maximalIdeal S, σ x ∈ IsLocalRing.maximalIdeal S) (g : S) :
    σ g ∈ Ideal.span {g} := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hg hπ
  have hmax : IsLocalRing.maximalIdeal S = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hπm : π ∈ IsLocalRing.maximalIdeal S := by
    rw [hmax]; exact Ideal.mem_span_singleton_self _
  have h1 : σ π ∈ Ideal.span {π} := hmax ▸ hσ π hπm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  rw [Ideal.mem_span_singleton']
  refine ⟨σ u * c ^ n * ↑u⁻¹, ?_⟩
  rw [map_mul, map_pow, ← hc]
  have : ((u⁻¹ : Sˣ) : S) * u = 1 := by simp
  calc σ u * c ^ n * ↑u⁻¹ * (↑u * π ^ n)
      = σ u * c ^ n * (↑u⁻¹ * ↑u) * π ^ n := by ring
    _ = σ u * (c * π) ^ n := by rw [this]; ring

/-- If a ring automorphism `ρ` maps the ideal `𝔮` onto itself, then `ρ x ∈ 𝔮 ↔ x ∈ 𝔮`. -/
private theorem mem_iff_of_map_eq {R : Type*} [CommRing R] (ρ : R ≃+* R) {𝔮 : Ideal R}
    (h : 𝔮.map ρ = 𝔮) (x : R) : ρ x ∈ 𝔮 ↔ x ∈ 𝔮 := by
  have h' : 𝔮.comap ρ.symm = 𝔮 := by
    rw [← Ideal.map_comap_of_equiv ρ]; exact h
  conv_lhs => rw [← h']
  simp

/-- For a height-one prime `𝔮` fixed by `ρ` and an element `g`, `s * ρ g = a * g` for some
`s ∉ 𝔮`. -/
private theorem exists_mul_apply_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (ρ : R ≃+* R) (𝔮 : Ideal R) [𝔮.IsPrime]
    (h𝔮 : 𝔮.height = 1) (hfix : 𝔮.map ρ = 𝔮) (g : R) :
    ∃ a s : R, s ∉ 𝔮 ∧ s * ρ g = a * g := by
  have hmem := mem_iff_of_map_eq ρ hfix
  have hle : 𝔮.primeCompl ≤ Submonoid.comap (ρ : R →+* R) 𝔮.primeCompl := by
    intro s hs
    simp only [Submonoid.mem_comap, Ideal.mem_primeCompl_iff] at hs ⊢
    exact fun h => hs ((hmem s).1 h)
  letI : IsDomain (Localization.AtPrime 𝔮) := inferInstance
  haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔮) :=
    MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_isNoetherianRing_of_height_eq_one
      𝔮 h𝔮 (Localization.AtPrime 𝔮)
  set ρ' : Localization.AtPrime 𝔮 →+* Localization.AtPrime 𝔮 :=
    IsLocalization.map (Localization.AtPrime 𝔮) (ρ : R →+* R) hle with hρ'
  have hρ'a : ∀ x : R, ρ' (algebraMap R _ x) = algebraMap R _ (ρ x) := fun x => by
    simp [hρ']
  have hloc : ∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮),
      ρ' x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮) := by
    intro x hx
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮.primeCompl x
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime 𝔮) 𝔮] at hx
    rw [hρ', IsLocalization.map_mk',
      IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime 𝔮) 𝔮]
    exact (hmem a).2 hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
    (apply_mem_span_singleton_of_isDVR ρ' hloc (algebraMap R _ g))
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮.primeCompl c
  refine ⟨a, s, s.2, ?_⟩
  have hinj := IsLocalization.injective (Localization.AtPrime 𝔮)
    (M := 𝔮.primeCompl) 𝔮.primeCompl_le_nonZeroDivisors
  apply hinj
  rw [hρ'a] at hc
  have hs := IsLocalization.mk'_spec (Localization.AtPrime 𝔮) a s
  simp only [map_mul]
  rw [← hc, ← hs]
  ring

/-- Let `R` be a noetherian integrally closed domain, `𝔡` a nonzero ideal and `ρ` a ring
automorphism of `R` mapping every minimal prime of `𝔡` onto itself. If `𝔡 ⊆ √(gR)`, then
`ρ g ∈ gR`. -/
@[mmp "lem_tzn1_qt_unit_ratio"]
public theorem apply_mem_span_singleton_of_le_radical {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {𝔡 : Ideal R} (h𝔡 : 𝔡 ≠ ⊥) (ρ : R ≃+* R)
    (hρ : ∀ 𝔭 ∈ 𝔡.minimalPrimes, 𝔭.map ρ = 𝔭) {g : R}
    (hg : 𝔡 ≤ (Ideal.span {g}).radical) :
    ρ g ∈ Ideal.span {g} := by
  by_cases hg0 : g = 0
  · simp [hg0]
  set K := FractionRing R
  have key := MMP.IsIntegrallyClosed.iInf_localization_height_eq_one_eq_bot (R := R) K
  have hK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hg0K : algebraMap R K g ≠ 0 := fun h => hg0 (hK (by simpa using h))
  have hx : algebraMap R K (ρ g) * (algebraMap R K g)⁻¹ ∈
      (⨅ 𝔮 : PrimeSpectrum R, ⨅ _ : 𝔮.asIdeal.height = 1,
      Localization.subalgebra.ofField K _ 𝔮.asIdeal.primeCompl_le_nonZeroDivisors) := by
    rw [Algebra.mem_iInf]
    intro 𝔮
    rw [Algebra.mem_iInf]
    intro h𝔮
    haveI := 𝔮.isPrime
    have hex : ∃ a s : R, s ∉ 𝔮.asIdeal ∧ s * ρ g = a * g := by
      by_cases hgq : g ∈ 𝔮.asIdeal
      · have hd : 𝔡 ≤ 𝔮.asIdeal :=
          (Ideal.IsPrime.radical_le_iff 𝔮.isPrime).2
            ((Ideal.span_singleton_le_iff_mem _).2 hgq) |> hg.trans
        obtain ⟨𝔭, h𝔭, h𝔭𝔮⟩ := Ideal.exists_minimalPrimes_le hd
        have h𝔭p : 𝔭.IsPrime := h𝔭.1.1
        have h𝔭bot : 𝔭 ≠ ⊥ := fun h => h𝔡 (le_bot_iff.1 (h ▸ h𝔭.1.2))
        have heq : 𝔭 = 𝔮.asIdeal := by
          by_contra hne
          have hlt : 𝔭 < 𝔮.asIdeal := lt_of_le_of_ne h𝔭𝔮 hne
          have : 𝔮.asIdeal.height ≤ ((1 : ℕ) : ℕ∞) := by rw [h𝔮]; simp
          rw [Ideal.height_le_iff (n := 1)] at this
          have h0 := this 𝔭 h𝔭p hlt
          have : 𝔭.height = 0 := by
            have : 𝔭.height < ((1 : ℕ) : ℕ∞) := h0
            simpa using this
          exact h𝔭bot (Ideal.height_eq_zero_iff_eq_bot.1 this)
        have := hρ 𝔭 h𝔭
        rw [heq] at this
        exact exists_mul_apply_eq ρ 𝔮.asIdeal h𝔮 this g
      · exact ⟨ρ g, g, hgq, by ring⟩
    obtain ⟨a, s, hs, hsa⟩ := hex
    refine ⟨a, s, hs, ?_⟩
    have hsK : algebraMap R K s ≠ 0 := by
      intro h
      have : s = 0 := hK (by simpa using h)
      exact hs (this ▸ Ideal.zero_mem _)
    have := congrArg (algebraMap R K) hsa
    simp only [map_mul] at this
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hg0K hsK]
    linear_combination this
  rw [key, Algebra.mem_bot] at hx
  obtain ⟨r, hr⟩ := hx
  rw [Ideal.mem_span_singleton']
  refine ⟨r, hK ?_⟩
  simp only [map_mul]
  rw [hr, mul_assoc, inv_mul_cancel₀ hg0K, mul_one]

end MMP.RingEquiv
