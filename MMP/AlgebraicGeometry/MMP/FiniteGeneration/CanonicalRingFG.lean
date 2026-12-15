module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.SectionRing
public import MMP.AlgebraicGeometry.Divisor.Canonical.Basic
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Singularities.Snc.KltOfCoeffLtOne
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.KltLogCanonicalRingFG

/-!
# Finite generation of the canonical ring

For a `ℚ`-divisor `D` on a normal variety `X`, write `R(X, D) = ⨁_{m ≥ 0} H⁰(X, 𝒪_X(⌊mD⌋))`
for the section ring of `D`. Let `X` be a smooth projective variety over `ℂ` and `K_X` a canonical
divisor of `X`. Then the canonical ring `R(X, K_X)` of `X` is a finitely generated `ℂ`-algebra.

If `(X, Δ)` is a projective Kawamata log terminal (klt) pair over `ℂ` with `K_X + Δ` `ℚ`-Cartier,
then `R(X, K_X + Δ)` is a finitely generated `ℂ`-algebra
(`Flips.IsKawamataLogTerminal.finiteType_sectionRing`). If `X` is smooth, then the pair `(X, 0)`
is klt and `K_X` is Cartier, so the case `Δ = 0` gives finite generation of `R(X, K_X)`.

## Main results

* `Mori.Divisor.IsCanonicalDivisor.finiteType_sectionRing`: the canonical ring of a smooth
  projective complex variety is of finite type over `ℂ`.

## Implementation notes

For `sX : X ⟶ Spec ℂ`, `R(X, K_X) = Mori.DivisorWithCoeffs.sectionRing K_X` is a
`Γ(X, 𝒪_X)`-algebra, and finite generation over `ℂ` is stated as `RingHom.FiniteType` of
`(algebraMap Γ(X, 𝒪_X) R(X, K_X)).comp (Mori.scalarsToGlobalSections ℂ sX)`. Since `K_X` has
integer coefficients, `⌊mK_X⌋ = mK_X`, so `R(X, K_X)` is `H⁰(X, 𝒪_X(mK_X))` in degree `m`.
Smoothness of `X` is `Mori.IsSmoothScheme sX`; a smooth variety satisfies `IsLocallyNoetherian X`
and `IsNormal X`, which `Mori.DivisorWithCoeffs.sectionRing` requires.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Corollary 1.1.2
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.Divisor.IsCanonicalDivisor

/-- The zero divisor on a smooth scheme is an snc divisor. -/
private theorem canfg_isSNCDivisor_zero {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    (hsm : IsSmoothScheme sX) : MMP.Flips.IsSNCDivisor sX (0 : Divisor X) := by
  have : Smooth sX := MMP.Mori.IsSmoothScheme.smooth hsm
  refine ⟨fun E => Or.inl rfl, fun E hE => by simp at hE, fun p _ => ?_⟩
  have := isRegularLocalRing_stalk_of_smooth_over_field sX p
  obtain ⟨n, z, hz⟩ := MMP.Mori.exists_isRegularSystemOfParameters (X.presheaf.stalk p)
  exact ⟨n, z, fun E => absurd E.2.1 (by simp), hz,
    fun E => absurd E.2.1 (by simp), fun E => absurd E.2.1 (by simp)⟩

/-- The section ring of an integral divisor agrees with that of the associated `ℚ`-divisor. -/
private theorem canfg_sectionRing_eq {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    (K : Divisor X) :
    DivisorWithCoeffs.sectionRing (Divisor.toQDivisor K + 0) =
      DivisorWithCoeffs.sectionRing K := by
  have h : ∀ m : ℕ, (m • (Divisor.toQDivisor K + 0)).roundDown = (m • K).roundDown := by
    intro m
    ext E
    simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul, add_zero,
      Divisor.coeff_toQDivisor, nsmul_eq_mul]
    have e : ((m : ℚ) * (K.coeff E : ℚ)) = ((m * K.coeff E : ℤ) : ℚ) := by push_cast; ring
    rw [e, Int.floor_intCast]
    simp
  ext p
  change (∀ m : ℕ, _ ∈ _) ↔ (∀ m : ℕ, _ ∈ _)
  simp only [h]

/-- **The canonical ring is finitely generated.** Let `X` be a smooth projective variety over `ℂ`
and `K` a canonical divisor of `X`. Then the canonical ring `R(X, K) = ⨁_{m ≥ 0} H⁰(X, 𝒪_X(mK))`
is a finitely generated `ℂ`-algebra. -/
@[mmp "thm_iit_canonical_ring_fg"]
public theorem finiteType_sectionRing {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    [IsLocallyNoetherian X] [IsNormal X] (hX : IsProjectiveVariety ℂ sX)
    (hsm : IsSmoothScheme sX) {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) :
    ((algebraMap Γ(X, ⊤) (DivisorWithCoeffs.sectionRing K)).comp
      (scalarsToGlobalSections ℂ sX)).FiniteType := by
  have hV : AlgebraicGeometry.IsVariety ℂ sX := hX.toIsVariety
  have : IsIntegral X := hV.toIsIntegral
  have : LocallyOfFiniteType sX := hV.toLocallyOfFiniteType
  have : QuasiCompact sX := hV.toQuasiCompact
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hklt : MMP.Flips.IsKawamataLogTerminal sX n K (QDivisor.toRDivisor (0 : QDivisor X)) := by
    rw [map_zero]
    exact MMP.Flips.isKawamataLogTerminal_of_isSNCDivisor sX hV hsm
      (canfg_isSNCDivisor_zero sX hsm) (fun _ => le_rfl) (fun P h => absurd rfl h)
      (fun _ => zero_lt_one) hK
  have : Smooth sX := MMP.Mori.IsSmoothScheme.smooth hsm
  have : IsSmoothVariety ℂ sX := ⟨⟩
  have hQ : (Divisor.toQDivisor K + 0).IsQCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).2.2.2.2.2 _
  have := MMP.Flips.IsKawamataLogTerminal.finiteType_sectionRing hklt hX hQ
  rwa [canfg_sectionRing_eq K] at this

end MMP.Mori.Divisor.IsCanonicalDivisor
