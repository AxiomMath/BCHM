module
public import MMP.AlgebraicGeometry.Toric.Divisor.Defs
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Toric.Divisor.LocalRingDvr
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint

/-!
# Toric divisors are prime divisors

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a rational polyhedral cone with
affine toric variety `X_σ = Spec k[P_σ]`, and let `ρ` be a ray of `σ`. The toric divisor
`D_ρ = V(𝔭_ρ)`, the reduced closed subscheme on the zero locus of the orbit ideal `𝔭_ρ`, is a
prime divisor of `X_σ`: since `𝔭_ρ` is prime, `D_ρ` is integral with generic point `𝔭_ρ`, and the
codimension of `V(𝔭_ρ)` is the height of `𝔭_ρ`, which is `dim k[P_σ]_{𝔭_ρ} = 1` because this
localization is a discrete valuation ring.

## Main results

* `PointedCone.IsRayOf.exists_primeDivisor_idealSheaf_eq_toricDivisor`: for a ray `ρ` of a
  strictly convex rational polyhedral cone `σ`, the ideal sheaf `toricDivisor k 𝕜 p σ ρ` is the
  ideal sheaf of a prime divisor of `X_σ`.

## Implementation notes

A prime divisor `E : Mori.PrimeDivisor X` is recorded by its ideal sheaf `E.idealSheaf`, and `D_ρ`
by the ideal sheaf `toricDivisor k 𝕜 p σ ρ`; so "`D_ρ` is a prime divisor" is the statement that
some prime divisor has ideal sheaf `D_ρ`.

The complex numbers are replaced by an arbitrary domain `k`, and `ℝ` by a linearly ordered field
`𝕜`. The lattice `N` is free of finite rank over `ℤ` and `M` is identified with its dual through
the perfect pairing `p`; the perfect pairing is needed, since for `M = 0` the ring `k[P_σ]` is
`k`, the orbit ideal is `0`, and `D_ρ = X_σ` has codimension zero. Strict convexity of `σ`, part of
the notion of a cone, is needed as well: a line `σ = ℓ` is a one-dimensional face of itself, its
orbit ideal is `0` because `P_σ ⊆ ℓ^⊥`, and again `D_σ = X_σ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2, §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.3
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

universe u

/-- An ideal sheaf with reduced subscheme equals its radical. -/
private theorem idealSheaf_eq_radical {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsReduced I.subscheme] : I = I.radical := by
  refine le_antisymm I.le_radical ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.radical_ideal, ← Scheme.IdealSheafData.ker_subschemeι_app]
  intro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have : IsReduced Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) := inferInstance
  exact IsNilpotent.eq_zero ⟨n, by rwa [← map_pow]⟩

/-- A point of coheight one is the generic point of a prime divisor whose ideal sheaf is the
vanishing ideal of the closure of the point. -/
private theorem exists_primeDivisor_idealSheaf_eq_vanishingIdeal {X : Scheme.{u}} (x : X)
    (hx : Order.coheight x = 1) :
    ∃ E : PrimeDivisor X, E.idealSheaf =
      Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩ := by
  refine ⟨PrimeDivisor.ofCoheightOne x hx, ?_⟩
  set E := PrimeDivisor.ofCoheightOne x hx
  haveI : IsIntegral E.idealSheaf.subscheme := E.integral
  haveI : IsReduced E.idealSheaf.subscheme := inferInstance
  rw [idealSheaf_eq_radical E.idealSheaf, ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1

/-- Let `ρ` be a ray of a strictly convex rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N`, where `N` is a
lattice with dual `M` under the perfect pairing `p`. Then the toric divisor of the affine toric
variety `X_σ = Spec k[P_σ]` over a domain `k` is a prime divisor of `X_σ`: some prime divisor of
`X_σ` has ideal sheaf `toricDivisor k 𝕜 p σ ρ`. -/
@[mmp "lem_tsr_toric_divisor_prime"]
public theorem PointedCone.IsRayOf.exists_primeDivisor_idealSheaf_eq_toricDivisor
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hρ : PointedCone.IsRayOf p ρ σ) (k : Type*) [CommRing k] [IsDomain k] :
    ∃ E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) := by
  obtain ⟨hprime, hdom, hdvr⟩ :=
    PointedCone.IsRayOf.isDiscreteValuationRing_localizationAtPrime_orbitIdeal p hσ hσs hρ k
  set P := orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
  have hht : P.height = 1 := by
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h
    exact_mod_cast h.symm
  let x : affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := (⟨P, hprime⟩ : PrimeSpectrum _)
  have hcoh : Order.coheight x = 1 := by
    rw [← idealHeight_eq_coheight]
    exact hht
  obtain ⟨E, hE⟩ := exists_primeDivisor_idealSheaf_eq_vanishingIdeal x hcoh
  refine ⟨E, hE.trans ?_⟩
  unfold toricDivisor
  congr 1
  exact TopologicalSpace.Closeds.ext
    (PrimeSpectrum.closure_singleton (⟨P, hprime⟩ : PrimeSpectrum _))

end MMP

end
