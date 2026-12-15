module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.SectionRing
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierMultiples

/-!
# The section ring of a divisor of negative Iitaka dimension

Let `X` be a normal integral scheme, proper over a field `k`, and `D` an `ℝ`-divisor on `X` with
`κ(X, D) = -∞`. The groups `H⁰(X, 𝒪_X(⌊mD⌋))` vanish for every `m ≥ 1`, so the section ring
`R(X, D) = ⨁_{m ≥ 0} H⁰(X, 𝒪_X(⌊mD⌋)) tᵐ` equals the degree-zero part `H⁰(X, 𝒪_X)`. Since `X`
is proper over `k`, `H⁰(X, 𝒪_X)` is a finite-dimensional `k`-vector space, so `R(X, D)` is a
finitely generated `k`-algebra.

## Main results

* `Mori.RDivisor.finiteType_sectionRing_of_iitakaDimension_eq_bot`: if `κ(X, D) = -∞`, then
  `R(X, D)` is a finitely generated `k`-algebra.

## Implementation notes

[FujinoMori2000] works over `ℂ`; here the base is any field `k`. The section ring
`Mori.DivisorWithCoeffs.sectionRing` is a `Γ(X, 𝒪_X)`-algebra, and its `k`-algebra structure is
the restriction of scalars along `Mori.scalarsToGlobalSections k f : k →+* Γ(X, 𝒪_X)` induced by
the structure morphism `f : X ⟶ Spec k`. Finite generation is therefore stated as
`RingHom.FiniteType` of the composite ring map `k →+* R(X, D)`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Negative Iitaka dimension.** If `D` is an `ℝ`-divisor on a normal integral scheme `X`
proper over a field `k` with `κ(X, D) = -∞`, then the section ring `R(X, D)` is a finitely
generated `k`-algebra, the `k`-algebra structure coming from the structure morphism
`f : X ⟶ Spec k`. -/
@[mmp "lem_iit_kappa_negative_ring"]
public theorem finiteType_sectionRing_of_iitakaDimension_eq_bot {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X] (D : RDivisor X)
    (hD : iitakaDimension f D = ⊥) :
    ((algebraMap Γ(X, ⊤) (DivisorWithCoeffs.sectionRing D)).comp
      (scalarsToGlobalSections k f)).FiniteType := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hzero : ∀ m : ℕ, 0 < m → (m • D).roundDown.divisorialSubmodule ⊤ = ⊥ := by
    intro m hm
    by_contra h
    have hD' := hD
    unfold iitakaDimension at hD'
    rw [iSup_eq_bot] at hD'
    have h1 := hD' m
    rw [iSup_eq_bot] at h1
    have h2 := h1 hm
    rw [iSup_eq_bot] at h2
    exact WithBot.coe_ne_bot (h2 h)
  have hE : (0 • D).roundDown = (0 : Divisor X) := by
    ext E
    simp [DivisorWithCoeffs.coeff_roundDown]
  have hfin := Divisor.IsCartier.finite_divisorialSubmodule_top f
    (D := (0 • D).roundDown) (hE ▸ Divisor.isCartier_zero)
  letI : Module k (((0 : ℕ) • D).roundDown.divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections k f)
  letI : Algebra k (DivisorWithCoeffs.sectionRing D) :=
    ((algebraMap Γ(X, ⊤) (DivisorWithCoeffs.sectionRing D)).comp
      (scalarsToGlobalSections k f)).toAlgebra
  let ψ : ((0 : ℕ) • D).roundDown.divisorialSubmodule ⊤ →ₗ[k] DivisorWithCoeffs.sectionRing D :=
    { toFun := fun a => ⟨Polynomial.C a.1, fun m => by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simpa using a.2
        · rw [Polynomial.coeff_C, if_neg (by omega)]
          exact Submodule.zero_mem _⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp
      map_smul' := fun c a => by
        apply Subtype.ext
        change Polynomial.C ((scalarsToGlobalSections k f c • a).1) =
          (algebraMap Γ(X, ⊤) (Polynomial _) (scalarsToGlobalSections k f c)) *
            Polynomial.C a.1
        rw [Polynomial.algebraMap_apply, ← map_mul]
        rfl }
  have hsurj : Function.Surjective ψ := by
    intro p
    refine ⟨⟨p.1.coeff 0, p.2 0⟩, ?_⟩
    apply Subtype.ext
    change Polynomial.C (p.1.coeff 0) = p.1
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := p.2 n
      rw [hzero n hn, Submodule.mem_bot] at this
      rw [this, Polynomial.coeff_C, if_neg (by omega)]
  haveI : Module.Finite k (DivisorWithCoeffs.sectionRing D) :=
    Module.Finite.of_surjective ψ hsurj
  exact Module.Finite.finiteType _

end MMP.Mori.RDivisor
