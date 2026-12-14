module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Etale.AdjoinRoot

/-!
# Adjoining a root of a unit is finite étale

For a scheme `X`, a unit `u ∈ Γ(X, 𝒪_X)ˣ` and a natural number `d` invertible on `X`, the scheme
`Spec_X 𝒪_X[T]/(T^d - u)` is the base change of `Spec Γ(X, 𝒪_X)[T]/(T^d - u) ⟶ Spec Γ(X, 𝒪_X)`
along the canonical morphism `X ⟶ Spec Γ(X, 𝒪_X)`, and the structure morphism
`Spec_X 𝒪_X[T]/(T^d - u) ⟶ X` is finite and étale.

For `R = Γ(X, 𝒪_X)`, the ring `R[T]/(T^d - u)` is a free `R`-module of rank `d` and is étale over
`R` since `d T^{d-1}` is invertible modulo `T^d - u`, as `T · d T^{d-1} = d u` is a unit modulo
`T^d - u`. Finite morphisms and étale morphisms of schemes are stable under base change.

## Main results

* `isFinite_and_etale_pullback_fst_toSpecΓ_adjoinRoot`: the morphism `Spec_X 𝒪_X[T]/(T^d - u) ⟶ X`
  is finite and étale.

## Implementation notes

* [KollarMori] states that `Spec_X 𝒪_X[T]/(T^d - u) ⟶ X` is finite and étale when `X` is a normal
  variety over `ℂ` and `d ≥ 1`. `isFinite_and_etale_pullback_fst_toSpecΓ_adjoinRoot` allows an
  arbitrary scheme `X` and assumes only that `d` is a unit in `Γ(X, 𝒪_X)`.
* `Spec_X 𝒪_X[T]/(T^d - u)` is written as the fibre product
  `X ×_{Spec Γ(X, 𝒪_X)} Spec (Γ(X, 𝒪_X)[T]/(T^d - u))`, with `AdjoinRoot` for the quotient ring
  `Γ(X, 𝒪_X)[T]/(T^d - u)`. Since the quasi-coherent `𝒪_X`-algebra `𝒪_X[T]/(T^d - u)` is pulled
  back from global sections, `X ×_{Spec Γ(X, 𝒪_X)} Spec (Γ(X, 𝒪_X)[T]/(T^d - u))` is isomorphic to
  `Spec_X 𝒪_X[T]/(T^d - u)` over `X`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.50
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe w

namespace MMP

/-- **Adjoining a `d`-th root of a unit is finite étale.** For a scheme `X`, a unit
`u ∈ Γ(X, 𝒪_X)ˣ` and `d` invertible on `X`, the morphism
`Spec_X 𝒪_X[T]/(T^d - u) = X ×_{Spec Γ(X, 𝒪_X)} Spec (Γ(X, 𝒪_X)[T]/(T^d - u)) ⟶ X` is finite
and étale. -/
@[mmp "lem_tsr_ak_root_cover_etale"]
public theorem isFinite_and_etale_pullback_fst_toSpecΓ_adjoinRoot {X : Scheme.{w}}
    (u : Γ(X, ⊤)ˣ) (d : ℕ) (hd : IsUnit (d : Γ(X, ⊤))) :
    IsFinite (pullback.fst X.toSpecΓ (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, ⊤) (AdjoinRoot (Polynomial.X ^ d - C (u : Γ(X, ⊤)))))))) ∧
    Etale (pullback.fst X.toSpecΓ (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, ⊤) (AdjoinRoot (Polynomial.X ^ d - C (u : Γ(X, ⊤)))))))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, ⊤) (AdjoinRoot (Polynomial.X ^ d - C (u : Γ(X, ⊤))))))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr
      (monic_X_pow_sub_C_of_isUnit_natCast _ hd).finite_adjoinRoot
  have : Etale (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, ⊤) (AdjoinRoot (Polynomial.X ^ d - C (u : Γ(X, ⊤))))))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr (AdjoinRoot.etale_X_pow_sub_C u hd)
  exact ⟨inferInstance, inferInstance⟩

end MMP
