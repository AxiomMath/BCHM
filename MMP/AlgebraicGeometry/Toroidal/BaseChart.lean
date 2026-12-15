module
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# Base charts

For a scheme `B` over a field `k`, a divisor `D = ∑ dᵢ Dᵢ` on `B` with integer coefficients `dᵢ`,
pairwise distinct prime divisors `Dᵢ` and support `Supp D = ⋃_{dᵢ ≠ 0} Dᵢ`, a point `b ∈ B` and
`r ∈ ℕ`, a *base chart of `(B, D)` at `b`* is an open neighbourhood `V` of `b` together with
functions `u_1, …, u_r ∈ 𝒪_B(V)` such that the morphism `u = (u_1, …, u_r) : V → 𝔸^r` over `k` is
smooth and `D ∩ V = u⁻¹(∂𝔸^r)` as reduced closed subschemes of `V`, where `𝔸^r` is the affine
space over `k` with coordinates `x_1, …, x_r`, its toric boundary `∂𝔸^r` is the reduced union of
the coordinate hyperplanes `x_i = 0`, and `D ∩ V` is the reduced closed subscheme of `V` on
`V ∩ Supp D`.

## Main definitions

* `IsBaseChart`: `(V, u_1, …, u_r)` is a base chart of `(B, D)` at `b`.

## Implementation notes

* The affine space `𝔸^r` is `Spec k[ℕ^r]`, with the monoid `ℕ^r` written as `ULift (Fin r) →₀ ℕ` so
  that it lives in the universe of `k`; then `k[ℕ^r]` is the polynomial ring
  `MvPolynomial (ULift (Fin r)) k`, and its toric boundary is
  `monoidToricBoundary k (ULift (Fin r) →₀ ℕ)`.
* The functions `u_i` are sections of `𝒪_B` over `V`. The morphism `u : V → 𝔸^r` is the composite
  of `AlgebraicGeometry.Scheme.toSpecΓ` for `V` with `Spec.map φ`, where
  `φ : k[x_1, …, x_r] → Γ(V, 𝒪_V)` is the `k`-algebra map sending `x_i` to `u_i`, the `k`-algebra
  structure on `Γ(V, 𝒪_V)` coming from the composite of the inclusion `V → B` with the structure
  morphism `B → Spec k`.
* A closed subscheme is recorded by its ideal sheaf. The scheme-theoretic preimage `u⁻¹(∂𝔸^r)`
  is `AlgebraicGeometry.Scheme.IdealSheafData.comap`, and `D ∩ V` is the preimage under the open
  immersion `V → B` of the reduced closed subscheme on `Supp D`
  (`Mori.DivisorWithCoeffs.suppIdeal`), which is the reduced closed subscheme of `V` on
  `V ∩ Supp D`.
* `IsBaseChart` is defined for an arbitrary scheme `B` over `k` and divisor `D`; it assumes neither
  that `B` is smooth nor that `D` is a simple normal crossing divisor, so in particular not that
  `(B, D)` is an SNC base (`IsSNCBase`).

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- `(V, u_1, …, u_r)` is a *base chart* of `(B, D)` at `b`: `V` is an open neighbourhood of `b`,
the morphism `u = (u_1, …, u_r) : V ⟶ 𝔸^r = Spec k[ℕ^r]` over `k` is smooth, and the
scheme-theoretic preimage `u⁻¹(∂𝔸^r)` of the toric boundary is the reduced closed subscheme
`D ∩ V` of `V`. -/
@[mmp "def_tzn1_base_chart"]
public structure IsBaseChart {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (D : Mori.Divisor B) (b : B) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) : Prop where
  /-- `V` is a neighbourhood of `b`. -/
  mem : b ∈ V
  /-- The morphism `u = (u_1, …, u_r) : V ⟶ 𝔸^r` over `k` is smooth. -/
  smooth : Smooth (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin r) ↦
        V.topIso.inv (u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
  /-- `u⁻¹(∂𝔸^r) = D ∩ V` as reduced closed subschemes of `V`. -/
  comap_monoidToricBoundary : (monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).comap
    (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin r) ↦
          V.topIso.inv (u i.down)))) = D.suppIdeal.comap V.ι

end MMP
