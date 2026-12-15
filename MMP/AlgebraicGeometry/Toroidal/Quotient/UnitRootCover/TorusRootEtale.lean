module
public import MMP.Attr
public import MMP.RingTheory.Etale.AddMonoidAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Extracting roots on a torus is étale

For a commutative ring `k` and an abelian group `M`, write `k[M]` for the group algebra of `M` over
`k` and `χ^m ∈ k[M]` for the basis element of `m ∈ M`. A homomorphism `j : A →+ B` of abelian
groups induces the map of group algebras `k[A] → k[B]`, `χ^a ↦ χ^{j a}`, and hence a morphism of
schemes `Spec k[B] ⟶ Spec k[A]`. This file proves that this morphism is étale when `j` is
injective, `B ⧸ j(A)` is finite, `N • b ∈ j(A)` for every `b ∈ B`, and the integer `N ≥ 1` is
invertible in `k`.

The main example is a free abelian group `L` of finite rank `d` with `A = L` and
`B = (1/N)L = {x ∈ L ⊗ ℚ : N x ∈ L}`. Choosing a basis `ℓ_1, …, ℓ_d` of `L` and writing
`u_i = χ^{ℓ_i}` and `s_i = χ^{ℓ_i / N}`, so that `k[L] = k[u_1^{±1}, …, u_d^{±1}]` and
`k[(1/N)L] = k[s_1^{±1}, …, s_d^{±1}]`, the morphism of tori `Spec k[(1/N)L] ⟶ Spec k[L]` is given
by `u_i ↦ s_i^N`, and extracts `N`-th roots of the coordinates.

## Main results

* `etale_SpecMap_mapDomainRingHom`: for an injective homomorphism `j : A →+ B` of abelian groups
  with finite cokernel such that `N • b ∈ j(A)` for every `b ∈ B`, and `N` a unit of `k`, the
  morphism `Spec k[B] ⟶ Spec k[A]` induced by `j` is étale.

## Implementation notes

* In [AbramovichKaru2000] the base is `ℂ` and `j` is the inclusion `L ⊆ (1/N)L`. Here `k` is any
  commutative ring in which `N` is invertible, and `j : A →+ B` is any injective homomorphism of
  abelian groups such that `N • B ⊆ j(A)` and `B ⧸ j(A)` is finite. For `A = L` free of finite
  rank and `B = (1/N)L` these hold, `B ⧸ A ≅ (ℤ/N)^d`; equivalently one may take `B = L` and
  `j = N • id`.
* The finiteness of `B ⧸ j(A)` does not follow from `N • B ⊆ j(A)` alone (take `A = 0`, `N = p` a
  prime and `B` an infinite `𝔽_p`-vector space), and without it the morphism is not locally of
  finite presentation.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AbramovichKaru2000]
-/

open AlgebraicGeometry

universe u

namespace MMP

/-- **Extracting `N`-th roots on a torus is étale.** Let `k` be a commutative ring, `j : A →+ B` an
injective homomorphism of abelian groups with `B ⧸ j(A)` finite and `N • b ∈ j(A)` for all `b ∈ B`
(e.g. the inclusion `L ⊆ (1/N)L` for a free abelian group `L` of finite rank), and let `N` be
invertible in `k`. Then the morphism `Spec k[B] ⟶ Spec k[A]` induced by the map of group algebras
`k[A] → k[B]`, `χ^a ↦ χ^{j a}`, is étale. -/
@[mmp "lem_tzn1_qt_drop_units_root_torus"]
public theorem etale_SpecMap_mapDomainRingHom {k : Type u} [CommRing k] {A B : Type u}
    [AddCommGroup A] [AddCommGroup B] (j : A →+ B) (hj : Function.Injective j)
    (hfin : Finite (B ⧸ j.range)) (N : ℕ) (hN : IsUnit (N : k))
    (hNB : ∀ b : B, N • b ∈ j.range) :
    Etale (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k j))) := by
  have h := (AddMonoidAlgebra.finite_and_etale_mapDomain (k := k) j N hN hNB
    (Or.inl ⟨hj, hfin⟩)).2
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact h

end MMP
