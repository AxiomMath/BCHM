module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso
public import MMP.AlgebraicGeometry.IdealSheafBasicOpen

/-!
# The labelling of an snc chart is bijective

Let `(q : V → B, b', z, i)` be an snc chart (`IsSNCChart`) of an snc pair
`(B, D_B = ∑_{i' ∈ I} D_{i'})` (`IsSNCPair`) at a point `b`. The labelling `i` is injective by
definition; in fact it is a bijection onto the set `{i' ∈ I : b ∈ D_{i'}}` of components of `D_B`
through `b`. Indeed, if `D_{i₀}` passes through `b`, its generic point `η` generalizes `b`, and
since the étale morphism `q` is flat, hence generalizing, some `ζ` with `q(ζ) = η` exists. Then
`ζ ∈ q⁻¹(Supp D_B) = V(z_1 ⋯ z_k)`, so `ζ ∈ V(z_j) = q⁻¹(D_{i(j)})` for some `j`. Thus the generic
point of `D_{i₀}` lies on the prime divisor `D_{i(j)}`, and two prime divisors one of which
contains the generic point of the other are equal, so `i₀ = i(j)`.

## Main results

* `IsSNCChart.bijective`: the labelling of an snc chart is bijective.

## Implementation notes

The labelling already takes values in the components of `D_B` through `b`, so bijectivity onto
that set is `Function.Bijective i`. [Abramovich–Karu][AK00] state bijectivity of the labelling
only for a closed point `b`; the argument above applies at every point `b`, so
`IsSNCChart.bijective` has no closedness hypothesis.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- The labelling `i` of an snc chart `(q, b', z, i)` of an snc pair `(B, D)` at `b` is a
bijection onto the components of `D` through `b`. -/
@[mmp "lem_tsr_tor_snc_labelling"]
public theorem IsSNCChart.bijective {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V}
    {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hD : IsSNCPair sB D) (h : IsSNCChart sB D b q b' z i) : Function.Bijective i := by
  refine ⟨h.injective, fun e => ?_⟩
  haveI := h.etale
  haveI := h.isAffine
  have hη : e.1.genericPoint ⤳ b := by
    rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact e.2.2
  obtain ⟨ζ, hζb, hζ⟩ := (Flat.generalizingMap q)
    (show e.1.genericPoint ⤳ q.base b' from h.base_apply ▸ hη)
  have hηD : e.1.genericPoint ∈ (D.supp : Set B) := by
    have h1 : e.1.idealSheaf.support ≤ D.supp :=
      Finset.le_sup (f := fun E : Mori.PrimeDivisor B => E.idealSheaf.support) e.2.1
    exact h1 (Flips.primeDivisor_genericPoint_mem_support e.1)
  have hζV : ζ ∈ V.zeroLocus {∏ j, z j} := by
    rw [← h.preimage_supp]
    show q.base ζ ∈ (D.supp : Set B)
    rw [hζ]; exact hηD
  obtain ⟨j, hj⟩ : ∃ j, ζ ∉ V.basicOpen (z j) := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact ((Scheme.mem_zeroLocus_iff _ _ ζ).mp hζV) _ rfl
      ((Scheme.mem_basicOpen_prod _ z trivial).2 fun j _ => hcon j)
  have hsup := (Scheme.IdealSheafData.mem_support_ofIdealTop_span_singleton_iff (z j) ζ).2 hj
  rw [← h.comap_idealSheaf j, Scheme.IdealSheafData.support_comap] at hsup
  have hmem : e.1.genericPoint ∈ (i j).1.support := by
    have : q.base ζ ∈ ((i j).1.idealSheaf.support : Set B) := hsup
    rwa [hζ] at this
  exact ⟨j, Subtype.ext (Flips.eq_of_genericPoint_mem_primeDivisor_support hmem).symm⟩

end MMP
