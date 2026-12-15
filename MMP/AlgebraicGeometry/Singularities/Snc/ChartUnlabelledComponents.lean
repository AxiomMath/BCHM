module
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.IdealSheafBasicOpen

/-!
# Unlabelled components miss an snc chart

Let `B` be a scheme over a field `k` with a divisor `D`, and let `(q : V → B, b', z, i)` be an snc
chart of `(B, D)` at a point `b` of `B`, in the sense of `IsSNCChart`. If `E` is a component of `D`
that is not one of the labels `i(j)`, then `q⁻¹(E) = ∅`.

## Main results

* `IsSNCChart.preimage_support_eq_empty`: the preimage of an unlabelled component of `D` under the
  étale map of an snc chart is empty.

## Implementation notes

The components `D_i` of `D` are the elements of `D.support`, so an index `i₀` not of the form
`i(j)` is a prime divisor `E ∈ D.support` different from every `(i j).1`. The preimage
`q⁻¹(D_{i₀})` is taken as a subset of `V`; it is the support of the scheme-theoretic preimage.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- A prime divisor whose generic point lies on another prime divisor is that prime divisor. -/
private theorem eq_of_genericPoint_mem_support' {Y : Scheme.{u}} {E P : Mori.PrimeDivisor Y}
    (hE : E.genericPoint ∈ P.support) : E = P := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hle : E.genericPoint ≤ P.genericPoint := specializes_iff_mem_closure.mpr hE
  by_contra hne
  have hlt : E.genericPoint < P.genericPoint := lt_of_le_not_ge hle fun h =>
    hne (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (Specializes.antisymm (show E.genericPoint ⤳ P.genericPoint from h)
        (show P.genericPoint ⤳ E.genericPoint from hle)).eq)
  have h2 := Order.coheight_add_one_le hlt
  rw [Mori.PrimeDivisor.coheight_genericPoint, Mori.PrimeDivisor.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-- If `(q, b', z, i)` is an snc chart of `(B, D)` at `b` and `E` is a component of `D` that is
not one of the labels `i(j)`, then `q⁻¹(E) = ∅`. -/
@[mmp "lem_tsr_ak_snc_chart_unlabelled"]
public theorem IsSNCChart.preimage_support_eq_empty {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V}
    {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hc : IsSNCChart sB D b q b' z i) {E : Mori.PrimeDivisor B} (hE : E ∈ D.support)
    (hE' : ∀ j, (i j).1 ≠ E) :
    q.base ⁻¹' E.support = ∅ := by
  haveI := hc.isAffine
  haveI := hc.etale
  refine Set.eq_empty_iff_forall_notMem.mpr fun ζ hζ => ?_
  have hη : E.genericPoint ⤳ q.base ζ := by
    have h : q.base ζ ∈ E.support := hζ
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact specializes_iff_mem_closure.mpr h
  obtain ⟨ζ', -, hζ'⟩ := (Flat.generalizingMap q) hη
  have hmemE : q.base ζ' ∈ E.support := by
    rw [hζ', AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hsupp : q.base ζ' ∈ (D.supp : Set B) := by
    have hle : E.idealSheaf.support ≤ D.supp := Finset.le_sup (f := fun E => E.idealSheaf.support) hE
    exact hle hmemE
  rw [← Set.mem_preimage, hc.preimage_supp, Scheme.mem_zeroLocus_iff] at hsupp
  have hnot := hsupp (∏ j, z j) rfl
  obtain ⟨j, hj⟩ : ∃ j, ζ' ∉ V.basicOpen (z j) := by
    by_contra hcon
    exact hnot ((Scheme.mem_basicOpen_prod _ z trivial).2 fun j _ =>
      by_contra fun h => hcon ⟨j, h⟩)
  have h1 := (Scheme.IdealSheafData.mem_support_ofIdealTop_span_singleton_iff (z j) ζ').2 hj
  rw [← hc.comap_idealSheaf j, Scheme.IdealSheafData.support_comap] at h1
  have h2 : E.genericPoint ∈ (i j).1.support := by
    have : q.base ζ' ∈ (i j).1.idealSheaf.support := h1
    rwa [hζ'] at this
  exact hE' j (eq_of_genericPoint_mem_support' h2).symm

end MMP
