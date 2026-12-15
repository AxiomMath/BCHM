module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibreComponentPrime
public import MMP.AlgebraicGeometry.Divisor.PullbackColength

/-!
# Prime divisors lying over a prime divisor

Let `h : V ⟶ T` be a morphism of schemes that is weakly semistable with reduced fibres, and let
`P` be a prime divisor of `T`. The prime divisors `Q` of `V` lying over `P`, that is, those whose
support maps onto the support of `P`, have as supports exactly the irreducible components of
the preimage `h ⁻¹' P.support`.

## Main results

* `IsWeaklySemistableWithReducedFibres.maximal_support_of_mem_primesOver`: the support of a
  prime divisor lying over `P` is a maximal irreducible subset of `h ⁻¹' P.support`.
* `IsWeaklySemistableWithReducedFibres.image_support_primesOver`: the supports of the prime
  divisors lying over `P` are exactly the maximal irreducible subsets of `h ⁻¹' P.support`.

## Implementation notes

An irreducible component of a subset `S` of a topological space is a maximal element among the
irreducible subsets of the space contained in `S`; for `S` the whole space this is Mathlib's
`irreducibleComponents`. A prime divisor is identified with its support, so the equality in
`IsWeaklySemistableWithReducedFibres.image_support_primesOver` is between two sets of subsets
of `V`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- A prime divisor whose generic point lies on another prime divisor is that prime divisor:
both generic points have coheight one, so neither can be a proper generization of the other. -/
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

/-- A maximal irreducible subset of `h ⁻¹' P.support` is the support of a prime divisor lying
over `P`. -/
private theorem exists_mem_primesOver_of_maximal {k : Type u} [Field k]
    {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) (P : Mori.PrimeDivisor T) {Z : Set V}
    (hZ : Maximal (fun W : Set V => IsIrreducible W ∧ W ⊆ h ⁻¹' (P.support : Set T)) Z) :
    ∃ Q ∈ PrimeDivisor.primesOver h P, (Q.support : Set V) = Z := by
  haveI : Flat h := hh.flat
  have hPcl : IsClosed (P.support : Set T) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]; exact isClosed_closure
  have hPcl' : IsClosed (h ⁻¹' (P.support : Set T)) := hPcl.preimage h.continuous
  have hηP : P.genericPoint ∈ (P.support : Set T) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]; exact subset_closure rfl
  have hZcl : IsClosed Z := by
    rw [← closure_subset_iff_isClosed]
    exact hZ.2 ⟨hZ.1.1.closure, closure_minimal hZ.1.2 hPcl'⟩ subset_closure
  set z : V := hZ.1.1.genericPoint with hzdef
  have hgz : IsGenericPoint z (closure Z) := hZ.1.1.isGenericPoint_genericPoint_closure
  have hZeq : Z = closure {z} := by
    rw [hgz.def, hZcl.closure_eq]
  have hzZ : z ∈ Z := by rw [hZeq]; exact subset_closure rfl
  have hhz : h z ∈ (P.support : Set T) := hZ.1.2 hzZ
  have hξ : P.genericPoint ⤳ h z := by
    rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact hhz
  obtain ⟨z', hz'z, hz'eq⟩ := (Flat.generalizingMap h) hξ
  have hz'Z : z' ∈ Z := by
    have hsub : closure {z'} ⊆ h ⁻¹' (P.support : Set T) := by
      refine closure_minimal ?_ hPcl'
      rw [Set.singleton_subset_iff]
      rw [Set.mem_preimage, hz'eq]; exact hηP
    have hle : Z ⊆ closure {z'} := by
      rw [hZeq]; exact hz'z.closure_subset
    exact hZ.2 ⟨isIrreducible_singleton.closure, hsub⟩ hle (subset_closure rfl)
  have hzz' : z ⤳ z' := by
    rw [specializes_iff_mem_closure, ← hZeq]; exact hz'Z
  have hz'z_eq : z' = z := (hz'z.antisymm hzz').eq
  have hhzη : h z = P.genericPoint := by rw [← hz'z_eq]; exact hz'eq
  have hemb := (h.fiberι P.genericPoint).isEmbedding
  obtain ⟨w, hw⟩ : z ∈ Set.range (h.fiberι P.genericPoint) := by
    rw [Scheme.Hom.range_fiberι]; exact hhzη
  have hfib : ∀ t : h.fiber P.genericPoint, h (h.fiberι P.genericPoint t) = P.genericPoint := by
    intro t
    have : h.fiberι P.genericPoint t ∈ Set.range (h.fiberι P.genericPoint) := ⟨t, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  have hcomp : closure {w} ∈ irreducibleComponents (h.fiber P.genericPoint) := by
    refine ⟨isIrreducible_singleton.closure, fun S hT hwT => ?_⟩
    have hS : IsIrreducible (h.fiberι P.genericPoint '' S) :=
      hT.image _ hemb.continuous.continuousOn
    have hSsub : closure (h.fiberι P.genericPoint '' S) ⊆ h ⁻¹' (P.support : Set T) := by
      refine closure_minimal ?_ hPcl'
      rintro _ ⟨t, -, rfl⟩
      rw [Set.mem_preimage, hfib t]; exact hηP
    have hZS : Z ⊆ closure (h.fiberι P.genericPoint '' S) := by
      rw [hZeq]
      refine closure_minimal ?_ isClosed_closure
      rintro _ rfl
      refine subset_closure ⟨w, hwT (subset_closure rfl), hw⟩
    have hSZ := hZ.2 ⟨hS.closure, hSsub⟩ hZS
    intro t ht
    have h1 : h.fiberι P.genericPoint t ∈ closure {z} := by
      rw [← hZeq]; exact hSZ (subset_closure ⟨t, ht, rfl⟩)
    have h2 : h.fiberι P.genericPoint w ⤳ h.fiberι P.genericPoint t := by
      rw [hw]; exact specializes_iff_mem_closure.mpr h1
    exact specializes_iff_mem_closure.mp (hemb.isInducing.specializes_iff.mp h2)
  obtain ⟨Q, hQ, hQeq⟩ := hh.exists_mem_primesOver_support_eq_closure P hcomp
  refine ⟨Q, hQ, ?_⟩
  rw [hQeq, hw, hZeq]

/-- The support of a prime divisor lying over `P` is a maximal irreducible subset of
`h ⁻¹' P.support`. -/
theorem IsWeaklySemistableWithReducedFibres.maximal_support_of_mem_primesOver {k : Type u} [Field k]
    {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) {P : Mori.PrimeDivisor T}
    {Q : Mori.PrimeDivisor V} (hQ : Q ∈ PrimeDivisor.primesOver h P) :
    Maximal (fun W : Set V => IsIrreducible W ∧ W ⊆ h ⁻¹' (P.support : Set T))
      (Q.support : Set V) := by
  have hQsub : (Q.support : Set V) ⊆ h ⁻¹' (P.support : Set T) := by
    intro x hx
    have : h x ∈ h '' (Q.support : Set V) := ⟨x, hx, rfl⟩
    rw [show h '' (Q.support : Set V) = P.support from hQ] at this
    exact this
  have hQirr : IsIrreducible (Q.support : Set V) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact isIrreducible_singleton.closure
  refine ⟨⟨hQirr, hQsub⟩, fun W hW hle => ?_⟩
  obtain ⟨Z, hZmax, hWZ⟩ := exists_maximal_isIrreducible_superset hW.1 hW.2
  obtain ⟨Q', hQ', hQ'Z⟩ := exists_mem_primesOver_of_maximal hh P hZmax
  have hmem : Q.genericPoint ∈ Q'.support := by
    have : Q.genericPoint ∈ (Q.support : Set V) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
      exact subset_closure rfl
    exact hQ'Z ▸ hWZ (hle this)
  have hQQ' := eq_of_genericPoint_mem_support' hmem
  subst hQQ'
  exact hQ'Z ▸ hWZ

/-- If `h : V ⟶ T` is weakly semistable with respect to `DT` and `P` is a prime divisor of `T`,
then the supports of the prime divisors of `V` lying over `P` are exactly the maximal irreducible
subsets of `h ⁻¹' P.support`, that is, its irreducible components. -/
@[mmp "lem_msp_primes_over_components"]
public theorem IsWeaklySemistableWithReducedFibres.image_support_primesOver {k : Type u} [Field k]
    {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) (P : Mori.PrimeDivisor T) :
    AlgebraicGeometry.PrimeDivisor.support '' PrimeDivisor.primesOver h P =
      {Z : Set V |
        Maximal (fun W : Set V => IsIrreducible W ∧ W ⊆ h ⁻¹' (P.support : Set T)) Z} := by
  ext Z
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact hh.maximal_support_of_mem_primesOver hQ
  · intro hZ
    obtain ⟨Q, hQ, hQZ⟩ := exists_mem_primesOver_of_maximal hh P hZ
    exact ⟨Q, hQ, hQZ⟩

end MMP

end
