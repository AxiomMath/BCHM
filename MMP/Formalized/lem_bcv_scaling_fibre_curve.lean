module
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
public import MMP.AlgebraicGeometry.Morphisms.Birational.FiniteFibreLocus

/-!
# A proper birational morphism contracting no curve over an open is an isomorphism there

Let `f : X ⟶ Z` be a proper birational morphism of varieties over a field `k` with `Z` normal,
and let `O ⊆ Z` be open. If no irreducible curve `C ⊆ f⁻¹(O)` is contracted by `f` to a point,
then `f` restricts to an isomorphism `f⁻¹(O) ⟶ O`.

Over a closed point `z ∈ O` an infinite fibre is a proper `k`-scheme with an infinite irreducible
component, so it has a non-closed point specializing to a closed point, and a proper curve
between them is an irreducible curve mapped to `z`. So every closed point of `O` has finite
fibre. A proper birational morphism onto a normal variety is an isomorphism over the open set of
points with finite fibre, and an open subset of a variety containing every closed point of `O`
contains `O`.

## Main results

* `Mori.isIso_morphismRestrict_of_forall_isContractedBy`: `f ∣_ O` is an isomorphism.

## Implementation notes

Curves are `Mori.ProperCurve`s, irreducible one-dimensional closed subsets proper over `k`, and
`f(C)` is a point when `Mori.ProperCurve.IsContractedBy` holds. A curve contracted by the proper
morphism `f` lies in a fibre over a closed point, so it is automatically proper over `k`; the
hypothesis therefore ranges over all contracted irreducible curves. Such a curve lies in `f⁻¹(O)`
exactly when the image of its generic point lies in `O`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Helpers

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- The fibre of a proper morphism `f` of `k`-schemes over a closed point is proper over `k`. -/
private theorem isProper_fiberι_comp {k : Type u} [Field k] {X Z : Scheme.{u}}
    (sZ : Z ⟶ Spec (.of k)) [LocallyOfFiniteType sZ] (f : X ⟶ Z) [IsProper f] (z : Z)
    (hz : IsClosed ({z} : Set Z)) : IsProper (f.fiberι z ≫ f ≫ sZ) := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace sZ
  have : LocallyOfFiniteType (Z.fromSpecResidueField z) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hz
  have : IsFinite (Z.fromSpecResidueField z ≫ sZ) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : IsProper (f.fiberToSpecResidueField z) :=
    inferInstanceAs (IsProper (Limits.pullback.snd f (Z.fromSpecResidueField z)))
  rw [Scheme.Hom.fiber_fac_assoc]
  infer_instance

/-- An injective morphism `ι : W ⟶ Y` to a separated `k`-scheme of finite type maps a proper curve
of `W` onto a proper curve of `Y`. -/
private theorem isProperCurve_of_injective {k : Type u} [Field k] {W Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsSeparated sY] [LocallyOfFiniteType sY] (ι : W ⟶ Y)
    (hι : Function.Injective ι) (C : ProperCurve (ι ≫ sY)) : IsProperCurve sY (ι C.point) := by
  have hφsY : (C.ι ≫ ι) ≫ sY = C.ι ≫ ι ≫ sY := Category.assoc _ _ _
  have : AlgebraicGeometry.IsCurve k ((C.ι ≫ ι) ≫ sY) := hφsY ▸ C.isCurve
  have : IsProper ((C.ι ≫ ι) ≫ sY) := by rw [hφsY]; infer_instance
  have hnc : ¬ ∃ z, Set.range (C.ι ≫ ι) = {z} := by
    rintro ⟨z, hz⟩
    have : Subsingleton C.scheme := ⟨fun a b => C.ι.isEmbedding.injective (hι (by
      have ha : (C.ι ≫ ι) a ∈ ({z} : Set Y) := hz ▸ ⟨a, rfl⟩
      have hb : (C.ι ≫ ι) b ∈ ({z} : Set Y) := hz ▸ ⟨b, rfl⟩
      simpa using ha.trans hb.symm))⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology C.scheme
    rw [C.dim_eq] at h0
    exact absurd h0 (by decide)
  have hker := C.ker_comp ι
  constructor
  · have h1 := (MMP.Mori.isCurve_imageι_comp sY (C.ι ≫ ι) hnc).topologicalKrullDim_eq_one
    change topologicalKrullDim (C.ι ≫ ι).ker.subscheme = 1 at h1
    rwa [hker] at h1
  · have h1 : IsProper ((C.ι ≫ ι).imageι ≫ sY) := isProper_imageι_comp _ sY
    change IsProper ((C.ι ≫ ι).ker.subschemeι ≫ sY) at h1
    rwa [hker] at h1

/-- A proper morphism of varieties over a field with an infinite fibre over a closed point
contracts a proper curve to that point. -/
private theorem exists_properCurve_isContractedBy_of_infinite_fibre {k : Type u} [Field k]
    {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    (hX : IsVariety k sX) (hZ : IsVariety k sZ) (f : X ⟶ Z) (hfs : f ≫ sZ = sX) [IsProper f]
    {z : Z} (hz : IsClosed ({z} : Set Z)) (hinf : (f ⁻¹' {z}).Infinite) :
    ∃ C : ProperCurve sX, C.IsContractedBy f ∧ f C.point = z := by
  have : IsSeparated sX := hX.toIsSeparated
  have : LocallyOfFiniteType sX := hX.toLocallyOfFiniteType
  have : LocallyOfFiniteType sZ := hZ.toLocallyOfFiniteType
  let ι := f.fiberι z
  have hsF : IsProper (ι ≫ sX) := by
    have h : ι ≫ sX = ι ≫ f ≫ sZ := by rw [hfs]
    rw [h]
    exact isProper_fiberι_comp sZ f z hz
  have : IsLocallyNoetherian (f.fiber z) := LocallyOfFiniteType.isLocallyNoetherian (ι ≫ sX)
  have : CompactSpace (f.fiber z) := QuasiCompact.compactSpace_of_compactSpace (ι ≫ sX)
  have : JacobsonSpace (f.fiber z) := LocallyOfFiniteType.jacobsonSpace (ι ≫ sX)
  have : IsNoetherian (f.fiber z) := {}
  have hFinf : Infinite (f.fiber z) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hinf (Set.finite_coe_iff.mp (Finite.of_equiv _ (f.fiberHomeo z).toEquiv))
  obtain ⟨η, p, hηp, hpc, hne⟩ : ∃ η p : f.fiber z, η ⤳ p ∧ IsClosed ({p} : Set (f.fiber z)) ∧
      η ≠ p := by
    by_contra hcon
    push Not at hcon
    have hsing : ∀ T ∈ irreducibleComponents (f.fiber z), T.Finite := by
      intro T hT
      have hTc : IsClosed T := isClosed_of_mem_irreducibleComponents T hT
      have hTi : IsIrreducible T := hT.1
      obtain ⟨η, hη⟩ := QuasiSober.sober hTi hTc
      obtain ⟨p, hpT, hpc⟩ := nonempty_inter_closedPoints (Z := T) ⟨η, hη.mem⟩
        hTc.isLocallyClosed
      have hpc' := mem_closedPoints_iff.mp hpc
      have hηp : η = p := hcon η p (hη.specializes hpT) hpc'
      subst hηp
      rw [← hη.def, hpc'.closure_eq]
      exact Set.finite_singleton _
    have hfin := (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      (α := f.fiber z)).sUnion hsing
    rw [sUnion_irreducibleComponents] at hfin
    have := Set.finite_univ_iff.mp hfin
    exact not_finite (f.fiber z)
  obtain ⟨y, -, hyp, hyZ, hyC⟩ := MMP.Fourfold.exists_isProperCurve_of_specializes (ι ≫ sX) hηp
    hpc hpc (Set.mem_singleton p)
    (fun h => hne (Set.mem_singleton_iff.mp h))
  let C' : ProperCurve (ι ≫ sX) := ⟨y, hyC⟩
  let C : ProperCurve sX := ⟨ι y, isProperCurve_of_injective sX ι ι.isEmbedding.injective C'⟩
  have hrange : Set.range (C'.ι ≫ ι) = closure {ι y} := C'.range_comp ι rfl
  have hrι : Set.range ι = f ⁻¹' {z} := f.range_fiberι z
  have hclF : closure {ι y} ⊆ f ⁻¹' {z} := by
    rw [← hrange, ← hrι]
    rintro _ ⟨w, rfl⟩
    exact ⟨C'.ι w, by simp⟩
  have h2 : f (ι y) = z := hclF (subset_closure rfl)
  exact ⟨C, fun x hx => (hclF hx).trans h2.symm, h2⟩

end Helpers

/-- **A proper birational morphism contracting no curve over `O` is an isomorphism over `O`.**
Let `f : X ⟶ Z` be a proper birational morphism of varieties over `k` with `Z` normal, and
`O ⊆ Z` an open subset such that no irreducible curve `C ⊆ f⁻¹(O)` has `f(C)` a point. Then
`f ∣_ O : f⁻¹(O) ⟶ O` is an isomorphism. -/
@[mmp "lem_bcv_scaling_fibre_curve"]
public theorem isIso_morphismRestrict_of_forall_isContractedBy {k : Type u} [Field k]
    {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    (hX : IsVariety k sX) (hZ : IsNormalVariety k sZ) (f : X ⟶ Z) (hfs : f ≫ sZ = sX)
    [IsProper f] (hf : IsBirationalMorphism f) (O : Z.Opens)
    (hO : ∀ C : ProperCurve sX, C.IsContractedBy f → f C.point ∉ O) :
    IsIso (f ∣_ O) := by
  have : IsIntegral X := hX.toIsIntegral
  have : IsIntegral Z := hZ.1.toIsIntegral
  have : IsNormal Z := hZ.2
  have : LocallyOfFiniteType sZ := hZ.1.toLocallyOfFiniteType
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace sZ
  have hb := MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hf
  obtain ⟨⟨hU, hiso⟩, -, -⟩ :=
    MMP.Resolution.Bridges.isIso_finiteFibreLocus_and_exceptionalSet_eq k hX hZ.1 f hfs hb
  have hbir : IsBiregular f ⟨MMP.Resolution.Bridges.finiteFibreLocus f, hU⟩ := hiso
  have hle : O ≤ ⟨MMP.Resolution.Bridges.finiteFibreLocus f, hU⟩ := by
    intro y hyO
    by_contra hy
    obtain ⟨z, ⟨hzO, hzV⟩, hzc⟩ : ((O : Set Z) ∩ (MMP.Resolution.Bridges.finiteFibreLocus f)ᶜ ∩
        closedPoints Z).Nonempty :=
      nonempty_inter_closedPoints ⟨y, hyO, hy⟩
        (O.isOpen.isLocallyClosed.inter hU.isClosed_compl.isLocallyClosed)
    obtain ⟨C, hC, hCz⟩ := exists_properCurve_isContractedBy_of_infinite_fibre hX hZ.1 f hfs
      (mem_closedPoints_iff.mp hzc) hzV
    exact hO C hC (hCz ▸ hzO)
  exact isBiregular_iff_le_biregularLocus.mpr (hle.trans (le_biregularLocus hbir))

end MMP.Mori
