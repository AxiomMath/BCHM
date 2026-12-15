module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Flat
public import MMP.AlgebraicGeometry.Dimension.VarietyDimensionFormula

/-!
# Weakly semistable morphisms are equidimensional

Let `X` and `B` be integral schemes locally of finite type over a field `k`, let `DB` be a
divisor on `B`, let `f : X ⟶ B` be weakly semistable over `(B, DB)` (`IsWeaklySemistable`) and
let `b ∈ B` be a closed point. Then every irreducible component `C` of the fibre `f⁻¹(b)` has
dimension `dim X - dim B`.

Let `y` be the generic point of `C`, viewed in `X`, and let `𝔪_b` and `𝔪_y` be the maximal
ideals of `𝒪_{B,b}` and `𝒪_{X,y}`. The morphism `f` is flat (`IsWeaklySemistable.flat`), so
`𝒪_{B,b} → 𝒪_{X,y}` is a flat local homomorphism and
`dim 𝒪_{X,y} = dim 𝒪_{B,b} + dim 𝒪_{X,y}/𝔪_b 𝒪_{X,y}`. As `C` is an irreducible component of
the fibre, `y` has no proper generalization in the fibre, so `𝔪_y` is minimal over
`𝔪_b 𝒪_{X,y}` and `dim 𝒪_{X,y}/𝔪_b 𝒪_{X,y} = 0`. Since `b` is a closed point of an integral
scheme locally of finite type over `k`, `dim 𝒪_{B,b} = dim B`; hence `dim 𝒪_{X,y} = dim B`.
Finally `dim C + dim 𝒪_{X,y} = dim X` by `dimension_formula_of_isGenericPoint`.

## Main results

* `IsWeaklySemistable.topologicalKrullDim_add_eq_of_mem_irreducibleComponents_fiber`: for every
  irreducible component `C` of the fibre over a closed point `b`, `dim C + dim B = dim X`.

## Implementation notes

* The fibre is Mathlib's scheme-theoretic fibre `f.fiber b`, and `C` is an irreducible component
  of its underlying space. Dimensions are `topologicalKrullDim`, valued in `WithBot ℕ∞`; the
  identity `dim C = dim X - dim B` is written `dim C + dim B = dim X`, which is equivalent because
  all three dimensions are finite.
* In [AK00], `(B, DB)` is assumed to be an snc pair and `X` a normal variety. Here `X` and `B`
  are only assumed integral and locally of finite type over `k`, which suffices for flatness of
  `f`, for the equality of the local dimension of `B` at a closed point with `dim B`, and for
  finiteness of all dimensions. Smoothness of `B`, the snc condition on `DB`, normality and
  separatedness are not assumed.

## References

* [D. Abramovich and K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

private theorem ringKrullDim_eq_of_flat_of_minimalPrime {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S]
    [Module.Flat R S] [IsLocalHom (algebraMap R S)]
    (h : IsLocalRing.maximalIdeal S ∈
      ((IsLocalRing.maximalIdeal R).map (algebraMap R S)).minimalPrimes) :
    ringKrullDim S = ringKrullDim R := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  have : (IsLocalRing.maximalIdeal S).LiesOver (IsLocalRing.maximalIdeal R) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap R S)).symm⟩
  have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S)
  have h0 : ((IsLocalRing.maximalIdeal S).map
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R S)))).height = 0 := by
    have hp : ((IsLocalRing.maximalIdeal S).map
        (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R S)))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact h.1.2)
    rw [Ideal.height_eq_zero_iff]
    rw [Ideal.minimalPrimes_eq_comap] at h
    obtain ⟨q, hq, hqe⟩ := h
    rw [← hqe, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact hq
  rw [h0, add_zero] at h1
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h1]

private theorem ringKrullDim_stalk_eq_of_flat {X B : Scheme.{u}} (f : X ⟶ B) [Flat f]
    [IsLocallyNoetherian X] [IsLocallyNoetherian B] (y : X)
    (hy : ∀ z : X, z ⤳ y → f z = f y → z = y) :
    ringKrullDim (X.presheaf.stalk y) = ringKrullDim (B.presheaf.stalk (f y)) := by
  algebraize [(f.stalkMap y).hom]
  have : IsLocalHom (algebraMap (B.presheaf.stalk (f y)) (X.presheaf.stalk y)) :=
    inferInstanceAs <| IsLocalHom (f.stalkMap y).hom
  have : Module.Flat (B.presheaf.stalk (f y)) (X.presheaf.stalk y) := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact Flat.stalkMap f y
  refine ringKrullDim_eq_of_flat_of_minimalPrime ?_
  refine ⟨⟨inferInstance, ?_⟩, fun Q ⟨hQ, hIQ⟩ hQm => ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    exact (IsLocalRing.maximalIdeal_comap _).ge
  · let P : PrimeSpectrum (X.presheaf.stalk y) := ⟨Q, hQ⟩
    let z := X.fromSpecStalk y P
    have hz1 : z ⤳ y := by
      have : z ∈ Set.range (X.fromSpecStalk y) := ⟨P, rfl⟩
      rw [Scheme.range_fromSpecStalk] at this
      exact this
    have hP : (Spec.map (f.stalkMap y)) P = IsLocalRing.closedPoint (B.presheaf.stalk (f y)) := by
      apply PrimeSpectrum.ext
      show Ideal.comap _ Q = IsLocalRing.maximalIdeal _
      refine le_antisymm (IsLocalRing.le_maximalIdeal ?_) ?_
      · intro h
        have : (1 : X.presheaf.stalk y) ∈ Q := by
          have : (1 : B.presheaf.stalk (f y)) ∈ Ideal.comap (f.stalkMap y).hom Q := by
            rw [h]; trivial
          simpa using this
        exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr this)
      · exact Ideal.map_le_iff_le_comap.mp hIQ
    have hz2 : f z = f y := by
      have h := Scheme.SpecMap_stalkMap_fromSpecStalk f (x := y)
      have h2 : B.fromSpecStalk (f y) ((Spec.map (f.stalkMap y)) P) = f z :=
        congrArg (fun g => g.base P) h
      rw [hP, Scheme.fromSpecStalk_closedPoint] at h2
      exact h2.symm
    have hz := hy z hz1 hz2
    have hPc : P = IsLocalRing.closedPoint (X.presheaf.stalk y) := by
      apply (X.fromSpecStalk y).isEmbedding.injective
      rw [Scheme.fromSpecStalk_closedPoint]
      exact hz
    exact (congrArg PrimeSpectrum.asIdeal hPc).ge

/-- The generic point of an irreducible component of a fibre of `f` has no proper generalization
in its fibre. -/
public theorem eq_of_specializes_fiberι_of_isGenericPoint {X B : Scheme.{u}} (f : X ⟶ B) (b : B)
    {C : Set (f.fiber b)} (hC : C ∈ irreducibleComponents (f.fiber b)) {y' : f.fiber b}
    (hy' : IsGenericPoint y' C) :
    ∀ z : X, z ⤳ f.fiberι b y' → f z = f (f.fiberι b y') → z = f.fiberι b y' := by
  have hemb := (f.fiberι b).isEmbedding
  have hfy : f (f.fiberι b y') = b := by
    have : f.fiberι b y' ∈ Set.range (f.fiberι b) := ⟨y', rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  intro z hz hfz
  rw [hfy] at hfz
  have hzr : z ∈ Set.range (f.fiberι b) := by
    rw [Scheme.Hom.range_fiberι]
    exact hfz
  obtain ⟨z', rfl⟩ := hzr
  have h1 : z' ⤳ y' := (hemb.isInducing.specializes_iff).mp hz
  have h2 : C ⊆ closure {z'} := by
    rw [← hy'.def]
    exact specializes_iff_closure_subset.mp h1
  have h3 : closure {z'} ⊆ C := hC.2 (isIrreducible_singleton.closure) h2
  have h4 : z' ∈ closure {y'} := by
    rw [hy'.def]
    exact h3 (subset_closure rfl)
  exact congrArg _ (h1.antisymm (specializes_iff_mem_closure.mpr h4)).eq

/-- **Weakly semistable morphisms are equidimensional.** Let `X` and `B` be integral schemes
locally of finite type over a field `k` and `f : X ⟶ B` weakly semistable over `(B, DB)`. For a
closed point `b ∈ B`, every irreducible component `C` of the fibre `f⁻¹(b)` satisfies
`dim C + dim B = dim X`, i.e. `dim C = dim X - dim B`. -/
@[mmp "lem_tsr_ws_equidimensional"]
public theorem IsWeaklySemistable.topologicalKrullDim_add_eq_of_mem_irreducibleComponents_fiber
    {k : Type u} [Field k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
    {f : X ⟶ B} [IsIntegral X] [IsIntegral B] [LocallyOfFiniteType sB]
    [LocallyOfFiniteType (f ≫ sB)] (hf : IsWeaklySemistable sB DB f) {b : B}
    (hb : b ∈ closedPoints B) {C : Set (f.fiber b)} (hC : C ∈ irreducibleComponents (f.fiber b)) :
    topologicalKrullDim C + topologicalKrullDim B = topologicalKrullDim X := by
  haveI : Flat f := hf.flat
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  obtain ⟨y', hy'⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  have hbcl : IsClosed ({b} : Set B) := hb
  have hemb := (f.fiberι b).isEmbedding
  have hrange : IsClosed (Set.range (f.fiberι b)) := by
    rw [Scheme.Hom.range_fiberι]
    exact hbcl.preimage f.continuous
  have hfy : f (f.fiberι b y') = b := by
    have : f.fiberι b y' ∈ Set.range (f.fiberι b) := ⟨y', rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  have himg : f.fiberι b '' C = closure {f.fiberι b y'} := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [← hy'.def]
      refine (image_closure_subset_closure_image (f.fiberι b).continuous).trans ?_
      rw [Set.image_singleton]
    · intro w hw
      have hwr : w ∈ Set.range (f.fiberι b) :=
        (closure_minimal (by rintro _ rfl; exact ⟨y', rfl⟩) hrange) hw
      obtain ⟨w', rfl⟩ := hwr
      refine ⟨w', ?_, rfl⟩
      rw [← hy'.def, ← specializes_iff_mem_closure]
      rw [← specializes_iff_mem_closure] at hw
      exact (hemb.isInducing.specializes_iff).mp hw
  have hdimC : topologicalKrullDim C = topologicalKrullDim (closure {f.fiberι b y'}) := by
    have e := ((hemb.homeomorphImage C).trans (Homeomorph.setCongr himg))
    exact e.isHomeomorph.topologicalKrullDim_eq
  have hst := ringKrullDim_stalk_eq_of_flat f (f.fiberι b y')
    (eq_of_specializes_fiberι_of_isGenericPoint f b hC hy')
  rw [hfy] at hst
  have hWX : IsGenericPoint (f.fiberι b y')
      ((⟨closure {f.fiberι b y'}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        TopologicalSpace.IrreducibleCloseds X) : Set X) := rfl
  have hWB : IsGenericPoint b
      ((⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        TopologicalSpace.IrreducibleCloseds B) : Set B) := rfl
  have hX := (dimension_formula_of_isGenericPoint (f ≫ sB) hWX).1
  have hB := (dimension_formula_of_isGenericPoint sB hWB).2.2.1 b hbcl
  rw [hdimC, ← hB, ← hst]
  exact hX

end MMP
