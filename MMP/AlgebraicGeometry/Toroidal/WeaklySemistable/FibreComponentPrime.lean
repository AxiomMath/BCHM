module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOver
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibresFlat
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective

/-!
# Components of fibres over prime divisors are prime divisors

Let $h : V \to T$ be weakly semistable with respect to an snc divisor $D_T$ on $T$
(`IsWeaklySemistableWithReducedFibres`), let $P$ be a prime divisor of $T$ with generic point
$\eta_P$, and let $z$ be the generic point of an irreducible component of the scheme-theoretic
fibre $V_{\eta_P} = V \times_T \operatorname{Spec} \kappa(\eta_P)$. Then the closure of $z$ in
$V$ is a prime divisor $Q$ of $V$ lying over $P$, that is, $h(Q) = P$.

Since $h$ is flat, the dimension formula at $z$ gives
$$\dim \mathcal{O}_{V,z} = \dim \mathcal{O}_{T,\eta_P} + \dim \mathcal{O}_{V_{\eta_P},z}
  = 1 + 0 = 1,$$
so $\overline{\{z\}}$ has codimension one; as $h$ is proper,
$h(\overline{\{z\}}) = \overline{\{h(z)\}} = \overline{\{\eta_P\}} = P$.

## Main results

* `IsWeaklySemistableWithReducedFibres.exists_mem_primesOver_support_eq_closure`: the closure of
  the image in `V` of the generic point of an irreducible component of $V_{\eta_P}$ is the support
  of a prime divisor in `Mori.PrimeDivisor.primesOver h P`.

## Implementation notes

The fibre is Mathlib's `Scheme.Hom.fiber`, and a point `z` of it is sent to `V` by
`Scheme.Hom.fiberι`. A point is the generic point of an irreducible component exactly when its
closure is an irreducible component, so the hypothesis on `z` is
`closure {z} ∈ irreducibleComponents (h.fiber P.genericPoint)`. A prime divisor carries the
structure of an integral closed subscheme, so the conclusion that `closure {z}` is a prime divisor
lying over `P` is the existence of a prime divisor in `Mori.PrimeDivisor.primesOver h P` whose
support is `closure {h.fiberι P.genericPoint z}`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- Dimension formula for a flat local homomorphism of Noetherian local rings whose closed point
is minimal over the extended maximal ideal. -/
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

/-- A flat morphism of locally Noetherian schemes preserves the dimension of the local ring at a
point with no proper generalization in its fibre. -/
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
      rwa [Scheme.fromSpecStalk_closedPoint]
    intro a ha
    have h3 : P.asIdeal = IsLocalRing.maximalIdeal _ := congrArg PrimeSpectrum.asIdeal hPc
    show a ∈ P.asIdeal
    rw [h3]
    exact ha

/-- If `h : V ⟶ T` is weakly semistable with respect to an snc divisor, `P` is a prime divisor of
`T` and `z` is the generic point of an irreducible component of the fibre of `h` over `η_P`, then
the closure of `z` in `V` is the support of a prime divisor of `V` lying over `P`. -/
@[mmp "lem_msp_fibre_component_prime"]
public theorem IsWeaklySemistableWithReducedFibres.exists_mem_primesOver_support_eq_closure
    {k : Type u} [Field k] {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T}
    {h : V ⟶ T} (hh : IsWeaklySemistableWithReducedFibres sT DT h) (P : Mori.PrimeDivisor T)
    {z : h.fiber P.genericPoint}
    (hz : closure {z} ∈ irreducibleComponents (h.fiber P.genericPoint)) :
    ∃ Q ∈ PrimeDivisor.primesOver h P,
      (Q.support : Set V) = closure {h.fiberι P.genericPoint z} := by
  haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sT := hh.isSNCPair.isVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sT)
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  haveI : Flat h := hh.flat
  have hpr : IsProper h := IsProjective.isProper hh.isGrothendieckProjective
  have hemb := (h.fiberι P.genericPoint).isEmbedding
  have hfx : h (h.fiberι P.genericPoint z) = P.genericPoint := by
    have : h.fiberι P.genericPoint z ∈ Set.range (h.fiberι P.genericPoint) := ⟨z, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  have hmin : ∀ w : V, w ⤳ h.fiberι P.genericPoint z →
      h w = h (h.fiberι P.genericPoint z) → w = h.fiberι P.genericPoint z := by
    intro w hw hfw
    rw [hfx] at hfw
    have hwr : w ∈ Set.range (h.fiberι P.genericPoint) := by
      rw [Scheme.Hom.range_fiberι]
      exact hfw
    obtain ⟨w', rfl⟩ := hwr
    have h1 : w' ⤳ z := (hemb.isInducing.specializes_iff).mp hw
    have h2 : closure {z} ⊆ closure {w'} := specializes_iff_closure_subset.mp h1
    have h3 : closure {w'} ⊆ closure {z} := hz.2 (isIrreducible_singleton.closure) h2
    have h4 : w' ∈ closure {z} := h3 (subset_closure rfl)
    have h5 : z ⤳ w' := specializes_iff_mem_closure.mpr h4
    exact congrArg _ (h1.antisymm h5).eq
  have hst := ringKrullDim_stalk_eq_of_flat h (h.fiberι P.genericPoint z) hmin
  rw [hfx, ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
    P.coheight_genericPoint] at hst
  have hco : Order.coheight (h.fiberι P.genericPoint z) = 1 := by
    exact_mod_cast hst
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco, ?_, ?_⟩
  · show h '' ((AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco).support : Set V) = P.support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, P.support_eq_closure]
    refine Set.Subset.antisymm ?_ ?_
    · refine (image_closure_subset_closure_image h.continuous).trans ?_
      rw [Set.image_singleton, hfx]
    · refine closure_minimal ?_ (h.isClosedMap _ isClosed_closure)
      rintro _ rfl
      exact ⟨_, subset_closure rfl, hfx⟩
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne]

end MMP

end
