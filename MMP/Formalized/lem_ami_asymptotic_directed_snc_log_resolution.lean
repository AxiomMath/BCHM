module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.LogResolution.Basic
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Divisor.SmoothRDivisors
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalImagePushforward
public import MMP.AlgebraicGeometry.Singularities.Semismooth.Normalization
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres
public import MMP.AlgebraicGeometry.Singularities.LogResolution.MoriComparison
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorImage

/-!
# A criterion for a log resolution by an SNC divisor

Let `X` be a smooth variety of dimension `n`, `D` an `ℝ`-divisor on `X` and `μ : Y ⟶ X` a
projective birational morphism from a smooth variety `Y`. Let `B` be a reduced SNC divisor on `Y`
such that every prime divisor `E ⊆ Y` with `dim μ(E) ≤ n - 2`, and every prime divisor `E ⊆ Y`
with `dim μ(E) = n - 1` and `μ(E) ⊆ Supp D`, is a component of `B`. Then `μ` is a log resolution
of `D`.

Every component of `μ^*D` or of `except(μ)` is a component of `B`: a prime divisor `E` with
`dim μ(E) = n - 1` maps onto a prime divisor `P` of `X`, it is not exceptional since `μ` is an
isomorphism over the complement of a closed subset of codimension at least two, and its
coefficient in `μ^*D` is that of `P` in `D`. A reduced subdivisor of an SNC divisor is SNC.

## Main results

* `IsLogResolution.of_isSNCDivisor`: if every prime divisor `E ⊆ Y` with `dim μ(E) ≤ n - 2`,
  and every one with `dim μ(E) = n - 1` and `μ(E) ⊆ Supp D`, is a component of the SNC divisor
  `B`, then `μ` is a log resolution of `D`.

## Implementation notes

* `Supp D` is the support of the Weil `ℝ`-divisor `wD` of `D` (`IsWeilRDivisorOf`), as a closed
  subset of `X`.
* Dimensions are topological Krull dimensions; `dim μ(E) ≤ n - 2` is written
  `dim μ(E) + 2 ≤ n` and `dim μ(E) = n - 1` is written `dim μ(E) + 1 = n`, so that no truncated
  subtraction occurs. `μ` is proper, so `μ(E)` is closed.
* A component of `B` is a prime divisor with nonzero coefficient in `B`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, Def. 9.1.10][lazarsfeld2004]
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct

namespace MMP.Intersection

open MMP.Mori (Divisor RDivisor DivisorWithCoeffs)

section Aux

/-- Every `ℝ`-divisor on a Noetherian integral scheme has a Weil divisor. -/
private theorem exists_isWeilRDivisorOf_aux {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [NoetherianSpace X] (D : RCartierDivisor X) :
    ∃ w, IsWeilRDivisorOf D w := by
  obtain ⟨m, c, A, hA⟩ := CartierDivisorWithCoeffs.exists_isRepresentation D
  choose wA hwA using fun i => exists_isWeilDivisorOfCartier (A i)
  exact ⟨_, m, c, A, wA, hA, hwA, rfl⟩

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant_aux {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact notMem_cartierSupport_of_isArtinianRing A (genericPoint X) (hdense (Set.mem_univ _))

/-- Along a dominant morphism of Noetherian integral schemes, every `ℝ`-divisor has the Weil
divisor of a pull-back. -/
private theorem exists_isWeilPullback_aux {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X'] [NoetherianSpace X']
    (μ : X' ⟶ X) [IsDominant μ] (D : RCartierDivisor X) : ∃ F, IsWeilPullback μ D F := by
  obtain ⟨m, c, A, hA⟩ := CartierDivisorWithCoeffs.exists_isRepresentation D
  choose A' hA' using fun i => exists_isPullback (pullbackCondition_of_isDominant_aux μ (A i))
  obtain ⟨F, hF⟩ := exists_isWeilRDivisorOf_aux (∑ i, A' i ⊗ₜ c i)
  exact ⟨F, m, c, A, _, ⟨hA, fun i => pullbackCondition_of_isDominant_aux μ (A i), A', rfl, hA'⟩,
    hF⟩

/-- A prime divisor contains its generic point. -/
private theorem genericPoint_mem_support_aux {Z : Scheme.{u}} (P : MMP.Mori.PrimeDivisor Z) :
    P.genericPoint ∈ P.support := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

/-- If the generic point of `Y` lies over the biregular locus of `μ`, then the reduced divisor
on the prime divisors contained in `Exc(μ)` exists. -/
private theorem exists_isExceptionalDivisorSum_aux {X Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [CompactSpace Y] {μ : Y ⟶ X}
    (hη : genericPoint Y ∈ μ ⁻¹ᵁ MMP.Mori.biregularLocus μ) :
    ∃ E : Divisor Y, IsExceptionalDivisorSum μ E := by
  classical
  set W : Y.Opens := μ ⁻¹ᵁ MMP.Mori.biregularLocus μ with hW
  have hsub : ∀ P : MMP.Mori.PrimeDivisor Y,
      P.support ⊆ exceptionalLocus μ → P.genericPoint ∉ W := by
    intro P hP hmem
    exact exceptionalLocus_subset_exceptionalSet μ (hP (genericPoint_mem_support_aux P)) hmem
  have hfin : {P : MMP.Mori.PrimeDivisor Y | P.support ⊆ exceptionalLocus μ}.Finite := by
    haveI : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
    refine Set.Finite.of_finite_image
      ((MMP.Mori.finite_coheight_eq_one_mem_closure_notMem (genericPoint Y) W hη).subset ?_)
      AlgebraicGeometry.PrimeDivisor.genericPoint_injective.injOn
    rintro - ⟨P, hP, rfl⟩
    exact ⟨by rw [(genericPoint_spec Y).def]; trivial, hsub P hP, P.coheight_genericPoint⟩
  exact ⟨Finsupp.ofSupportFinite
    (fun P => if P.support ⊆ exceptionalLocus μ then (1 : ℤ) else 0)
    (hfin.subset fun P hP => by by_contra h; exact hP (if_neg h)), fun _ => rfl⟩

/-- The dimension of the closure of a point is its height. -/
private theorem topologicalKrullDim_closure_singleton {X : Scheme.{u}} (x : X) :
    topologicalKrullDim (closure {x} : Set X) = (Order.height x : WithBot ℕ∞) := by
  have h := (Scheme.Subvariety.ofPoint x).dim_eq_topologicalKrullDim_support
  rw [Scheme.Subvariety.support_ofPoint] at h
  rw [← h, Scheme.Subvariety.dim_eq_height_genericPoint, Scheme.Subvariety.genericPoint_ofPoint]

end Aux

/-- **An SNC divisor containing the relevant prime divisors gives a log resolution.** Let `X` be
a smooth variety of dimension `n` over `k`, `D` an `ℝ`-divisor on `X` with Weil `ℝ`-divisor `wD`,
`μ : Y ⟶ X` a projective birational morphism from a smooth variety `Y` and `B` an SNC divisor on
`Y`. If every prime divisor `E` of `Y` with `dim μ(E) ≤ n - 2`, and every one with
`dim μ(E) = n - 1` and `μ(E) ⊆ Supp D`, is a component of `B`, then `μ` is a log resolution
of `D`. -/
@[mmp "lem_ami_asymptotic_directed_snc_log_resolution"]
public theorem IsLogResolution.of_isSNCDivisor {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : MMP.Mori.IsVariety k sX) (hXs : MMP.Mori.IsSmoothScheme sX)
    {n : ℕ} (hn : topologicalKrullDim X = n) {D : RCartierDivisor X} {wD : RDivisor X}
    (hD : IsWeilRDivisorOf D wD) {μ : Y ⟶ X} (hproj : IsProjectiveMorphism μ)
    (hbir : MMP.Mori.IsBirationalMorphism μ) (hY : MMP.Mori.IsVariety k (μ ≫ sX))
    (hYs : MMP.Mori.IsSmoothScheme (μ ≫ sX)) {B : Divisor Y} (hB : IsSNCDivisor (μ ≫ sX) B)
    (hB₂ : ∀ E : MMP.Mori.PrimeDivisor Y,
      topologicalKrullDim (μ '' E.support) + 2 ≤ n → B.coeff E ≠ 0)
    (hB₁ : ∀ E : MMP.Mori.PrimeDivisor Y, topologicalKrullDim (μ '' E.support) + 1 = n →
      μ '' E.support ⊆ (wD.supp : Set X) → B.coeff E ≠ 0) :
    IsLogResolution sX D μ := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨sX⟩
  have : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType sX›
  have : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral (f := sX)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : Smooth sX := (MMP.Mori.isSmoothScheme_iff _).mp hXs
  have : IsNormal X := AlgebraicGeometry.isNormal_of_smooth_over_field sX
  have : LocallyOfFiniteType (μ ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (f := μ ≫ sX)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ sX)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  have : AlgebraicGeometry.IsNoetherian Y := {}
  have : IsProper μ := isProper_of_isProjectiveMorphism μ hproj
  have : IsDominant μ := hbir.isDominant
  have hpure : IsPureDimensional X n := by
    intro Z hZ
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ
    subst hZ
    rw [(Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq]
    exact hn
  have hsum : ∀ x : X, Order.height x + Order.coheight x = n :=
    fun x => height_add_coheight_eq_of_isPureDimensional k hpure x
  have hdim : ∀ E : MMP.Mori.PrimeDivisor Y, topologicalKrullDim (μ '' E.support) =
      (Order.height (μ E.genericPoint) : WithBot ℕ∞) := by
    intro E
    rw [E.image_support_eq_closure μ.isClosedMap]
    exact topologicalKrullDim_closure_singleton _
  have hnot : ∀ E : MMP.Mori.PrimeDivisor Y,
      μ E.genericPoint ∉ MMP.Mori.biregularLocus μ → B.coeff E ≠ 0 := by
    intro E hE
    apply hB₂ E
    rw [hdim]
    have hc : 1 < Order.coheight (μ E.genericPoint) := by
      by_contra h
      exact hE (MMP.Spreading.mem_biregularLocus_of_coheight_le_one_of_isNormal μ hbir
        (not_lt.mp h))
    have h2 : 2 ≤ Order.coheight (μ E.genericPoint) := by
      have := Order.add_one_le_of_lt hc
      simpa [one_add_one_eq_two] using this
    have h3 : Order.height (μ E.genericPoint) + 2 ≤ (n : ℕ∞) :=
      (add_le_add_right h2 _).trans_eq (hsum _)
    simpa using WithBot.coe_le_coe.mpr h3
  have hyes : ∀ E : MMP.Mori.PrimeDivisor Y,
      μ E.genericPoint ∈ MMP.Mori.biregularLocus μ →
      ¬ E.support ⊆ exceptionalLocus μ ∧ ∃ Q : MMP.Mori.PrimeDivisor X,
        Q.genericPoint = μ E.genericPoint ∧ IsIso (μ.stalkMap E.genericPoint) ∧
        topologicalKrullDim (μ '' E.support) + 1 = n := by
    intro E hE
    have hnE : ¬ E.support ⊆ exceptionalLocus μ := fun h =>
      exceptionalLocus_subset_exceptionalSet μ (h (genericPoint_mem_support_aux E)) hE
    obtain ⟨Q, hQ, hiso⟩ := exists_primeDivisor_genericPoint_eq_of_not_subset hnE
    refine ⟨hnE, Q, hQ, hiso, ?_⟩
    rw [hdim]
    have hc : Order.coheight (μ E.genericPoint) = 1 := by
      rw [← hQ]; exact Q.coheight_genericPoint
    have := hsum (μ E.genericPoint)
    rw [hc] at this
    exact_mod_cast this
  obtain ⟨F, hF⟩ := exists_isWeilPullback_aux μ D
  have hηX : μ (genericPoint Y) = genericPoint X := map_genericPoint_of_isDominant μ
  have hηU : genericPoint X ∈ MMP.Mori.biregularLocus μ :=
    MMP.Spreading.mem_biregularLocus_of_coheight_le_one_of_isNormal μ hbir (y := genericPoint X)
      (by
        have : Order.coheight (genericPoint X) = 0 := Order.coheight_eq_zero.mpr
          fun b _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes b)
        rw [this]; exact zero_le_one)
  obtain ⟨Eμ, hEμ⟩ := exists_isExceptionalDivisorSum_aux (μ := μ)
    (show μ (genericPoint Y) ∈ MMP.Mori.biregularLocus μ by rw [hηX]; exact hηU)
  refine ⟨hproj, hbir, hY, hYs, F, Eμ, hF, hEμ, ?_⟩
  refine IsSNCDivisor.of_support_subset hB (isReducedEffective_reducedDivisorOf _) ?_
  rw [reducedUnion, support_reducedDivisorOf]
  intro P hP
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finsupp.mem_support_iff] at hP
  obtain ⟨j, hj⟩ := hP
  rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply]
  by_cases hbr : μ P.genericPoint ∈ MMP.Mori.biregularLocus μ
  · obtain ⟨hnE, Q, hQ, hiso, hd⟩ := hyes P hbr
    fin_cases j
    · change F P ≠ 0 at hj
      have hFj := hF.coeff_eq_of_genericPoint_eq hD hQ
      rw [DivisorWithCoeffs.coeff_apply] at hFj
      have hq : wD.coeff Q ≠ 0 := hFj ▸ hj
      refine hB₁ P hd ?_
      rw [P.image_support_eq_closure μ.isClosedMap, ← hQ]
      exact closure_minimal (Set.singleton_subset_iff.mpr
        (DivisorWithCoeffs.mem_supp_iff.mpr ⟨Q, hq, genericPoint_mem_support_aux Q⟩)) wD.supp.isClosed
    · exfalso
      change (MMP.Mori.Divisor.toRDivisor Eμ).coeff P ≠ 0 at hj
      rw [MMP.Mori.Divisor.coeff_toRDivisor] at hj
      apply hj
      have := hEμ P
      rw [if_neg hnE] at this
      exact_mod_cast this
  · exact hnot P hbr

end MMP.Intersection
