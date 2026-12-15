module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverGenericPoint
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyCrepantPullbackDifference
public import MMP.AlgebraicGeometry.Vanishing.CoveringTrick
public import MMP.AlgebraicGeometry.Positivity.RestrictOpenBase

/-!
# Resolutions computing the threshold over a prime divisor

Let `f : X ⟶ Y` be a proper surjective morphism from a normal variety `X`, with structure
morphism `sX` over a field `k` of characteristic zero, to a normal scheme `Y`. Let `Ω` be a
nonzero rational top form on `X` with `K_X = div_X(Ω)`, and `B` an `ℝ`-divisor on `X` with
`K_X + B` `ℝ`-Cartier such that `(X, B)` is sub-lc over the generic point `η_Y` of `Y`. For a prime
divisor `P` of `Y` with generic point `η_P` there are an open `U₀ ⊆ Y` containing `η_P`, a
Cartier divisor `P₀` on `U₀` with Weil divisor `P ∩ U₀`, a projective birational morphism
`μ : X̃ ⟶ X` from a smooth variety, and, writing `h = μ ≫ f` and
`B̃ = μ^*(K_X + B) - div_{X̃}(μ^*Ω)`, an snc divisor `G` on `h⁻¹(U₀)` containing the supports
of `B̃|_{h⁻¹(U₀)}` and of `h^*P₀`, such that some component `E` of `G` over `η_P` has
`coeff_E(h^*P₀) > 0` and every component `E` of `G` over `η_Y` has `coeff_E(B̃) ≤ 1`, where a
component `E` lies over a point `η` of `Y` when `h` maps the generic point `η_E` of `E` to `η`.

## Main results

* `MMP.Flips.IsSubLcOverGenericPoint.exists_snc_resolution_near_primeDivisor`: for a prime
  divisor `P` of `Y`, the existence of an open `U₀`, a Cartier divisor `P₀` on `U₀`, a smooth
  projective birational model `μ : X̃ ⟶ X` and an snc divisor `G` on `h⁻¹(U₀)`, with `G`
  containing the supports of `B̃|_{h⁻¹(U₀)}` and `h^*P₀`, some component of `G` over `η_P`
  having positive coefficient in `h^*P₀`, and every component of `G` over `η_Y` having
  coefficient at most `1` in `B̃`.

## Implementation notes

* The Cartier divisor `P₀` is a Cartier Weil divisor on the open subscheme `U₀`, equal to the
  restriction of `P` (the divisor `Finsupp.single P 1`) to `U₀`.
* The preimage `h⁻¹(U₀)` is the open subscheme `(μ ≫ f) ⁻¹ᵁ U₀` of `X̃`, a `k`-scheme through
  its inclusion followed by `μ ≫ sX`, where `sX` is the structure morphism of `X`. The
  pull-back `h^*P₀` is a Weil divisor on it, the pull-back (`MMP.Mori.Divisor.IsPullback`) of
  `P₀` along the restriction `(μ ≫ f) ∣_ U₀`.
* The divisor `B̃` is given by the `ℝ`-Cartier pull-back relation
  `div_{X̃}(μ^*Ω) + B̃ = μ^*(div_X(Ω) + B)` (`MMP.Flips.IsRCartierPullback`), and its
  restriction to `h⁻¹(U₀)` is `MMP.Mori.DivisorWithCoeffs.restrictOpen`.
* The conditions `h(η_E) = η_P` and `h(η_E) = η_Y` on a component `E` of `G` are read on the
  generic point of `E` in `h⁻¹(U₀)`, mapped to `Y`.
* The field `k` is any field of characteristic zero, not only `ℂ`, since log resolutions exist
  over such fields. The sub-lc hypothesis is `MMP.Flips.IsSubLcOverGenericPoint`, which includes
  that `K_X + B` is `ℝ`-Cartier. The base `Y` need not carry a `k`-structure: it is any integral,
  locally Noetherian, normal scheme, which is all that is used of it (its local ring at `η_P` is
  a discrete valuation ring, so `P` is Cartier near `η_P`).

## References

* O. Fujino, S. Mori, *A canonical bundle formula*, J. Differential Geom. 56 (2000), §4
* F. Ambro, *Shokurov's boundary property*, J. Differential Geom. 67 (2004), §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips.IsSubLcOverGenericPoint

open MMP.Mori

section Helpers

/-- A closed point-free Krull step: if `h` is a dominant morphism of integral locally Noetherian
schemes with injective stalk maps, `x` a point whose image has coheight one, then `x` has a
generization `z` of coheight one mapping to `h x`. -/
private theorem exists_generization_coheight_one {X' Y : Scheme.{u}} [IsIntegral X'] [IsIntegral Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y] (h : X' ⟶ Y)
    (hinj : ∀ x, Function.Injective (h.stalkMap x))
    (x : X') (hx : Order.coheight (h x) = 1) :
    ∃ z : X', z ⤳ x ∧ h z = h x ∧ Order.coheight z = 1 := by
  classical
  set S := Y.presheaf.stalk (h x)
  have hSdim : ringKrullDim S = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hx]; rfl
  have hm : IsLocalRing.maximalIdeal S ≠ ⊥ := by
    intro hbot
    have : IsField S := (IsLocalRing.isField_iff_maximalIdeal_eq).2 hbot
    have h0 := ringKrullDim_eq_zero_of_isField this
    rw [hSdim] at h0
    exact one_ne_zero h0
  obtain ⟨π, hπm, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  set R := X'.presheaf.stalk x
  set t : R := (h.stalkMap x).hom π with ht
  have ht0 : t ≠ 0 := fun e => hπ0 (hinj x (by rw [map_zero]; exact e))
  have htm : t ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal _).1 hπm (isUnit_of_map_unit (h.stalkMap x).hom π hu)
  obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {t} ≤ IsLocalRing.maximalIdeal R from
      (Ideal.span_singleton_le_iff_mem _).2 htm)
  have hqprime : q.IsPrime := hq.1.1
  have htq : t ∈ q := hq.1.2 (Ideal.subset_span rfl)
  have hh1 : q.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {t}) q hq
  have hh0 : q.height ≠ 0 := by
    intro h0
    have hq0 : q ∈ (⊥ : Ideal R).minimalPrimes := (Ideal.height_eq_zero_iff).1 h0
    have hle : q ≤ ⊥ := hq0.2 ⟨(inferInstance : (⊥ : Ideal R).IsPrime), le_rfl⟩ bot_le
    exact ht0 (by simpa using hle htq)
  have hq1 : q.height = 1 := le_antisymm hh1 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hh0))
  let z : X' := X'.fromSpecStalk x ⟨q, hqprime⟩
  have hzx : z ⤳ x := Stacks.Chow.specializes_fromSpecStalk x ⟨q, hqprime⟩
  have hzc : Order.coheight z = 1 :=
    (Stacks.Chow.coheight_fromSpecStalk_eq_height x ⟨q, hqprime⟩).trans hq1
  refine ⟨z, hzx, ?_, hzc⟩
  by_contra hne
  have hsp : h z ⤳ h x := hzx.map h.base.hom.continuous
  have hlt : h x < h z := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.2 hsp) fun h' => hne ?_
    exact (hsp.antisymm (Scheme.le_iff_specializes.1 h')).eq
  have h2 := Order.coheight_add_one_le hlt
  have hc0 : Order.coheight (h z) = 0 := by
    rw [hx] at h2
    have h3 : Order.coheight (h z) + 1 ≤ 0 + 1 := by simpa using h2
    exact le_antisymm (ENat.add_le_add_iff_right (by decide) |>.1 h3) bot_le
  have : Ring.KrullDimLE 0 (Y.presheaf.stalk (h z)) := krullDimLE_of_coheight_le (by simp [hc0])
  have : IsArtinianRing (Y.presheaf.stalk (h z)) := isArtinianRing_iff_krullDimLE_zero.2 this
  have hπ' : (Y.presheaf.stalkSpecializes hsp).hom π ≠ 0 := by
    obtain ⟨U, hyU, s, hs⟩ := TopCat.Presheaf.germ_exist Y.presheaf π
    have hy'U : h z ∈ U := hsp.mem_open U.isOpen hyU
    have e : (Y.presheaf.stalkSpecializes hsp).hom π = Y.presheaf.germ U (h z) hy'U s := by
      rw [← hs]
      exact (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _)
    rw [e]
    intro h0
    have := germ_injective_of_isIntegral Y (h z) hy'U (h0.trans (map_zero _).symm)
    apply hπ0
    rw [← hs, this, map_zero]
  have hu := IsArtinianRing.isUnit_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ')
  have key := Scheme.Hom.stalkSpecializes_stalkMap_apply h z x hzx π
  letI := (X'.presheaf.stalkSpecializes hzx).hom.toAlgebra
  haveI := Stacks.Chow.isLocalization_stalk_of_specializes hzx ⟨q, hqprime⟩ rfl
  have hmax : algebraMap R (X'.presheaf.stalk z) t ∈ IsLocalRing.maximalIdeal _ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q t).2 htq
  have hunit : IsUnit ((h.stalkMap z).hom ((Y.presheaf.stalkSpecializes hsp).hom π)) := hu.map _
  rw [key] at hunit
  exact (IsLocalRing.mem_maximalIdeal _).1 hmax hunit

/-- The stalk maps of a dominant morphism of integral schemes are injective. -/
private theorem injective_stalkMap_of_isDominant' {A X : Scheme.{u}} [IsIntegral A]
    [IsIntegral X] (f : A ⟶ X) [IsDominant f] (x : A) : Function.Injective (f.stalkMap x) := by
  intro b b' hbb
  have := congrArg (algebraMap (A.presheaf.stalk x) A.functionField) hbb
  rw [← MMP.Mori.functionFieldMap_algebraMap_stalk,
    ← MMP.Mori.functionFieldMap_algebraMap_stalk] at this
  exact IsFractionRing.injective _ _ ((functionFieldMap f).injective this)

section S1

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

private theorem exists_isLocalEquation_single' [IsIntegral X] [NoetherianSpace X] {P : X}
    (hUFD : UniqueFactorizationMonoid (X.presheaf.stalk P)) (E : MMP.Mori.PrimeDivisor X) :
    ∃ U : X.Opens, P ∈ U ∧ ∃ φ : (RationalFunctions X)ˣ,
      Divisor.IsLocalEquation (Finsupp.single E 1 : Divisor X) U φ := by
  classical
  obtain ⟨U, s, hPU, hs0, hord, hmax⟩ :=
    MMP.Intersection.exists_section_ord_eq_ite E.coheight_genericPoint P hUFD
  have hmem : ∀ Z : irreducibleComponents X, componentGenericPoint X Z ∈ U := fun Z => by
    rw [genericPoint_mem_iff]
    exact ⟨P, hPU, Z.2.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _) trivial⟩
  have hunit : ∀ Z : irreducibleComponents X,
      IsUnit (X.presheaf.germ U _ (hmem Z) s) := fun Z => by
    obtain ⟨b, hb⟩ := (RationalFunctions.isField_stalk X Z).mul_inv_cancel (hs0 _ (hmem Z))
    exact ⟨⟨_, b, hb, by rwa [mul_comm]⟩, rfl⟩
  refine ⟨U, hPU, (Pi.isUnit_iff.2 hunit).unit, fun F hF => ?_⟩
  have hFU := F.genericPoint_mem_of_nonempty hF
  have hφ : F.toComponent.hom (X.presheaf.germ U _ hFU s) =
      ((Pi.isUnit_iff.2 hunit).unit : RationalFunctions X) F.component :=
    TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
  by_cases hFE : F = E
  · subst hFE
    rw [if_pos rfl]
    have := F.isDiscreteValuationRing_localRing
    exact (F.ord_eq_one_of_irreducible
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (hmax hFU)) hφ).symm
  · rw [if_neg (Ne.symm hFE)]
    exact (F.ord_eq_zero_of_isUnit (MMP.Intersection.isUnit_of_ord_eq_zero
      ((hord _ hFU F.coheight_genericPoint.le).trans (if_neg fun e =>
        hFE (AlgebraicGeometry.PrimeDivisor.genericPoint_injective e)))) hφ).symm

/-- A divisor with a local equation on `W` has Cartier restriction to `W`. -/
private theorem isCartier_restrictOpen_of_isLocalEquation' [IsIntegral X] {D : Divisor X}
    {W : X.Opens} {g : (RationalFunctions X)ˣ}
    (hg : D.IsLocalEquation W g) (hne : Nonempty W) : Divisor.IsCartier (D.restrictOpen W) := by
  have : IsDominant W.ι := Opens.isDominant_ι (W.isOpen.dense (by
    obtain ⟨y⟩ := hne; exact ⟨y.1, y.2⟩))
  intro x
  obtain ⟨g', hg', hφg'⟩ := MMP.Positivity.exists_ord_eq_of_units g
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap W.ι)).2 hg')
  refine ⟨W.ι ⁻¹ᵁ W, x.2, φ', fun E hE => ?_⟩
  · have hP : ((OpenWeilRestriction.primeDivisorMap W.ι E).support ∩ W).Nonempty := by
      rw [← PrimeDivisor.genericPoint_mem_iff]
      exact (congrArg (· ∈ W) (OpenWeilRestriction.genericPoint_primeDivisorMap W.ι E)).mpr
        ((E.genericPoint_mem_iff _).2 hE)
    rw [DivisorWithCoeffs.coeff_restrictOpen, hg _ hP, hφg', hφ',
      MMP.Positivity.ord_functionFieldMap_of_isIso W.ι E _
        (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- A prime divisor of an integral Noetherian normal scheme is Cartier near its generic point. -/
private theorem exists_open_isCartier_single [IsIntegral X] [NoetherianSpace X]
    (P : MMP.Mori.PrimeDivisor X) :
    ∃ U : X.Opens, P.genericPoint ∈ U ∧
      Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor X)) := by
  have := P.isDiscreteValuationRing_localRing
  have hUFD : UniqueFactorizationMonoid (X.presheaf.stalk P.genericPoint) := inferInstance
  obtain ⟨U, hU, φ, hφ⟩ := exists_isLocalEquation_single' hUFD P
  exact ⟨U, hU, isCartier_restrictOpen_of_isLocalEquation' hφ ⟨⟨_, hU⟩⟩⟩

end S1

section Geometry

open MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `Q` of `X`. -/
private theorem exists_strict_transform (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ Q : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) Q =
        some E ∧ ∀ D : RDivisor X, birationalInverseTransform f hf D E = D Q := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  have hQ := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP
  refine ⟨P, hQ, fun D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hQ
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- At a non-exceptional prime divisor `P` of `Y`, the coefficient of the crepant pull-back `Γ`
of `Θ` is the coefficient of the strict transform of `Θ`. -/
private theorem coeff_crepant_eq_birationalInverseTransform [PerfectField k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Θ : RDivisor X}
    (hKΘ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Θ)) {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    {P : Mori.PrimeDivisor Y} (hP : ¬ IsExceptionalPrimeDivisor sX f P) :
    Γ.coeff P = (birationalInverseTransform f hf Θ).coeff P := by
  classical
  obtain ⟨Ex, aE, GP', hEx, hGP', -, hform⟩ := discrepancy_formula hX Θ ω hω0 hK hKΘ f hY hf
  have hGG := IsRCartierPullback.eq f hGP' hΓ
  have hPEx : P ∉ Ex := fun h => hP ((hEx P).mp h)
  have hsum0 : (∑ E ∈ Ex, Finsupp.single E (aE E)) P = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun E hE => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hPEx hE
  have h := DFunLike.congr_fun hform P
  simp only [Finsupp.add_apply, hsum0, add_zero, hGG] at h
  change Γ P = (birationalInverseTransform f hf Θ) P
  change ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) +
    (birationalInverseTransform f hf Θ) P =
    ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) + Γ P at h
  linarith

/-- A prime divisor of a log resolution with nonzero coefficient in the crepant boundary `B'` of
`B` lies in the reduced divisor `G` on the strict transform of `Δ` and the exceptional divisors,
when `Δ` has the support of `B`. -/
private theorem coeff_eq_one_of_coeff_ne_zero [PerfectField k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {B Δ : RDivisor X}
    (hKB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + B))
    (hΔ : ∀ Q, B.coeff Q ≠ 0 → Δ.coeff Q ≠ 0) {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] {B' : RDivisor Y}
    (hB' : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + B'))
    {G : Divisor Y}
    (hG : ∀ P, ((birationalInverseTransform f hf Δ).coeff P ≠ 0 ∨
      IsExceptionalPrimeDivisor sX f P) → G.coeff P = 1)
    {F : Mori.PrimeDivisor Y} (hF : B'.coeff F ≠ 0) : G.coeff F = 1 := by
  by_cases hex : IsExceptionalPrimeDivisor sX f F
  · exact hG F (Or.inr hex)
  · refine hG F (Or.inl ?_)
    have h1 := coeff_crepant_eq_birationalInverseTransform hX hω0 hK hKB f hY hf hB' hex
    have hn := hK.topologicalKrullDim_eq
    obtain ⟨Q, -, hQ⟩ := exists_strict_transform hX hn f hY hf hex
    have h2 : B'.coeff F = B.coeff Q := by
      rw [h1, DivisorWithCoeffs.coeff_apply, hQ B]; rfl
    have h3 := hΔ Q (h2 ▸ hF)
    rw [DivisorWithCoeffs.coeff_apply, hQ Δ]
    exact h3

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap' {Y V : Scheme.{u}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : Mori.PrimeDivisor V) :
    Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

/-- `E` and `E ∩ f⁻¹(U)` have the same valuation. -/
private theorem valuation_eq_comap' [CompactSpace X] (D : DivisorOver k sX) (U : X.Opens)
    [Nonempty U] [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    D.valuation =
      (DivisorOver.valuation (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))).comap
        (functionFieldMap U.ι) := by
  have := D.isIntegral
  have := D.isNormal
  have := D.isLocallyNoetherian
  have := D.isDominant
  have := hY.isIntegral
  have := hY.isNormal
  have := hY.isLocallyNoetherian
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  have := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap']
  rfl

/-- **The coefficient of the crepant boundary over the sub-lc locus is at most one.** Let `(X, B)`
be sub-lc over `U₁` and `μ : Y ⟶ X` a proper birational morphism from a normal variety with
crepant boundary `B'`. A prime divisor `F` of `Y` whose centre meets `f⁻¹(U₁)` has
`coeff_F(B') ≤ 1`. -/
private theorem coeff_le_one_of_isSubLcOver [PerfectField k] [CompactSpace X] {Y₀ : Scheme.{u}}
    (f : X ⟶ Y₀) (U₁ : Y₀.Opens) [Nonempty (f ⁻¹ᵁ U₁)] {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω0 : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {B : RDivisor X}
    (hKB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + B))
    (hsub : IsSubLcOver sX f U₁ n (divisorOfForm ω) (B.restrictOpen (f ⁻¹ᵁ U₁)))
    {Y : Scheme.{u}} (μ : Y ⟶ X) [IsProper μ] (hY : IsNormalVariety k (μ ≫ sX))
    (hμ : IsBirationalMorphism μ)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (μ ≫ sX)] [IsDominant μ] {B' : RDivisor Y}
    (hB' : IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ ω)) + B'))
    (F : Mori.PrimeDivisor Y) (hF : μ F.genericPoint ∈ f ⁻¹ᵁ U₁) : B'.coeff F ≤ 1 := by
  classical
  have hX : IsNormalVariety k sX := hsub.1
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hσ0 : pullbackRationalPluriForms sX μ ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero μ hμ.functionFieldMap_bijective
      hd hω0
  obtain ⟨hKY, -⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hX hω0 hK μ hY hμ
  have hKDY : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ ω)) + B') := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hB'
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  let ER : ProperDivisorOver k (μ ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hY F, (inferInstance : IsProper (𝟙 Y))⟩
  have hER : ER.valuation = F.divisorialValuation := Valuation.ext fun φ => by
    change F.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
    rw [functionFieldMap_id_apply]
  have h1 := isDiscrepancy_divisorialValuation hY _ hσ0 hKY hKDY F
  rw [← hER] at h1
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff_sub hX hω0 hK μ hY hμ hB' ER
    (-B'.coeff F)).mpr (by rw [add_sub_cancel_left]; exact h1)
  let EX : ProperDivisorOver k sX := ProperDivisorOver.mk ⟨Y, μ, hY, hμ, F⟩ inferInstance
  have hEXv : EX.valuation = ER.valuation.comap (functionFieldMap μ) := by rw [hER]; rfl
  have hlog : IsLogDiscrepancy sX n (divisorOfForm ω) B EX.valuation (1 + -B'.coeff F) :=
    ⟨_, hEXv ▸ h2, rfl⟩
  set U := f ⁻¹ᵁ U₁ with hU
  have hcen : (EX.center : Set X) = closure {EX.f EX.E.genericPoint} := by
    rw [EX.center_eq_toDivisorOver_center]
    exact EX.toDivisorOver.center_eq_closure_genericPoint
  have hUc : ((EX.center : Set X) ∩ U).Nonempty :=
    ⟨μ F.genericPoint, by rw [hcen]; exact subset_closure rfl, hF⟩
  obtain ⟨hY', hf', hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen EX U hUc
  have hb := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hX hK hKB EX U hUc hY' hf' E' hE'
    _).2 hlog
  haveI hNe : Nonempty U := ⟨⟨_, hF⟩⟩
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  have hval := valuation_eq_comap' EX.toDivisorOver U hY' hf' E' hE'
  unfold IsSubLcOver at hsub
  obtain ⟨-, -, -, hall⟩ := hsub
  have h0 := hall EX hF _ hval.symm _ hb
  linarith

include sX in
/-- A point of an open subscheme of a scheme locally of finite type over a field which is closed in
the open subscheme is closed in the scheme. -/
private theorem isClosed_singleton_ι' (U : X.Opens) {x : (U : Scheme.{u})}
    (hx : IsClosed ({x} : Set (U : Scheme.{u}))) : IsClosed ({U.ι x} : Set X) := by
  have := LocallyOfFiniteType.jacobsonSpace sX
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  have h1 : ({U.ι x} : Set X) = U.ι '' {x} := by simp
  rw [h1]
  exact (hx.isLocallyClosed).image U.ι.isOpenEmbedding.toIsInducing
    U.ι.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- The restriction of a (reduced) snc divisor to an open subscheme is snc. -/
private theorem isSNCDivisor_restrictOpen' {S : Divisor X} (hS : IsSNCDivisor sX S)
    (U : X.Opens) : IsSNCDivisor (U.ι ≫ sX) (S.restrictOpen U) := by
  refine ⟨fun E => hS.1 _, fun E hE => ?_, fun p hp => ?_⟩
  · have hE' : OpenWeilRestriction.primeDivisorMap U.ι E ∈ S.support := by
      rw [Finsupp.mem_support_iff] at hE ⊢
      exact hE
    have hsm := hS.2.1 _ hE'
    have : LocallyOfFinitePresentation
        ((OpenWeilRestriction.primeDivisorMap U.ι E).idealSheaf.subschemeι ≫ sX) :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType
        (f := (OpenWeilRestriction.primeDivisorMap U.ι E).idealSheaf.subschemeι ≫ sX)).mpr
        inferInstance
    refine (MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff U.ι sX
      (OpenWeilRestriction.primeDivisorMap U.ι E).idealSheaf E.idealSheaf
      (MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap U.ι E)).mpr ?_
    intro z _
    have h1 : z ∈ smoothLocus
        ((OpenWeilRestriction.primeDivisorMap U.ι E).idealSheaf.subschemeι ≫ sX) := by
      rw [hsm]; trivial
    rwa [smoothLocus_eq_smoothLocus] at h1
  · exact (MMP.Threefold.Mori.OpenRestriction.sncStalk_restrict_iff U.ι S p).mpr
      (hS.2.2 _ (isClosed_singleton_ι' (sX := sX) U hp))

end Geometry

section PullbackSupport

variable {T S : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
  [IsLocallyNoetherian S] [IsNormal S]

/-- The support of a divisor is the union of the supports of its prime components. -/
private theorem coe_supp_eq_biUnion' {X : Scheme.{u}} (D : Divisor X) :
    (D.supp : Set X) = ⋃ E ∈ D.support, (AlgebraicGeometry.PrimeDivisor.support E) := by
  rw [MMP.Mori.DivisorWithCoeffs.supp, TopologicalSpace.Closeds.coe_finset_sup,
    Finset.sup_set_eq_biUnion]
  rfl

/-- A rational function which is, at a point `x`, the image of a unit of `𝒪_{X,x}` has order zero
along every prime divisor through `x`. -/
private theorem ord_eq_zero_of_isUnit_stalk' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {x : X} {W : irreducibleComponents X} (hx : x ∈ W.1)
    (φ : (RationalFunctions X)ˣ) (a : (X.presheaf.stalk x)ˣ)
    (ha : (stalkToRationalFunctions X hx).hom a = (φ : RationalFunctions X) W)
    (E : MMP.Mori.PrimeDivisor X) (hE : x ∈ E.support) : E.ord φ = 0 := by
  have hspec : E.genericPoint ⤳ x := by
    rwa [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  obtain rfl : W = E.component :=
    eq_of_mem_irreducibleComponents hx (E.support_subset_component hE)
  rw [PrimeDivisor.ord_eq_ordUnit]
  refine PrimeDivisor.ordUnit_eq_zero_of_isUnit E
    ((a.isUnit).map (X.presheaf.stalkSpecializes hspec).hom) ?_
  rw [E.toComponent_stalkSpecializes hspec hx, ha]
  rfl

/-- The support of the pull-back `B'` of a divisor `B` along a dominant morphism lies in the
inverse image of the support of `B`. -/
private theorem coe_supp_subset_preimage_of_isPullback' (g : S ⟶ T) [IsDominant g]
    {B : Divisor T}
    {hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp}
    {B' : Divisor S} (h : B.IsPullback g hB B') :
    (B'.supp : Set S) ⊆ g ⁻¹' (B.supp : Set T) := by
  rw [coe_supp_eq_biUnion']
  intro y hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨Q, hQ, hyQ⟩ := hy
  have hη : g Q.genericPoint ∈ (B.supp : Set T) := by
    by_contra hne
    let U : T.Opens := ⟨(B.supp : Set T)ᶜ, B.supp.isClosed.isOpen_compl⟩
    have hφ : B.IsLocalEquation U 1 := fun E ⟨x, hxE, hxU⟩ => by
      rw [PrimeDivisor.ord_eq_ordUnit, map_one, PrimeDivisor.ordUnit_one]
      by_contra hBE
      exact hxU (DivisorWithCoeffs.support_subset_supp hBE hxE)
    have hE : (Q.support ∩ g ⁻¹ᵁ U).Nonempty := by
      refine ⟨Q.genericPoint, ?_, hne⟩
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have h1 := h U 1 hφ Q hE
    rw [pullbackComponent_eq hB hφ (Q.map_componentGenericPoint_mem g hE)
      (mem_pointComponent _) 1 (by simp), map_one, PrimeDivisor.ordUnit_one] at h1
    exact (Finsupp.mem_support_iff.mp hQ) h1
  have hcl : Q.support ⊆ g ⁻¹' (B.supp : Set T) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact closure_minimal (Set.singleton_subset_iff.2 hη)
      (B.supp.isClosed.preimage g.continuous)
  exact hcl hyQ

/-- The inverse image of the support of an effective Cartier divisor lies in the support of its
pull-back. -/
private theorem preimage_subset_coe_supp_of_isPullback' (g : S ⟶ T) [IsDominant g]
    {B : Divisor T} (hBc : B.IsCartier) (hB0 : 0 ≤ B)
    {hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp}
    {B' : Divisor S} (h : B.IsPullback g hB B') :
    g ⁻¹' (B.supp : Set T) ⊆ (B'.supp : Set S) := by
  intro y hy
  by_contra hyB'
  obtain ⟨U, hxU, φ, hφ⟩ := hBc (g y)
  obtain ⟨a, ha⟩ := (h.isLocalEquation hφ).exists_unit_stalk (show y ∈ g ⁻¹ᵁ U from hxU) hyB'
    (mem_pointComponent y)
  obtain ⟨s, hs⟩ := exists_stalk_eq_of_forall_zero_le_ord (mem_pointComponent (g y)) φ
    fun E hE => by rw [← hφ E ⟨g y, hE, hxU⟩]; exact hB0 E
  set Z := pointComponent y
  set z := componentGenericPoint S Z
  have hzy : z ⤳ y := (isGenericPoint_componentGenericPoint S Z).specializes
    (mem_pointComponent y)
  have hgzy : g z ⤳ g y := g.base.hom.map_specializes hzy
  have hzU : g z ∈ U := hgzy.mem_open U.isOpen hxU
  have hWz : g z ∈ (pointComponent (g y)).1 :=
    mem_irreducibleComponent_of_irreducibleSpace _ _
  obtain ⟨a₀, ha₀⟩ := hφ.exists_unit_stalk hzU (hB Z) hWz
  have hs₀ : (T.presheaf.stalkSpecializes hgzy).hom s = a₀ := by
    apply stalkToRationalFunctions_injective hWz
    rw [ha₀]
    change (T.presheaf.stalkSpecializes hgzy ≫ T.presheaf.stalkSpecializes _).hom s = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
    exact hs
  have hsa : (g.stalkMap y).hom s = a := by
    apply stalkToRationalFunctions_injective (mem_pointComponent y)
    rw [ha]
    have e1 := congrArg Units.val ((pullbackLocalEquation_apply g hB hφ Z hzU).trans
      (pullbackComponent_eq hB hφ hzU hWz a₀ ha₀))
    change ((pullbackLocalEquation g hB hφ : (RationalFunctions S)ˣ) : RationalFunctions S) Z =
      (g.stalkMap z).hom a₀ at e1
    rw [e1, ← hs₀]
    change _ = (g.stalkMap z).hom ((T.presheaf.stalkSpecializes hgzy).hom s)
    rw [Scheme.Hom.stalkSpecializes_stalkMap_apply]
    rfl
  have hsu : IsUnit s := (isUnit_map_iff (g.stalkMap y).hom s).mp (hsa ▸ a.isUnit)
  obtain ⟨E, hE, hyE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hy
  exact hE ((hφ E ⟨g y, hyE, hxU⟩).trans
    (ord_eq_zero_of_isUnit_stalk' (mem_pointComponent (g y)) φ hsu.unit hs E hyE))

end PullbackSupport

section Glue

/-- The generic point of an integral scheme does not lie on a prime divisor. -/
private theorem genericPoint_notMem_primeDivisor_support {Y : Scheme.{u}} [IsIntegral Y]
    (P : MMP.Mori.PrimeDivisor Y) : genericPoint Y ∉ (P.support : Set Y) := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h1 : P.genericPoint ⤳ genericPoint Y := specializes_iff_mem_closure.mpr h
  have h2 : genericPoint Y ⤳ P.genericPoint := (genericPoint_spec Y).specializes trivial
  have h3 : P.genericPoint = genericPoint Y := (h1.antisymm h2).eq
  have h4 : Order.coheight (genericPoint Y) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y _
    exact Scheme.le_iff_specializes.2 ((genericPoint_spec Y).specializes trivial)
  have := P.coheight_genericPoint
  rw [h3, h4] at this
  exact zero_ne_one this

/-- A proper dominant morphism is surjective. -/
private theorem surjective_of_isProper_of_isDominant {A B : Scheme.{u}} (g : A ⟶ B)
    [IsProper g] [IsDominant g] : Function.Surjective g := by
  have hc : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
  have hd : DenseRange g := IsDominant.denseRange (f := g)
  intro y
  have : Set.range g = Set.univ := by
    rw [← hc.closure_eq]
    exact hd.closure_eq
  have hy : y ∈ Set.range g := this ▸ Set.mem_univ y
  exact hy

end Glue

section Positivity

/-- **A prime divisor over `P` with positive multiplicity.** Let `h : X' ⟶ Y` be a surjective
dominant morphism of integral locally Noetherian normal schemes, `U₀ ∋ η_P` open in `Y` such that
`P|_{U₀}` is Cartier, and `P₀'` the pull-back of `P|_{U₀}` along `h ∣_ U₀`. Then there is a prime
divisor `E` of `h⁻¹(U₀)` with `h(η_E) = η_P` and `coeff_E(P₀') > 0`. -/
private theorem exists_primeDivisor_over_primeDivisor {X' Y : Scheme.{u}} [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (h : X' ⟶ Y) [IsDominant h]
    (hsurj : Function.Surjective h) (P : MMP.Mori.PrimeDivisor Y) (U₀ : Y.Opens)
    (hU₀ : P.genericPoint ∈ U₀) (P₀ : Divisor U₀)
    (hP₀ : P₀ = DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1 : Divisor Y))
    (hcart : P₀.IsCartier)
    {hB : ∀ Z : irreducibleComponents (h ⁻¹ᵁ U₀), (h ∣_ U₀) (componentGenericPoint _ Z) ∉ P₀.supp}
    {P₀' : Divisor (h ⁻¹ᵁ U₀)} (hp : P₀.IsPullback (h ∣_ U₀) hB P₀') :
    ∃ E : MMP.Mori.PrimeDivisor (h ⁻¹ᵁ U₀), h ((h ⁻¹ᵁ U₀).ι E.genericPoint) = P.genericPoint ∧
      0 < P₀'.coeff E := by
  classical
  haveI : Nonempty U₀ := ⟨⟨_, hU₀⟩⟩
  obtain ⟨x, hx⟩ := hsurj P.genericPoint
  haveI : Nonempty (h ⁻¹ᵁ U₀) := ⟨⟨x, by change h x ∈ U₀; rw [hx]; exact hU₀⟩⟩
  haveI : IsIntegral (h ⁻¹ᵁ U₀).toScheme := inferInstance
  haveI : IsIntegral U₀.toScheme := inferInstance
  have hinj := fun x => injective_stalkMap_of_isDominant' h x
  obtain ⟨z, hzx, hzh, hzc⟩ := exists_generization_coheight_one h hinj x
    (by rw [hx]; exact P.coheight_genericPoint)
  have hzP : h z = P.genericPoint := hzh.trans hx
  have hzV : z ∈ h ⁻¹ᵁ U₀ := by change h z ∈ U₀; rw [hzP]; exact hU₀
  let E' : MMP.Mori.PrimeDivisor X' := AlgebraicGeometry.PrimeDivisor.ofCoheightOne z hzc
  have hE'g : E'.genericPoint = z := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne z hzc
  obtain ⟨E, hE⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (h ⁻¹ᵁ U₀).ι E').2
    (by
      have : E'.genericPoint ∈ Set.range (h ⁻¹ᵁ U₀).ι := by
        rw [hE'g, Scheme.Opens.range_ι]; exact hzV
      exact this)
  have hEg : (h ⁻¹ᵁ U₀).ι E.genericPoint = z := by
    rw [← hE'g, ← hE]; exact (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm
  refine ⟨E, by rw [hEg]; exact hzP, ?_⟩
  haveI : AlgebraicGeometry.IsNoetherian X' := {}
  haveI : CompactSpace (h ⁻¹ᵁ U₀) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have hcomm : ∀ v : (h ⁻¹ᵁ U₀), U₀.ι ((h ∣_ U₀) v) = h ((h ⁻¹ᵁ U₀).ι v) := fun v =>
    congrArg (fun φ => φ v) (morphismRestrict_ι h U₀)
  have hP₀coeff : ∀ Q : MMP.Mori.PrimeDivisor U₀, P₀.coeff Q =
      if P = OpenWeilRestriction.primeDivisorMap U₀.ι Q then 1 else 0 := by
    intro Q
    rw [hP₀, DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_apply,
      Finsupp.single_apply]
  have hG : IsRCartierPullback (h ∣_ U₀) (Divisor.toRDivisor P₀) (Divisor.toRDivisor P₀') :=
    ⟨1, fun _ => 1, fun _ => P₀, fun _ => P₀', fun _ => hcart, by simp,
      fun _ => ⟨hB, hp⟩, by simp⟩
  have hEV : (E.support ∩ ((h ∣_ U₀) ⁻¹ᵁ (⊤ : U₀.toScheme.Opens) : Set (h ⁻¹ᵁ U₀))).Nonempty :=
    ⟨E.genericPoint, by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl,
      trivial⟩
  have hnn := IsRCartierPullback.coeff_nonneg_of_preimage hG (O := ⊤)
    (fun Q _ => by
      rw [Divisor.coeff_toRDivisor, hP₀coeff]
      split_ifs <;> simp) E hEV
  rw [Divisor.coeff_toRDivisor] at hnn
  have hnn' : 0 ≤ P₀'.coeff E := by exact_mod_cast hnn
  refine lt_of_le_of_ne hnn' (Ne.symm ?_)
  have hP₀nonneg : 0 ≤ P₀ := Finsupp.le_def.2 fun Q => by
    show (0 : ℤ) ≤ P₀ Q
    have := hP₀coeff Q
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [this]; split_ifs <;> simp
  obtain ⟨Q, hQ⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff U₀.ι P).2
    (by rw [Scheme.Opens.range_ι]; exact hU₀)
  have hQc : P₀.coeff Q ≠ 0 := by rw [hP₀coeff, if_pos hQ.symm]; exact one_ne_zero
  let zV : (h ⁻¹ᵁ U₀) := ⟨z, hzV⟩
  have hgz : (h ∣_ U₀) zV = Q.genericPoint := by
    apply U₀.ι.isOpenEmbedding.injective
    rw [hcomm]
    change h z = _
    rw [hzP, ← hQ]
    exact OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hmem : (h ∣_ U₀) zV ∈ (P₀.supp : Set U₀) := by
    rw [hgz]
    exact DivisorWithCoeffs.support_subset_supp hQc (MMP.Flips.primeDivisor_genericPoint_mem_support Q)
  have hsupp := preimage_subset_coe_supp_of_isPullback' (h ∣_ U₀) hcart hP₀nonneg hp hmem
  rw [coe_supp_eq_biUnion'] at hsupp
  obtain ⟨E₂, hE₂, hzE₂⟩ := Set.mem_iUnion₂.mp hsupp
  have hsp : E₂.genericPoint ⤳ zV := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hzE₂
    exact specializes_iff_mem_closure.mpr hzE₂
  have hsp' : (h ⁻¹ᵁ U₀).ι E₂.genericPoint ⤳ z := hsp.map (h ⁻¹ᵁ U₀).ι.base.hom.continuous
  have hΦ := OpenWeilRestriction.genericPoint_primeDivisorMap (h ⁻¹ᵁ U₀).ι E₂
  have hc1 : Order.coheight ((h ⁻¹ᵁ U₀).ι E₂.genericPoint) = 1 := by
    rw [← hΦ]
    exact (OpenWeilRestriction.primeDivisorMap (h ⁻¹ᵁ U₀).ι E₂).coheight_genericPoint
  have heq : (h ⁻¹ᵁ U₀).ι E₂.genericPoint = z := by
    by_contra hne
    have hlt : z < (h ⁻¹ᵁ U₀).ι E₂.genericPoint := by
      refine lt_of_le_not_ge (Scheme.le_iff_specializes.2 hsp') fun h' => hne ?_
      exact (hsp'.antisymm (Scheme.le_iff_specializes.1 h')).eq
    have h2 := Order.coheight_add_one_le hlt
    rw [hc1, hzc] at h2
    exact absurd h2 (by decide)
  have hE₂E : E₂ = E := by
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    apply (h ⁻¹ᵁ U₀).ι.isOpenEmbedding.injective
    rw [heq, hEg]
  exact hE₂E ▸ Finsupp.mem_support_iff.mp hE₂

end Positivity

end Helpers

/-- **Resolutions computing the threshold exist.** Let `f : X ⟶ Y` be a proper surjective
morphism from a normal variety `X` over a field of characteristic zero to an integral, locally
Noetherian, normal scheme `Y`, `Ω ≠ 0` a rational top form on
`X` with `K_X = div_X(Ω)`, and `B` an `ℝ`-divisor on `X` such that `(X, B)` is sub-lc over the
generic point of `Y` (in particular `K_X + B` is `ℝ`-Cartier). For a prime divisor `P` of `Y`
there are an open `U₀ ∋ η_P`, a Cartier divisor `P₀ = P|_{U₀}` on `U₀`, a projective birational
morphism `μ : X̃ ⟶ X` from a smooth variety, the divisor `B̃` with
`div_{X̃}(μ^*Ω) + B̃ = μ^*(K_X + B)`, the pull-back `h^*P₀` along `h = μ ≫ f` and an snc divisor
`G` on `h⁻¹(U₀)` containing the supports of `B̃|_{h⁻¹(U₀)}` and `h^*P₀`, such that some
component `E` of `G` with `h(η_E) = η_P` has `coeff_E(h^*P₀) > 0` and every component `E` of
`G` with `h(η_E) = η_Y` has `coeff_E(B̃) ≤ 1`. -/
@[mmp "lem_cbf_threshold_resolution_exists"]
public theorem exists_snc_resolution_near_primeDivisor {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) [IsProper f] [Surjective f]
    {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (B : RDivisor X)
    (hB : IsSubLcOverGenericPoint sX f n (divisorOfForm Ω) B) (P : Mori.PrimeDivisor Y) :
    ∃ (U₀ : Y.Opens) (P₀ : Divisor U₀), P.genericPoint ∈ U₀ ∧ P₀.IsCartier ∧
      P₀ = DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1) ∧
      ∃ (X' : Scheme.{u}) (_ : IsIntegral X') (_ : IsLocallyNoetherian X') (_ : IsNormal X')
        (μ : X' ⟶ X) (_ : IsProper μ) (hμ : IsBirationalMorphism μ),
        IsProjectiveMorphism μ ∧ Mori.IsVariety k (μ ≫ sX) ∧ IsSmoothScheme (μ ≫ sX) ∧
        haveI : IsDominant μ := hμ.isDominant
        haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
        ∃ (B' : RDivisor X') (P₀' : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)) (G : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)),
          IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
            (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B') ∧
          (∃ hP₀ : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
              ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉ P₀.supp,
            P₀.IsPullback ((μ ≫ f) ∣_ U₀) hP₀ P₀') ∧
          IsSNCDivisor (((μ ≫ f) ⁻¹ᵁ U₀).ι ≫ μ ≫ sX) G ∧
          (∀ E, (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E ≠ 0 → E ∈ G.support) ∧
          (∀ E, P₀'.coeff E ≠ 0 → E ∈ G.support) ∧
          (∃ E ∈ G.support, f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint ∧
            0 < P₀'.coeff E) ∧
          ∀ E ∈ G.support, f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y →
            (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E ≤ 1 := by
  classical
  have hsurjf : Function.Surjective f := Surjective.surj
  haveI hYc : CompactSpace Y := ⟨by
    have := (isCompact_univ (X := X)).image f.base.hom.continuous
    rwa [Set.image_univ_of_surjective hsurjf] at this⟩
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  obtain ⟨U₀, hηU₀, hcart⟩ := exists_open_isCartier_single P
  refine ⟨U₀, DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1), hηU₀, hcart, rfl, ?_⟩
  obtain ⟨hKcart, U₁, hU₁ne, hsub⟩ := hB
  haveI : Nonempty (f ⁻¹ᵁ U₁) := hU₁ne
  have hXnv : IsNormalVariety k sX := hsub.1
  have hKcan : (divisorOfForm Ω).IsCanonicalDivisor sX n := hsub.2.1
  haveI : IsDominant f := inferInstance
  let Δ : RDivisor X := Finsupp.mapRange (fun r : ℝ => if r ≠ 0 then (1 : ℝ) else 0) (by simp) B
  have hΔc : ∀ Q, (B.coeff Q ≠ 0 → Δ.coeff Q = 1) ∧ (B.coeff Q = 0 → Δ.coeff Q = 0) :=
    fun Q => by
      simp only [Δ, DivisorWithCoeffs.coeff_apply, Finsupp.mapRange_apply]
      exact ⟨fun h => if_pos h, fun h => by simp [h]⟩
  have hΔ : IsBoundary Δ := fun E => by
    by_cases h0 : B.coeff E = 0
    · rw [(hΔc E).2 h0]; simp
    · rw [(hΔc E).1 h0]; simp
  have hΔB : ∀ Q, B.coeff Q ≠ 0 → Δ.coeff Q ≠ 0 := fun Q h => by
    rw [(hΔc Q).1 h]; exact one_ne_zero
  have hPclosed : IsClosed (P.support : Set Y) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  let Z : Closeds X := ⟨f ⁻¹' (P.support : Set Y), hPclosed.preimage f.base.hom.continuous⟩
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hIsupp : (I.support : Set X) = f ⁻¹' (P.support : Set Y) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have hI : I ≠ ⊥ := by
    intro hbot
    have h1 : I.support = ⊤ := Scheme.IdealSheafData.support_eq_top_iff.2 hbot
    have hmem : genericPoint X ∈ (I.support : Set X) := by rw [h1]; trivial
    rw [hIsupp] at hmem
    exact genericPoint_notMem_primeDivisor_support P
      (by rw [← map_genericPoint_of_isDominant f]; exact hmem)
  obtain ⟨X', μ, hlog, hproj, -, hbir, G, hG01, hGiff, hGcover, hGsnc⟩ :=
    exists_isLogResolution_isEffectiveCartierDivisor_comap sX hXnv Δ hΔ (ι := Unit)
      (fun _ => I) (fun _ => hI)
  obtain ⟨-, hvar, hsm, hprop, -⟩ := hlog
  haveI : IsIntegral X' := hvar.toIsIntegral
  haveI : LocallyOfFiniteType (μ ≫ sX) := hvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ sX)
  haveI : IsNormal X' :=
    isNormal_of_isRegular X' (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hsm)
  haveI : IsProper μ := hprop
  haveI : IsDominant μ := hbir.isDominant
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
  have hY' : IsNormalVariety k (μ ≫ sX) := ⟨hvar, inferInstance⟩
  refine ⟨X', inferInstance, inferInstance, inferInstance, μ, hprop, hbir, hproj, hvar, hsm, ?_⟩
  obtain ⟨G', hG'⟩ := (existsUnique_isRCartierPullback μ hKcart).exists
  let B' : RDivisor X' :=
    G' - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω))
  have hB' : IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B') := by
    have : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B' = G' := by
      simp [B']
    rw [this]; exact hG'
  have hμs : Function.Surjective μ := surjective_of_isProper_of_isDominant μ
  have hsurjh : Function.Surjective (μ ≫ f) := fun y => by
    obtain ⟨x, hx⟩ := hsurjf y
    obtain ⟨x', hx'⟩ := hμs x
    exact ⟨x', by change f (μ x') = y; rw [hx', hx]⟩
  obtain ⟨x₀, hx₀⟩ := hsurjh P.genericPoint
  haveI : Nonempty ((μ ≫ f) ⁻¹ᵁ U₀) :=
    ⟨⟨x₀, by change (μ ≫ f) x₀ ∈ U₀; rw [hx₀]; exact hηU₀⟩⟩
  haveI : Nonempty U₀ := ⟨⟨_, hηU₀⟩⟩
  haveI : IsDominant (μ ≫ f) := inferInstance
  haveI : AlgebraicGeometry.IsNoetherian X' := {}
  haveI : CompactSpace ((μ ≫ f) ⁻¹ᵁ U₀) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have hB0 : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
      ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉
        (DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1 : Divisor Y)).supp :=
    MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant ((μ ≫ f) ∣_ U₀) _
  obtain ⟨P₀', hP₀'⟩ := hcart.exists_isPullback hB0
  have hGP : ∀ F : Mori.PrimeDivisor X', f (μ F.genericPoint) ∈ (P.support : Set Y) →
      G.coeff F = 1 := by
    intro F hF
    refine (hGiff F).2 (Or.inr (Or.inr ⟨(), ?_⟩))
    have hcl : IsClosed (μ ⁻¹' (I.support : Set X)) :=
      I.support.isClosed.preimage μ.base.hom.continuous
    have key : (F.support : Set X') ⊆ μ ⁻¹' (I.support : Set X) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      refine closure_minimal (Set.singleton_subset_iff.2 ?_) hcl
      show μ F.genericPoint ∈ (I.support : Set X)
      rw [hIsupp]; exact hF
    simpa [Scheme.IdealSheafData.support_comap] using key
  have hΦg : ∀ E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀),
      Mori.PrimeDivisor.genericPoint
          (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) =
        ((μ ≫ f) ⁻¹ᵁ U₀).ι (Mori.PrimeDivisor.genericPoint E) := fun E =>
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  refine ⟨B', P₀', G.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀), hB', ⟨hB0, hP₀'⟩,
    isSNCDivisor_restrictOpen' (sX := μ ≫ sX) hGsnc _, ?_, ?_, ?_, ?_⟩
  · intro E hE
    rw [DivisorWithCoeffs.coeff_restrictOpen] at hE
    have h1 := coeff_eq_one_of_coeff_ne_zero hXnv hΩ hKcan hKcart hΔB μ hY' hbir hB'
      (fun P' hP' => (hGiff P').2 (Or.elim hP' Or.inl fun h => Or.inr (Or.inl h))) hE
    rw [Finsupp.mem_support_iff]
    change G.coeff (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) ≠ 0
    rw [h1]; exact one_ne_zero
  · intro E hE
    have hEs : E.genericPoint ∈ (P₀'.supp : Set _) :=
      DivisorWithCoeffs.support_subset_supp hE (MMP.Flips.primeDivisor_genericPoint_mem_support E)
    have hpre := coe_supp_subset_preimage_of_isPullback' ((μ ≫ f) ∣_ U₀) hP₀' hEs
    rw [Set.mem_preimage, coe_supp_eq_biUnion'] at hpre
    obtain ⟨Q, hQ, hQs⟩ := Set.mem_iUnion₂.mp hpre
    have hQP : OpenWeilRestriction.primeDivisorMap U₀.ι Q = P := by
      by_contra hne
      have h0 : (Finsupp.single P (1 : ℤ)) (OpenWeilRestriction.primeDivisorMap U₀.ι Q) ≠ 0 := by
        have h := Finsupp.mem_support_iff.mp hQ
        exact h
      exact h0 (by rw [Finsupp.single_apply, if_neg (fun h => hne h.symm)])
    have hcomm : U₀.ι (((μ ≫ f) ∣_ U₀) E.genericPoint) =
        f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) :=
      congrArg (fun φ => φ E.genericPoint) (morphismRestrict_ι (μ ≫ f) U₀)
    have hmem : f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) ∈ (P.support : Set Y) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hQs
      have h2 : U₀.ι (((μ ≫ f) ∣_ U₀) E.genericPoint) ∈
          closure {U₀.ι (AlgebraicGeometry.PrimeDivisor.genericPoint Q)} := by
        refine map_mem_closure U₀.ι.base.hom.continuous hQs ?_
        intro a ha
        rw [Set.mem_singleton_iff] at ha
        subst ha
        exact Set.mem_singleton _
      rw [← hcomm, ← hQP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact h2
    have h1 := hGP (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E)
      (by rw [hΦg]; exact hmem)
    rw [Finsupp.mem_support_iff]
    change G.coeff (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) ≠ 0
    rw [h1]; exact one_ne_zero
  · obtain ⟨E, hEη, hEpos⟩ := exists_primeDivisor_over_primeDivisor (μ ≫ f) hsurjh P U₀ hηU₀ _
      rfl hcart hP₀'
    refine ⟨E, ?_, hEη, hEpos⟩
    have h1 := hGP (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) (by
      rw [hΦg]
      change (μ ≫ f) (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint) ∈ _
      rw [hEη]; exact MMP.Flips.primeDivisor_genericPoint_mem_support P)
    rw [Finsupp.mem_support_iff]
    change G.coeff (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) ≠ 0
    rw [h1]; exact one_ne_zero
  · intro E hE hEY
    obtain ⟨x, hx⟩ := hU₁ne
    have hηU₁ : genericPoint Y ∈ U₁ :=
      ((genericPoint_spec Y).mem_open_set_iff U₁.isOpen).2 ⟨f x, trivial, hx⟩
    exact coeff_le_one_of_isSubLcOver f U₁ hΩ hKcan hKcart hsub μ hY' hbir hB'
      (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) (by
        change f (μ _) ∈ U₁
        rw [hΦg, hEY]
        exact hηU₁)

end MMP.Flips.IsSubLcOverGenericPoint
