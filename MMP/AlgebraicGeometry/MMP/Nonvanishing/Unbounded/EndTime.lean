module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Singularities.HighMultiplicityNotKlt
public import MMP.AlgebraicGeometry.Singularities.KltOneResolution
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderPullback
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.RSupport
public import MMP.AlgebraicGeometry.Singularities.RationalKltPerturbationAmple
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen

/-!
# A coefficient at least one at the end time of an unbounded datum

Let `X` be a smooth complex variety of dimension `n`, with structure morphism `sX : X ⟶ Spec ℂ` and
canonical divisor `K = K_X`. Let `A ≥ 0` be a `ℚ`-divisor and `B ≥ 0` an `ℝ`-divisor on `X`, put
`Δ = A + B` and assume `K_X + Δ` is pseudo-effective. Let `k` be a natural number, `L` an integral
divisor on `X`, `π : Y ⟶ X` a morphism and `D : UnboundedDatum sX n K A B k L π` an unbounded
datum for `(X, Δ, k)` along `π`. Write `m = D.m`, `ε = D.ε`, `x = D.x` and `H = D.H` for its
integer, rational number, closed point and `ℝ`-divisor, so that `0 < ε < m`, `x ∉ Supp A`,
`(1 - ε/m) mult_x H > n`, where `mult_x` is the multiplicity at `x`, and the asymptotic order of
vanishing `σ_E(K_X + Δ)` is `0` for every divisor `E` over `X` whose center contains `x`. For
`t ∈ [0, m]` let `Δ_t = ((m - t)/m) A + B + (t/m) H` and let `Θ_t = D.Θ t` be the crepant boundary
on `Y` with `K_Y + Θ_t = π^*(K_X + Δ_t)`. Put `A' = (ε/m) A`, let `(π^*A')_exc` be the part of
`π^*A'` supported on `π`-exceptional primes, let `N_σ = N_σ(π^*(K_X + Δ))` be the negative part of
Nakayama's σ-decomposition [Nakayama2004], and let `C = D.C ≥ 0`, `F' = D.F' ≥ 0` and `η = D.η > 0`
be the divisors and rational number of `D`. The divisors `Φ_t = D.Φ t`, `N_t = D.N t` and
`Γ_t = D.Γ t` on `Y` are `Φ_t = C + Θ_t⁺ + (π^*A')_exc + η F' - π^*A'`,
`N_t = (t + 1) N_σ + Θ_t⁻ + (π^*A')_exc` and `Γ_t = Φ_t - Φ_t ⊓ N_t`. Then, for `u = m - ε`, some
coefficient of `Γ_u` is at least `1`.

The boundary `Δ_u = (ε/m) A + B + (u/m) H` satisfies `mult_x Δ_u ≥ (u/m) mult_x H > n`, so no open
neighbourhood of `x` makes `(X, Δ_u)` klt. Let `X°` be the complement of the union of the images
`π(F)` of the finitely many prime divisors `F` of `Y` with `coeff_F Θ_u ≥ 1`. If `x ∈ X°`, `π`
restricts to a log resolution of `(X°, Δ_u)` whose crepant boundary has all coefficients `< 1`,
and `(X°, Δ_u)` is klt, which is impossible. So some prime divisor `F` of `Y` with
`coeff_F Θ_u ≥ 1` has `x ∈ π(F)`. Such an `F` is `π`-exceptional or the strict transform of a
component of `Supp(Δ + H)`, so it is a component of the reduced divisor `D.S`, along which `C`
vanishes. Since `x ∉ Supp A`, `π^*A'` and `(π^*A')_exc` vanish along `F`, and since
`σ_F(K_X + Δ) = 0`, so does `N_σ`. Hence `coeff_F N_u = 0` and
`coeff_F Γ_u = coeff_F Φ_u = coeff_F Θ_u + η coeff_F F' ≥ 1`.

## Main results

* `UnboundedDatum.exists_one_le_coeff_Γ`: some coefficient of `D.Γ (D.m - D.ε)` is at least `1`.

## Implementation notes

The time `u = m - ε` is `(D.m : ℝ) - D.ε`. The varieties `X` and `Y` lie in `Scheme.{0}`, and the
dimension `n` of `X` enters through the hypothesis `K.IsCanonicalDivisor sX n`. In [BCHM], `A` is
ample and `(X, Δ)` is log smooth with coefficients at most `1`; here only `A ≥ 0`, `B ≥ 0` (so
`Δ_u ≥ 0`) and the pseudo-effectivity of `K_X + Δ` are assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-! ### Restriction of pull-backs and log resolutions to an open subset -/

/-- A dominant morphism of irreducible schemes restricts to a dominant morphism over a nonempty
open of the target with nonempty preimage. -/
private theorem isDominant_morphismRestrict {X U : Scheme.{u}} [IrreducibleSpace X]
    (π : X ⟶ U) [IsDominant π] (V : U.Opens) [Nonempty (π ⁻¹ᵁ V)] :
    IsDominant (π ∣_ V) := by
  haveI : IsDominant (π ⁻¹ᵁ V).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (π ⁻¹ᵁ V)
  have hc : (π ∣_ V) ≫ V.ι = (π ⁻¹ᵁ V).ι ≫ π := morphismRestrict_ι π V
  haveI : IsDominant ((π ⁻¹ᵁ V).ι ≫ π) := inferInstance
  rw [← hc] at this
  refine ⟨?_⟩
  have hd : DenseRange (V.ι.base ∘ (π ∣_ V).base) := this.denseRange
  rw [DenseRange, (V.ι.isOpenEmbedding.isInducing).dense_iff]
  intro x
  have := hd.closure_range
  rw [Set.range_comp] at this
  rw [this]
  trivial

/-- The pull-back of an `ℝ`-Cartier divisor along `p` restricts to the pull-back along the
restriction of `p` over an open subset. -/
private theorem isRCartierPullback_morphismRestrict {W X : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace W] [CompactSpace X] {p : W ⟶ X} [IsDominant p] (S : X.Opens) [Nonempty S]
    [CompactSpace S] [Nonempty (p ⁻¹ᵁ S)] [CompactSpace (p ⁻¹ᵁ S)] {D : RDivisor X}
    {G : RDivisor W} (hG : MMP.Flips.IsRCartierPullback p D G) :
    MMP.Flips.IsRCartierPullback (p ∣_ S) (DivisorWithCoeffs.restrictOpen S D)
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G) := by
  haveI : IsDominant S.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty S
  haveI : IsDominant (p ⁻¹ᵁ S).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (p ⁻¹ᵁ S)
  haveI : IsDominant (p ∣_ S) := isDominant_morphismRestrict p S
  obtain ⟨hDcc, hGcc⟩ :=
    Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hG
  have hres := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen S hDcc
  have hresW :=
    Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen (p ⁻¹ᵁ S) hGcc
  obtain ⟨Gp, hGp, -⟩ := MMP.Flips.existsUnique_isRCartierPullback (p ∣_ S)
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hres).2
  have h1 : MMP.Flips.IsRCartierPullback ((p ∣_ S) ≫ S.ι) D Gp :=
    (MMP.Flips.IsRCartierPullback.comp_iff hres).mpr hGp
  have h2 : MMP.Flips.IsRCartierPullback ((p ⁻¹ᵁ S).ι ≫ p) D
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G) :=
    (MMP.Flips.IsRCartierPullback.comp_iff hG).mpr hresW
  rw [morphismRestrict_ι] at h1
  rwa [MMP.Flips.IsRCartierPullback.eq _ h1 h2] at hGp

/-- The pull-back of `D` has coefficient zero along a prime divisor lying over a point outside
the support of `D`. -/
private theorem coeff_eq_zero_of_isRCartierPullback_of_notMem_supp {W X : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace W] [CompactSpace X] {p : W ⟶ X} [IsDominant p]
    {D : RDivisor X} {G : RDivisor W} (hG : MMP.Flips.IsRCartierPullback p D G)
    (F : MMP.Mori.PrimeDivisor W) (hF : p F.genericPoint ∉ D.supp) : G.coeff F = 0 := by
  let S : X.Opens := ⟨(D.supp : Set X)ᶜ, D.supp.isClosed.isOpen_compl⟩
  have hFS : p F.genericPoint ∈ S := hF
  haveI : Nonempty S := ⟨⟨_, hFS⟩⟩
  haveI : IsNoetherian X := {}
  haveI : IsNoetherian W := {}
  haveI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace S.ι
  haveI : Nonempty (p ⁻¹ᵁ S) := ⟨⟨F.genericPoint, hFS⟩⟩
  haveI : CompactSpace (p ⁻¹ᵁ S) := QuasiCompact.compactSpace_of_compactSpace (p ∣_ S)
  have hres := isRCartierPullback_morphismRestrict S hG
  have hD0 : DivisorWithCoeffs.restrictOpen S D = 0 := by
    refine DivisorWithCoeffs.ext' fun Q => ?_
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    by_contra hne
    have hsub := DivisorWithCoeffs.support_subset_supp hne
    have hgen : (OpenWeilRestriction.primeDivisorMap S.ι Q).genericPoint ∈
        (OpenWeilRestriction.primeDivisorMap S.ι Q).support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have h2 := hsub hgen
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap] at h2
    exact Q.genericPoint.2 h2
  have hzero : MMP.Flips.IsRCartierPullback (p ∣_ S) (DivisorWithCoeffs.restrictOpen S D) 0 := by
    rw [hD0]
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp,
      fun j => Fin.elim0 j, by simp⟩
  haveI : IsDominant (p ∣_ S) := isDominant_morphismRestrict p S
  have hG0 := MMP.Flips.IsRCartierPullback.eq (p ∣_ S) hres hzero
  obtain ⟨Q, hQ⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (p ⁻¹ᵁ S).ι F).2
    (by rw [Scheme.Opens.range_ι]; exact hFS)
  have := congrArg (fun T : RDivisor (p ⁻¹ᵁ S) => T.coeff Q) hG0
  simp only [DivisorWithCoeffs.coeff_restrictOpen, hQ] at this
  simpa using this

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_birationalInverseTransform_of_map_eq' {k : Type} [Field k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety k sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D).coeff E = D.coeff P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q' = some E →
        Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

/-- A point of an open subscheme of a scheme locally of finite type over a field which is closed in
the open subscheme is closed in the scheme. -/
private theorem isClosed_singleton_ι {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] (U : X.Opens) {x : (U : Scheme.{0})}
    (hx : IsClosed ({x} : Set (U : Scheme.{0}))) : IsClosed ({U.ι x} : Set X) := by
  have := LocallyOfFiniteType.jacobsonSpace sX
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  have h1 : ({U.ι x} : Set X) = U.ι '' {x} := by simp
  rw [h1]
  exact (hx.isLocallyClosed).image U.ι.isOpenEmbedding.toIsInducing
    U.ι.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- The restriction of a (reduced) snc divisor to an open subscheme is snc. -/
private theorem isSNCDivisor_restrictOpen {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] {S : Divisor X} (hS : IsSNCDivisor sX S) (U : X.Opens) :
    IsSNCDivisor (U.ι ≫ sX) (S.restrictOpen U) := by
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
      (hS.2.2 _ (isClosed_singleton_ι sX U hp))

/-- The restriction of a log resolution over an open subset. -/
private theorem isLogResolution_restrictOpen {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [AlgebraicGeometry.IsVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : Y ⟶ X} {R Δ : RDivisor X} (hres : MMP.Flips.IsLogResolution sX R π)
    (hRΔ : ∀ Q, R Q ≠ 0 ↔ Δ Q ≠ 0) (U : X.Opens) [Nonempty U] [CompactSpace U]
    (hbd : IsBoundary (Δ.restrictOpen U)) :
    MMP.Flips.IsLogResolution (U.ι ≫ sX) (Δ.restrictOpen U) (π ∣_ U) := by
  classical
  obtain ⟨hlv, hYvar, hYsm, hfp, hfb, G, hG01, hGiff, hGsnc⟩ := hres
  have hX : IsNormalVariety ℂ sX := hlv.isNormalVariety
  have hY : IsNormalVariety ℂ (π ≫ sX) := ⟨hYvar, inferInstance⟩
  haveI := hfp
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (π ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsDominant π := hfb.isDominant
  haveI : IsNoetherian X := {}
  haveI : IsNoetherian Y := {}
  haveI : Nonempty (π ⁻¹ᵁ U) := by
    have hVset : (U : Set X).Nonempty := ⟨_, (Classical.arbitrary U).2⟩
    obtain ⟨x, hx⟩ := (inferInstance : IsDominant π).denseRange.exists_mem_open U.isOpen hVset
    exact ⟨⟨x, hx⟩⟩
  haveI : CompactSpace (π ⁻¹ᵁ U) := QuasiCompact.compactSpace_of_compactSpace (π ∣_ U)
  have hcomm : (π ∣_ U) ≫ U.ι = (π ⁻¹ᵁ U).ι ≫ π := morphismRestrict_ι π U
  have hVs : (π ∣_ U) ≫ U.ι ≫ sX = (π ⁻¹ᵁ U).ι ≫ π ≫ sX := by
    rw [← Category.assoc, hcomm, Category.assoc]
  have hXU : IsNormalVariety ℂ (U.ι ≫ sX) := hX.restrictOpen U
  have hYV : IsNormalVariety ℂ ((π ⁻¹ᵁ U).ι ≫ π ≫ sX) := hY.restrictOpen (π ⁻¹ᵁ U)
  have hYV' : IsNormalVariety ℂ ((π ∣_ U) ≫ U.ι ≫ sX) := by rw [hVs]; exact hYV
  have hfb' := isBirationalMorphism_morphismRestrict hfb U
  obtain ⟨n, hn⟩ := Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim sX
  refine ⟨⟨hXU, hbd⟩, hYV'.1, ?_, inferInstance, hfb', G.restrictOpen (π ⁻¹ᵁ U), ?_, ?_, ?_⟩
  · rw [hVs]; exact MMP.Threefold.Resolution.isSmoothScheme_ι ℂ hYsm _
  · intro P
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hG01 _
  · intro P
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    set P' := OpenWeilRestriction.primeDivisorMap (π ⁻¹ᵁ U).ι P with hP'
    have hP'gen : P'.genericPoint = (π ⁻¹ᵁ U).ι P.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap _ _
    have hπgen : π P'.genericPoint = U.ι ((π ∣_ U) P.genericPoint) := by
      rw [hP'gen, ← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]
    have hexc : IsExceptionalPrimeDivisor (U.ι ≫ sX) (π ∣_ U) P ↔
        IsExceptionalPrimeDivisor sX π P' := by
      rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
          hXU hYV' hfb' P,
        Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
          hX hY hfb P', hπgen, Helpers_lem_bqp_exceptional_contracted.coheight_openι]
    by_cases hE : IsExceptionalPrimeDivisor sX π P'
    · exact ⟨fun _ => Or.inr (hexc.mpr hE), fun _ => (hGiff P').mpr (Or.inr hE)⟩
    · obtain ⟨Q', hQ'eq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn π hY hfb hE
      have hQ'U : Q'.genericPoint ∈ (U : Set X) := by
        rw [← hQ'eq, hπgen]; exact ((π ∣_ U) P.genericPoint).2
      obtain ⟨Q, hQ⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff U.ι Q').2
        (by rw [Scheme.Opens.range_ι]; exact hQ'U)
      have hQgen : Q.genericPoint = (π ∣_ U) P.genericPoint := by
        apply U.ι.isOpenEmbedding.injective
        have h1 := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι Q
        rw [hQ] at h1
        exact h1.symm.trans (hQ'eq.symm.trans hπgen)
      have e1 := coeff_birationalInverseTransform_of_map_eq' hX R hY hfb P' Q' hQ'eq
      have e2 := coeff_birationalInverseTransform_of_map_eq' hXU (Δ.restrictOpen U) hYV' hfb' P Q
        hQgen.symm
      rw [DivisorWithCoeffs.coeff_restrictOpen, hQ] at e2
      have key : (birationalInverseTransform π hfb R).coeff P' ≠ 0 ↔
          (birationalInverseTransform (π ∣_ U) hfb' (Δ.restrictOpen U)).coeff P ≠ 0 := by
        rw [e1, e2]
        simpa [DivisorWithCoeffs.coeff_apply] using hRΔ Q'
      rw [hGiff P']
      constructor
      · rintro (h | h)
        · exact Or.inl (key.mp h)
        · exact absurd h hE
      · rintro (h | h)
        · exact Or.inl (key.mpr h)
        · exact absurd (hexc.mp h) hE
  · have := isSNCDivisor_restrictOpen (π ≫ sX) hGsnc (π ⁻¹ᵁ U)
    rw [hVs]; exact this

/-! ### Canonical divisors under restriction -/

/-- The divisor of the pull-back `f^*ω` of a nonzero top form along a proper birational morphism
from a smooth variety is a canonical divisor, with push-forward the divisor of `ω`. -/
private theorem form_data_of_form {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hX : IsNormalVariety ℂ sX) (f : Y ⟶ X) [IsProper f] [IsDominant f]
    (hY : IsNormalVariety ℂ (f ≫ sX))
    (hs : IsSmoothScheme (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0) (hn : topologicalKrullDim X = n) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := Y) f.toRationalMap
        (divisorOfForm (pullbackRationalPluriForms sX f ω)) = divisorOfForm ω := by
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hX.1
  haveI : AlgebraicGeometry.IsVariety ℂ (f ≫ sX) := hY.1
  have hbij := hf.functionFieldMap_bijective
  have hdim : topologicalKrullDim Y = n := by
    rw [← hn]
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf).symm
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hτ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f hbij hd hω0
  refine ⟨?_, ?_⟩
  · obtain ⟨K₀, hK₀⟩ := exists_isCanonicalDivisor_of_isSmoothScheme (f ≫ sX) hs hdim
    exact hK₀.of_linearlyEquivalent <| by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hτ0
  · refine Finsupp.ext fun Γ => ?_
    obtain ⟨E, heq, hiso, htr⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf Γ
    rw [htr]
    change E.ordForm (pullbackRationalPluriForms sX f ω) = (divisorOfForm ω).coeff Γ
    rw [MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f hbij hd E Γ heq ω,
      coeff_divisorOfForm]

/-- The divisor of the pull-back of a form depends only on the morphism. -/
private theorem divisorOfForm_pullback_congr {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsIntegral Z] [IsLocallyNoetherian Z] [CompactSpace Z]
    (f g : Z ⟶ X) (h : f = g) [IsDominant f] [IsDominant g] [LocallyOfFiniteType (f ≫ sX)]
    [LocallyOfFiniteType (g ≫ sX)] {n : ℕ} (ω : RationalPluriForms sX n 1) :
    divisorOfForm (pullbackRationalPluriForms sX f ω) =
      divisorOfForm (pullbackRationalPluriForms sX g ω) := by
  subst h
  rfl

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero_aux {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

/-- The coefficient of the boundary along a prime divisor of `X` over `U` is `< 1` when the
crepant boundary has no coefficient `≥ 1` over `U`. -/
private theorem coeff_lt_one_of_genericPoint_mem {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hX : IsNormalVariety ℂ sX) {π : Y ⟶ X} [IsProper π] [IsDominant π]
    [LocallyOfFiniteType (π ≫ sX)] (hY : IsNormalVariety ℂ (π ≫ sX))
    (hfb : IsBirationalMorphism π) {n : ℕ} {σ : RationalTopForms sX n} {Δ : RDivisor X}
    {Θ : RDivisor Y} (hΘ : IsCrepantBoundaryWith sX π σ Δ Θ) (U : X.Opens)
    (hlt : ∀ P : Mori.PrimeDivisor Y, 1 ≤ Θ.coeff P → ∀ y ∈ P.support, π y ∉ U)
    (Q : Mori.PrimeDivisor X) (hQ : Q.genericPoint ∈ (U : Set X)) : Δ.coeff Q < 1 := by
  obtain ⟨E, hE, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hY hfb Q
  have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX π hY.1 hfb hE
  have e := IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hfb hΘ hinv
  by_contra h
  push Not at h
  rw [← e] at h
  have hgen : E.genericPoint ∈ E.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  exact hlt E h _ hgen (by rw [hE]; exact hQ)

/-- **Klt over an open subset from a log resolution.** If `K_Y + Θ = π^*(K_X + Δ)` on a log
resolution of `(X, Δ)` and no component of `Θ` with coefficient `≥ 1` meets the preimage of an
open subset `U`, then `(U, Δ|_U)` is klt. -/
private theorem isKawamataLogTerminal_restrictOpen_of_coeff_lt_one {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)}
    [AlgebraicGeometry.IsVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : Y ⟶ X} [AlgebraicGeometry.IsVariety ℂ (π ≫ sX)] [IsDominant π]
    {R Δ : RDivisor X} (hres : MMP.Flips.IsLogResolution sX R π)
    (hRΔ : ∀ Q, R Q ≠ 0 ↔ Δ Q ≠ 0) (hΔ0 : 0 ≤ Δ)
    {n : ℕ} {σ : RationalTopForms sX n} {Θ : RDivisor Y}
    (hΘ : IsCrepantBoundaryWith sX π σ Δ Θ)
    (hK : (formDivisor sX σ).IsCanonicalDivisor sX n)
    (U : X.Opens) [Nonempty U] [CompactSpace U]
    (hlt : ∀ P : Mori.PrimeDivisor Y, 1 ≤ Θ.coeff P → ∀ y ∈ P.support, π y ∉ U) :
    IsKawamataLogTerminal (U.ι ≫ sX) n ((formDivisor sX σ).restrictOpen U)
      (Δ.restrictOpen U) := by
  classical
  have hres' := hres
  obtain ⟨hlv, hYvar, hYsm, hfp, hfb, G, hG01, hGiff, hGsnc⟩ := hres
  have hX : IsNormalVariety ℂ sX := hlv.isNormalVariety
  have hY : IsNormalVariety ℂ (π ≫ sX) := ⟨hYvar, inferInstance⟩
  haveI := hfp
  haveI : IsNoetherian X := {}
  haveI : IsNoetherian Y := {}
  have hn : topologicalKrullDim X = n := hΘ.1
  have hσ0 : σ ≠ 0 := hΘ.2.1
  have hω0 : σ.toPluriForms sX ≠ 0 := toPluriForms_ne_zero_aux hσ0
  have hΔlt : ∀ Q : Mori.PrimeDivisor X, Q.genericPoint ∈ (U : Set X) → Δ.coeff Q < 1 :=
    coeff_lt_one_of_genericPoint_mem hX hY hfb hΘ U hlt
  have hbd : IsBoundary (Δ.restrictOpen U) := fun Q => by
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    refine ⟨hΔ0 _, (hΔlt _ ?_).le⟩
    have h1 := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι Q
    change (OpenWeilRestriction.primeDivisorMap U.ι Q).genericPoint ∈ (U : Set X)
    rw [h1]
    exact (Q.genericPoint).2
  have hres2 := isLogResolution_restrictOpen hres' hRΔ U hbd
  haveI : Nonempty (π ⁻¹ᵁ U) := by
    have hVset : (U : Set X).Nonempty := ⟨_, (Classical.arbitrary U).2⟩
    obtain ⟨x, hx⟩ := (inferInstance : IsDominant π).denseRange.exists_mem_open U.isOpen hVset
    exact ⟨⟨x, hx⟩⟩
  haveI : CompactSpace (π ⁻¹ᵁ U) := QuasiCompact.compactSpace_of_compactSpace (π ∣_ U)
  have hcomm : (π ∣_ U) ≫ U.ι = (π ⁻¹ᵁ U).ι ≫ π := morphismRestrict_ι π U
  have hVs : (π ∣_ U) ≫ U.ι ≫ sX = (π ⁻¹ᵁ U).ι ≫ π ≫ sX := by
    rw [← Category.assoc, hcomm, Category.assoc]
  have hXU : IsNormalVariety ℂ (U.ι ≫ sX) := hX.restrictOpen U
  have hYV : IsNormalVariety ℂ ((π ⁻¹ᵁ U).ι ≫ π ≫ sX) := hY.restrictOpen (π ⁻¹ᵁ U)
  have hYV' : IsNormalVariety ℂ ((π ∣_ U) ≫ U.ι ≫ sX) := by rw [hVs]; exact hYV
  have hfb' := isBirationalMorphism_morphismRestrict hfb U
  haveI : IsDominant (π ∣_ U) := hfb'.isDominant
  haveI : IsDominant U.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  haveI : IsDominant (π ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  have hs' : IsSmoothScheme ((π ∣_ U) ≫ U.ι ≫ sX) := hres2.2.2.1
  have hnU : topologicalKrullDim U = n :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq hX U).trans hn
  have hnY : topologicalKrullDim Y = n :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (π ≫ sX) hfb).symm.trans hn
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hωU0 := Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero U.ι
    (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective U) hd hω0
  have hKU : divisorOfForm (pullbackRationalPluriForms sX U.ι (σ.toPluriForms sX)) =
      (formDivisor sX σ).restrictOpen U :=
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι U hn (σ.toPluriForms sX)
  obtain ⟨hKVcan, hpush⟩ := form_data_of_form hXU (π ∣_ U) hYV' hs' hfb' hωU0 hnU
  set KV := divisorOfForm (pullbackRationalPluriForms (U.ι ≫ sX) (π ∣_ U)
    (pullbackRationalPluriForms sX U.ι (σ.toPluriForms sX))) with hKVdef
  have hKVeq : KV = (divisorOfForm (pullbackRationalPluriForms sX π (σ.toPluriForms sX))).restrictOpen
      (π ⁻¹ᵁ U) := by
    have hbU := Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective U
    have hbV := Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective (π ⁻¹ᵁ U)
    have h1 := MMP.Flips.pullbackRationalPluriForms_comp U.ι (π ∣_ U) hbU
      hfb'.functionFieldMap_bijective hd (σ.toPluriForms sX)
    have h2 := MMP.Flips.pullbackRationalPluriForms_comp π (π ⁻¹ᵁ U).ι
      hfb.functionFieldMap_bijective hbV hd (σ.toPluriForms sX)
    have h3 := Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι (sX := π ≫ sX) (π ⁻¹ᵁ U) hnY
      (pullbackRationalPluriForms sX π (σ.toPluriForms sX))
    rw [← h3, h2, hKVdef, h1]
    exact divisorOfForm_pullback_congr _ _ hcomm _
  have hpbU := isRCartierPullback_morphismRestrict U hΘ.2.2
  have eA : (Divisor.toRDivisor (formDivisor sX σ) + Δ).restrictOpen U =
      Divisor.toRDivisor ((formDivisor sX σ).restrictOpen U) + Δ.restrictOpen U := by
    refine DivisorWithCoeffs.ext' fun Q => ?_
    simp [DivisorWithCoeffs.coeff_restrictOpen]
  have eB : (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX π
        (σ.toPluriForms sX))) + Θ).restrictOpen (π ⁻¹ᵁ U) =
      Divisor.toRDivisor KV + Θ.restrictOpen (π ⁻¹ᵁ U) := by
    rw [hKVeq]
    refine DivisorWithCoeffs.ext' fun Q => ?_
    simp [DivisorWithCoeffs.coeff_restrictOpen]
  rw [eA, eB] at hpbU
  have hKΔU := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hpbU).1
  have hpush' : RationalMap.transformDivisor (X := π ⁻¹ᵁ U) (π ∣_ U).toRationalMap KV =
      (formDivisor sX σ).restrictOpen U := hpush.trans hKU
  have hlt' : ∀ P : Mori.PrimeDivisor (π ⁻¹ᵁ U), (Θ.restrictOpen (π ⁻¹ᵁ U)).coeff P < 1 := by
    intro P
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    by_contra h
    push Not at h
    have hgen : (OpenWeilRestriction.primeDivisorMap (π ⁻¹ᵁ U).ι P).genericPoint =
        (π ⁻¹ᵁ U).ι P.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap _ _
    have hmem : (OpenWeilRestriction.primeDivisorMap (π ⁻¹ᵁ U).ι P).genericPoint ∈
        (OpenWeilRestriction.primeDivisorMap (π ⁻¹ᵁ U).ι P).support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    refine hlt _ h _ hmem ?_
    rw [hgen]
    exact (P.genericPoint).2
  exact IsLogResolution.isKawamataLogTerminal_of_forall_coeff_lt_one hres2 (hK.restrictOpen hX U)
    hKΔU hKVcan hpush' hpbU hlt'

/-! ### Multiplicity at a point -/

private theorem multiplicityAt_nonneg' {X : Scheme} {D : RDivisor X} (hD : 0 ≤ D) (x : X) :
    0 ≤ D.multiplicityAt x := by
  unfold DivisorWithCoeffs.multiplicityAt
  refine Finset.sum_nonneg fun P _ => ?_
  exact nsmul_nonneg (hD P) _

private theorem multiplicityAt_mono' {X : Scheme} {D D' : RDivisor X} (h : D ≤ D') (x : X) :
    D.multiplicityAt x ≤ D'.multiplicityAt x := by
  have h1 : D' = D + (D' - D) := by abel
  have := multiplicityAt_nonneg' (D := D' - D) (sub_nonneg.mpr h) x
  rw [h1, DivisorWithCoeffs.multiplicityAt_add]
  linarith [DivisorWithCoeffs.multiplicityAt_add D (D' - D) x, show D + (D' - D) = D' by abel]

private theorem multiplicityAt_smul' {X : Scheme} {c : ℝ} (hc : 0 < c) (D : RDivisor X) (x : X) :
    (c • D).multiplicityAt x = c * D.multiplicityAt x := by
  unfold DivisorWithCoeffs.multiplicityAt
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  have hs : (c • D).support = D.support := Finsupp.support_smul_eq hc.ne'
  rw [hs]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp [nsmul_eq_mul]
  ring

/-! ### The coefficient of `D.Γ (D.m - D.ε)` along a component over `D.x` -/

section Main

variable {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X}
    {π : Y ⟶ X} [AlgebraicGeometry.IsVariety ℂ (π ≫ sX)] [IsDominant π]

/-- If a prime divisor `F` of `Y` contains a point lying over `D.x` and the coefficient of
`D.Θ (D.m - D.ε)` along `F` is at least `1`, then so is the coefficient of `D.Γ (D.m - D.ε)`. -/
private theorem UnboundedDatum.one_le_coeff_Γ_of_one_le_coeff_Θ
    (hA0 : 0 ≤ A) (hB : 0 ≤ B)
    (hpsef : (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).IsPseudoEffectiveOver sX)
    (D : UnboundedDatum sX n K A B k L π) {F : Mori.PrimeDivisor Y} {y : Y}
    (hy : y ∈ F.support) (hyx : π y = D.x)
    (hF : 1 ≤ (D.Θ ((D.m : ℝ) - D.ε)).coeff F) :
    1 ≤ (D.Γ ((D.m : ℝ) - D.ε)).coeff F := by
  classical
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hεpos : (0 : ℝ) < (D.ε : ℝ) := by exact_mod_cast D.ε_pos
  have hεlt : (D.ε : ℝ) < D.m := by exact_mod_cast D.ε_lt_m
  have hut : ((D.m : ℝ) - D.ε) ∈ Set.Icc (0 : ℝ) D.m := ⟨by linarith, by linarith⟩
  have hX : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hY : IsNormalVariety ℂ (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  have hΘ := D.isCrepantBoundaryWith_Θ _ hut
  have hn : topologicalKrullDim X = n := hΘ.1
  have hxcl : D.x ∈ closure {π F.genericPoint} := by
    have hyF : y ∈ closure {F.genericPoint} := by
      rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact hy
    have := image_closure_subset_closure_image π.continuous ⟨y, hyF, hyx⟩
    rwa [Set.image_singleton] at this
  have hz : π F.genericPoint ∉
      (((D.ε : ℝ) / D.m) • QDivisor.toRDivisor A).supp := by
    intro hz
    obtain ⟨E, hE, hzE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hz
    have hxE : D.x ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hzE ⊢
      exact closure_minimal (Set.singleton_subset_iff.mpr hzE) isClosed_closure hxcl
    have hAE : A.coeff E ≠ 0 := by
      intro h0
      apply hE
      change ((D.ε : ℝ) / D.m) * ((A E : ℚ) : ℝ) = 0
      have : A E = 0 := h0
      rw [this]; simp
    exact D.x_notMem_supp (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, hAE, hxE⟩)
  have hpA : D.pullbackA'.coeff F = 0 :=
    coeff_eq_zero_of_isRCartierPullback_of_notMem_supp D.isRCartierPullback_pullbackA' F hz
  have hpAE : D.pullbackA'Exc F = 0 := by
    rw [D.pullbackA'Exc_eq, Finsupp.filter_apply]
    split_ifs
    · exact hpA
    · rfl
  have hsm : IsSmoothScheme (π ≫ sX) := by
    obtain ⟨-, -, hYsm, -⟩ := D.isLogResolution
    exact hYsm
  have hNσ : D.Nσ.coeff F = 0 := by
    haveI : Smooth (π ≫ sX) := IsSmoothScheme.smooth hsm
    haveI : IsSmoothVariety ℂ (π ≫ sX) := ⟨⟩
    set E := DivisorOver.ofPrimeDivisor ℂ hY F with hE
    have hσ := DivisorOver.sigma_of_isRCartierPullback D.isGrothendieckProjective_comp
      D.isBirationalMorphism hpsef D.isRCartierPullback_pullbackKΔ E
    have hcen : D.x ∈ ((IsPair.compDivisorOver π hY
        D.isBirationalMorphism E).center : Set X) := by
      have hv : (IsPair.compDivisorOver π hY
          D.isBirationalMorphism E).valuation =
          (⟨Y, π, hY, D.isBirationalMorphism, F⟩ : DivisorOver ℂ sX).valuation := by
        rw [IsPair.valuation_compDivisorOver]
        have hEv : E.valuation = F.divisorialValuation := Valuation.ext fun φ => by
          change F.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
          rw [functionFieldMap_id_apply]
        rw [hEv]
        rfl
      have hgen := MMP.Threefold.Mori.ModelIndependence.center_eq_of_valuation_eq hX hv
      rw [DivisorOver.center_eq_closure_genericPoint, hgen]
      exact hxcl
    have h0 := D.sigma_eq_zero _ hcen
    have h1 := D.isSigmaNegativePart_Nσ.ofReal_coeff F
    rw [hσ, h0] at h1
    have h2 := ENNReal.ofReal_eq_zero.mp h1
    exact le_antisymm h2 (D.isSigmaNegativePart_Nσ.nonneg F)
  have hS1 : D.S.coeff F = 1 := by
    rw [D.coeff_S_eq_one_iff F]
    by_cases hex : IsExceptionalPrimeDivisor sX π F
    · exact Or.inr hex
    · left
      obtain ⟨P, hPeq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn π hY
        D.isBirationalMorphism hex
      have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX π hY.1
        D.isBirationalMorphism hPeq
      have e1 := IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY
        D.isBirationalMorphism hΘ hinv
      have e3 := coeff_birationalInverseTransform_of_map_eq' hX
        (Divisor.toRDivisor (MMP.Intersection.reducedDivisor
          (QDivisor.toRDivisor A + B + D.H))) hY D.isBirationalMorphism F P hPeq
      rw [e3]
      have hA0' : (0 : ℝ) ≤ (A P : ℝ) := by exact_mod_cast hA0 P
      have hB0 : 0 ≤ B P := hB P
      have hH0 : 0 ≤ D.H P := D.H_nonneg P
      have hcoef : ((((D.m : ℝ) - ((D.m : ℝ) - D.ε)) / D.m) • QDivisor.toRDivisor A + B +
          (((D.m : ℝ) - D.ε) / D.m) • D.H) P =
          ((D.m : ℝ) - ((D.m : ℝ) - D.ε)) / D.m * (A P : ℝ) + B P +
            ((D.m : ℝ) - D.ε) / D.m * D.H P := rfl
      have e1' : (D.Θ ((D.m : ℝ) - D.ε)) F = ((D.m : ℝ) - ((D.m : ℝ) - D.ε)) / D.m * (A P : ℝ)
          + B P + ((D.m : ℝ) - D.ε) / D.m * D.H P := e1.trans hcoef
      by_cases hmem : P ∈ (QDivisor.toRDivisor A + B + D.H).support
      · have h1' := MMP.Intersection.coeff_reducedDivisorOf
          (QDivisor.toRDivisor A + B + D.H).support P
        change (((MMP.Intersection.reducedDivisorOf
            (QDivisor.toRDivisor A + B + D.H).support).coeff P : ℤ) : ℝ) ≠ 0
        rw [h1', if_pos hmem]
        norm_num
      · exfalso
        have hz : (QDivisor.toRDivisor A + B + D.H) P = 0 := Finsupp.notMem_support_iff.mp hmem
        have hAc : (QDivisor.toRDivisor A) P = (A P : ℝ) := rfl
        have hz' : (A P : ℝ) + B P + D.H P = 0 := by
          have := hz
          simp only [Finsupp.coe_add, Pi.add_apply] at this
          rw [hAc] at this
          exact this
        have hAz : (A P : ℝ) = 0 := by linarith
        have hBz : B P = 0 := by linarith
        have hHz : D.H P = 0 := by linarith
        have hΘ0 : (D.Θ ((D.m : ℝ) - D.ε)) F = 0 := by rw [e1', hAz, hBz, hHz]; ring
        have : (D.Θ ((D.m : ℝ) - D.ε)).coeff F = 0 := hΘ0
        linarith
  have hC : D.C F = 0 := by
    have h0 : D.C'.coeff F = 0 := D.coeff_C'_eq_zero_of_coeff_S F hS1
    rw [D.C_eq]
    change ((D.c : ℝ))⁻¹ * ((D.C'.coeff F : ℤ) : ℝ) = 0
    rw [h0]; simp
  have hF'0 : (0 : ℝ) ≤ ((D.F'.coeff F : ℤ) : ℝ) := by
    have := D.F'_nonneg F
    exact_mod_cast this
  have hηpos : (0 : ℝ) < (D.η : ℝ) := by exact_mod_cast D.η_pos
  have hΘF : (D.Θ ((D.m : ℝ) - D.ε)) F = (D.Θ ((D.m : ℝ) - D.ε)).coeff F := rfl
  have hΦ : 1 ≤ D.Φ ((D.m : ℝ) - D.ε) F := by
    rw [D.Φ_eq, Finsupp.add_apply, hC, D.R_eq, zero_add]
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      posPart_def, Finsupp.sup_apply, Finsupp.coe_zero, Pi.zero_apply]
    have hpA' : D.pullbackA' F = 0 := hpA
    rw [hpAE, hpA']
    have h1 : ((D.F' : Divisor Y).toRDivisor) F = ((D.F'.coeff F : ℤ) : ℝ) := rfl
    rw [h1]
    have := mul_nonneg hηpos.le hF'0
    rw [← hΘF] at hF
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (D.Θ ((D.m : ℝ) - D.ε)) F)]
    linarith
  have hN : D.N ((D.m : ℝ) - D.ε) F = 0 := by
    rw [D.N_eq]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, negPart_def, Finsupp.sup_apply,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.neg_apply]
    have hNσ' : D.Nσ F = 0 := hNσ
    rw [hNσ', hpAE]
    rw [← hΘF] at hF
    rw [max_eq_right (by linarith : -(D.Θ ((D.m : ℝ) - D.ε)) F ≤ 0)]
    simp
  have hΓ : (D.Γ ((D.m : ℝ) - D.ε)).coeff F = D.Φ ((D.m : ℝ) - D.ε) F := by
    rw [DivisorWithCoeffs.coeff_apply, D.Γ_eq, Finsupp.sub_apply, Finsupp.inf_apply, hN]
    rw [inf_of_le_right (by linarith)]
    simp
  rw [hΓ]
  exact hΦ

end Main

/-- Let `X` be a smooth complex variety with canonical divisor `K` of dimension `n`, let `A ≥ 0`
and `B ≥ 0` with `K + A + B` pseudo-effective, and let `D` be an unbounded datum for
`(X, A + B, k)` along `π : Y ⟶ X`. Then some coefficient of `D.Γ (D.m - D.ε)` is at least `1`. -/
@[mmp "lem_bnv_unbounded_end"]
public theorem UnboundedDatum.exists_one_le_coeff_Γ {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X}
    {π : Y ⟶ X} [AlgebraicGeometry.IsVariety ℂ (π ≫ sX)] [IsDominant π]
    (hK : K.IsCanonicalDivisor sX n) (hA0 : 0 ≤ A) (hB : 0 ≤ B)
    (hpsef : (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).IsPseudoEffectiveOver sX)
    (D : UnboundedDatum sX n K A B k L π) :
    ∃ P : Mori.PrimeDivisor Y, 1 ≤ (D.Γ ((D.m : ℝ) - D.ε)).coeff P := by
  classical
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hεpos : (0 : ℝ) < (D.ε : ℝ) := by exact_mod_cast D.ε_pos
  have hεlt : (D.ε : ℝ) < D.m := by exact_mod_cast D.ε_lt_m
  have hut : ((D.m : ℝ) - D.ε) ∈ Set.Icc (0 : ℝ) D.m := ⟨by linarith, by linarith⟩
  suffices h : ∃ F : Mori.PrimeDivisor Y, 1 ≤ (D.Θ ((D.m : ℝ) - D.ε)).coeff F ∧
      ∃ y ∈ F.support, π y = D.x by
    obtain ⟨F, hF, y, hy, hyx⟩ := h
    exact ⟨F, UnboundedDatum.one_le_coeff_Γ_of_one_le_coeff_Θ hA0 hB hpsef D hy hyx hF⟩
  by_contra hcon
  push Not at hcon
  have hX : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hY : IsNormalVariety ℂ (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  let 𝒢 : Finset (Mori.PrimeDivisor Y) :=
    (D.Θ ((D.m : ℝ) - D.ε)).support.filter fun P => 1 ≤ (D.Θ ((D.m : ℝ) - D.ε)).coeff P
  let Z : Set X := ⋃ P ∈ 𝒢, π '' (P.support : Set Y)
  have hZ : IsClosed Z := by
    refine isClosed_biUnion_finset fun P _ => ?_
    refine π.isClosedMap _ ?_
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isClosed_closure
  let U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hmemG : ∀ P : Mori.PrimeDivisor Y, 1 ≤ (D.Θ ((D.m : ℝ) - D.ε)).coeff P → P ∈ 𝒢 := by
    intro P hP
    refine Finset.mem_filter.mpr ⟨?_, hP⟩
    rw [Finsupp.mem_support_iff]
    intro h0
    have : (D.Θ ((D.m : ℝ) - D.ε)).coeff P = 0 := h0
    linarith
  have hxU : D.x ∈ U := by
    intro hxZ
    obtain ⟨P, hP, y, hy, hyx⟩ := Set.mem_iUnion₂.mp hxZ
    exact hcon P (Finset.mem_filter.mp hP).2 y hy hyx
  have hlt : ∀ P : Mori.PrimeDivisor Y, 1 ≤ (D.Θ ((D.m : ℝ) - D.ε)).coeff P →
      ∀ y ∈ P.support, π y ∉ U := by
    intro P hP y hy hyU
    exact hyU (Set.mem_iUnion₂.mpr ⟨P, hmemG P hP, y, hy, rfl⟩)
  haveI : Nonempty U := ⟨⟨D.x, hxU⟩⟩
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace U.ι
  have hΘ := D.isCrepantBoundaryWith_Θ _ hut
  set Δu : RDivisor X := (((D.m : ℝ) - ((D.m : ℝ) - D.ε)) / D.m) • QDivisor.toRDivisor A + B +
    (((D.m : ℝ) - D.ε) / D.m) • D.H with hΔu
  have hΔcoeff : ∀ Q, Δu Q = (D.ε : ℝ) / D.m * (A Q : ℝ) + B Q +
      (1 - (D.ε : ℝ) / D.m) * D.H Q := by
    intro Q
    have : Δu Q = ((D.m : ℝ) - ((D.m : ℝ) - D.ε)) / D.m * (A Q : ℝ) + B Q +
        ((D.m : ℝ) - D.ε) / D.m * D.H Q := rfl
    rw [this]
    field_simp
    ring
  have hapos : (0 : ℝ) < (D.ε : ℝ) / D.m := div_pos hεpos hmpos
  have hbpos : (0 : ℝ) < 1 - (D.ε : ℝ) / D.m := by
    rw [sub_pos, div_lt_one hmpos]; exact hεlt
  have hΔ0 : 0 ≤ Δu := by
    intro Q
    rw [hΔcoeff]
    have h1 : (0 : ℝ) ≤ (A Q : ℝ) := by exact_mod_cast hA0 Q
    have h2 : 0 ≤ B Q := hB Q
    have h3 : 0 ≤ D.H Q := D.H_nonneg Q
    change 0 ≤ _
    positivity
  have hRΔ : ∀ Q, (Divisor.toRDivisor (MMP.Intersection.reducedDivisor
      (QDivisor.toRDivisor A + B + D.H))) Q ≠ 0 ↔ Δu Q ≠ 0 := by
    intro Q
    have h1 : (0 : ℝ) ≤ (A Q : ℝ) := by exact_mod_cast hA0 Q
    have h2 : 0 ≤ B Q := hB Q
    have h3 : 0 ≤ D.H Q := D.H_nonneg Q
    have hRQ : (Divisor.toRDivisor (MMP.Intersection.reducedDivisor
        (QDivisor.toRDivisor A + B + D.H))) Q ≠ 0 ↔
        Q ∈ (QDivisor.toRDivisor A + B + D.H).support := by
      have h1' := MMP.Intersection.coeff_reducedDivisorOf
        (QDivisor.toRDivisor A + B + D.H).support Q
      change (((MMP.Intersection.reducedDivisorOf
          (QDivisor.toRDivisor A + B + D.H).support).coeff Q : ℤ) : ℝ) ≠ 0 ↔ _
      rw [h1']
      by_cases h : Q ∈ (QDivisor.toRDivisor A + B + D.H).support <;> simp [h]
    rw [hRQ, Finsupp.mem_support_iff, hΔcoeff]
    have e1 : (QDivisor.toRDivisor A + B + D.H) Q = (A Q : ℝ) + B Q + D.H Q := rfl
    rw [e1]
    constructor
    · intro h h0
      apply h
      have ha : (D.ε : ℝ) / D.m * (A Q : ℝ) = 0 := by
        have := mul_nonneg hapos.le h1
        have := mul_nonneg hbpos.le h3
        linarith
      have hb : (1 - (D.ε : ℝ) / D.m) * D.H Q = 0 := by
        have := mul_nonneg hapos.le h1
        have := mul_nonneg hbpos.le h3
        linarith
      have hA' : (A Q : ℝ) = 0 := (mul_eq_zero.mp ha).resolve_left hapos.ne'
      have hH' : D.H Q = 0 := (mul_eq_zero.mp hb).resolve_left hbpos.ne'
      have hB' : B Q = 0 := by
        have := mul_nonneg hapos.le h1
        have := mul_nonneg hbpos.le h3
        linarith
      rw [hA', hB', hH']; ring
    · intro h h0
      apply h
      have hA' : (A Q : ℝ) = 0 := by linarith
      have hB' : B Q = 0 := by linarith
      have hH' : D.H Q = 0 := by linarith
      rw [hA', hB', hH']; ring
  have hK' : (formDivisor sX D.σ).IsCanonicalDivisor sX n := by
    rw [D.formDivisor_σ]; exact hK
  have hklt := isKawamataLogTerminal_restrictOpen_of_coeff_lt_one
    (R := Divisor.toRDivisor (MMP.Intersection.reducedDivisor
      (QDivisor.toRDivisor A + B + D.H))) (Δ := Δu) D.isLogResolution hRΔ hΔ0 hΘ hK' U hlt
  rw [D.formDivisor_σ] at hklt
  have hmult : (n : ℝ) < Δu.multiplicityAt D.x := by
    have hle : (1 - (D.ε : ℝ) / D.m) • D.H ≤ Δu := by
      intro Q
      rw [hΔcoeff]
      have h1 : (0 : ℝ) ≤ (A Q : ℝ) := by exact_mod_cast hA0 Q
      have h2 : 0 ≤ B Q := hB Q
      have := mul_nonneg hapos.le h1
      change (1 - (D.ε : ℝ) / D.m) * D.H Q ≤ _
      linarith
    have h1 := multiplicityAt_mono' hle D.x
    rw [multiplicityAt_smul' hbpos] at h1
    exact lt_of_lt_of_le D.lt_one_sub_mul_multiplicityAt_H h1
  exact not_isKawamataLogTerminal_restrictOpen_of_lt_multiplicityAt hΔ0 D.isClosed_x hmult U
    hxU (K.restrictOpen U) hklt

end MMP.BCHM

end
