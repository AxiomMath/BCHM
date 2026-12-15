module

public import MMP.AlgebraicGeometry.Singularities.Dlt.GenericLogSmoothCriterion
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SegmentNonKltCentres
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentreCoefficients
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentreStratum
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.StratumExtraComponent
public import MMP.AlgebraicGeometry.Singularities.Dlt.DltLogCanonical
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion

/-!
# Convex combinations of a log canonical and a dlt boundary

Let `(X, Θ₁)` be a log canonical pair and `(X, Θ₂)` a divisorially log terminal pair, both
computed with the same canonical divisor `K_X`, such that every component of `⌊Θ₂⌋` has
coefficient `1` in `Θ₁`. For `0 < t ≤ 1` the pair `(X, Θₜ)` with `Θₜ = (1 - t) Θ₁ + t Θ₂` is
again dlt. Log discrepancies are affine along the segment, so `(X, Θₜ)` is lc and every non-klt
centre of `(X, Θₜ)` is a non-klt centre of `(X, Θ₂)`; near the generic point of such a centre
`(X, Θ₂)` is log smooth, and the components of `Θ₁` through the centre are among the components
of `⌊Θ₂⌋` through it, so `(X, Θₜ)` is log smooth there too.

## Main results

* `BCHM.IsDivisoriallyLogTerminal.one_sub_smul_add_smul`: `(X, (1 - t) Θ₁ + t Θ₂)` is dlt.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k` over a perfect field
`k`; [BCHM] works over `k = ℂ`. Log canonicity of `(X, Θ₁)` is `Flips.IsLogCanonical`,
computed with a canonical divisor `K` of dimension `n`, and `K + Θ₂` is assumed `ℝ`-Cartier for
the same `K`, as in [BCHM], where `K_X` is one fixed canonical divisor.

Since `Θ₂` is a boundary, the components of `⌊Θ₂⌋` are exactly the prime divisors of
coefficient `1` in `Θ₂`; the hypothesis on `⌊Θ₂⌋` is stated in that form.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

section Copies

/-- Smoothness of an open subscheme. -/
private theorem isSmoothScheme_restrictOpen_iff (V : X.Opens) :
    IsSmoothScheme (V.ι ≫ sX) ↔ V ≤ Mori.smoothLocus sX := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  unfold IsSmoothScheme
  rw [smoothLocus_eq_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq,
    ← smoothLocus_eq_smoothLocus]
  constructor
  · intro h x hx
    have : (⟨x, hx⟩ : V) ∈ V.ι ⁻¹ᵁ Mori.smoothLocus sX := h ▸ trivial
    exact this
  · intro h
    exact eq_top_iff.2 fun x _ => h x.2

/-- The restriction of a log pair to a nonempty open subscheme is a log pair. -/
private theorem isLogPair_restrictOpen' {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (U : X.Opens)
    [Nonempty U] : IsLogPair (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  have hX := hΔ.isNormalVariety
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  obtain ⟨n, K, hK, m, r, L, hLc, hsum⟩ := hΔ.exists_isCanonicalDivisor
  refine ⟨hX.restrictOpen U, fun P => ?_, n, K.restrictOpen U, hK.restrictOpen hX U, m, r,
    fun j => (L j).restrictOpen U,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc j) U, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hΔ.isEffective _
  · ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    have h1 : ∀ Q : MMP.Mori.PrimeDivisor X,
        (∑ j, r j • (L j).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * ((L j).coeff Q : ℝ) := fun Q => coeff_sum_smul_toRDivisor r L Q
    have h2 : ∀ Q : MMP.Mori.PrimeDivisor U.toScheme,
        (∑ j, r j • ((L j).restrictOpen U).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * (((L j).restrictOpen U).coeff Q : ℝ) := fun Q =>
      coeff_sum_smul_toRDivisor r (fun j => (L j).restrictOpen U) Q
    rw [h1] at key
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen] at key ⊢
    exact key

private theorem isClosed_support'' (P : Mori.PrimeDivisor X) : IsClosed (P.support : Set X) := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact isClosed_closure

end Copies

section Local

/-- Log smoothness of `(O, Θ|_O)` from log smoothness of `(U, Θ'|_U)` for `O ⊆ U` when `Θ` and
`Θ'` have the same prime components meeting `O`. -/
private theorem isLogSmooth_restrictOpen_of_support {Θ Θ' : RDivisor X}
    (hΘ : IsLogPair sX Θ) (U O : X.Opens) [Nonempty O] (hOU : O ≤ U)
    (hU : IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Θ'))
    (hsupp : ∀ P : Mori.PrimeDivisor X, (∃ y ∈ O, y ∈ P.support) →
      (Θ.coeff P ≠ 0 ↔ Θ'.coeff P ≠ 0)) :
    IsLogSmooth (O.ι ≫ sX) (DivisorWithCoeffs.restrictOpen O Θ) := by
  classical
  refine ⟨isLogPair_restrictOpen' hΘ O, ?_, ?_⟩
  · rw [isSmoothScheme_restrictOpen_iff]
    intro x hx
    exact (isSmoothScheme_restrictOpen_iff U).mp hU.isSmoothScheme (hOU hx)
  · have hS : MMP.Intersection.IsReducedEffective (MMP.Intersection.reducedDivisor Θ') := by
      intro P
      unfold MMP.Intersection.reducedDivisor
      rw [MMP.Intersection.coeff_reducedDivisorOf]
      by_cases h : P ∈ Θ'.support <;> simp [h]
    have h1 := isSNCDivisor_restrictOpen_of_forall_mem (sX := sX) hS {U} O
      (fun x hx => ⟨U, rfl, hOU hx⟩) (fun U' hU' => by
        rw [Set.mem_singleton_iff] at hU'
        subst hU'
        have := hU.isSNCDivisor
        rwa [MMP.Intersection.reducedDivisor_restrictOpen] at this)
    have heq : (MMP.Intersection.reducedDivisor Θ).restrictOpen O =
        (MMP.Intersection.reducedDivisor Θ').restrictOpen O := by
      ext G
      set P := OpenWeilRestriction.primeDivisorMap O.ι G with hP
      have hmem : P.genericPoint ∈ O := by
        rw [hP, OpenWeilRestriction.genericPoint_primeDivisorMap]
        exact G.genericPoint.2
      have hiff := hsupp P ⟨P.genericPoint, hmem, MMP.Flips.primeDivisor_genericPoint_mem_support P⟩
      rw [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_restrictOpen]
      unfold MMP.Intersection.reducedDivisor
      rw [MMP.Intersection.coeff_reducedDivisorOf, MMP.Intersection.coeff_reducedDivisorOf]
      simp only [Finsupp.mem_support_iff]
      exact if_congr hiff rfl rfl
    rw [MMP.Intersection.reducedDivisor_restrictOpen, heq]
    exact h1

/-- The coefficients of a convex combination of two divisors. -/
private theorem coeff_one_sub_smul_add_smul (Θ₁ Θ₂ : RDivisor X) (t : ℝ)
    (P : Mori.PrimeDivisor X) :
    ((1 - t) • Θ₁ + t • Θ₂).coeff P = (1 - t) * Θ₁.coeff P + t * Θ₂.coeff P := by
  simp [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul]

/-- A prime divisor contains the closure of a point `η` iff it contains `η`. -/
private theorem subset_support_iff_mem_of_isGenericPoint {W : Set X} {η : X}
    (hη : IsGenericPoint η W) (Q : Mori.PrimeDivisor X) : W ⊆ Q.support ↔ η ∈ Q.support := by
  refine ⟨fun h => h hη.mem, fun h => ?_⟩
  rw [← hη.def]
  exact closure_minimal (Set.singleton_subset_iff.2 h) (isClosed_support'' Q)

/-- Near the generic point of `W`, `(X, (1 - t) Θ₁ + t Θ₂)` is log smooth, as soon as `(X, Θ₂)`
is log smooth on a neighbourhood `U` of that point and every component of `Supp Θ₁` through `W` is
a component of `Supp Θ₂`. -/
private theorem exists_isLogSmooth_combination {Θ₁ Θ₂ : RDivisor X} {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) (hΘ₁ : ∀ P, 0 ≤ Θ₁.coeff P) (hΘ₂ : ∀ P, 0 ≤ Θ₂.coeff P)
    (hΘt : IsLogPair sX ((1 - t) • Θ₁ + t • Θ₂))
    (U : X.Opens) (hU : IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Θ₂))
    {W : Set X} {η : X} (hη : IsGenericPoint η W) (hηU : η ∈ U)
    (hextra : ∀ P : Mori.PrimeDivisor X, W ⊆ P.support → Θ₁.coeff P ≠ 0 → Θ₂.coeff P ≠ 0) :
    ∃ O : X.Opens, η ∈ O ∧
      IsLogSmooth (O.ι ≫ sX) (DivisorWithCoeffs.restrictOpen O ((1 - t) • Θ₁ + t • Θ₂)) := by
  classical
  set R : Finset (Mori.PrimeDivisor X) :=
    (Θ₁.support ∪ Θ₂.support).filter (fun P => ¬ W ⊆ P.support) with hR
  let O : X.Opens := ⟨(U : Set X) ∩ ⋂ P ∈ R, (P.support : Set X)ᶜ,
    U.isOpen.inter (isOpen_biInter_finset fun P _ => (isClosed_support'' P).isOpen_compl)⟩
  have hηO : η ∈ O := by
    refine ⟨hηU, Set.mem_iInter₂.2 fun P hP hmem => ?_⟩
    exact (Finset.mem_filter.1 hP).2 ((subset_support_iff_mem_of_isGenericPoint hη P).2 hmem)
  haveI : Nonempty O := ⟨⟨η, hηO⟩⟩
  refine ⟨O, hηO, isLogSmooth_restrictOpen_of_support hΘt U O (fun x hx => hx.1) hU ?_⟩
  rintro P ⟨y, hyO, hyP⟩
  have hcoeff := coeff_one_sub_smul_add_smul Θ₁ Θ₂ t P
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases h2 : Θ₂.coeff P = 0
    · by_cases h1 : Θ₁.coeff P = 0
      · exact absurd (by rw [hcoeff, h1, h2]; simp) h
      · have hWP : W ⊆ P.support := by
          by_contra hW
          have hPR : P ∈ R := Finset.mem_filter.2
            ⟨Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h1), hW⟩
          exact (Set.mem_iInter₂.1 hyO.2 P hPR) hyP
        exact absurd h2 (hextra P hWP h1)
    · exact h2
  · have h3 := mul_nonneg (sub_nonneg.2 ht1) (hΘ₁ P)
    have h4 := mul_pos ht0 (lt_of_le_of_ne (hΘ₂ P) (Ne.symm h))
    rw [hcoeff]
    exact ne_of_gt (by linarith)

/-- The centre of the restriction of a divisor over `X` to an open `U` is the preimage in `U` of
its centre. -/
private theorem coe_center_restrict (D : ProperDivisorOver k sX) (U : X.Opens)
    (hY : Mori.IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : Mori.IsBirationalMorphism (D.f ∣_ U)) (hp : IsProper (D.f ∣_ U))
    (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    ((ProperDivisorOver.mk ⟨_, D.f ∣_ U, hY, hf, E'⟩ hp :
        ProperDivisorOver k (U.ι ≫ sX)).center : Set U) = U.ι ⁻¹' (D.center : Set X) := by
  have h1 : (D.center : Set X) = closure {D.f D.E.genericPoint} := by
    rw [D.center_eq_toDivisorOver_center]
    exact D.toDivisorOver.center_eq_closure_genericPoint
  have h2 : ((ProperDivisorOver.mk ⟨_, D.f ∣_ U, hY, hf, E'⟩ hp :
        ProperDivisorOver k (U.ι ≫ sX)).center : Set U) =
      closure {(D.f ∣_ U) E'.genericPoint} := by
    rw [ProperDivisorOver.center_eq_toDivisorOver_center]
    exact DivisorOver.center_eq_closure_genericPoint
      (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))
  have h3 : U.ι ((D.f ∣_ U) E'.genericPoint) = D.f D.E.genericPoint := by
    have : U.ι ((D.f ∣_ U) E'.genericPoint) = D.f ((D.f ⁻¹ᵁ U).ι E'.genericPoint) :=
      congrArg (fun g : (D.f ⁻¹ᵁ U).toScheme ⟶ X => g E'.genericPoint)
        (morphismRestrict_ι D.f U)
    rw [this, Helpers_lem_bcv_model_dlt_lc.ι_genericPoint_eq D.toDivisorOver U E' hE']
  rw [h2, h1, U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton, h3]

/-- The restriction to an open of the reduced divisor of a set of components of `Θ` is snc, if
`Θ` is log smooth on that open. -/
private theorem isSNCDivisor_restrictOpen_reducedDivisorOf {Θ : RDivisor X} (U : X.Opens)
    (hU : IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Θ))
    {S : Finset (Mori.PrimeDivisor X)} (hS : ∀ Q ∈ S, Q ∈ Θ.support) :
    IsSNCDivisor (U.ι ≫ sX) ((MMP.Intersection.reducedDivisorOf S).restrictOpen U) := by
  classical
  have hsnc := hU.isSNCDivisor
  rw [MMP.Intersection.reducedDivisor_restrictOpen] at hsnc
  refine hsnc.of_support_subset (fun E => ?_) (fun E hE => ?_)
  · rw [DivisorWithCoeffs.coeff_restrictOpen, MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp
  · have hE' : ((MMP.Intersection.reducedDivisorOf S).restrictOpen U).coeff E ≠ 0 :=
      Finsupp.mem_support_iff.1 hE
    rw [DivisorWithCoeffs.coeff_restrictOpen, MMP.Intersection.coeff_reducedDivisorOf] at hE'
    refine Finsupp.mem_support_iff.2 ?_
    show ((MMP.Intersection.reducedDivisor Θ).restrictOpen U).coeff E ≠ 0
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf]
    by_cases hmem : OpenWeilRestriction.primeDivisorMap U.ι E ∈ S
    · simp [hS _ hmem]
    · simp [hmem] at hE'

/-- The support of a prime divisor of an open `U` is the preimage of the support of its image. -/
private theorem support_eq_preimage_primeDivisorMap (U : X.Opens) [Nonempty U]
    (G : Mori.PrimeDivisor U.toScheme) :
    (G.support : Set U.toScheme) =
      U.ι ⁻¹' (OpenWeilRestriction.primeDivisorMap U.ι G).support := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    OpenWeilRestriction.genericPoint_primeDivisorMap,
    U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]

/-- A prime divisor of `X` meeting an open `U` is the image of a prime divisor of `U`. -/
private theorem exists_primeDivisorMap_eq_of_mem_open (U : X.Opens) [Nonempty U]
    (Q : Mori.PrimeDivisor X) {y : X} (hyU : y ∈ U) (hyQ : y ∈ Q.support) :
    ∃ G, OpenWeilRestriction.primeDivisorMap U.ι G = Q := by
  refine (OpenWeilRestriction.mem_range_primeDivisorMap_iff U.ι Q).2 ?_
  rw [Scheme.Opens.range_ι]
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hyQ
  exact (specializes_iff_mem_closure.mpr hyQ).mem_open U.isOpen hyU

/-- A prime divisor of `U` contains a subset `C` of `U` which is the preimage of `W` iff the
image of the divisor contains `W`, where `W` has a generic point in `U`. -/
private theorem center_subset_support_iff (U : X.Opens) [Nonempty U] {W : Set X} {η : X}
    (hη : IsGenericPoint η W) (hηU : η ∈ U) {C : Set U.toScheme} (hcen : C = U.ι ⁻¹' W)
    (G : Mori.PrimeDivisor U.toScheme) :
    C ⊆ G.support ↔ W ⊆ (OpenWeilRestriction.primeDivisorMap U.ι G).support := by
  have hηcen : (⟨η, hηU⟩ : U) ∈ C := by
    rw [hcen]
    exact hη.mem
  constructor
  · intro h
    rw [subset_support_iff_mem_of_isGenericPoint hη]
    have := h hηcen
    rw [support_eq_preimage_primeDivisorMap] at this
    exact this
  · intro h z hz
    rw [support_eq_preimage_primeDivisorMap]
    rw [hcen] at hz
    exact h hz

/-- If the centre `C` of a divisor is maximal among the irreducible subsets of the intersection
of the components in `A` in `U`, then its image is maximal among the irreducible subsets of
the intersection of the components of `S`, provided `C` is the preimage of `W`. -/
private theorem maximal_inter_iInter_of_maximal_center (U : X.Opens) [Nonempty U] {W : Set X}
    {η : X} (hη : IsGenericPoint η W) (hηU : η ∈ U) (S : Finset (Mori.PrimeDivisor X))
    (hSW : ∀ Q ∈ S, W ⊆ Q.support) {C : Set U.toScheme} (hcen : C = U.ι ⁻¹' W)
    (hCirr : IsIrreducible C) {A : Set (Mori.PrimeDivisor U.toScheme)}
    (hM : Maximal (fun T : Set U.toScheme =>
      IsIrreducible T ∧ T ⊆ ⋂ P' ∈ A, (P'.support : Set U.toScheme)) C)
    (hA : ∀ G ∈ A, OpenWeilRestriction.primeDivisorMap U.ι G ∈ S) :
    Maximal (fun T : Set X => IsIrreducible T ∧
      T ⊆ (U : Set X) ∩ ⋂ Q ∈ S, (Q.support : Set X)) (W ∩ (U : Set X)) := by
  have hWU : W ∩ (U : Set X) = U.ι '' C := by
    rw [hcen, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hWU]
    exact hCirr.image _ U.ι.continuous.continuousOn
  · rintro y ⟨hyW, hyU⟩
    exact ⟨hyU, Set.mem_iInter₂.2 fun Q hQ => hSW Q hQ hyW⟩
  · rintro T' ⟨hT'irr, hT'sub⟩ hle y' hy'
    have hTirr : IsIrreducible (U.ι ⁻¹' T') :=
      ⟨⟨⟨η, hηU⟩, hle ⟨hη.mem, hηU⟩⟩, hT'irr.2.preimage U.ι.isOpenEmbedding⟩
    have hTsub : U.ι ⁻¹' T' ⊆ ⋂ P' ∈ A, (P'.support : Set U.toScheme) := by
      intro y hy
      refine Set.mem_iInter₂.2 fun P' hP' => ?_
      have := Set.mem_iInter₂.1 (hT'sub hy).2 _ (hA P' hP')
      rw [support_eq_preimage_primeDivisorMap]
      exact this
    have hcT : C ⊆ U.ι ⁻¹' T' := fun z hz => by
      rw [hcen] at hz
      exact hle ⟨hz, z.2⟩
    have hy'U : y' ∈ U := (hT'sub hy').1
    have h3 := hM.2 ⟨hTirr, hTsub⟩ hcT (show (⟨y', hy'U⟩ : U) ∈ U.ι ⁻¹' T' from hy')
    rw [hcen] at h3
    exact ⟨h3, hy'U⟩

/-- Let `(X, Θ₁)` be log canonical, `(X, Θ₂)` a boundary which is log smooth on a neighbourhood
`U` of the generic point of the centre `W` of a divisor of non-positive log discrepancy, and
suppose every component of coefficient `1` in `Θ₂` has coefficient `1` in `Θ₁`. Then every
component of `Supp Θ₁` through `W` is a component of `Supp Θ₂`. -/
private theorem coeff_ne_zero_of_subset_of_coeff_ne_zero [PerfectField k] {n : ℕ} {K : Divisor X}
    {Θ₁ Θ₂ : RDivisor X} (h₁ : IsLogCanonical sX n K Θ₁) (hX : IsNormalVariety k sX)
    (hbd : IsBoundary Θ₂)
    (hfloor : ∀ P : Mori.PrimeDivisor X, Θ₂.coeff P = 1 → Θ₁.coeff P = 1)
    (U : X.Opens) (hUls : IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Θ₂))
    {W : Set X} {η : X} (hη : IsGenericPoint η W) (hηU : η ∈ U)
    (F : ProperDivisorOver k sX) (hFW : (F.center : Set X) = W) {n' : ℕ} {K' : Divisor X}
    {b : ℝ} (hlb : IsLogDiscrepancy sX n' K' Θ₂ F.valuation b) (hb0 : b ≤ 0)
    {P : Mori.PrimeDivisor X} (hWP : W ⊆ P.support) (hP1 : Θ₁.coeff P ≠ 0) :
    Θ₂.coeff P ≠ 0 := by
  classical
  intro hP2
  have hU : ((F.center : Set X) ∩ U).Nonempty := ⟨η, hFW ▸ hη.mem, hηU⟩
  haveI hNe : Nonempty U := ⟨⟨η, hηU⟩⟩
  have hXU : IsNormalVariety k (U.ι ≫ sX) := hUls.isLogPair.isNormalVariety
  haveI : IsIntegral U := hXU.1.toIsIntegral
  haveI : IsLocallyNoetherian U := hXU.1.toLocallyOfFiniteType.isLocallyNoetherian
  haveI : IsNormal U := hXU.2
  haveI : LocallyOfFiniteType (U.ι ≫ sX) := hXU.1.toLocallyOfFiniteType
  haveI : CompactSpace U := by
    haveI : AlgebraicGeometry.IsVariety k (U.ι ≫ sX) := hXU.1
    exact QuasiCompact.compactSpace_of_compactSpace (U.ι ≫ sX)
  obtain ⟨a, ha, -⟩ := id hlb
  obtain ⟨hK', hKD', -⟩ := id ha
  obtain ⟨hY, hf, hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen F U hU
  have hres := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hX hK' hKD' F U hU hY hf E' hE'
    b).2 hlb
  set ν : ProperDivisorOver k (U.ι ≫ sX) :=
    ProperDivisorOver.mk ⟨_, F.f ∣_ U, hY, hf, E'⟩ hp with hν
  have hbd1 : ∀ P' : Mori.PrimeDivisor U.toScheme,
      (DivisorWithCoeffs.restrictOpen U Θ₂).coeff P' ≤ 1 := fun P' => by
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact (hbd _).2
  have hC := fun {P' : Mori.PrimeDivisor U.toScheme} =>
    hUls.coeff_eq_one_of_isLogDiscrepancy_nonpos hbd1 ν hres hb0 (P := P')
  have hM := hUls.maximal_center_subset_iInter_of_isLogDiscrepancy_nonpos hbd1 ν hres hb0
  have hcen : (ν.center : Set U) = U.ι ⁻¹' W := by
    rw [← hFW]
    exact coe_center_restrict F U hY hf hp E' hE'
  have hcenG := center_subset_support_iff U hη hηU hcen
  set S : Finset (Mori.PrimeDivisor X) := Θ₂.support.filter (fun Q => W ⊆ Q.support) with hSdef
  have hSmem : ∀ Q, Q ∈ S ↔ Θ₂.coeff Q ≠ 0 ∧ W ⊆ Q.support := fun Q => by
    rw [hSdef, Finset.mem_filter, Finsupp.mem_support_iff]
    rfl
  have hS1 : ∀ Q ∈ S, Θ₁.coeff Q = 1 := by
    intro Q hQ
    obtain ⟨hQ2, hQW⟩ := (hSmem Q).1 hQ
    obtain ⟨G, hG⟩ := exists_primeDivisorMap_eq_of_mem_open U Q hηU
      ((subset_support_iff_mem_of_isGenericPoint hη Q).1 hQW)
    have hcG : (DivisorWithCoeffs.restrictOpen U Θ₂).coeff G = Θ₂.coeff Q := by
      rw [DivisorWithCoeffs.coeff_restrictOpen, hG]
    have h1 := hC (P' := G) (by rw [hcG]; exact hQ2) ((hcenG G).2 (hG ▸ hQW))
    exact hfloor Q (by rw [← hcG]; exact h1)
  have hS := isSNCDivisor_restrictOpen_reducedDivisorOf U hUls
    (S := S) fun Q hQ => (Finset.mem_filter.1 hQ).1
  have hWmax := maximal_inter_iInter_of_maximal_center U hη hηU S
    (fun Q hQ => ((hSmem Q).1 hQ).2) hcen ν.center.isIrreducible hM fun G hG => by
      obtain ⟨hc0, hcP⟩ := hG
      rw [DivisorWithCoeffs.coeff_restrictOpen] at hc0
      exact (hSmem _).2 ⟨hc0, (hcenG G).1 hcP⟩
  have hPS : P ∉ S := fun h => ((hSmem P).1 h).1 hP2
  exact hP1 (h₁.coeff_eq_zero_of_subset_of_maximal_inter_iInter U hUls.isSmoothScheme hS1 hS
    hWmax hPS hWP)

end Local

/-- Let `(X, Θ₁)` be log canonical and `(X, Θ₂)` divisorially log terminal, with `K + Θ₂`
`ℝ`-Cartier for the canonical divisor `K` of `(X, Θ₁)`, and suppose every prime divisor of
coefficient `1` in `Θ₂` (a component of `⌊Θ₂⌋`) has coefficient `1` in `Θ₁`. Then for
`0 < t ≤ 1` the pair `(X, (1 - t) Θ₁ + t Θ₂)` is divisorially log terminal. -/
@[mmp "lem_bcv_dlt_combination"]
public theorem IsDivisoriallyLogTerminal.one_sub_smul_add_smul [PerfectField k] {n : ℕ}
    {K : Divisor X} {Θ₁ Θ₂ : RDivisor X} (h₁ : IsLogCanonical sX n K Θ₁)
    (h₂ : IsDivisoriallyLogTerminal sX Θ₂)
    (hK₂ : IsCartierCombination (Divisor.toRDivisor K + Θ₂))
    (hfloor : ∀ P : Mori.PrimeDivisor X, Θ₂.coeff P = 1 → Θ₁.coeff P = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsDivisoriallyLogTerminal sX ((1 - t) • Θ₁ + t • Θ₂) := by
  classical
  have hK := h₁.2.1
  have hlc₂ : IsLogCanonical sX n K Θ₂ := h₂.isLogCanonical hK hK₂
  have hX : IsNormalVariety k sX := h₂.isNormalVariety
  have hKt : IsCartierCombination (Divisor.toRDivisor K + ((1 - t) • Θ₁ + t • Θ₂)) :=
    MMP.Flips.IsCartierCombination.toRDivisor_add_segment h₁.2.2.1 hK₂ t
  have hb₁ := h₁.1.isBoundary
  have hb₂ := h₂.isBoundary
  have hcoeff := coeff_one_sub_smul_add_smul Θ₁ Θ₂ t
  have hbd : IsBoundary ((1 - t) • Θ₁ + t • Θ₂) := fun P => by
    rw [hcoeff]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (hb₁ P).1) (mul_nonneg ht0.le (hb₂ P).1), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left (hb₁ P).2 (sub_nonneg.2 ht1),
      mul_le_mul_of_nonneg_left (hb₂ P).2 ht0.le]
  have hpair : IsLogPair sX ((1 - t) • Θ₁ + t • Θ₂) :=
    ⟨hX, fun P => (hbd P).1, n, K, hK, hKt⟩
  refine (isDivisoriallyLogTerminal_iff_forall_isNonKltCentre hpair hbd).2 ?_
  intro W hW η hη
  have hW₂ : IsNonKltCentre sX Θ₂ W := IsNonKltCentre.of_smul_add_smul h₁ hlc₂ ht0 ht1 hW
  obtain ⟨U, hηU, hUls⟩ :=
    (isDivisoriallyLogTerminal_iff_forall_isNonKltCentre h₂.toIsLogPair hb₂).1 h₂ W hW₂ η hη
  obtain ⟨-, F, n', K', b, hFW, hlb, hb0⟩ := hW₂
  obtain ⟨O, hηO, hO⟩ := exists_isLogSmooth_combination ht0 ht1 (fun P => (hb₁ P).1)
    (fun P => (hb₂ P).1) hpair U hUls hη hηU fun P hWP hP1 =>
      coeff_ne_zero_of_subset_of_coeff_ne_zero h₁ hX hb₂ hfloor U hUls hη hηU F hFW hlb hb0 hWP
        hP1
  exact ⟨O, hηO, hO⟩

end MMP.BCHM
