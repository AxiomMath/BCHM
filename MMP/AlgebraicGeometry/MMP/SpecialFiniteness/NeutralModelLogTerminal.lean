module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.NeutralModel
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleOver
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.NefDivisorNotContracted
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmple
public import MMP.AlgebraicGeometry.Singularities.Dlt.QFactorialKltPerturbation
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NegativeOfPullbackDifference
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.NonExceptionalLogDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.Dlt.DltLogCanonical
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.MMP.Contraction.SemiampleContraction
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.DivisorLocalRingImage
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen
public import MMP.AlgebraicGeometry.MMP.BasepointFree.NefAdjointBigBoundarySemiample
public import MMP.AlgebraicGeometry.Divisor.Negativity.ProperBirational
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# A neutral model is a log terminal model

Let `U` be a normal projective complex variety, `π : X ⟶ U` a projective morphism and
`(X, Δ = A + B)` a `ℚ`-factorial dlt pair with `A ≥ 0` big over `U` and `B ≥ 0`. Let `D ≥ 0` be
an `ℝ`-divisor with `K_X + Δ ∼_{ℝ,U} D` such that every component of `D` is either nef over `U`
or contained in the stable base locus `𝐁(D/U)`. Then every neutral model `f : X ⤏ Y` over `U` for
`(X, Δ)` with respect to `A` and `D` is a log terminal model of `K_X + Δ` over `U`.

A component of `D` which is nef over `U` is not contracted by `f`, so every `f`-exceptional prime
divisor lies in `𝐁(D/U)`. The adjoint divisor `K_Y + f_* Δ` is semiample over `U` by the base
point free theorem, and comparing `p^* (K_X + Δ)` and `q^* (K_Y + f_* Δ)` on a common resolution
`(W, p, q)` shows that the log discrepancy of every `f`-exceptional divisor strictly increases
from `(X, Δ)` to `(Y, f_* Δ)`, i.e. `f` is `(K_X + Δ)`-negative.

## Main results

* `BCHM.RationalMap.IsNeutralModel.isLogTerminalModel`: a neutral model is a log terminal model.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`, as in [BCHM]; `π` and `π_Y` are morphisms over `ℂ`,
which is the pair of equations `π ≫ s_U = s_X` and `π_Y ≫ s_U = s_Y`. The standing assumptions on
`(X, A + B)` (`ℚ`-factorial, dlt, `A ≥ 0`, `B ≥ 0`), on `D ≥ 0`, and the projectivity of `π` are
fields of `BCHM.RationalMap.IsNeutralModel`, so they are not repeated.

A component of `D` is a prime divisor `P` with nonzero coefficient in `D`. That `P` is nef over
`U` is `Flips.IsRelativelyNef` of the `ℝ`-divisor `Finsupp.single P 1`; that `P` is contained in
`𝐁(D/U)` is the inequality `P.idealSheaf.support ≤ Mori.RDivisor.stableBaseLocusOver π D` of
closed subsets of `X`.

The negativity of `f` is shown through the push-forward of the difference
`p^* (K_X + Δ) - q^* (K_Y + f_* Δ)`, using
`BCHM.RationalMap.IsBirationalContractionOver.isNegative_of_transformDivisor_nonneg`: an effective
member `M` of the real linear system of the semiample divisor `K_Y + f_* Δ`, avoiding the generic
points of the strict transforms of the `f`-exceptional primes, gives an `ℝ`-divisor
`D^* ∼_{ℝ,U} D` on `X` whose coefficients along the `f`-exceptional primes are those of the
difference, and whose other coefficients are nonnegative; the stable base locus condition then
forces these coefficients to be positive.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsNeutralModel

open MMP.Mori MMP.Flips

section Aux

/-- A pull-back of an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_isRCartierPullback' {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), rfl⟩

private theorem isRCartier_of_isCartierCombination {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D : RDivisor X} (h : IsCartierCombination D) :
    MMP.Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, hL, hD⟩ := h
  have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hD
  exact ⟨m, r, L, hL, fun Γ => by rw [hD', MMP.Fourfold.coeff_sum_smul_toRDivisor]⟩

/-- **The support of a pull-back lies over the support.** Let `g : T ⟶ X` be a dominant morphism of
normal varieties, `G` an `ℝ`-Cartier divisor on `X` with pull-back `G'`. If `t ∈ Supp G'`, then
`g t ∈ Supp G`. -/
private theorem mem_supp_of_mem_supp_pullback {T X : Scheme.{0}} [IsIntegral T] [IsIntegral X]
    [CompactSpace T] [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian X] [IsNormal X]
    {g : T ⟶ X} [IsDominant g] {G : RDivisor X} {G' : RDivisor T}
    (hG' : IsRCartierPullback g G G') {t : T} (ht : t ∈ DivisorWithCoeffs.supp G') :
    g t ∈ DivisorWithCoeffs.supp G := by
  by_contra hgt
  obtain ⟨E, hE, htE⟩ := DivisorWithCoeffs.mem_supp_iff.1 ht
  let O : X.Opens :=
    ⟨(DivisorWithCoeffs.supp G : Set X)ᶜ, (DivisorWithCoeffs.supp G).isClosed.isOpen_compl⟩
  have hO : ∀ P : Mori.PrimeDivisor X, (P.support ∩ (O : Set X)).Nonempty → G.coeff P = 0 := by
    intro P ⟨x, hxP, hxO⟩
    by_contra hne
    exact hxO (DivisorWithCoeffs.mem_supp_iff.2 ⟨P, hne, hxP⟩)
  have hEO : (E.support ∩ (g ⁻¹ᵁ O : Set T)).Nonempty := ⟨t, htE, hgt⟩
  have h1 := hG'.coeff_nonneg_of_preimage (O := O) (fun P hP => (hO P hP).ge) E hEO
  have hG'neg : IsRCartierPullback g (-G) (-G') := by
    have := MMP.Fourfold.isRCartierPullback_smul (-1 : ℝ) hG'
    simpa only [neg_one_smul] using this
  have h2 := hG'neg.coeff_nonneg_of_preimage (O := O)
    (fun P hP => by
      have : (-G).coeff P = 0 := by
        have := hO P hP
        simp [DivisorWithCoeffs.coeff] at this ⊢
        exact this
      exact this.ge) E hEO
  apply hE
  have h2' : 0 ≤ -(G'.coeff E) := by
    simpa [DivisorWithCoeffs.coeff] using h2
  linarith

section Rle

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rle_trans {π : X ⟶ U} {D D' D'' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (h' : RDivisor.RLinearlyEquivalentOver π D' D'') :
    RDivisor.RLinearlyEquivalentOver π D D'' := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  obtain ⟨k', l', r', φ', s', L', hL', e'⟩ := h'
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · have : D - D'' = (D - D') + (D' - D'') := by abel
    rw [this, e, e']
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

private theorem rle_symm {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') : RDivisor.RLinearlyEquivalentOver π D' D := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨k, l, -r, φ, -s, L, hL, ?_⟩
  rw [← neg_sub, e]
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  abel

private theorem rle_refl (π : X ⟶ U) (D : RDivisor X) : RDivisor.RLinearlyEquivalentOver π D D :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

private theorem rle_of_sub_eq {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (he : A - B = A' - B') :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [← he]; exact h⟩

/-- A divisor `ℝ`-linearly equivalent to an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_rle {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (hD' : IsCartierCombination D') :
    IsCartierCombination D := by
  obtain ⟨m, r, L', hL', rfl⟩ := hD'
  obtain ⟨k, l, r₂, φ, s, L, hL, e⟩ := h
  refine ⟨m + (k + l), Fin.append r (Fin.append r₂ s),
    Fin.append L' (Fin.append (fun i => principalDivisor (φ i)) L), fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL' j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa using Divisor.isCartier_principalDivisor (φ j)
      · simpa using (hL j).1
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have := eq_add_of_sub_eq e
    rw [this]
    simp only [toRDivisor_eq_mapCoeffs]
    abel

end Rle

/-- A contraction is dominant: `𝒪_Z ⟶ q_* 𝒪_W` being an isomorphism forces `q` to be
surjective. -/
private theorem isDominant_of_isContraction {k : Type} [Field k] {Z W : Scheme.{0}}
    {sZ : Z ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)} {q : W ⟶ Z}
    (hc : IsContraction k sZ sW q) : IsDominant q := by
  haveI := hc.isProper
  haveI : IsIntegral Z := hc.isVariety_target.toIsIntegral
  have hcl : IsClosed (Set.range q) := q.isClosedMap.isClosed_range
  have hsurj : Set.range q = Set.univ := by
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z, z ∉ Set.range q := by
      by_contra h
      exact hne (Set.eq_univ_of_forall fun z => by_contra fun hz => h ⟨z, hz⟩)
    let U : Z.Opens := ⟨(Set.range q)ᶜ, hcl.isOpen_compl⟩
    have hbot : q ⁻¹ᵁ U = ⊥ := by
      refine TopologicalSpace.Opens.ext (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · exact absurd ⟨x, rfl⟩ (show q x ∈ (Set.range q)ᶜ from hx)
      · exact hx.elim
    haveI : Nonempty U := ⟨⟨z, hz⟩⟩
    haveI : IsDomain Γ(Z, U) := IsIntegral.component_integral U
    haveI := hc.isIso_app U
    haveI : Subsingleton Γ(W, q ⁻¹ᵁ U) := by rw [hbot]; infer_instance
    have hb := (ConcreteCategory.isIso_iff_bijective (q.app U)).1 (hc.isIso_app U)
    haveI : Subsingleton Γ(Z, U) := hb.1.subsingleton
    exact not_subsingleton Γ(Z, U) ‹_›
  exact ⟨by rw [DenseRange, hsurj]; exact dense_univ⟩

end Aux

section Semiample

/-- **An effective `ℝ`-Cartier member of a semiample real linear system avoiding finitely many
points.** -/
private theorem exists_effective_member_avoiding {Y U : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hYn : IsNormalVariety ℂ sY) (hYp : Mori.IsProjectiveVariety ℂ sY)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {πY : Y ⟶ U} (hπY : πY ≫ sU = sY) {D : RDivisor Y} (hD : D.IsSemiampleOver πY)
    {ι : Type} [Finite ι] (y : ι → Y) :
    ∃ M : RDivisor Y, 0 ≤ M ∧ IsCartierCombination M ∧
      RDivisor.RLinearlyEquivalentOver πY M D ∧ ∀ j, y j ∉ DivisorWithCoeffs.supp M := by
  obtain ⟨Z, hZl, hZc, hZnor, sZ, πZ, h, H, G, hZn, hZp, hπZ, hcon, hhπ, hamp, hpb, hlin⟩ :=
    hD.exists_isContraction hYn hYp hUn hUp hπY
  haveI := hZl
  haveI := hZc
  haveI := hZnor
  haveI : IsIntegral Z := hZn.1.toIsIntegral
  haveI : IsDominant h := isDominant_of_isContraction hcon
  haveI := hUp
  obtain ⟨H', hH'mem, hH'avoid⟩ :=
    hamp.exists_mem_realLinearSystemOver_forall_not_subset_supp hZn
      (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU) hπZ (ι := ι)
      (fun j => ({h (y j)} : Set Z)) (fun j => Set.singleton_nonempty _)
  obtain ⟨hH'0, hH'lin⟩ := hH'mem
  have hHc : IsCartierCombination H := by
    obtain ⟨m, r, L, -, -, hL, rfl⟩ := id hamp
    exact ⟨m, r, L, fun j => (hL j).1, rfl⟩
  have hH'c : IsCartierCombination H' := isCartierCombination_of_rle hH'lin hHc
  obtain ⟨M, hM⟩ := (existsUnique_isRCartierPullback h hH'c).exists
  have hM0 : 0 ≤ M :=
    ((MMP.Fourfold.isEffective_of_isRCartierPullback h (isRCartier_of_isCartierCombination hH'c)
      hH'0).2 M hM)
  have hMc : IsCartierCombination M := isCartierCombination_of_isRCartierPullback' hM
  have hMG : RDivisor.RLinearlyEquivalentOver πY M G := by
    have := RDivisor.RLinearlyEquivalentOver.pullback hH'lin hM hpb
    rwa [hhπ] at this
  refine ⟨M, hM0, hMc, rle_trans hMG (rle_symm hlin), fun j hj => ?_⟩
  have := mem_supp_of_mem_supp_pullback hM hj
  exact hH'avoid j (Set.singleton_subset_iff.2 this)

end Semiample

section Canonical

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_iv {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_iv {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_iv {X Y W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ) {p : W ⟶ X} {q : W ⟶ Y}
    (hpq : IsCommonResolution sX sY φ p q) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdW
  obtain ⟨KY₀, hKY₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  obtain ⟨KW, hKW, hpKW⟩ := MMP.Fourfold.TerminalChainComparison.Main.exists_isCanonicalDivisor_transformDivisor_eq
    hX hWp hpq.isBirationalMorphism_fst hK hK₀
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rw [hss]; exact hKW
  have hcan := MMP.Fourfold.TerminalChainComparison.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply toRDivisor_injective_iv
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_iv, transformDivisor_toRDivisor_iv, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_iv]
  rw [heq]
  exact hcan

end Canonical

section Nef

variable {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [QuasiCompact sX] [IsLocallyNoetherian X]
  [IsNormal X]

private theorem exists_isRIntersectionNumber {D : RDivisor X} (hD : IsCartierCombination D)
    (C : ProperCurve sX) : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber ℂ sX D r L C x := by
  obtain ⟨m, r, L, hL, hDeq⟩ := hD
  have h := MMP.Flips.isRIntersectionNumber_sum_degreeOn ℂ sX C r L hL
  refine ⟨m, r, L, ∑ j, r j * ((L j).degreeOn ℂ sX C.ι C.dim_le (hL j) : ℝ), ?_⟩
  rwa [hDeq, show (fun j => r j • DivisorWithCoeffs.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero (L j))
    = fun j => r j • Divisor.toRDivisor (L j) from by
      funext j; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]]

private theorem isCartierCombination_add_smul' {D N : RDivisor X} (hD : IsCartierCombination D)
    (hN : IsCartierCombination N) (c : ℝ) : IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

private theorem eq_zero_of_isNumericallyTrivialOver' {f : X ⟶ Y} {N : RDivisor X}
    (hN : IsNumericallyTrivialOver ℂ sX f N) {C : ProperCurve sX} (hC : C.IsContractedBy f)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber ℂ sX N r L C x) : x = 0 :=
  hN.2.2 C hC m r L x 0 Fin.elim0 Fin.elim0 0 hx
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

private theorem isNumericallyEquivalentOver_add' {f : X ⟶ Y} {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsNumericallyTrivialOver ℂ sX f N) :
    IsNumericallyEquivalentOver ℂ sX f (D + N) D := by
  have := isCartierCombination_add_smul' hD hN.1 1
  rw [one_smul] at this
  refine ⟨this, hD, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨m₃, r₃, L₃, x₃, h₃⟩ := exists_isRIntersectionNumber hN.1 C
  have h0 := eq_zero_of_isNumericallyTrivialOver' hN hC h₃
  have hsum := (IsRIntersectionNumber.eq_and_linear ℂ sX C).2 D N r₂ L₂ r₃ L₃ x₂ x₃ 1 1 h₂ h₃
  rw [one_smul, one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum, h0]
  ring

private theorem isRelativelyNef_of_isNumericallyEquivalentOver' {f : X ⟶ Y} {D D' : RDivisor X}
    (h : IsNumericallyEquivalentOver ℂ sX f D' D) (hD : IsRelativelyNef ℂ sX f D) :
    IsRelativelyNef ℂ sX f D' := by
  obtain ⟨m, r, L, hL, hDeq, hnef⟩ := hD
  obtain ⟨m', r', L', hL', hD'eq⟩ := h.1
  refine ⟨m', r', L', hL', by rw [hD'eq]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs],
    fun C hC x hx => ?_⟩
  have hy := MMP.Flips.isRIntersectionNumber_sum_degreeOn ℂ sX C r L hL
  rw [← hDeq] at hy
  rw [h.2.2 C hC m' r' L' x m r L _ hx hy]
  exact hnef C hC _ hy

/-- Relative nefness is invariant under `ℝ`-linear equivalence over the base. -/
private theorem isRelativelyNef_of_rle {U : Scheme.{0}} [CompactSpace X] {π : X ⟶ U}
    {D D' : RDivisor X} (hD : IsRelativelyNef ℂ sX π D)
    (h : RDivisor.RLinearlyEquivalentOver π D' D) : IsRelativelyNef ℂ sX π D' := by
  have hnum := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ)
    (sX := sX) h
  have hD' : D' = D + (D' - D) := by abel
  have hcart : IsCartierCombination D := by
    obtain ⟨m, r, L, hL, hDeq, -⟩ := hD
    exact ⟨m, r, L, hL, by rw [hDeq]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  have := isNumericallyEquivalentOver_add' (f := π) hcart hnum
  rw [← hD'] at this
  exact isRelativelyNef_of_isNumericallyEquivalentOver' this hD

end Nef

section StageS

/-- The push-forward of an effective `ℝ`-divisor is effective. -/
private theorem transformDivisor_nonneg' {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    {D : RDivisor X'} (hD : 0 ≤ D) : 0 ≤ Mori.RationalMap.transformDivisor φ D := by
  classical
  have h : Mori.RationalMap.transformDivisor φ D =
      D.sum (fun P r => Mori.RationalMap.transformDivisor φ (Finsupp.single P r)) := by
    conv_lhs => rw [← Finsupp.sum_single D]
    simp only [Finsupp.sum, map_sum]
  rw [h]
  refine Finset.sum_nonneg fun P _ => ?_
  beta_reduce
  rw [Mori.RationalMap.transformDivisor_single]
  rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
  · exact le_rfl
  · exact Finsupp.single_nonneg.2 (hD P)

/-- **The adjoint divisor on the target of a neutral model is semiample.** -/
private theorem isSemiampleOver_transformDivisor
    {X Y U W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U]
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {A B D : RDivisor X} {f : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hf : IsNeutralModel sX sY π πY n K A B D f)
    (hA : A.IsBigOver π) (hpq : IsCommonResolution sX sY f p q) :
    RDivisor.IsSemiampleOver πY
      (Mori.RationalMap.transformDivisor f (Divisor.toRDivisor K + (A + B))) := by
  classical
  have hXn : IsNormalVariety ℂ sX := hf.isQFactorial.1
  have hYn : IsNormalVariety ℂ sY := hf.isQFactorial_target.1
  have hφ := hf.isBirationalContractionOver
  haveI := hU
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hφ.isGrothendieckProjective_target hπYs
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : QuasiCompact sY := hYn.1.toQuasiCompact
  have hKY := isCanonicalDivisor_transformDivisor_iv hXn hYn hφ hpq hf.isCanonicalDivisor
  set KY := Mori.RationalMap.transformDivisor f K with hKYdef
  set fA := Mori.RationalMap.transformDivisor f A with hfAdef
  set fB := Mori.RationalMap.transformDivisor f B with hfBdef
  have hΓ : Mori.RationalMap.transformDivisor f (A + B) = fA + fB := map_add _ _ _
  have hDy : Mori.RationalMap.transformDivisor f (Divisor.toRDivisor K + (A + B)) =
      Divisor.toRDivisor KY + (fA + fB) := by
    rw [map_add, transformDivisor_toRDivisor_iv, hΓ]
  have hnef : IsRelativelyNef ℂ sY πY (Divisor.toRDivisor KY + (fA + fB)) := by
    rw [← hDy]; exact hf.isRelativelyNef
  have hcart : IsCartierCombination (Divisor.toRDivisor KY + (fA + fB)) := by
    obtain ⟨m, r, L, hL, hD, -⟩ := hnef
    exact ⟨m, r, L, hL, hD⟩
  have hdlt : IsDivisoriallyLogTerminal sY (fA + fB) := by
    rw [← hΓ]; exact hf.isDivisoriallyLogTerminal_target
  have hlc : IsLogCanonical sY n KY (fA + fB) := hdlt.isLogCanonical hKY hcart
  have hklt0 := hdlt.isKawamataLogTerminal_sub_smul_roundDown hf.isQFactorial_target hKY
    (ε := 1) one_pos le_rfl
  have hfA : 0 ≤ fA := transformDivisor_nonneg' f hf.nonneg_left
  have hfB : 0 ≤ fB := transformDivisor_nonneg' f hf.nonneg_right
  have hbigA : RDivisor.IsBigOver πY fA := hφ.isBigOver_transformDivisor hXn hYn hA
  have hZ : ∀ Z : Set Y, IsNonKltCentre sY (fA + fB) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver πY fA : Set Y) := by
    intro Z hZ
    rw [← hΓ] at hZ
    exact hf.not_subset_augmentedBaseLocusOver Z hZ
  obtain ⟨A', B', hA'e, hA'q, hA'amp, hB'0, hklt', hrle⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hYp hU hπYs hlc hfA
      hbigA hfB hZ hklt0
  haveI : IsDominant πY := hbigA.2.1
  have hbig' : RDivisor.IsBigOver πY (QDivisor.toRDivisor A' + B') :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv πY hbigA.1 hA'amp hB'0 (rle_refl _ _)
  have hnef' : IsRelativelyNef ℂ sY πY (Divisor.toRDivisor KY + (QDivisor.toRDivisor A' + B')) :=
    isRelativelyNef_of_rle hnef hrle
  have hsemi := IsKawamataLogTerminal.isSemiampleOver_of_isBigOver hYp hU hπYs hklt' hbig' hnef'
  rw [hDy]
  obtain ⟨Z, i1, i2, i3, ψ, g, H, G, h1, h2, h3, h4, h5, h6⟩ := hsemi
  exact ⟨Z, i1, i2, i3, ψ, g, H, G, h1, h2, h3, h4, h5, rle_trans (rle_symm hrle) h6⟩

end StageS

section Exceptional

/-- A variety is separated over the terminal scheme. -/
private theorem isSeparated_terminal_of_isVariety_iv {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (h : Mori.IsVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) := by
  have := h
  rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- A normal variety is separated over the terminal scheme. -/
private theorem isSeparated_terminal_iv {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (h : IsNormalVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) :=
  isSeparated_terminal_of_isVariety_iv h.1

/-- The local ring at a point lying over the generic point of a prime divisor is isomorphic to the
local ring of the divisor, for a dominant morphism inducing an isomorphism of function fields. -/
private theorem isIso_stalkMap_of_map_eq_genericPoint_iv {X W : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] (p : W ⟶ X) [IsDominant p]
    (hp : Function.Bijective (functionFieldMap p)) {w : W} {P : Mori.PrimeDivisor X}
    (hw : p w = P.genericPoint) : IsIso (p.stalkMap w) := by
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := by
    haveI := P.isDiscreteValuationRing_localRing
    exact inferInstanceAs (ValuationRing P.localRing)
  haveI : ValuationRing (X.presheaf.stalk (p w)) := by rw [hw]; infer_instance
  exact MMP.Positivity.isIso_stalkMap_of_valuationRing p hp w

/-- For a separated dominant morphism inducing an isomorphism of function fields, at most one
point lies over the generic point of a prime divisor. -/
private theorem eq_of_map_eq_genericPoint_iv {X W : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] (p : W ⟶ X) [IsSeparated p]
    [IsDominant p] (hp : Function.Bijective (functionFieldMap p)) {w w' : W}
    {P : Mori.PrimeDivisor X} (hw : p w = P.genericPoint) (hw' : p w' = P.genericPoint) :
    w = w' := by
  haveI := isIso_stalkMap_of_map_eq_genericPoint_iv p hp hw
  haveI := isIso_stalkMap_of_map_eq_genericPoint_iv p hp hw'
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := by
    haveI := P.isDiscreteValuationRing_localRing
    exact inferInstanceAs (ValuationRing P.localRing)
  haveI : ValuationRing (X.presheaf.stalk (p w)) := by rw [hw]; infer_instance
  exact MMP.Positivity.eq_of_isIso_stalkMap p hp (hw'.trans hw.symm)

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse_iv {X W : Scheme.{0}} [IsIntegral X] [IsIntegral W]
    [IsReduced W] [IsSeparated (X ↘ ⊤_ Scheme)] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- **The inverse of a resolution at a prime divisor.** If `p : W ⟶ X` is a proper birational
morphism with inverse `h`, and the prime divisor `G` of `W` lies over the prime divisor `P` of `X`,
then some representative of `h` is defined at the generic point of `P` and sends it to that of
`G`. -/
private theorem exists_partialMap_apply_eq_iv {X W : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsSeparated (X ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p]
    (hp : Function.Bijective (functionFieldMap p)) {h : X.RationalMap W}
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) {P : Mori.PrimeDivisor X}
    {G : Mori.PrimeDivisor W} (hG : p G.genericPoint = P.genericPoint) :
    ∃ g : X.PartialMap W, g.toRationalMap = h ∧
      ∃ hP : P.genericPoint ∈ g.domain, g.hom ⟨P.genericPoint, hP⟩ = G.genericPoint := by
  have hdom : P.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id P.coheight_genericPoint.le
  obtain ⟨g, hgP, hg⟩ := RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse_iv hinv g hg
  have hw : p (g.hom ⟨P.genericPoint, hgP⟩) = P.genericPoint := by
    change (g.hom ≫ p) ⟨P.genericPoint, hgP⟩ = _
    rw [hgp]; rfl
  exact ⟨g, hg, hgP, eq_of_map_eq_genericPoint_iv p hp hw hG⟩

/-- A prime divisor is `φ`-exceptional iff the image of its generic point has coheight at least
two. -/
private theorem isExceptional_iff_coheight_iv {X Y : Scheme.{0}} [IrreducibleSpace X]
    [IsReduced X] [Y.IsSeparated] {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    Mori.RationalMap.IsExceptional φ P ↔ 2 ≤ Order.coheight (g'.hom ⟨P.genericPoint, hP⟩) := by
  have hdef : Mori.RationalMap.DefinedAt φ P.genericPoint :=
    Scheme.RationalMap.mem_domain.mpr ⟨g', hP, hg'⟩
  rw [Mori.RationalMap.isExceptional_iff]
  have hc := MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP
  constructor
  · intro H
    exact (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp (H hdef)) _
      (by rw [hc]; exact subset_closure rfl)
  · intro H _
    refine MMP.Flips.le_closedsCodimension_iff_le_coheight.mpr fun x hx => ?_
    rw [hc] at hx
    exact H.trans (Order.coheight_anti (specializes_iff_mem_closure.mpr hx))

/-- A birational morphism of normal varieties does not send the generic point of a prime divisor
to the generic point of the target. -/
private theorem coheight_apply_ne_zero_iv {W Y : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {q : W ⟶ Y} [IsDominant q]
    (hq : Function.Bijective (functionFieldMap q)) (G : Mori.PrimeDivisor W) :
    Order.coheight (q G.genericPoint) ≠ 0 := by
  intro h0
  have hmax : IsMax (q G.genericPoint) := Order.coheight_eq_zero.mp h0
  have hgy : q G.genericPoint = genericPoint Y :=
    (Specializes.antisymm (hmax (genericPoint_specializes _)) (genericPoint_specializes _)).eq
  haveI : ValuationRing (Y.presheaf.stalk (q G.genericPoint)) := by
    rw [hgy]
    change ValuationRing Y.functionField
    infer_instance
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq G.genericPoint
  have h1 := ringKrullDim_eq_of_ringEquiv
    (asIso (q.stalkMap G.genericPoint)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, G.coheight_genericPoint,
    h0] at h1
  have h2 : (0 : ℕ∞) = 1 := by exact_mod_cast h1
  exact absurd h2 (by norm_num)

/-- **A non-exceptional prime divisor has a transform.** Let `(W, p, q)` be a common resolution of
a birational map `φ : X ⤏ Y` of normal varieties, `P` a prime divisor of `X` which is not
`φ`-exceptional and `G` the prime divisor of `W` over it. Then `q` maps the generic point of `G` to
the generic point of a prime divisor `Q` of `Y`, and `φ_* P = Q`. -/
private theorem exists_transformPrimeDivisor_iv {X Y W : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {φ : X.RationalMap Y}
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    {P : Mori.PrimeDivisor X} {G : Mori.PrimeDivisor W}
    (hG : p G.genericPoint = P.genericPoint) (hP : ¬ Mori.RationalMap.IsExceptional φ P) :
    ∃ Q : Mori.PrimeDivisor Y, q G.genericPoint = Q.genericPoint ∧
      Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_iv hX
  haveI : Y.IsSeparated := ⟨isSeparated_terminal_iv hY⟩
  obtain ⟨h, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  obtain ⟨g, hg, hPg, hgG⟩ :=
    exists_partialMap_apply_eq_iv hpq.isBirationalMorphism_fst.functionFieldMap_bijective hinv hG
  set g' : X.PartialMap Y := g.compHom q with hg'def
  have hg' : g'.toRationalMap = φ := by
    rw [← hcomp, hg'def, Scheme.RationalMap.compHom_toRationalMap, hg]
  have hPg' : P.genericPoint ∈ g'.domain := hPg
  have hval : g'.hom ⟨P.genericPoint, hPg'⟩ = q G.genericPoint := by
    rw [← hgG]; rfl
  have h2 : ¬ 2 ≤ Order.coheight (g'.hom ⟨P.genericPoint, hPg'⟩) :=
    fun h' => hP ((isExceptional_iff_coheight_iv g' hg' P hPg').mpr h')
  rw [hval] at h2
  have hle : Order.coheight (q G.genericPoint) ≤ 1 := by
    by_contra hlt
    exact h2 (by simpa [one_add_one_eq_two] using Order.add_one_le_of_lt (not_le.mp hlt))
  have hne := coheight_apply_ne_zero_iv hpq.isBirationalMorphism_snd.functionFieldMap_bijective G
  have h1 : Order.coheight (q G.genericPoint) = 1 :=
    le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1,
    (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1).symm, ?_⟩
  exact MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g' hg' hPg'
    (by rw [hval]; exact AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1)

/-- A prime divisor with a transform is not exceptional. -/
private theorem not_isExceptional_of_transformPrimeDivisor_eq_some' {X' Y' : Scheme.{0}}
    {φ : X'.RationalMap Y'} {P : Mori.PrimeDivisor X'} {E : Mori.PrimeDivisor Y'}
    (h : Mori.RationalMap.transformPrimeDivisor φ P = some E) :
    ¬ Mori.RationalMap.IsExceptional φ P := by
  rw [Mori.RationalMap.isExceptional_iff]
  intro H
  obtain ⟨hdef, -⟩ := Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h
  have h2 := H hdef
  have hsupp := Mori.RationalMap.support_transformPrimeDivisor h
  have h3 : closedsCodimension (Mori.RationalMap.transform φ P.idealSheaf.support) = 1 := by
    have : Mori.RationalMap.transform φ P.idealSheaf.support =
        ⟨_, (TopologicalSpace.IrreducibleCloseds.closureSingleton E.genericPoint).isClosed⟩ := by
      ext1
      rw [← hsupp, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      rfl
    rw [this, closedsCodimension_coe]
    exact E.codimension_closure_genericPoint
  rw [h3] at h2
  norm_num at h2

end Exceptional

section LinSys

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rle_smul {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (t : ℝ) :
    RDivisor.RLinearlyEquivalentOver π (t • D) (t • D') := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨k, l, t • r, φ, t • s, L, hL, ?_⟩
  rw [← smul_sub, e]
  simp [Finset.smul_sum, smul_smul, smul_add]

private theorem rle_add_right {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (E : RDivisor X) :
    RDivisor.RLinearlyEquivalentOver π (D + E) (D' + E) :=
  rle_of_sub_eq h (by rw [add_sub_add_right_eq_sub])

private theorem coeff_ne_zero_of_le_supp {C : RDivisor X} {P : Mori.PrimeDivisor X}
    (h : P.idealSheaf.support ≤ DivisorWithCoeffs.supp C) : C.coeff P ≠ 0 := by
  have hη : P.genericPoint ∈ P.idealSheaf.support := by
    have : P.genericPoint ∈ P.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact this
  obtain ⟨E, hE, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.1 (h hη)
  have := MMP.Flips.eq_of_genericPoint_mem_primeDivisor_support hmem
  subst this
  exact hE

/-- **Positivity from the stable base locus.** Let `D ≥ 0`, `D' ∼_{ℝ,U} D`, and `S` a finite set of
prime divisors, each of which is a component of `D` contained in `𝐁(D/U)`. If `D'` is nonnegative
off `S`, then `D' ≥ 0` and `D'` is positive on `S`. -/
private theorem nonneg_and_pos_of_stableBaseLocus (π : X ⟶ U) {D D' : RDivisor X} (hD0 : 0 ≤ D)
    (hlin : RDivisor.RLinearlyEquivalentOver π D' D) (S : Finset (Mori.PrimeDivisor X))
    (hS : ∀ P ∈ S, D.coeff P ≠ 0 ∧ P.idealSheaf.support ≤ RDivisor.stableBaseLocusOver π D)
    (hrest : ∀ P, P ∉ S → 0 ≤ D'.coeff P) :
    0 ≤ D' ∧ ∀ P ∈ S, 0 < D'.coeff P := by
  classical
  have hDpos : ∀ P ∈ S, 0 < D.coeff P := fun P hP =>
    lt_of_le_of_ne (hD0 P) (Ne.symm (hS P hP).1)
  have hbase : ∀ C ∈ RDivisor.realLinearSystemOver π D, ∀ P ∈ S, C.coeff P ≠ 0 := by
    intro C hC P hP
    refine coeff_ne_zero_of_le_supp ((hS P hP).2.trans ?_)
    exact iInf₂_le C hC
  have hS0 : ∀ P ∈ S, 0 ≤ D'.coeff P := by
    by_contra hcon
    push Not at hcon
    set T : Finset (Mori.PrimeDivisor X) := S.filter (fun P => D'.coeff P < 0) with hT
    have hTne : T.Nonempty := by
      obtain ⟨P, hP, hP0⟩ := hcon
      exact ⟨P, Finset.mem_filter.2 ⟨hP, hP0⟩⟩
    obtain ⟨P0, hP0T, hmax⟩ := Finset.exists_max_image T
      (fun P => -D'.coeff P / (D.coeff P - D'.coeff P)) hTne
    obtain ⟨hP0S, hP0neg⟩ := Finset.mem_filter.1 hP0T
    set t0 : ℝ := -D'.coeff P0 / (D.coeff P0 - D'.coeff P0) with ht0
    have hd0 := hDpos P0 hP0S
    have hden : 0 < D.coeff P0 - D'.coeff P0 := by linarith
    have ht0pos : 0 < t0 := div_pos (by linarith) hden
    have ht01 : t0 < 1 := by
      rw [ht0, div_lt_one hden]; linarith
    have hkey : t0 * D.coeff P0 + (1 - t0) * D'.coeff P0 = 0 := by
      have : t0 * (D.coeff P0 - D'.coeff P0) = -D'.coeff P0 := by
        rw [ht0]; field_simp
      linarith
    set C : RDivisor X := t0 • D + (1 - t0) • D' with hC
    have hCc : ∀ Q, C.coeff Q = t0 * D.coeff Q + (1 - t0) * D'.coeff Q := by
      intro Q
      simp [hC, DivisorWithCoeffs.coeff]
    have hC0 : 0 ≤ C := by
      intro Q
      change (0 : ℝ) ≤ C.coeff Q
      rw [hCc]
      by_cases hQS : Q ∈ S
      · by_cases hQ : D'.coeff Q < 0
        · have hQT : Q ∈ T := Finset.mem_filter.2 ⟨hQS, hQ⟩
          have hle := hmax Q hQT
          have hdq := hDpos Q hQS
          have hden' : 0 < D.coeff Q - D'.coeff Q := by linarith
          have : -D'.coeff Q ≤ t0 * (D.coeff Q - D'.coeff Q) := by
            have := (div_le_iff₀ hden').1 hle
            exact this
          nlinarith
        · have hQ' : 0 ≤ D'.coeff Q := not_lt.1 hQ
          have := hD0 Q
          have h1 : (0 : ℝ) ≤ D.coeff Q := this
          nlinarith
      · have := hrest Q hQS
        have h1 : (0 : ℝ) ≤ D.coeff Q := hD0 Q
        nlinarith
    have hCl : RDivisor.RLinearlyEquivalentOver π C D := by
      refine rle_of_sub_eq (rle_smul hlin (1 - t0)) ?_
      rw [hC]
      module
    exact hbase C ⟨hC0, hCl⟩ P0 hP0S (by rw [hCc]; exact hkey)
  have hall : 0 ≤ D' := by
    intro Q
    change (0 : ℝ) ≤ D'.coeff Q
    by_cases hQ : Q ∈ S
    · exact hS0 Q hQ
    · exact hrest Q hQ
  refine ⟨hall, fun P hP => lt_of_le_of_ne (hS0 P hP) (Ne.symm (hbase D' ⟨hall, hlin⟩ P hP))⟩

end LinSys

section Core

/-- **A neutral model is `K + Δ`-negative.** -/
private theorem isNegative_of_neutral
    {X Y U W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U]
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {A B D : RDivisor X} {f : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hf : IsNeutralModel sX sY π πY n K A B D f)
    (hA : A.IsBigOver π)
    (hD : (Divisor.toRDivisor K + (A + B)).RLinearlyEquivalentOver π D)
    (hcomp : ∀ P : Mori.PrimeDivisor X, D.coeff P ≠ 0 →
      IsRelativelyNef ℂ sX π (Finsupp.single P 1) ∨
        P.idealSheaf.support ≤ RDivisor.stableBaseLocusOver π D)
    (hpq : IsCommonResolution sX sY f p q) :
    BCHM.RationalMap.IsNegative sX sY π πY f (Divisor.toRDivisor K + (A + B)) := by
  classical
  have hXn : IsNormalVariety ℂ sX := hf.isQFactorial.1
  have hYn : IsNormalVariety ℂ sY := hf.isQFactorial_target.1
  have hφ := hf.isBirationalContractionOver
  haveI := hU
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  have hUn : IsNormalVariety ℂ sU := ⟨hUv, inferInstance⟩
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hU hφ.isGrothendieckProjective hπs
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hφ.isGrothendieckProjective_target hπYs
  haveI := hXp
  haveI := hYp
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : QuasiCompact sY := hYn.1.toQuasiCompact
  haveI : IsProper sY := isProper_of_isProjectiveMorphism _ hYp.isProjective
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hqs : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hqs]; exact hWp
  obtain ⟨h₀, hinv, hcompq⟩ := hpq.exists_isInverse_compHom
  have hbase : p ≫ π = q ≫ πY :=
    MMP.NonPositiveSections.comp_eq_comp_of_isOver f p q h₀ hinv hcompq
      hφ.isOver
  have hsemi := isSemiampleOver_transformDivisor hU hπs hπYs hf hA hpq
  set Dx : RDivisor X := Divisor.toRDivisor K + (A + B) with hDx
  set Dy : RDivisor Y := Mori.RationalMap.transformDivisor f Dx with hDy
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_iv hXn
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := isSeparated_terminal_iv hYn
  have hDxc : IsCartierCombination Dx :=
    MMP.Fourfold.IsQFactorial.isCartierCombination hf.isQFactorial Dx
  have hnefY : IsRelativelyNef ℂ sY πY Dy := hf.isRelativelyNef
  have hDyc : IsCartierCombination Dy := by
    obtain ⟨m, r, L, hL, hD', -⟩ := hnefY
    exact ⟨m, r, L, hL, hD'⟩
  have hDc : IsCartierCombination D := isCartierCombination_of_rle (rle_symm hD) hDxc
  obtain ⟨pD, hpD⟩ := (existsUnique_isRCartierPullback p hDxc).exists
  obtain ⟨qD, hqD⟩ := (existsUnique_isRCartierPullback q hDyc).exists
  obtain ⟨pDD, hpDD⟩ := (existsUnique_isRCartierPullback p hDc).exists
  have hG : ∀ P : Mori.PrimeDivisor X, ∃ G : Mori.PrimeDivisor W,
      Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P ∧
        ∀ G' : Mori.PrimeDivisor W,
          Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G' = some P →
            G' = G := fun P => by
    obtain ⟨G, hG1, hG2⟩ := MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hXn hWp.1
      hpq.isBirationalMorphism_fst P
    exact ⟨G, hG1, hG2⟩
  choose G hGP hGu using hG
  let S : Finset (Mori.PrimeDivisor X) :=
    D.support.filter (fun P => Mori.RationalMap.IsExceptional f P)
  have hSmem : ∀ P, P ∈ S ↔ Mori.RationalMap.IsExceptional f P := by
    intro P
    simp only [S, Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨fun h => h.2, fun h => ⟨hf.coeff_ne_zero_of_isExceptional P h, h⟩⟩
  obtain ⟨M, hM0, hMc, hMlin, hMavoid⟩ :=
    exists_effective_member_avoiding hYn hYp hUn hU hπYs hsemi (ι := S)
      (fun P => q (G P.1).genericPoint)
  obtain ⟨qM, hqM⟩ := (existsUnique_isRCartierPullback q hMc).exists
  have hqM0 : 0 ≤ qM :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback q (isRCartier_of_isCartierCombination hMc)
      hM0).2 qM hqM
  have hgen : ∀ E : Mori.PrimeDivisor W, E.genericPoint ∈ E.support := fun E => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hqMzero : ∀ P : S, qM.coeff (G P.1) = 0 := by
    intro P
    by_contra hne
    have hmem : (G P.1).genericPoint ∈ DivisorWithCoeffs.supp qM :=
      DivisorWithCoeffs.mem_supp_iff.2 ⟨G P.1, hne, hgen _⟩
    exact hMavoid P (mem_supp_of_mem_supp_pullback hqM hmem)
  have hpDD_pD : RDivisor.RLinearlyEquivalentOver (p ≫ π) pD pDD :=
    RDivisor.RLinearlyEquivalentOver.pullback hD hpD hpDD
  have hqM_qD : RDivisor.RLinearlyEquivalentOver (q ≫ πY) qM qD :=
    RDivisor.RLinearlyEquivalentOver.pullback hMlin hqM hqD
  rw [← hbase] at hqM_qD
  have h1 : RDivisor.RLinearlyEquivalentOver (p ≫ π) (qM + (pD - qD)) pD := by
    have := rle_add_right hqM_qD (pD - qD)
    rwa [show qD + (pD - qD) = pD by abel] at this
  have hlinW : RDivisor.RLinearlyEquivalentOver (p ≫ π) pDD (qM + (pD - qD)) :=
    rle_trans (rle_symm hpDD_pD) (rle_symm h1)
  have hpush := RDivisor.RLinearlyEquivalentOver.transformDivisor hXn hWp
    hpq.isBirationalMorphism_fst hlinW
  have hppD : Mori.RationalMap.transformDivisor (X := W) p.toRationalMap pDD = D :=
    MMP.Flips.transformDivisor_of_isRCartierPullback hXn hWp hpq.isBirationalMorphism_fst hpDD
  rw [hppD] at hpush
  set Dstar := Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (qM + (pD - qD))
    with hDstar
  have hDstar_lin : RDivisor.RLinearlyEquivalentOver π Dstar D := rle_symm hpush
  have hcoeffstar : ∀ P : Mori.PrimeDivisor X,
      Dstar.coeff P = (qM + (pD - qD)).coeff (G P) := fun P =>
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq (hGP P) (hGu P) _
  have hcoeffE : ∀ P : Mori.PrimeDivisor X,
      (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD)).coeff P =
        (pD - qD).coeff (G P) := fun P =>
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq (hGP P) (hGu P) _
  have hsubc : ∀ E : Mori.PrimeDivisor W, (pD - qD).coeff E = pD.coeff E - qD.coeff E := by
    intro E; simp [DivisorWithCoeffs.coeff_apply]
  have haddc : ∀ E : Mori.PrimeDivisor W,
      (qM + (pD - qD)).coeff E = qM.coeff E + (pD - qD).coeff E := by
    intro E; simp [DivisorWithCoeffs.coeff_apply]
  have hnonexc : ∀ P : Mori.PrimeDivisor X, ¬ Mori.RationalMap.IsExceptional f P →
      (pD - qD).coeff (G P) = 0 := by
    intro P hP
    have hGp : p (G P).genericPoint = P.genericPoint :=
      (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p (G P) P).1 (hGP P)
    obtain ⟨Q, hqG, hPQ⟩ := exists_transformPrimeDivisor_iv hXn hYn hpq hGp hP
    have hGQ : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap (G P) = some Q :=
      (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q (G P) Q).2 hqG
    have e1 : pD.coeff (G P) = Dx.coeff P :=
      hpD.coeff_of_transformPrimeDivisor_eq_some hXn hWp hpq.isBirationalMorphism_fst (hGP P)
    have e2 : qD.coeff (G P) = Dy.coeff Q :=
      hqD.coeff_of_transformPrimeDivisor_eq_some hYn hWq hpq.isBirationalMorphism_snd hGQ
    have e3 : Dy.coeff Q = Dx.coeff P :=
      IsBirationalContractionOver.coeff_transformDivisor hXn.1 hYn hφ hPQ Dx
    rw [hsubc, e1, e2, e3, sub_self]
  have hS : ∀ P ∈ S, D.coeff P ≠ 0 ∧
      P.idealSheaf.support ≤ RDivisor.stableBaseLocusOver π D := by
    intro P hP
    have hexc := (hSmem P).1 hP
    have hne := hf.coeff_ne_zero_of_isExceptional P hexc
    refine ⟨hne, ?_⟩
    rcases hcomp P hne with hnef | hle
    · exfalso
      haveI : QuasiCompact sX := hXn.1.toQuasiCompact
      have h0 := IsBirationalContractionOver.transformDivisor_single_ne_zero hXn hYn hπs hπYs hφ
        hnef
      rw [Mori.RationalMap.transformDivisor_single] at h0
      rcases hQ : Mori.RationalMap.transformPrimeDivisor f P with _ | Q
      · rw [hQ] at h0
        exact h0 (by simp)
      · exact not_isExceptional_of_transformPrimeDivisor_eq_some' hQ hexc
    · exact hle
  have hrest : ∀ P, P ∉ S → 0 ≤ Dstar.coeff P := by
    intro P hP
    have hnex : ¬ Mori.RationalMap.IsExceptional f P := fun h => hP ((hSmem P).2 h)
    rw [hcoeffstar, haddc, hnonexc P hnex, add_zero]
    exact hqM0 (G P)
  obtain ⟨hD'0, hpos⟩ := nonneg_and_pos_of_stableBaseLocus π hf.nonneg_divisor hDstar_lin S hS
    hrest
  have hexcE : ∀ P ∈ S, (pD - qD).coeff (G P) = Dstar.coeff P := by
    intro P hP
    rw [hcoeffstar, haddc, hqMzero ⟨P, hP⟩, zero_add]
  have hpush0 : 0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD) := by
    intro P
    change (0 : ℝ) ≤ (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD)).coeff P
    rw [hcoeffE]
    by_cases hP : P ∈ S
    · rw [hexcE P hP]; exact (hpos P hP).le
    · rw [hnonexc P (fun h => hP ((hSmem P).2 h))]
  have hsupp : ∀ P : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional f P →
      (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD)).coeff P ≠ 0 := by
    intro P hP
    have hPS := (hSmem P).2 hP
    rw [hcoeffE, hexcE P hPS]
    exact (hpos P hPS).ne'
  exact IsBirationalContractionOver.isNegative_of_transformDivisor_nonneg hXn hYn
    (IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX)
    (IsProjectiveVariety.isQuasiProjectiveVariety ℂ sY) hφ hpq hpD hqD hnefY hpush0 hsupp

end Core

/-- **A neutral model is a log terminal model.** Let `U` be a normal projective complex variety,
`π : X ⟶ U` and `π_Y : Y ⟶ U` morphisms over `ℂ`, and `f : X ⤏ Y` a neutral model over `U` for the
`ℚ`-factorial dlt pair `(X, A + B)` with respect to `A` and `D`, where `K` is a canonical divisor
of `X` of dimension `n`. If `A` is big over `U`, `K + A + B ∼_{ℝ,U} D`, and every component `P` of
`D` is either nef over `U` or contained in the stable base locus `𝐁(D/U)`, then `f` is a log
terminal model of `K + A + B` over `U`. -/
@[mmp "lem_bsl_contract"]
public theorem isLogTerminalModel
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U]
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {A B D : RDivisor X} {f : X.RationalMap Y}
    (hf : IsNeutralModel sX sY π πY n K A B D f)
    (hA : A.IsBigOver π)
    (hD : (Divisor.toRDivisor K + (A + B)).RLinearlyEquivalentOver π D)
    (hcomp : ∀ P : Mori.PrimeDivisor X, D.coeff P ≠ 0 →
      IsRelativelyNef ℂ sX π (Finsupp.single P 1) ∨
        P.idealSheaf.support ≤ RDivisor.stableBaseLocusOver π D) :
    IsLogTerminalModel sX sY π πY n K (A + B) f := by
  classical
  have hXn : IsNormalVariety ℂ sX := hf.isQFactorial.1
  have hYn : IsNormalVariety ℂ sY := hf.isQFactorial_target.1
  have hφ := hf.isBirationalContractionOver
  haveI := hU
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYn.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hφ.isGrothendieckProjective_target hπYs
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  obtain ⟨W, p, q, hpq, -, hWl, hWn, hWc, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU
      hXn hYn hφ.isGrothendieckProjective hφ.isGrothendieckProjective_target hπs hπYs
      hφ.isBirational hφ.isOver
  haveI := hWl
  haveI := hWn
  haveI := hWc
  haveI : IsIntegral W := hpq.isNormalVariety.1.toIsIntegral
  have hKΔ : IsCartierCombination (Divisor.toRDivisor K + (A + B)) :=
    MMP.Fourfold.IsQFactorial.isCartierCombination hf.isQFactorial _
  exact ⟨hf.isDivisoriallyLogTerminal.isLogCanonical hf.isCanonicalDivisor hKΔ,
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sY,
    hf.isQFactorial_target,
    isNegative_of_neutral hU hπs hπYs hf hA hD hcomp hpq,
    hf.isDivisoriallyLogTerminal_target, hf.isRelativelyNef⟩

end MMP.BCHM.RationalMap.IsNeutralModel
