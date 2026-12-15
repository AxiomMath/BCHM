module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.AdjointIdeal.ReducedSncBoundary
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.LogDiscrepancyPositiveInteger
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.TopFormDivisors
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.LogDiscrepancySmooth
public import MMP.AlgebraicGeometry.Singularities.LogResolution.MoriComparison
public import MMP.AlgebraicGeometry.Dimension.IntegralLocallyOfFiniteType

/-!
# Multiplier ideals and zero-boundary adjoint ideals agree

Let `X` be a smooth variety over a field `k` and `D` an effective `ℚ`-divisor on `X`. For the
empty boundary `Δ = 0` no prime divisor over `X` has log discrepancy zero, so the reduced sum `Γ`
vanishes, and the divisor `E` with `K_Y = μ^*K_X + E` is the relative canonical divisor
`K_{Y/X}`. Hence the reduced-boundary adjoint ideal `𝒥_{0,D} = μ_*𝒪_Y(E - ⌊μ^*D⌋)`, computed on
a projective log resolution `μ : Y ⟶ X` of `D`, is the multiplier ideal
`𝒥_μ(X, D) = μ_*𝒪_Y(K_{Y/X} - ⌊μ^*D⌋)` computed on the same `μ`, which is in particular a
multiplier ideal `𝒥(X, D)` of `D`.

## Main results

* `IsReducedAdjointIdealOn.isMultiplierIdealOn`: `𝒥_{0,D}` computed on `μ` is `𝒥_μ(X, D)`.

## Implementation notes

The adjoint ideal `IsReducedAdjointIdealOn` is stated for a Weil `ℚ`-divisor `D`, and the
multiplier ideal `Intersection.IsMultiplierIdealOn` for an `ℝ`-Cartier divisor in `Div(X) ⊗ ℝ`. The
two are matched through an `ℝ`-Cartier divisor `D'` whose Weil divisor
(`Intersection.IsWeilRDivisorOf`) is `D`; on the smooth variety `X` every Weil divisor is Cartier,
so such a `D'` exists. The conclusion is on the same log resolution `μ`; since the multiplier ideal
is independent of the resolution, it gives `𝒥_{0,D} = 𝒥(X, D)`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Fourfold

open MMP.Mori

section PullbackCoefficients

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (μ : Y ⟶ X) [IsDominant μ]

/-- The coefficient along a prime divisor `P` of `Y` of the pull-back along `μ` of a divisor of
`X`, all of whose divisors are Cartier, as an additive map. -/
private noncomputable def pbCoeff (hcart : ∀ L : Divisor X, L.IsCartier)
    (P : MMP.Mori.PrimeDivisor Y) : Divisor X →+ ℤ where
  toFun L := (L.pullback (hcart L)
    (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ L)).coeff P
  map_zero' := by
    rw [Divisor.IsPullback.pullback_eq Divisor.isCartier_zero (Divisor.isPullback_zero _)]
    rfl
  map_add' L₁ L₂ := by
    have h := Divisor.IsPullback.add (hcart L₁) (hcart L₂)
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ (L₁ + L₂))
      (Divisor.isPullback_pullback (hcart L₁)
        (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ L₁))
      (Divisor.isPullback_pullback (hcart L₂)
        (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ L₂))
    rw [Divisor.IsPullback.pullback_eq (hcart (L₁ + L₂)) h]
    rfl

private theorem coeff_eq_pbCoeff (hcart : ∀ L : Divisor X, L.IsCartier) {L : Divisor X}
    {hB : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ L.supp}
    {L' : Divisor Y} (h : L.IsPullback μ hB L') (P : MMP.Mori.PrimeDivisor Y) :
    L'.coeff P = pbCoeff μ hcart P L := by
  rw [← Divisor.IsPullback.pullback_eq (hcart L) h]
  rfl

private theorem pbCoeff_eq_sum (hcart : ∀ L : Divisor X, L.IsCartier) (P : MMP.Mori.PrimeDivisor Y)
    (L : Divisor X) (S : Finset (MMP.Mori.PrimeDivisor X)) (hS : L.support ⊆ S) :
    pbCoeff μ hcart P L =
      ∑ Q ∈ S, L.coeff Q * pbCoeff μ hcart P (Finsupp.single Q 1) := by
  classical
  have h1 : L = ∑ Q ∈ S, Finsupp.single Q (L.coeff Q) := by
    conv_lhs => rw [← Finsupp.sum_single L]
    exact Finsupp.sum_of_support_subset L hS _ (by simp)
  conv_lhs => rw [h1]
  rw [map_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have : (Finsupp.single Q (L.coeff Q) : Divisor X) = L.coeff Q • Finsupp.single Q 1 := by
    rw [Finsupp.smul_single_one]
  rw [this, map_zsmul, smul_eq_mul]

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant' {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : MMP.Intersection.PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' MMP.Intersection.cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((MMP.Intersection.isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ MMP.Intersection.cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (MMP.Intersection.isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact MMP.Intersection.notMem_cartierSupport_of_isArtinianRing A (genericPoint X)
    (hdense (Set.mem_univ _))

end PullbackCoefficients

section WeilPullback

open MMP.Intersection

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {μ : Y ⟶ X} [IsDominant μ]

/-- **The pull-back of a `ℚ`-divisor on a smooth variety is the Weil pull-back of an
`ℝ`-Cartier divisor with the same Weil divisor.** -/
private theorem isWeilPullback_toRDivisor
    (hcart : ∀ L : Divisor X, L.IsCartier) (hq : ∀ B : QDivisor X, B.IsQCartier)
    {D : QDivisor X} {hD0 : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ D.supp}
    {F : QDivisor Y} (hF : D.IsPullback μ hD0 F)
    {D' : RCartierDivisor X} (hD' : IsWeilRDivisorOf D' (QDivisor.toRDivisor D)) :
    IsWeilPullback μ D' (QDivisor.toRDivisor F) := by
  classical
  haveI : IsNoetherian Y := {}
  obtain ⟨m, c, A, wA, hrep, hA, hw⟩ := hD'
  choose A' hA' using fun i => exists_isPullback (pullbackCondition_of_isDominant' μ (A i))
  choose wA' hwA' using fun i => exists_isWeilDivisorOfCartier (A' i)
  have hpb : ∀ i, (wA i).IsPullback μ
      (fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ (wA i) Z)
      (wA' i) := fun i =>
    isPullback_of_isWeilDivisorOfCartier μ (hA i) (hA' i) (hwA' i) _
  have hcoef : ∀ i P, ((wA' i).coeff P : ℝ) = (pbCoeff μ hcart P (wA i) : ℝ) := fun i P => by
    rw [coeff_eq_pbCoeff μ hcart (hpb i) P]
  have hFc : ∀ P, ((F.coeff P : ℚ) : ℝ) = ∑ i, c i * ((wA' i).coeff P : ℝ) := by
    intro P
    set m₀ := D.cartierIndex (hq D) with hm₀def
    have hm₀ : 0 < m₀ := QDivisor.cartierIndex_pos (hq D)
    obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul (hq D)
    obtain ⟨D₁, hD₁, hp₁⟩ := hF m₀ hm₀ D₀ hD₀ hD₀c
    have e1 : (D₁.coeff P : ℝ) = (m₀ : ℝ) * ((F.coeff P : ℚ) : ℝ) := by
      have := congrArg (fun G : QDivisor Y => G.coeff P) hD₁
      simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul] at this
      have h2 : (D₁.coeff P : ℚ) = (m₀ : ℚ) * F.coeff P := by exact_mod_cast this
      exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) h2
    have e2 : ∀ Q, (D₀.coeff Q : ℝ) = (m₀ : ℝ) * ((D.coeff Q : ℚ) : ℝ) := by
      intro Q
      have := congrArg (fun G : QDivisor X => G.coeff Q) hD₀
      simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul] at this
      have h2 : (D₀.coeff Q : ℚ) = (m₀ : ℚ) * D.coeff Q := by exact_mod_cast this
      exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) h2
    have e3 : ∀ Q, ((D.coeff Q : ℚ) : ℝ) = ∑ i, c i * ((wA i).coeff Q : ℝ) := by
      intro Q
      have := congrArg (fun G : RDivisor X => G.coeff Q) hw
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul] at this
      have e : ∀ L : Divisor X, (Divisor.toRDivisor L) Q = ((L Q : ℤ) : ℝ) := fun L =>
        Divisor.coeff_toRDivisor L Q
      have e' : (QDivisor.toRDivisor D) Q = ((D Q : ℚ) : ℝ) := QDivisor.coeff_toRDivisor D Q
      simp only [e, e'] at this
      exact this
    set S : Finset (MMP.Mori.PrimeDivisor X) :=
      D₀.support ∪ Finset.univ.biUnion fun i => (wA i).support with hSdef
    have hS0 : D₀.support ⊆ S := Finset.subset_union_left
    have hSi : ∀ i, (wA i).support ⊆ S := fun i =>
      (Finset.subset_biUnion_of_mem (fun i => (wA i).support) (Finset.mem_univ i)).trans
        Finset.subset_union_right
    have h1 := congrArg (Int.cast : ℤ → ℝ) (pbCoeff_eq_sum μ hcart P D₀ S hS0)
    have h2 := fun i => congrArg (Int.cast : ℤ → ℝ) (pbCoeff_eq_sum μ hcart P (wA i) S (hSi i))
    push_cast at h1 h2
    have hm0 : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
    have key : (m₀ : ℝ) * ((F.coeff P : ℚ) : ℝ) =
        (m₀ : ℝ) * ∑ i, c i * (pbCoeff μ hcart P (wA i) : ℝ) := by
      rw [← e1, coeff_eq_pbCoeff μ hcart hp₁ P, h1]
      simp_rw [e2, e3, h2]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [mul_left_cancel₀ hm0 key]
    exact Finset.sum_congr rfl fun i _ => by rw [hcoef i P]
  refine ⟨m, c, A, ∑ i, A' i ⊗ₜ c i,
    ⟨hrep, fun i => pullbackCondition_of_isDominant' μ (A i), A', rfl, hA'⟩, ?_⟩
  refine ⟨m, c, A', wA', rfl, hwA', ?_⟩
  refine DivisorWithCoeffs.ext' fun P => ?_
  rw [QDivisor.coeff_toRDivisor, hFc P]
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show (Divisor.toRDivisor (wA' i)) P = (((wA' i) P : ℤ) : ℝ) from
      Divisor.coeff_toRDivisor _ P]

end WeilPullback

section RelativeCanonical

open MMP.Intersection

/-- The relative canonical divisor `K_{X'/X}` of a birational morphism of non-singular
varieties exists. -/
private theorem exists_isRelativeCanonicalDivisor_aux {k : Type u} [Field k] {X V : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral V] [MMP.Mori.IsVariety k sX]
    (hX : MMP.Mori.IsSmoothScheme sX) {g : V ⟶ X} [MMP.Mori.IsVariety k (g ≫ sX)]
    (hV : MMP.Mori.IsSmoothScheme (g ≫ sX)) (hg : MMP.Mori.IsBirationalMorphism g) :
    ∃ K : V.CartierDivisor, IsRelativeCanonicalDivisor sX g K := by
  haveI : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (g ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation sX :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : LocallyOfFinitePresentation (g ≫ sX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : Smooth sX := (MMP.Mori.isSmoothScheme_iff _).mp hX
  haveI : Smooth (g ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hV
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_isIntegral (g ≫ sX)
  have hdX : topologicalKrullDim X = topologicalKrullDim V :=
    topologicalKrullDim_eq_of_isBirationalMorphism sX (g ≫ sX) hg
  have := smoothOfRelativeDimension_of_isVariety sX n (hdX.trans hn)
  have := smoothOfRelativeDimension_of_isVariety (g ≫ sX) n hn
  have hiX := Stacks.Discriminant.isInvertible_relativeDifferentialForms sX n
  haveI : Stacks.Ample.IsInvertibleModule V (Scheme.Hom.relativeDifferentialForms (g ≫ sX) n) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (g ≫ sX) n
  haveI : Stacks.Ample.IsInvertibleModule V ((Scheme.Modules.pullback g).obj
      (Scheme.Hom.relativeDifferentialForms sX n)) :=
    @Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback _ _
      g.toLRSHom.toShHom _ hiX
  have hreg := isRegularHom_jacobianSection sX hg n
  obtain ⟨K, hK⟩ := hreg.exists_isDivisorOfHom
  exact ⟨K, n, hn, Or.inl ⟨hreg, hK⟩⟩

/-- **The log discrepancy over a smooth variety.** If `(Y, φ, E)` is a divisor over a smooth
variety `X` with `Y` smooth, `K = K_{Y/X}` and `wK` its Weil divisor, every log discrepancy of `E`
with respect to `(X, 0)` is `1 + coeff_E(K_{Y/X})`. -/
private theorem eq_one_add_coeff_of_isLogDiscrepancy {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X]
    [IsNormal X] {E : MMP.Flips.SmoothProperDivisorOver k sX} {n : ℕ} {a : ℝ}
    (ha : MMP.Intersection.IsLogDiscrepancy sX n 0 E.toDivisorOver a)
    {K : E.Y.CartierDivisor} (hK : IsRelativeCanonicalDivisor sX E.f K) {wK : Divisor E.Y}
    (hwK : IsWeilDivisorOfCartier K wK) : a = 1 + (wK.coeff E.E : ℝ) := by
  classical
  haveI hYs := E.isSmoothVariety
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral sX
  haveI : IsIntegral E.Y := AlgebraicGeometry.IsVariety.toIsIntegral (E.f ≫ sX)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hXv : MMP.Mori.IsVariety k sX := inferInstance
  have hYv : MMP.Mori.IsVariety k (E.f ≫ sX) := inferInstance
  have hXsm : MMP.Mori.IsSmoothScheme sX := (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  have hYsm : MMP.Mori.IsSmoothScheme (E.f ≫ sX) :=
    (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  haveI : LocallyOfFiniteType (E.f ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian E.Y := LocallyOfFiniteType.isLocallyNoetherian (E.f ≫ sX)
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  haveI : IsNormal E.Y := isNormal_of_smooth_over_field (E.f ≫ sX)
  haveI : IsNoetherian E.Y := ⟨⟩
  haveI : IsDominant E.f := E.isBirationalMorphism.isDominant
  obtain ⟨-, -, ω, hω0, ⟨K₁, hK₁, hK₁c⟩, m, r, C, C', hCc, hsum, hpb, haeq⟩ := ha
  have hn : topologicalKrullDim X = n := hK₁.topologicalKrullDim_eq
  have hXn : MMP.Mori.IsNormalVariety k sX := ⟨hXv, inferInstance⟩
  have hDiv : MMP.Mori.divisorOfForm ω = K₁ :=
    MMP.Mori.DivisorWithCoeffs.ext' fun Γ => by rw [MMP.Mori.coeff_divisorOfForm, hK₁c]
  have hK₁cart : K₁.IsCartier :=
    (MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 K₁
  obtain ⟨D, hD⟩ := hK₁cart.exists_isWeilDivisorOfCartier
  obtain ⟨D', hD'⟩ := MMP.Intersection.exists_isPullback
    (pullbackCondition_of_isDominant' E.f D)
  obtain ⟨wD', hwD'⟩ := MMP.Intersection.exists_isWeilDivisorOfCartier D'
  have hB := MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp E.f K₁
  have hform := MMP.Intersection.IsRelativeCanonicalDivisor.divisorOfForm_pullbackRationalPluriForms
    hXsm hYsm E.isBirationalMorphism hn hω0 (hDiv ▸ hD) hD' hwD' hK hwK
  have hbridge := MMP.Fourfold.isPullback_of_isWeilDivisorOfCartier E.f hD hD' hwD' hB
  have hcoeff := congrArg (fun G => MMP.Mori.DivisorWithCoeffs.coeff G E.E) hform
  simp only [MMP.Mori.coeff_divisorOfForm, MMP.Mori.DivisorWithCoeffs.coeff_add,
    one_smul] at hcoeff
  have h1 : (E.toDivisorOver.ordPullback ω : ℝ) = (wD'.coeff E.E : ℝ) + (wK.coeff E.E : ℝ) := by
    exact_mod_cast hcoeff
  set x := E.f E.E.genericPoint with hx
  obtain ⟨V₀, hV₀, φ₀, hφ₀⟩ := hK₁cart x
  choose V hV φ hφ using fun i => hCc i x
  let Z0 := MMP.Mori.pointComponent x
  let g : Fin m → X.functionField := fun i =>
    MMP.Threefold.Mori.Helpers.evalFF Z0 ((φ i : MMP.Mori.RationalFunctions X))
  let g₀ : X.functionField :=
    MMP.Threefold.Mori.Helpers.evalFF Z0 ((φ₀ : MMP.Mori.RationalFunctions X))
  have hg : ∀ i, g i ≠ 0 := fun i => ((φ i).isUnit.map _).ne_zero
  have hg₀ : g₀ ≠ 0 := (φ₀.isUnit.map _).ne_zero
  have hZ : ∀ Γ : MMP.Mori.PrimeDivisor X, Γ.component = Z0 := fun Γ => Subsingleton.elim
    (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := X)) _ _
  have hgΓ : ∀ (Γ : MMP.Mori.PrimeDivisor X) (i : Fin m), x ∈ Γ.support →
      X.ord (g i) Γ.genericPoint = (C i).coeff Γ := by
    intro Γ i hΓ
    rw [hφ i Γ ⟨x, hΓ, hV i⟩, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ]
  have hgΓ₀ : ∀ Γ : MMP.Mori.PrimeDivisor X, x ∈ Γ.support →
      X.ord g₀ Γ.genericPoint = K₁.coeff Γ := by
    intro Γ hΓ
    rw [hφ₀ Γ ⟨x, hΓ, hV₀⟩, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ]
  let G : Option (Fin m) → X.functionField := fun j => Option.elim j g₀ g
  let w : Option (Fin m) → ℝ := fun j => Option.elim j 1 fun i => -r i
  have hG : ∀ j, G j ≠ 0 := by
    rintro (_ | i)
    exacts [hg₀, hg i]
  have key := MMP.Threefold.Bridges.sum_ord_functionFieldMap_eq_zero (f := E.f) E.E G hG w
    fun Γ hΓ => by
      have e1 := hsum Γ
      have e2 := hK₁c Γ
      simp only [Fintype.sum_option, G, w, Option.elim]
      simp_rw [hgΓ Γ _ hΓ, hgΓ₀ Γ hΓ]
      have e5 : ∑ i, ((C i).coeff Γ : ℝ) * -r i = -∑ i, r i * ((C i).coeff Γ : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e5]
      have e3 : ((0 : MMP.Mori.RDivisor X).coeff Γ) = 0 := rfl
      rw [e3, add_zero] at e1
      have e4 : ((K₁.coeff Γ : ℤ) : ℝ) = (Γ.ordForm ω : ℝ) := by exact_mod_cast e2
      linear_combination e4 + e1
  have hcoeff₀ : (wD'.coeff E.E : ℝ) =
      E.Y.ord (functionFieldMap E.f g₀) E.E.genericPoint := by
    exact_mod_cast MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hbridge hφ₀ E.E hV₀ Z0
  have hcoeffi : ∀ i, ((C' i).coeff E.E : ℝ) =
      E.Y.ord (functionFieldMap E.f (g i)) E.E.genericPoint := by
    intro i
    obtain ⟨hC, hCp⟩ := hpb i
    exact_mod_cast MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hCp (hφ i) E.E (hV i) Z0
  simp only [Fintype.sum_option, G, w, Option.elim] at key
  simp_rw [hcoeffi] at haeq
  have e5 : ∑ i, (E.Y.ord (functionFieldMap E.f (g i)) E.E.genericPoint : ℝ) * -r i =
      -∑ i, r i * (E.Y.ord (functionFieldMap E.f (g i)) E.E.genericPoint : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e5] at key
  linear_combination haeq + h1 + hcoeff₀ + key

end RelativeCanonical

/-- **Multiplier ideals and zero-boundary adjoint ideals agree.** Let `X` be a smooth variety and
`D` an effective `ℚ`-divisor on `X`. If `J = 𝒥_{0,D}` is the reduced-boundary adjoint ideal with
boundary `Δ = 0`, computed on the projective log resolution `μ : Y ⟶ X` of `D`, and `D'` is an
`ℝ`-Cartier divisor with Weil divisor `D`, then `J = 𝒥_μ(X, D')` is the multiplier ideal of `D'`
computed on `μ`; in particular `J` is the multiplier ideal `𝒥(X, D)`. -/
@[mmp "lem_ami_multiplier_ideal_adjoint_bridge"]
public theorem IsReducedAdjointIdealOn.isMultiplierIdealOn {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {D : QDivisor X} {μ : Y ⟶ X} {J : X.Opens → Set X.functionField}
    (h : IsReducedAdjointIdealOn sX 0 D μ J) {D' : MMP.Intersection.RCartierDivisor X}
    (hD' : MMP.Intersection.IsWeilRDivisorOf D' (QDivisor.toRDivisor D)) :
    MMP.Intersection.IsMultiplierIdealOn sX D' μ J := by
  classical
  obtain ⟨hXn, hXs, hΔ, hDnn, hstr, hlog, hY, hLN, hN, hdom, hYn, hbir, hD0, Γ, E, F, hΓ, hE, hF,
    hJ⟩ := h
  haveI := hY
  haveI := hLN
  haveI := hN
  haveI := hdom
  have hXv : AlgebraicGeometry.IsVariety k sX := hXn.1
  have hYv : AlgebraicGeometry.IsVariety k (μ ≫ sX) := hYn.1
  haveI := hXv
  haveI := hYv
  haveI : Smooth sX := (MMP.Mori.isSmoothScheme_iff _).mp hXs
  haveI : Smooth (μ ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hlog.isSmoothScheme
  haveI : IsSmoothVariety k sX := (isSmoothVariety_iff k sX).2 ⟨hXv, inferInstance⟩
  haveI hYsmooth : IsSmoothVariety k (μ ≫ sX) := (isSmoothVariety_iff k _).2 ⟨hYv, inferInstance⟩
  haveI : LocallyOfFiniteType (μ ≫ sX) := hYv.toLocallyOfFiniteType
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  haveI : IsNoetherian Y := ⟨⟩
  have hcart := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  have hq := MMP.Fourfold.isQCartier_of_isSmoothScheme hXs
  obtain ⟨K, hK⟩ := exists_isRelativeCanonicalDivisor_aux hXs hlog.isSmoothScheme hbir
  obtain ⟨wK, hwK⟩ := MMP.Intersection.exists_isWeilDivisorOfCartier K
  have hwKnn : ∀ P, 0 ≤ wK.coeff P := fun P => (hwK P).nonneg_of_isEffective
    (MMP.Intersection.IsRelativeCanonicalDivisor.isEffective sX hbir hK)
  let Esp : MMP.Mori.PrimeDivisor Y → MMP.Flips.SmoothProperDivisorOver k sX := fun P =>
    { Y := Y, f := μ, isNormalVariety := hYn, isBirationalMorphism := hbir, E := P,
      isProper := hlog.isProper, isSmoothVariety := hYsmooth }
  have hdisc : ∀ (P : MMP.Mori.PrimeDivisor Y) (n : ℕ) (a : ℝ),
      MMP.Intersection.IsLogDiscrepancy sX n (Divisor.toRDivisor (0 : Divisor X))
        ⟨Y, μ, hYn, hbir, P⟩ a → a = 1 + (wK.coeff P : ℝ) := fun P n a ha => by
    rw [map_zero] at ha
    exact eq_one_add_coeff_of_isLogDiscrepancy (E := Esp P) ha hK hwK
  have hΓ0 : ∀ P, Γ.coeff P = 0 := by
    intro P
    rcases hΓ.1 P with h0 | h1
    · exact h0
    · exfalso
      obtain ⟨n, hn⟩ := (hΓ.2 P).mp h1
      have h2 := hdisc P n 0 hn
      have h3 : (0 : ℝ) ≤ wK.coeff P := by exact_mod_cast hwKnn P
      linarith
  have hEw : E = wK := by
    refine DivisorWithCoeffs.ext' fun P => ?_
    obtain ⟨n, a, ha, hEa⟩ := hE P
    have h2 := hdisc P n a ha
    rw [hΓ0 P] at hEa
    have h3 : (E.coeff P : ℝ) = wK.coeff P := by rw [hEa, h2]; push_cast; ring
    exact_mod_cast h3
  have hFw : MMP.Intersection.IsWeilPullback μ D' (QDivisor.toRDivisor F) :=
    isWeilPullback_toRDivisor hcart hq hF hD'
  have hBdiv : Divisor.toQDivisor (0 : Divisor X) + D = D := by simp
  have hlog' : MMP.Mori.IsLogResolution sX (QDivisor.toRDivisor D) μ := by
    have h2 := hlog.toIsLogResolution
    rwa [hBdiv] at h2
  have hLR := hlog'.isLogResolution_of_supp_le hlog.isProjectiveMorphism hYv hD' le_rfl hFw
  refine ⟨hLR, hY, hLN, hN, hdom, K, wK, QDivisor.toRDivisor F, hK, hwK, hFw, ?_⟩
  rw [hJ, hEw]

end MMP.Fourfold
