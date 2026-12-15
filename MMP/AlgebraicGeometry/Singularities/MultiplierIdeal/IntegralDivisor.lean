module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.EffectiveIdealSheaf
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardTwist
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Divisor.Arithmetic
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalImagePushforward

/-!
# The multiplier ideal of an integral divisor

Let `X` be a non-singular variety over a field `k` and `G` a Cartier divisor on `X`, viewed as
the integral `ℝ`-divisor `G ⊗ 1`. Then the multiplier ideal `𝒥(X, G)` is `𝒪_X(-G)`: on a log
resolution `μ : X' ⟶ X` the pull-back `μ^*G` is integral, so `⌊μ^*G⌋ = μ^*G`, and
`μ_*𝒪_{X'}(K_{X'/X} - μ^*G) = 𝒪_X(-G) · μ_*𝒪_{X'}(K_{X'/X}) = 𝒪_X(-G)`.

## Main results

* `Intersection.IsMultiplierIdeal.eq_multiplierIdealSections_id_neg`: `𝒥(X, G) = 𝒪_X(-G)`.

## Implementation notes

* A multiplier ideal is recorded by its sections over the opens of `X`, as subsets of `K(X)`
  (`Intersection.IsMultiplierIdeal`), and `𝒪_X(-G) ⊆ K(X)` is
  `Intersection.multiplierIdealSections (𝟙 X) (-[G])` for the Weil divisor `[G]` of `G`, which on
  the normal scheme `X` is the line bundle of `-G`. Over the empty open both sides have the single
  section `0`.
* [lazarsfeld2004] assumes `G` effective, which makes `𝒪_X(-G)` an ideal of `𝒪_X`; the equality
  `𝒥(X, G) = 𝒪_X(-G)` of submodules of `K(X)` holds for every integral divisor, and is stated so.
* [lazarsfeld2004] works over `ℂ`; the argument computes on any given log resolution and uses no
  hypothesis on the base field.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry II*][lazarsfeld2004], §9.2.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct Pointwise

namespace MMP.Intersection

open MMP.Mori (Divisor RDivisor DivisorWithCoeffs)

section Helpers

variable {X X' : Scheme.{u}}

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant' [IsIntegral X] [IsLocallyNoetherian X]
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
    closure_minimal (Set.range_subset_iff.mpr fun y => hsub (Set.mem_univ y))
      (isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact notMem_cartierSupport_of_isArtinianRing A (genericPoint X) (hdense (Set.mem_univ _))

/-- Pull-back of Cartier divisors is additive. -/
private theorem isPullback_add' {f : X' ⟶ X} {D₁ D₂ : X.CartierDivisor}
    {D₁' D₂' : X'.CartierDivisor} (h₁ : IsPullback f D₁ D₁') (h₂ : IsPullback f D₂ D₂')
    (hc : PullbackCondition f (D₁ + D₂)) : IsPullback f (D₁ + D₂) (D₁' + D₂') := by
  refine ⟨hc, fun y => ?_⟩
  obtain ⟨a₁, b₁, ⟨g₁, hg₁, hab₁⟩, ha₁, hb₁, g₁', hg₁', h₁'⟩ := h₁.2 y
  obtain ⟨a₂, b₂, ⟨g₂, hg₂, hab₂⟩, ha₂, hb₂, g₂', hg₂', h₂'⟩ := h₂.2 y
  refine ⟨a₁ * a₂, b₁ * b₂, ⟨g₁ * g₂, hg₁.add hg₂, hab₁.mul hab₂⟩, ?_, ?_,
    g₁' * g₂', hg₁'.add hg₂', ?_⟩
  · rw [map_mul]; exact mul_mem ha₁ ha₂
  · rw [map_mul]; exact mul_mem hb₁ hb₂
  · rw [map_mul, map_mul]; exact h₁'.mul h₂'

/-- The pull-back `f^* : Div(X) → Div(X')` along a morphism satisfying the pull-back condition
for every divisor. -/
private noncomputable def pullbackHom' [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    (f : X' ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) :
    X.CartierDivisor →+ X'.CartierDivisor :=
  AddMonoidHom.mk' (fun A => (exists_isPullback (hf A)).choose) fun A B =>
    (exists_isPullback (hf (A + B))).choose_spec.unique
      (isPullback_add' (exists_isPullback (hf A)).choose_spec
        (exists_isPullback (hf B)).choose_spec (hf _))

private theorem isPullback_pullbackHom' [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    (f : X' ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) (A : X.CartierDivisor) :
    IsPullback f A (pullbackHom' f hf A) :=
  (exists_isPullback (hf A)).choose_spec

/-- Every Cartier divisor on a Noetherian integral scheme has a Weil divisor. -/
private theorem exists_isWeilDivisorOfCartier' [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (A : X.CartierDivisor) :
    ∃ w : Divisor X, IsWeilDivisorOfCartier A w := by
  have hfin := MMP.Mori.finite_setOf_genericPoint_mem (isClosed_cartierSupport A)
    (fun s hs h0 => by
      have : Ring.KrullDimLE 0 (X.presheaf.stalk s) :=
        krullDimLE_of_coheight_le (by simp [h0])
      have : IsArtinianRing (X.presheaf.stalk s) := isArtinianRing_iff_krullDimLE_zero.mpr this
      exact notMem_cartierSupport_of_isArtinianRing A s hs)
  refine ⟨Finsupp.ofSupportFinite (fun P => primeDivisorOrder P A) (hfin.subset fun P hP => ?_),
    fun P => ?_⟩
  · by_contra h
    refine hP ((isOrderAlong_primeDivisorOrder A P).eq_zero_of_not_subset fun h' => h ?_)
    change (primeDivisorSubvariety P).genericPoint ∈ cartierSupport A
    exact genericPoint_mem_cartierSupport_iff.mpr h'
  · rw [MMP.Mori.DivisorWithCoeffs.coeff_apply, Finsupp.ofSupportFinite_coe]
    exact isOrderAlong_primeDivisorOrder A P

/-- The Weil divisor of `-A` is `-[A]`. -/
private theorem isWeilDivisorOfCartier_neg' [IsLocallyNoetherian X] {A : X.CartierDivisor}
    {w : Divisor X} (h : IsWeilDivisorOfCartier A w) : IsWeilDivisorOfCartier (-A) (-w) := by
  intro P
  have := isOrderAlong_primeDivisorOrder (-A) P
  rw [map_neg, (h P).primeDivisorOrder_eq] at this
  simpa [DivisorWithCoeffs.coeff_neg] using this

/-- The Weil divisor of `1 ⊗ A` is the Weil divisor of `A`. -/
private theorem isWeilRDivisorOf_ofDivisor' {A : X.CartierDivisor}
    {w : Divisor X} (h : IsWeilDivisorOfCartier A w) :
    IsWeilRDivisorOf (CartierDivisorWithCoeffs.ofDivisor ℝ A) (MMP.Mori.Divisor.toRDivisor w) :=
  ⟨1, fun _ => 1, fun _ => A, fun _ => w,
    by simp [CartierDivisorWithCoeffs.IsRepresentation, CartierDivisorWithCoeffs.ofDivisor],
    fun _ => h, by simp⟩

/-- Every Weil divisor of a pull-back of the integral divisor `G ⊗ 1` is the (integral) Weil
divisor of the pull-back of `G`. -/
private theorem eq_toRDivisor_of_isWeilPullback_ofDivisor [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X'] {μ : X' ⟶ X} [IsDominant μ] {G : X.CartierDivisor}
    {F : RDivisor X'} (hF : IsWeilPullback μ (CartierDivisorWithCoeffs.ofDivisor ℝ G) F)
    {wG' : Divisor X'}
    (hw : IsWeilDivisorOfCartier (pullbackHom' μ (pullbackCondition_of_isDominant' μ) G) wG') :
    F = MMP.Mori.Divisor.toRDivisor wG' := by
  obtain ⟨m, c, A, D', ⟨hrep, -, A', hrep', hA'⟩, hD'⟩ := hF
  have hpc := pullbackCondition_of_isDominant' μ
  have hD : D' = pullbackHom' μ hpc G ⊗ₜ (1 : ℝ) := by
    unfold CartierDivisorWithCoeffs.IsRepresentation at hrep hrep'
    have hA'φ : ∀ i, A' i = pullbackHom' μ hpc (A i) :=
      fun i => (hA' i).unique (isPullback_pullbackHom' μ hpc _)
    have h1 := congrArg (LinearMap.rTensor ℝ (pullbackHom' μ hpc).toIntLinearMap) hrep
    rw [map_sum] at h1
    simp only [LinearMap.rTensor_tmul, AddMonoidHom.coe_toIntLinearMap] at h1
    have h0 : (LinearMap.rTensor ℝ (pullbackHom' μ hpc).toIntLinearMap)
        (CartierDivisorWithCoeffs.ofDivisor ℝ G) = pullbackHom' μ hpc G ⊗ₜ (1 : ℝ) := by
      simp [CartierDivisorWithCoeffs.ofDivisor]
    rw [h0] at h1
    rw [hrep']
    simp_rw [hA'φ]
    exact h1.symm
  rw [hD] at hD'
  exact hD'.unique (isWeilRDivisorOf_ofDivisor' hw)

/-- If `N` agrees with `𝒪_X` over every non-empty open, then the sheaf product `𝒪_X(A) · N` is
`𝒪_X(A)`. -/
private theorem setOf_mem_span_mul_eq' [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (wA : Divisor X) (N : X.Opens → Set X.functionField)
    (hN : ∀ V : X.Opens, Nonempty V → N V = multiplierIdealSections (𝟙 X) 0 V) (U : X.Opens) :
    {g | (U = ⊥ → g = 0) ∧ ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧
        g ∈ Submodule.span ℤ (multiplierIdealSections (𝟙 X) wA V * N V)} =
      multiplierIdealSections (𝟙 X) wA U := by
  ext g
  constructor
  · rintro ⟨h0, hg⟩
    refine ⟨fun hU => h0 (by simpa using hU), fun P hP => ?_⟩
    have hη : P.genericPoint ∈ U := genericPoint_mem_of_support_inter_nonempty P hP
    obtain ⟨V, hxV, -, hgV⟩ := hg _ hη
    have hPV : (P.support ∩ (𝟙 X) ⁻¹ᵁ V).Nonempty :=
      support_inter_nonempty_of_genericPoint_mem P hxV
    refine (Submodule.span_le
      (p := ((P.valuationOver (𝟙 X)).leAddSubgroup _).toIntSubmodule)).mpr ?_ hgV
    rintro _ ⟨a, ha, m, hm, rfl⟩
    rw [hN V ⟨⟨_, hxV⟩⟩] at hm
    change P.valuationOver (𝟙 X) (a * m) ≤ _
    rw [map_mul]
    calc _ ≤ WithZero.exp (wA.coeff P) * WithZero.exp ((0 : Divisor X).coeff P) :=
          mul_le_mul' (ha.2 P hPV) (hm.2 P hPV)
      _ = _ := by simp
  · intro hg
    refine ⟨fun hU => hg.1 (by simpa using hU), fun x hx =>
      ⟨U, hx, le_rfl, Submodule.subset_span ⟨g, hg, 1, ?_, mul_one g⟩⟩⟩
    rw [hN U ⟨⟨x, hx⟩⟩]
    refine ⟨fun hU => absurd (show x ∈ (𝟙 X) ⁻¹ᵁ U from hx) (by rw [hU]; exact id), fun P _ => ?_⟩
    simp

end Helpers

/-- **The multiplier ideal of an integral divisor** (Lazarsfeld §9.2): for a Cartier divisor `G`
on a non-singular variety `X` with Weil divisor `[G]`, every multiplier ideal `𝒥(X, G)` of the
integral `ℝ`-divisor `G` is `𝒪_X(-G)`: over every open `U ⊆ X` its sections are the rational
functions `g` with `ord_P(g) ≥ coeff_P [G]` along every prime divisor `P` meeting `U`. -/
@[mmp "lem_ami_multiplier_ideal_integral"]
public theorem IsMultiplierIdeal.eq_multiplierIdealSections_id_neg {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} [MMP.Mori.IsVariety k sX] (hXs : MMP.Mori.IsSmoothScheme sX)
    {G : X.CartierDivisor} {wG : Divisor X} (hwG : IsWeilDivisorOfCartier G wG)
    {J : X.Opens → Set X.functionField}
    (hJ : IsMultiplierIdeal sX (CartierDivisorWithCoeffs.ofDivisor ℝ G) J) :
    J = multiplierIdealSections (𝟙 X) (-wG) := by
  obtain ⟨X', μ, hlog, hint, hnoeth, hnorm, hdom, K, wK, F, hK, hwK, hF, rfl⟩ := hJ
  obtain ⟨hproj, hbir, hvar, hsm, -⟩ := hlog
  have : IsProper μ := isProper_of_isProjectiveMorphism μ hproj
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  have : IsNoetherian X' := ⟨⟩
  letI : X.Over (Spec (.of k)) := ⟨sX⟩
  letI : X'.Over (Spec (.of k)) := ⟨μ ≫ sX⟩
  have : μ.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : MMP.Mori.IsVariety k (X ↘ Spec (.of k)) := inferInstanceAs (MMP.Mori.IsVariety k sX)
  have : MMP.Mori.IsVariety k (X' ↘ Spec (.of k)) :=
    inferInstanceAs (MMP.Mori.IsVariety k (μ ≫ sX))
  have hpc := pullbackCondition_of_isDominant' μ
  obtain ⟨wG', hwG'⟩ := exists_isWeilDivisorOfCartier' (pullbackHom' μ hpc G)
  have hFeq := eq_toRDivisor_of_isWeilPullback_ofDivisor hF hwG'
  have hround : WeilRDivisor.roundDown F = wG' := by
    rw [hFeq]
    ext P
    simp [WeilRDivisor.coeff_roundDown, MMP.Mori.Divisor.coeff_toRDivisor]
  have hA' : IsPullback μ (-G) (-(pullbackHom' μ hpc G)) := by
    rw [← map_neg]
    exact isPullback_pullbackHom' μ hpc _
  funext U
  rw [hround, sub_eq_add_neg,
    multiplierIdealSections_add_pullback wK (isWeilDivisorOfCartier_neg' hwG) hA'
      (isWeilDivisorOfCartier_neg' hwG') U]
  refine setOf_mem_span_mul_eq' _ _ (fun V hV => ?_) U
  rw [IsRelativeCanonicalDivisor.multiplierIdealSections_eq_range (k := k) hsm hbir hK hwK V,
    multiplierIdealSections_eq_range_of_exceptional (k := k) (μ := 𝟙 X) (G := 0)
      (MMP.Mori.isBirationalMorphism_of_isIso _) le_rfl (fun P h => absurd rfl h) V]

end MMP.Intersection
