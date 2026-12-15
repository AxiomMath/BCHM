module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Boundary
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Adjunction
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerSmoothInCodimOne
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Discriminant
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.HorizontalBoundary
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.VerticalPrimeImage
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Adjunction
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerSmoothInCodimOne
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced
public import MMP.AlgebraicGeometry.Curves.GenusOneDifferentialCharacter
public import MMP.AlgebraicGeometry.CycleMap.Stacks.Pushforward
public import MMP.AlgebraicGeometry.Divisor.LinearlyTrivialOver
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.SurfaceContractionNullFace
public import MMP.AlgebraicGeometry.Morphisms.Smooth.ClosedFibreParameters
public import MMP.AlgebraicGeometry.Resolution.Blowup.CoherentIdealBlowup
public import MMP.AlgebraicGeometry.Resolution.CurveOnSurface.WeakSequenceLengthBound
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyCrepantPullback
public import MMP.AlgebraicGeometry.Vanishing.SncTorsionFreeness
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationDominant
public import MMP.RingTheory.RegularLocalRing.QuotientParameters
public import MMP.Analysis.Convex.RationalCone.HullBasisSalient

/-!
# The boundary of a fibre power lies below the discriminant

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties, with `Ω`
a top rational form on `X` such that `K_X = div_X(Ω)`. Let `h : V → T` be a semistable root model
of `f`: `T` is a smooth projective variety over `ℂ` with a generically finite surjection `T → Y`,
and `ρ` maps `V` to a normalization of `X` in a cyclic extension of `ℂ(X)`, whose map to `X` is
`π`. Let `B_V = (π ∘ ρ)^*(K_X + B) - div_V((π ∘ ρ)^* Ω)` be the crepant boundary on `V` and `B_T`
the discriminant on `T` of the base change of `f` along `T → Y`. For every `s`, let
`h^{(s)} : V^{(s)} = V ×_T ⋯ ×_T V → T` be the `s`-th fibre power, with projections
`pᵢ : V^{(s)} → V`, and `B^{(s)} = ∑ᵢ pᵢ^* B_V` its boundary. Then `B^{(s)} ≤ s (h^{(s)})^* B_T`.

On `V` one has `B_V ≤ h^* B_T`: horizontal prime divisors have a non-positive coefficient in
`B_V` and none in `h^* B_T`, while over a prime divisor `P` of `T` the fibre `h^* P` is reduced
and `coeff_P(B_T)` is the largest coefficient of `B_V` over `P`. With `V^sm` the smooth locus of
`h`, pulling back along the `pᵢ` to `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)` and summing gives the inequality
there, and `V^{(s)}_∘` contains every point of codimension one of `V^{(s)}`.

## Main results

* `IsSemistableRootModel.fibrePowerBoundary_le_nsmul_of_isPullback`: the boundary of the
  `s`-th fibre power of a semistable root model is at most `s` times the pull-back of the
  discriminant of the model.

## Implementation notes

* The discriminant `discriminant` is a function on the prime divisors of `T`; its pull-back is
  taken for any `ℚ`-divisor `B_T` with the same coefficients, and `(h^{(s)})^* B_T` is any
  `ℚ`-divisor in the relation `QDivisor.IsPullback` with `B_T` along
  `h^{(s)} = WidePullback.base`. Since `T` is smooth, `B_T` is `ℚ`-Cartier, so this pull-back
  exists and is unique.
* The statement is over `ℂ`, as is
  `IsSemistableRootModel.isGreatest_coeff_crepantBoundary_discriminant`, which identifies
  `coeff_P(B_T)` with the largest coefficient of `B_V` over `P`. The instance arguments on `V` and
  `V^{(s)}`, the dominance of `π ∘ ρ`, the finite type of `V` and the finite presentation of `h`
  are those needed to form `B_V`, `B^{(s)}` and the pull-back; all hold for a semistable root
  model of a klt-trivial fibration. The statement includes the case `s = 0`, where it holds
  trivially.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- The pull-back of an effective `ℚ`-Cartier `ℚ`-divisor is effective. -/
private theorem pbb_nonneg_of_isPullback {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {A : QDivisor Y} (hA : 0 ≤ A)
    (hAq : A.IsQCartier)
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ A.supp}
    {B : QDivisor X} (h : A.IsPullback f hB B) : 0 ≤ B := by
  have hm := QDivisor.cartierIndex_pos hAq
  obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hAq
  obtain ⟨D', hD', hp⟩ := h _ hm D₀ hD₀ hD₀c
  have hmq : (0 : ℚ) < (A.cartierIndex hAq : ℚ) := by exact_mod_cast hm
  have hD₀n : ∀ P : Mori.PrimeDivisor Y, (P.support ∩ (⊤ : Y.Opens)).Nonempty →
      0 ≤ D₀.coeff P := by
    intro P _
    have h2 := congrArg (fun G : QDivisor Y => G P) hD₀
    simp only [Finsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast] at h2
    have : (0 : ℚ) ≤ (D₀ P : ℚ) := by
      change (Divisor.toQDivisor D₀) P = _ at h2
      rw [show (Divisor.toQDivisor D₀) P = (D₀ P : ℚ) from rfl] at h2
      rw [h2]; exact mul_nonneg hmq.le (hA P)
    exact_mod_cast this
  intro E
  have hE : (E.support ∩ f ⁻¹ᵁ (⊤ : Y.Opens)).Nonempty := by
    refine ⟨E.genericPoint, ?_, trivial⟩
    change E.genericPoint ∈ E.support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have h0 := MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn hD₀c hD₀n hp E hE
  have h1 := congrArg (fun G : QDivisor X => G E) hD'
  simp only [Finsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast] at h1
  rw [show (Divisor.toQDivisor D') E = (D' E : ℚ) from rfl] at h1
  have h0' : (0 : ℚ) ≤ (D' E : ℚ) := by exact_mod_cast h0
  rw [h1] at h0'
  exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h0') hmq

/-- Generic points are preserved by generalizing maps. -/
private theorem pbb_isGen_map {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap f) {x : X}
    (hx : IsGen x) : IsGen (f x) := by
  intro b hb
  obtain ⟨x', hx'x, hfx'⟩ := hf hb
  rw [← hfx']
  exact (hx x' hx'x).map f.continuous

/-- A morphism out of a Noetherian scheme is quasi-compact. -/
private theorem pbb_quasiCompact_of_compact {V T : Scheme.{u}} [IsLocallyNoetherian V]
    [CompactSpace V] (h : V ⟶ T) : QuasiCompact h := by
  haveI : TopologicalSpace.NoetherianSpace V := by
    haveI : IsNoetherian V := {}
    infer_instance
  exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private lemma pbb_quasiCompact_widePullback_base {T : Scheme.{u}} :
    ∀ {s : ℕ} {Z : Fin s → Scheme.{u}} (g : ∀ i, Z i ⟶ T) [∀ i, QuasiCompact (g i)],
      QuasiCompact (WidePullback.base g)
  | 0, _, g, _ => by haveI := MMP.isIso_widePullback_base_zero_aux g; infer_instance
  | s + 1, _, g, _ => by
    haveI := pbb_quasiCompact_widePullback_base (fun i : Fin s => g i.succ)
    haveI : QuasiCompact (WidePullback.π g 0) :=
      MorphismProperty.of_isPullback (P := @QuasiCompact)
        (MMP.isPullback_widePullbackTail_aux g).flip inferInstance
    rw [← WidePullback.π_arrow g 0]
    infer_instance

/-- The fibre power of a quasi-compact morphism over a compact base is compact. -/
private theorem pbb_compactSpace_widePullback {T V : Scheme.{u}} [IsLocallyNoetherian V]
    [CompactSpace V] [CompactSpace T] (h : V ⟶ T) (s : ℕ) :
    CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) := by
  haveI := pbb_quasiCompact_of_compact h
  haveI := pbb_quasiCompact_widePullback_base (fun _ : Fin s => h)
  refine ⟨?_⟩
  have := QuasiCompact.isCompact_preimage (f := WidePullback.base (fun _ : Fin s => h))
    Set.univ isOpen_univ isCompact_univ
  simpa using this

/-- Every divisor on a scheme smooth over a field is Cartier. -/
private theorem pbb_isCartier_of_isSmoothScheme {k : Type u} [Field k] {T : Scheme.{u}}
    [IsLocallyNoetherian T] [IsNormal T] {sT : T ⟶ Spec (.of k)} (hT : IsSmoothScheme sT)
    (D : Divisor T) : D.IsCartier := by
  induction D using Finsupp.induction_linear with
  | zero => exact Divisor.isCartier_zero
  | add f g hf hg => exact hf.add hg
  | single E n =>
    simpa [Finsupp.smul_single] using
      (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hT E).zsmul n

/-- A prime divisor lying over a prime divisor is vertical. -/
private theorem pbb_not_isHorizontal_of_mem_primesOver {V T : Scheme.{u}} {h : V ⟶ T}
    {P : Mori.PrimeDivisor T} {Q : Mori.PrimeDivisor V}
    (hQ : Q ∈ PrimeDivisor.primesOver h P) : ¬ Q.IsHorizontal h := by
  intro hd
  have himg : h '' (Q.support : Set V) = P.support := hQ
  unfold PrimeDivisor.IsHorizontal at hd
  rw [himg] at hd
  refine MMP.IsWeaklySemistableWithReducedFibres.support_ne_univ_aux P ?_
  rw [← (MMP.IsWeaklySemistableWithReducedFibres.isClosed_support_aux P).closure_eq]
  exact hd.closure_eq

/-- **The pull-back of a `ℚ`-divisor on the base under a weakly semistable morphism.** If a
`ℚ`-divisor `G` on `V` has non-positive horizontal coefficients and `coeff_Q G ≤ coeff_P E` for
`Q` over `P`, then `G ≤ h^*E`. -/
private theorem pbb_exists_pullback_ge {k : Type u} [Field k] {V T : Scheme.{u}}
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : MMP.IsWeaklySemistableWithReducedFibres sT DT h)
    (E : QDivisor T) (G : QDivisor V)
    (hG : ∀ Q : Mori.PrimeDivisor V, Q.IsHorizontal h → G.coeff Q ≤ 0)
    (hGP : ∀ (P : Mori.PrimeDivisor T) (Q : Mori.PrimeDivisor V),
      Q ∈ PrimeDivisor.primesOver h P → G.coeff Q ≤ E.coeff P) :
    ∃ (hEV : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp)
      (Θ : QDivisor V), E.IsPullback h hEV Θ ∧ G ≤ Θ := by
  classical
  haveI : Flat h := hh.flat
  have hgenpt : ∀ Z : irreducibleComponents V, IsGen (h (componentGenericPoint V Z)) := fun Z =>
    pbb_isGen_map h (Flat.generalizingMap h) (isGen_componentGenericPoint Z)
  have hEV : ∀ (E : QDivisor T) (Z : irreducibleComponents V),
      h (componentGenericPoint V Z) ∉ E.supp := fun E Z => (hgenpt Z).notMem_supp _
  have hTc := pbb_isCartier_of_isSmoothScheme hh.isSNCPair.isSmoothScheme
  have hTq := isQCartier_of_forall_isCartier hTc
  have main : ∀ E : QDivisor T, ∃ R : QDivisor V, E.IsPullback h (hEV E) R ∧
      (∀ Q : Mori.PrimeDivisor V, Q.IsHorizontal h → R.coeff Q = 0) ∧
      (∀ (P : Mori.PrimeDivisor T) (Q : Mori.PrimeDivisor V),
        Q ∈ PrimeDivisor.primesOver h P → R.coeff Q = E.coeff P) := by
    intro E
    induction E using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ?_, fun Q _ => by simp, fun P Q _ => by simp⟩
      intro m hm D hD hDc
      have hD0 : D = 0 := by
        apply Divisor.toQDivisor_injective
        rw [hD]; simp
      subst hD0
      exact ⟨0, by simp, Divisor.isPullback_zero _⟩
    | add f g hf hg =>
      obtain ⟨Rf, hRf, hHf, hPf⟩ := hf
      obtain ⟨Rg, hRg, hHg, hPg⟩ := hg
      refine ⟨Rf + Rg, QDivisor.IsPullback.add (hTq f) (hTq g) hRf hRg (hEV _), ?_, ?_⟩
      · intro Q hQ
        simp [DivisorWithCoeffs.coeff_add, hHf Q hQ, hHg Q hQ]
      · intro P Q hQ
        simp [DivisorWithCoeffs.coeff_add, hPf P Q hQ, hPg P Q hQ]
    | single P c =>
      obtain ⟨hB1, hpb1⟩ := hh.exists_isPullback_single_sum_primesOver P
      set S : Divisor V := ∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q 1 with hS
      have hSQ : ∀ Q : Mori.PrimeDivisor V,
          S.coeff Q = if Q ∈ PrimeDivisor.primesOver h P then 1 else 0 := by
        intro Q
        show (∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q (1 : ℤ)) Q = _
        rw [Finsupp.finset_sum_apply]
        simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Set.Finite.mem_toFinset]
      have hcart : Divisor.IsCartier (Finsupp.single P 1 : Divisor T) := hTc _
      have hsg : ∀ Q : Mori.PrimeDivisor T,
          DivisorWithCoeffs.coeff (Finsupp.single P c : QDivisor T) Q = if P = Q then c else 0 := by
        intro Q
        rw [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
      have hRQ : ∀ Q : Mori.PrimeDivisor V,
          DivisorWithCoeffs.coeff (c • Divisor.toQDivisor S) Q =
            if Q ∈ PrimeDivisor.primesOver h P then c else 0 := by
        intro Q
        rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, hSQ]
        split_ifs <;> simp
      refine ⟨c • Divisor.toQDivisor S, ?_, ?_, ?_⟩
      · intro m hm D hD hDc
        have hDQ : ∀ Q : Mori.PrimeDivisor T, ((DivisorWithCoeffs.coeff D Q : ℤ) : ℚ) =
            (m : ℚ) * (if P = Q then c else 0) := by
          intro Q
          have := congrArg (fun G : QDivisor T => DivisorWithCoeffs.coeff G Q) hD
          simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, hsg] at this
          rw [this]
          simp
        have hDP : D = (DivisorWithCoeffs.coeff D P) • (Finsupp.single P 1 : Divisor T) := by
          ext Q
          by_cases hQP : P = Q
          · subst hQP; simp [DivisorWithCoeffs.coeff_apply]
          · have := hDQ Q
            rw [if_neg hQP, mul_zero] at this
            have h3 : DivisorWithCoeffs.coeff D Q = 0 := by exact_mod_cast this
            simpa [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, hQP] using h3
        have hnc : ((DivisorWithCoeffs.coeff D P : ℤ) : ℚ) = m * c := by
          have := hDQ P
          simpa using this
        refine ⟨(DivisorWithCoeffs.coeff D P) • S, ?_, ?_⟩
        · ext Q
          simp only [map_zsmul, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor,
            zsmul_eq_mul, smul_eq_mul]
          push_cast
          rw [hnc]
          ring
        · exact (hpb1.zsmul hcart (DivisorWithCoeffs.coeff D P)
            (fun Z => (hgenpt Z).notMem_supp _)).of_eq hDP.symm
            (hB₂ := fun Z => (hgenpt Z).notMem_supp _)
      · intro Q hQ
        have : Q ∉ PrimeDivisor.primesOver h P := fun hQP =>
          pbb_not_isHorizontal_of_mem_primesOver hQP hQ
        rw [hRQ, if_neg this]
      · intro P' Q hQ
        rw [hRQ, hsg]
        by_cases hQP : Q ∈ PrimeDivisor.primesOver h P
        · have e1 :=
            MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hQ
          have e2 :=
            MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hQP
          have : P = P' :=
            AlgebraicGeometry.PrimeDivisor.genericPoint_injective (e2.symm.trans e1)
          rw [if_pos hQP, if_pos this]
        · have hne : ¬ P = P' := by
            rintro rfl
            exact hQP hQ
          rw [if_neg hQP, if_neg hne]
  obtain ⟨Θ, hΘ, hH, hP⟩ := main E
  refine ⟨hEV E, Θ, hΘ, ?_⟩
  intro Q
  by_cases hQ : Q.IsHorizontal h
  · have h1 := hG Q hQ
    have h2 := hH Q hQ
    rw [DivisorWithCoeffs.coeff_apply] at h1 h2
    rw [h2]
    exact h1
  · obtain ⟨P, hP'⟩ := hh.exists_genericPoint_eq_of_not_isHorizontal hQ
    have hQP : Q ∈ PrimeDivisor.primesOver h P :=
      MMP.IsWeaklySemistableWithReducedFibres.mem_primesOver_of_map_genericPoint_mem hh P (by
        rw [hP']
        exact MMP.IsWeaklySemistableWithReducedFibres.genericPoint_mem_support_aux P)
    have h1 := hGP P Q hQP
    have h2 := hP P Q hQP
    rw [DivisorWithCoeffs.coeff_apply] at h1 h2
    rw [h2]
    exact h1

/-- **Comparison on the `i`-th factor of the fibre power.** If `G ≤ h^*E` on `V`, then
`G^{[i]} ≤ (h^{(s)})^*E` on the fibre power. -/
private theorem pbb_fibrePowerPullback_le {T V : Scheme.{u}} [IsLocallyNoetherian V] [IsNormal V]
    [CompactSpace V] [IsLocallyNoetherian T] [IsNormal T]
    (h : V ⟶ T) [LocallyOfFinitePresentation h] [Flat h] {s : ℕ}
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
    (i : Fin s)
    (hSc : ∀ D : Divisor h.smoothLocus.toScheme, D.IsCartier)
    (hcover : ∀ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      Q.genericPoint ∈ fpOpen h s)
    (E : QDivisor T) (hEq : E.IsQCartier)
    (hEs : ∀ Z : irreducibleComponents
        (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
      WidePullback.base (fun _ : Fin s => h)
        (componentGenericPoint (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) Z)
          ∉ E.supp)
    (B' : QDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)))
    (hB' : E.IsPullback (WidePullback.base (fun _ : Fin s => h)) hEs B')
    (hEV : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp)
    (Θ G : QDivisor V) (hΘ : E.IsPullback h hEV Θ) (hle : G ≤ Θ) :
    fibrePowerPullback h i G ≤ B' := by
  classical
  haveI : CompactSpace (fpOpen h s) := compactSpace_of_opens _
  haveI : CompactSpace (fpOpen h s).toScheme := compactSpace_of_opens (fpOpen h s)
  haveI : CompactSpace h.smoothLocus := compactSpace_of_opens _
  haveI : CompactSpace h.smoothLocus.toScheme := compactSpace_of_opens h.smoothLocus
  obtain ⟨-, hπ⟩ := MMP.flat_widePullback_base_and_π (fun _ : Fin s => h)
  haveI := hπ i
  set π := WidePullback.π (fun _ : Fin s => h) i with hπdef
  have hSq := isQCartier_of_forall_isCartier hSc
  have hgen : ∀ Z : irreducibleComponents (fpOpen h s).toScheme,
      IsGen (fpMap h i (componentGenericPoint _ Z)) := fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι (fpOpen h s) Z
    refine IsGen.of_ι h.smoothLocus ?_
    have e : h.smoothLocus.ι (fpMap h i (componentGenericPoint _ Z)) =
        π ((fpOpen h s).ι (componentGenericPoint _ Z)) :=
      congrArg (fun f => f (componentGenericPoint _ Z)) (fpMap_comp_ι h i)
    rw [e, ← hZ']
    exact pbb_isGen_map π (Flat.generalizingMap π) (isGen_componentGenericPoint Z')
  have hbase : π ≫ h = WidePullback.base (fun _ : Fin s => h) := WidePullback.π_arrow _ i
  have hq' : fpMap h i ≫ h.smoothLocus.ι ≫ h = (fpOpen h s).ι ≫ WidePullback.base
      (fun _ : Fin s => h) := by
    rw [← Category.assoc, fpMap_comp_ι, Category.assoc, hbase]
  have hES : ∀ Z : irreducibleComponents h.smoothLocus.toScheme,
      (h.smoothLocus.ι ≫ h) (componentGenericPoint h.smoothLocus.toScheme Z) ∉ E.supp :=
    fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι h.smoothLocus Z
    change h (h.smoothLocus.ι _) ∉ _
    rw [← hZ']
    exact hEV Z'
  have hBUE : ∀ Z : irreducibleComponents (fpOpen h s).toScheme,
      ((fpOpen h s).ι ≫ WidePullback.base (fun _ : Fin s => h))
        (componentGenericPoint (fpOpen h s).toScheme Z) ∉ E.supp := fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι (fpOpen h s) Z
    change WidePullback.base (fun _ : Fin s => h) ((fpOpen h s).ι _) ∉ _
    rw [← hZ']
    exact hEs Z'
  have hΘS := qIsPullback_restrictSource hΘ h.smoothLocus hES
  have hgS : ∀ Z : irreducibleComponents (fpOpen h s).toScheme,
      fpMap h i (componentGenericPoint _ Z) ∉ (G.restrictOpen h.smoothLocus).supp :=
    fun Z => (hgen Z).notMem_supp _
  have hΔ0 : 0 ≤ Θ.restrictOpen h.smoothLocus - G.restrictOpen h.smoothLocus := by
    intro P
    have := hle (OpenWeilRestriction.primeDivisorMap h.smoothLocus.ι P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply, sub_nonneg]
    exact this
  set ΘS := Θ.restrictOpen h.smoothLocus with hΘSdef
  set GS := G.restrictOpen h.smoothLocus with hGSdef
  set Δ := ΘS - GS with hΔdef
  have P1 := QDivisor.isPullback_pullback (f := fpMap h i) (hSq GS) hgS
  have hgΔ : ∀ Z : irreducibleComponents (fpOpen h s).toScheme,
      fpMap h i (componentGenericPoint _ Z) ∉ Δ.supp := fun Z => (hgen Z).notMem_supp _
  have P2 := QDivisor.isPullback_pullback (f := fpMap h i) (hSq Δ) hgΔ
  have hgsum : ∀ Z : irreducibleComponents (fpOpen h s).toScheme,
      fpMap h i (componentGenericPoint _ Z) ∉ (GS + Δ).supp := fun Z => (hgen Z).notMem_supp _
  have P12 := QDivisor.IsPullback.add (hSq _) (hSq _) P1 P2 hgsum
  have hsum : GS + Δ = ΘS := by rw [hΔdef]; abel
  have hgΘ : ∀ Z : irreducibleComponents (fpOpen h s).toScheme,
      fpMap h i (componentGenericPoint _ Z) ∉ ΘS.supp := fun Z => (hgen Z).notMem_supp _
  have P12' := qIsPullback_of_eq hsum (hB₂ := hgΘ) P12
  have hcomp := QDivisor.IsPullback.comp hΘS P12'
    (fun Z => by rw [hq']; exact hBUE Z)
  have hcomp' := qIsPullback_congr_hom' hq' (hg := hBUE) hcomp
  have hW := qIsPullback_restrictSource hB' (fpOpen h s) hBUE
  have heq := (hEq.existsUnique_isPullback hBUE).unique hcomp' hW
  have hnn := pbb_nonneg_of_isPullback hΔ0 (hSq Δ) P2
  have hkey : QDivisor.pullback (f := fpMap h i) GS (hSq GS) hgS ≤
      B'.restrictOpen (fpOpen h s) := by
    rw [← heq]
    exact le_add_of_nonneg_right hnn
  intro Q
  obtain ⟨Q₀, rfl⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (fpOpen h s).ι Q).2
    (by rw [Scheme.Opens.range_ι]; exact hcover Q)
  rw [fibrePowerPullback_apply h i G (hSq _) hgS Q₀]
  have h2 : (B'.restrictOpen (fpOpen h s)) Q₀ =
      B' (OpenWeilRestriction.primeDivisorMap (fpOpen h s).ι Q₀) := by
    have := DivisorWithCoeffs.coeff_restrictOpen (fpOpen h s) B' Q₀
    simpa [DivisorWithCoeffs.coeff_apply] using this
  rw [← h2]
  exact hkey Q₀

/-- **The boundary of a fibre power lies below the discriminant.** Let `f : (X, B) → Y` be a
klt-trivial fibration of normal projective complex varieties with normalized data `(b, φ, D)`,
root cover `π : X̃ ⟶ X`, and `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root model of `f`,
with induced fibration `f_T : (X_T, B_{X_T}) → T`. Let `B_T` be a `ℚ`-divisor on `T` whose
coefficients are those of the discriminant of `f_T`, and `B'` a pull-back of `B_T` along the
structure morphism `h^{(s)} : V^{(s)} ⟶ T` of the `s`-th fibre power. Then the boundary
`B^{(s)} = ∑ᵢ (B_V)^{[i]}` of the fibre power, with `B_V` the boundary of the model, satisfies
`B^{(s)} ≤ s • B'`. -/
@[mmp "lem_msp_power_boundary_bound"]
public theorem IsSemistableRootModel.fibrePowerBoundary_le_nsmul_of_isPullback
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of ℂ)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [CompactSpace V] {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T}
    [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV
      h ρ νX fT BXT φT DT ν)
    (s : ℕ) [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    (BT : QDivisor T)
    (hBT : ∀ P : Mori.PrimeDivisor T,
      discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P =
        (BT.coeff P : ℝ))
    (hsupp : ∀ Z : irreducibleComponents
        (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}),
      WidePullback.base (fun _ : Fin s => h)
        (componentGenericPoint (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}) Z)
        ∉ BT.supp)
    (B' : QDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)))
    (hB' : BT.IsPullback (WidePullback.base (fun _ : Fin s => h)) hsupp B') :
    fibrePowerBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) h s ≤ s • B' := by
  classical
  haveI := hX
  haveI := hY
  haveI := hM.isProjectiveVariety_T
  haveI := hM.isProjectiveVariety_V
  have hh := hM.isWeaklySemistableWithReducedFibres
  haveI : Flat h := hh.flat
  have hb : 0 < b := hK.2.2.2.2.2.2.1
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : ℂ[X])).map
      (algebraMap ℂ X.functionField)
    simpa using this
  have hη := hM.geometricallyIntegral_fiberToSpecResidueField hK.1.isIso_app hφ hb hsplit
  have hcover : ∀ Q : MMP.Mori.PrimeDivisor
      (widePullback T (fun _ : Fin s => V) (fun _ => h)), Q.genericPoint ∈ fpOpen h s :=
    fun Q => hh.mem_iInf_preimage_smoothLocus_of_coheight_le_one hη s
      (le_of_eq Q.coheight_genericPoint)
  haveI : CompactSpace T := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := sT) Set.univ isOpen_univ isCompact_univ⟩
  haveI := pbb_compactSpace_widePullback h s
  have hSc := isCartier_smoothLocus hM.isSmoothScheme_T h
  have hEq := isQCartier_of_forall_isCartier
    (pbb_isCartier_of_isSmoothScheme hM.isSmoothScheme_T) BT
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  have hG : ∀ Q : Mori.PrimeDivisor V, Q.IsHorizontal h →
      (crepantBoundary sX Ω B hB (ρ ≫ π)).coeff Q ≤ 0 := by
    intro Q hQ
    obtain ⟨m, hm, e⟩ := hM.exists_int_coeff_crepantBoundary_eq_of_isHorizontal hX hY hK hφ hsplit
      hB Q hQ
    rw [e]
    exact_mod_cast hm
  have hGP : ∀ (P : Mori.PrimeDivisor T) (Q : Mori.PrimeDivisor V),
      Q ∈ PrimeDivisor.primesOver h P →
      (crepantBoundary sX Ω B hB (ρ ≫ π)).coeff Q ≤ BT.coeff P := by
    intro P Q hQ
    have := (hM.isGreatest_coeff_crepantBoundary_discriminant hX hY hK hφ hB P).2 ⟨Q, hQ, rfl⟩
    beta_reduce at this
    rw [hBT P] at this
    exact_mod_cast this
  obtain ⟨hEV, Θ, hΘ, hle⟩ := pbb_exists_pullback_ge hh BT _ hG hGP
  have hfac := fun i : Fin s => pbb_fibrePowerPullback_le h i hSc hcover BT hEq hsupp B' hB'
    hEV Θ _ hΘ hle
  unfold fibrePowerBoundary
  calc ∑ i : Fin s, fibrePowerPullback h i (crepantBoundary sX Ω B hB (ρ ≫ π))
      ≤ ∑ _i : Fin s, B' := Finset.sum_le_sum fun i _ => hfac i
    _ = s • B' := by simp

end MMP.Flips

end
