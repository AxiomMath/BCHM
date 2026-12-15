module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Models
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.RelativeConeTheoremFinite
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.Singularities.KltAmpleAbsorption
public import MMP.AlgebraicGeometry.MMP.Fourfold.RelativeCurveFormDegree

/-!
# The cone theorem with an ample part, for real boundaries

Let `π : X ⟶ U` be a morphism of normal complex projective varieties, `(X, A + B)` a log
canonical pair with `A ≥ 0` a `π`-ample `ℝ`-Cartier divisor and `B ≥ 0`, and suppose some pair
`(X, Δ₀)` is Kawamata log terminal. Then there are finitely many rational curves `C₁, …, C_k`
contracted by `π`, with `(K_X + A + B) · Cⱼ < 0`, such that
`NE̅(X/U) = NE̅(X/U)_{(K_X + A + B) ≥ 0} + ∑ⱼ ℝ_{≥0} [Cⱼ]`.

## Main results

* `Flips.IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_of_isRelativelyAmple`: the
  cone theorem with an ample part for an lc pair `(X, A + B)` with `A` `π`-ample.

## Implementation notes

The varieties are over `ℂ`, in universe `0`. The boundary of the lc pair is written `A + B`, and
the pairs `(X, A + B)` and `(X, Δ₀)` share the canonical divisor `K` of dimension `n`.

The pairing of the `ℝ`-Cartier divisor `K_X + A + B` with a class `z ∈ N₁(X/U)` is computed from a
presentation `K_X + A + B = ∑ᵢ rᵢ Lᵢ` by Cartier divisors `Lᵢ` as `∑ᵢ rᵢ (z · 𝒪_X(Lᵢ))`. This does
not depend on the presentation, and the conclusion holds for every presentation, with the same
curves. The finite family of curves is indexed by a finite type `ι`, and `∑ⱼ ℝ_{≥0}[Cⱼ]` is the
convex cone `PointedCone.hull ℝ` spanned by their classes.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Theorem 3.8.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Pointwise

namespace MMP.Flips

open MMP.Mori

section Helpers

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- **Absorbing rays into a half-space.** Let `N` be a convex cone and `ψ ≤ Φ` linear forms on
`N`. If `N = N_{ψ ≥ 0} + hull (g j)` with every `g j ∈ N`, then
`N = N_{Φ ≥ 0} + hull {g j | Φ (g j) < 0}`. -/
private theorem coe_eq_add_hull_of_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : PointedCone ℝ V) (ψ Φ : V →ₗ[ℝ] ℝ) (hle : ∀ z ∈ N, ψ z ≤ Φ z)
    {ι₀ : Type*} (g : ι₀ → V) (hg : ∀ j, g j ∈ N)
    (heq : (N : Set V) = {z | z ∈ N ∧ 0 ≤ ψ z} + (PointedCone.hull ℝ (Set.range g) : Set V)) :
    (N : Set V) = {z | z ∈ N ∧ 0 ≤ Φ z} +
      (PointedCone.hull ℝ (Set.range fun j : {j // Φ (g j) < 0} => g j.1) : Set V) := by
  let P : PointedCone ℝ V :=
    { carrier := {z | z ∈ N ∧ 0 ≤ Φ z}
      add_mem' := fun {a b} ha hb => ⟨N.add_mem ha.1 hb.1, by
        rw [map_add]; linarith [ha.2, hb.2]⟩
      zero_mem' := ⟨N.zero_mem, by simp⟩
      smul_mem' := fun c z hz => ⟨Submodule.smul_mem N c hz.1, by
        change 0 ≤ Φ ((c : ℝ) • z)
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg c.2 hz.2⟩ }
  have hhull' : PointedCone.hull ℝ (Set.range fun j : {j // Φ (g j) < 0} => g j.1) ≤ N :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => hg _)
  apply Set.Subset.antisymm
  · intro z hz
    rw [heq] at hz
    obtain ⟨a, ⟨haN, ha⟩, h, hh, rfl⟩ := hz
    have hle' : PointedCone.hull ℝ (Set.range g) ≤
        P ⊔ PointedCone.hull ℝ (Set.range fun j : {j // Φ (g j) < 0} => g j.1) := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => ?_)
      by_cases hj : Φ (g j) < 0
      · exact (le_sup_right : PointedCone.hull ℝ
          (Set.range fun j : {j // Φ (g j) < 0} => g j.1) ≤ _)
          (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · exact (le_sup_left : P ≤ _) ⟨hg j, le_of_not_gt hj⟩
    obtain ⟨p, hp, h', hh', rfl⟩ := Submodule.mem_sup.mp (hle' hh)
    have haP : a ∈ P := ⟨haN, le_trans ha (hle a haN)⟩
    exact ⟨a + p, P.add_mem haP hp, h', hh', add_assoc _ _ _⟩
  · rintro _ ⟨a, ha, h, hh, rfl⟩
    exact N.add_mem ha.1 (hhull' hh)

/-- A contracted curve has its relative class in `NE̅(X/Y)`. -/
private theorem relativeClass_mem_cone {k : Type} [Field k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {f : X ⟶ Y} {C : ProperCurve sX}
    (hC : C.IsContractedBy f) : C.relativeClass f hC ∈ relativeClosedConeOfCurves sX f := by
  rw [← SetLike.mem_coe, coe_relativeClosedConeOfCurves]
  exact subset_closure (relativeClass_mem_relativeConeOfCurves hC)

/-- An `f`-ample invertible sheaf has non-negative degree on `NE̅(X/Y)`. -/
private theorem degree_nonneg_of_mem_cone {k : Type} [Field k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (hX : MMP.Mori.IsVariety k sX) (f : X ⟶ Y)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : MMP.Mori.IsRelativelyAmple f L)
    {z : RelativeNumericalCurveClasses sX f} (hz : z ∈ relativeClosedConeOfCurves sX f) :
    0 ≤ RelativeNumericalCurveClasses.degree sX f L z := by
  rw [← SetLike.mem_coe, coe_relativeClosedConeOfCurves] at hz
  refine closure_minimal (fun w hw => ?_) (isClosed_le continuous_const
    (RelativeNumericalCurveClasses.continuous_degree sX f L)) hz
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨C, hC⟩, rfl⟩ := hx
    change 0 ≤ OneCycle.degree ℝ sX L (C.cycle ℝ)
    rw [OneCycle.degree_cycle]
    exact_mod_cast (MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple hX f L hL C
      hC).le
  | zero => simp
  | add x y _ _ hx hy =>
    change 0 ≤ RelativeNumericalCurveClasses.degree sX f L (x + y)
    rw [map_add]
    exact add_nonneg hx hy
  | smul a x _ hx =>
    change 0 ≤ RelativeNumericalCurveClasses.degree sX f L ((a : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg a.2 hx

section Pairing

variable {X Z : Scheme.{0}} [IsIntegral X] [CompactSpace X] [IsLocallyNoetherian X] [IsNormal X]
  {sX : X ⟶ Spec (.of ℂ)} {f : X ⟶ Z}

variable (sX f) in
/-- The degree form `z ↦ (z · 𝒪_X(M))` of a Cartier divisor `M` on `N₁(X/Z)`. -/
private noncomputable def degreeForm (M : Divisor X) (hM : M.IsCartier) :
    RelativeNumericalCurveClasses sX f →ₗ[ℝ] ℝ :=
  haveI := hM.isInvertibleModule_divisorialSheaf
  RelativeNumericalCurveClasses.degree sX f M.divisorialSheaf

variable (sX f) in
/-- The pairing `z ↦ ∑ cᵢ (z · 𝒪_X(Mᵢ))` of a presentation `∑ cᵢ Mᵢ` by Cartier divisors. -/
private noncomputable def pairing {n : ℕ} (c : Fin n → ℝ) (M : Fin n → Divisor X)
    (hM : ∀ i, (M i).IsCartier) : RelativeNumericalCurveClasses sX f →ₗ[ℝ] ℝ :=
  ∑ i, c i • degreeForm sX f (M i) (hM i)

private theorem pairing_apply {n : ℕ} (c : Fin n → ℝ) (M : Fin n → Divisor X)
    (hM : ∀ i, (M i).IsCartier) (u : RelativeNumericalCurveClasses sX f) :
    pairing sX f c M hM u = ∑ i, c i * (haveI := (hM i).isInvertibleModule_divisorialSheaf
      RelativeNumericalCurveClasses.degree sX f (M i).divisorialSheaf u) := by
  simp [pairing, degreeForm]

end Pairing

end Helpers

/-- **The cone theorem with an ample part, real boundaries.** Let `π : X ⟶ U` be a morphism of
normal complex projective varieties, `(X, A + B)` a log canonical pair with `A ≥ 0` a
`π`-ample `ℝ`-Cartier divisor and `B ≥ 0`, and `(X, Δ₀)` a Kawamata log terminal pair. Then there
are finitely many rational curves `C j` contracted by `π` such that, for every presentation
`K_X + A + B = ∑ᵢ rᵢ Lᵢ` by Cartier divisors, `(K_X + A + B) · [C j] < 0` for every `j` and
`NE̅(X/U)` is the sum of its part where `K_X + A + B` is non-negative and the convex cone spanned
by the classes `[C j]`. -/
@[mmp "thm_bfd_real_cone_with_ample_part"]
public theorem IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_of_isRelativelyAmple
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : MMP.Mori.IsProjectiveVariety ℂ sX)
    (hU : MMP.Mori.IsProjectiveVariety ℂ sU) (hUn : MMP.Mori.IsNormalVariety ℂ sU)
    (π : X ⟶ U) (hπ : π ≫ sU = sX) {n : ℕ} {K : Divisor X}
    {A B Δ₀ : RDivisor X} (hΔ : IsLogCanonical sX n K (A + B))
    (hA : IsRelativelyAmple π A) (hA₀ : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → ProperCurve sX)
      (hC : ∀ j, (C j).IsContractedBy π),
      (∀ j, IsRationalCurve sX
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({(C j).point} : Set X)))) ∧
      ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ i, (L i).IsCartier),
        Divisor.toRDivisor K + (A + B) = ∑ i, r i • Divisor.toRDivisor (L i) →
        (∀ j, ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf
              ((C j).relativeClass π (hC j))) < 0) ∧
        (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) =
          {z | z ∈ relativeClosedConeOfCurves sX π ∧
            0 ≤ ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
              RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf z)} +
          (PointedCone.hull ℝ (Set.range fun j => (C j).relativeClass π (hC j)) :
            Set (RelativeNumericalCurveClasses sX π)) := by
  classical
  haveI := hX
  haveI := hU
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  have hUv : MMP.Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : IsProper sX := isProper_of_isProjectiveMorphism _ hX.isProjective
  haveI : IsProper π := by
    have : IsProper (π ≫ sU) := by rw [hπ]; infer_instance
    exact IsProper.of_comp π sU
  obtain ⟨B', hB'e, -, hB'Q, hB'klt, hB'amp⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_isRelativelyAmple_sub hUn π hπ hΔ hA hA₀ hB hΔ₀
  obtain ⟨hlv, hK, hC, -⟩ := id hΔ
  have hklt : IsKltPair sX n K B' :=
    (MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair sX n K B' hlv.isNormalVariety hK
      hB'klt.1.isBoundary hB'Q).mp hB'klt
  obtain ⟨m, a, L, hm, ha, hL, hHeq⟩ := hB'amp
  have hLc : ∀ j, (L j).IsCartier := fun j => (hL j).1
  have hLa : ∀ j, (L j).IsRelativelyAmple π (hLc j) := fun j => (hL j).isRelativelyAmple
  let j₀ : Fin m := ⟨0, hm⟩
  obtain ⟨ι₀, hfin, C, hC', hrat, -, heq⟩ :=
    IsKltPair.exists_relativeClosedConeOfCurves_eq_add_hull_of_isRelativelyAmple sU π hπ hklt
      hB'e (ha j₀) (hLc j₀) (hLa j₀)
  haveI := hfin
  obtain ⟨m₀, r₀, L₀, hL₀, hKAB₀⟩ := hC
  have hKAB : Divisor.toRDivisor K + (A + B) = ∑ i, r₀ i • Divisor.toRDivisor (L₀ i) := hKAB₀
  let Φ := pairing sX π r₀ L₀ hL₀
  let ψ := MMP.Fourfold.QDivisor.relativeCurveForm sX π (Divisor.toQDivisor K + B') hklt.1.2.2
  have hΦ : ∀ z, Φ z = ψ z + ∑ l, a l * RelativeNumericalCurveClasses.cartierDegree π z (L l)
      (hLc l) := by
    intro z
    have hD := hklt.1.2.2
    have h1 : ∑ i, r₀ i • Divisor.toRDivisor (L₀ i) =
        ∑ c : Unit ⊕ Fin m,
          Sum.elim (fun _ => 1 / (((Divisor.toQDivisor K + B').cartierIndex hD : ℕ) : ℝ)) a c •
          Divisor.toRDivisor (Sum.elim (fun _ =>
            ((Divisor.toQDivisor K + B').cartierIndexSMul hD : Divisor X)) L c) := by
      rw [← hKAB, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
      rw [← QDivisor.toRDivisor_eq_smul_cartierIndexSMul _ hD,
        map_add, QDivisor.toRDivisor_toQDivisor, ← add_assoc, add_assoc _ _ (∑ l, a l • _),
        ← hHeq]
      abel
    have h2 := RelativeNumericalCurveClasses.sum_mul_cartierDegree_eq_of_sum_smul_eq π z r₀ L₀
      hL₀ _ _ (fun c => Sum.rec (fun _ => Divisor.mem_cartierSubgroup.mp
        ((Divisor.toQDivisor K + B').cartierIndexSMul hD).2) hLc c) h1
    rw [Fintype.sum_sum_type] at h2
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton] at h2
    have h3 : Φ z = ∑ i, r₀ i * RelativeNumericalCurveClasses.cartierDegree π z (L₀ i) (hL₀ i) :=
      pairing_apply r₀ L₀ hL₀ z
    refine h3.trans (h2.trans ?_)
    rw [MMP.Fourfold.QDivisor.relativeCurveForm_apply]
  let g : ι₀ → RelativeNumericalCurveClasses sX π := fun j => (C j).relativeClass π (hC' j)
  have hg : ∀ j, g j ∈ relativeClosedConeOfCurves sX π := fun j => relativeClass_mem_cone _
  have hdnn : ∀ l, ∀ z ∈ relativeClosedConeOfCurves sX π,
      0 ≤ RelativeNumericalCurveClasses.cartierDegree π z (L l) (hLc l) := fun l z hz => by
    haveI := (hLc l).isInvertibleModule_divisorialSheaf
    exact degree_nonneg_of_mem_cone inferInstance π _ (hLa l) hz
  have hle : ∀ z ∈ relativeClosedConeOfCurves sX π,
      (ψ + a j₀ • degreeForm sX π (L j₀) (hLc j₀)) z ≤ Φ z := by
    intro z hz
    rw [hΦ, LinearMap.add_apply, LinearMap.smul_apply]
    have := Finset.single_le_sum (f := fun l => a l *
      RelativeNumericalCurveClasses.cartierDegree π z (L l) (hLc l))
      (fun l _ => mul_nonneg (ha l).le (hdnn l z hz)) (Finset.mem_univ j₀)
    have h4 : degreeForm sX π (L j₀) (hLc j₀) z =
        RelativeNumericalCurveClasses.cartierDegree π z (L j₀) (hLc j₀) := rfl
    simp only [smul_eq_mul, h4]
    linarith
  have key := coe_eq_add_hull_of_le (relativeClosedConeOfCurves sX π)
    (ψ + a j₀ • degreeForm sX π (L j₀) (hLc j₀)) Φ hle g hg heq
  refine ⟨{j : ι₀ // Φ (g j) < 0}, inferInstance, fun j => C j.1, fun j => hC' j.1,
    fun j => hrat j.1, ?_⟩
  intro m' r L' hL' hpres
  have hind : ∀ z, ∑ i, r i * (haveI := (hL' i).isInvertibleModule_divisorialSheaf
      RelativeNumericalCurveClasses.degree sX π (L' i).divisorialSheaf z) = Φ z := fun z => by
    have h2 := RelativeNumericalCurveClasses.sum_mul_cartierDegree_eq_of_sum_smul_eq π z r L' hL'
      r₀ L₀ hL₀ (hpres.symm.trans hKAB)
    have h3 : Φ z = ∑ i, r₀ i * RelativeNumericalCurveClasses.cartierDegree π z (L₀ i) (hL₀ i) :=
      pairing_apply r₀ L₀ hL₀ z
    exact h2.trans h3.symm
  refine ⟨fun j => ?_, ?_⟩
  · rw [hind]
    exact j.2
  · simp only [hind]
    exact key

end MMP.Flips
