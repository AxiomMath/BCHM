module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.ElementaryAlgebra
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.MMP.Fourfold.RestrictedSeries
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorCodimension
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
Helpers of card `prop_bnv_plt_case`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `prop_bnv_plt_case` is a card.
-/

@[expose] public section

namespace Helpers_prop_bnv_plt_case

open CategoryTheory AlgebraicGeometry
attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral
open MMP.Mori MMP.Flips


attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral



section RLE

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]




end RLE

section CartierIndex



end CartierIndex

section Polyhedra

variable {r : ℕ}


/-- A rational parallelotope is the convex hull of finitely many rational points (its corners). -/
theorem isRationalParallelotope_exists_finset {Q : Set (Fin r → ℝ)}
    (hQ : MMP.Fourfold.IsRationalParallelotope Q) :
    ∃ V : Finset (Fin r → ℚ),
      Q = convexHull ℝ ((fun v i => (v i : ℝ)) '' (V : Set (Fin r → ℚ))) := by
  classical
  obtain ⟨d, p, e, a, b, -, hab, rfl⟩ := hQ
  let φ : (Fin d → ℝ) →ᵃ[ℝ] (Fin r → ℝ) :=
    (Fintype.linearCombination ℝ (fun i j => (e i j : ℝ))).toAffineMap +
      AffineMap.const ℝ _ (fun j => (p j : ℝ))
  have hφ : ∀ s j, φ s j = (p j : ℝ) + ∑ i, s i * (e i j : ℝ) := fun s j => by
    simp [φ, Fintype.linearCombination_apply, add_comm]
  let corner : (Fin d → Bool) → Fin r → ℚ :=
    fun c j => p j + ∑ i, (if c i then b i else a i) * e i j
  let C : Set (Fin d → ℝ) := Set.univ.pi fun i => {(a i : ℝ), (b i : ℝ)}
  refine ⟨Finset.univ.image corner, ?_⟩
  have hbox : (Set.univ.pi fun i => Set.Icc (a i : ℝ) (b i)) = convexHull ℝ C := by
    rw [convexHull_pi]
    refine Set.pi_congr rfl fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (by exact_mod_cast (hab i).le)]
  have hV : (fun v i => (v i : ℝ)) '' ((Finset.univ.image corner : Finset _) :
      Set (Fin r → ℚ)) = φ '' C := by
    ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨fun i => ((if c i then b i else a i : ℚ) : ℝ), fun i _ => ?_, ?_⟩
      · by_cases h : c i <;> simp [h]
      · funext j
        rw [hφ]
        simp only [corner]
        push_cast
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by by_cases h : c i <;> simp [h])
    · rintro ⟨s, hs, rfl⟩
      have hs' : ∀ i, s i = ((if decide (s i = b i) then b i else a i : ℚ) : ℝ) := fun i => by
        rcases hs i (Set.mem_univ i) with h | h <;> by_cases h' : s i = b i <;> simp_all
      refine ⟨corner fun i => decide (s i = b i), ⟨_, rfl⟩, ?_⟩
      funext j; rw [hφ]; simp only [corner]; push_cast
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [← hs' i])
  rw [hV, ← AffineMap.image_convexHull, ← hbox]
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, Set.mem_univ_pi.2 hs, funext fun j => hφ s j⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, Set.mem_univ_pi.1 hs, funext fun j => hφ s j⟩


/-- The corners and the points of a rational parallelotope, in the parametrisation
`v₀ + ∑ cₑ wₑ`, `c ∈ [0,1]^d`. -/
theorem exists_param_of_isRationalParallelotope {Q : Set (Fin r → ℝ)}
    (hQ : MMP.Fourfold.IsRationalParallelotope Q) :
    ∃ (d : ℕ) (v₀ : Fin r → ℚ) (w : Fin d → Fin r → ℚ),
      (∀ y ∈ Q, ∃ c ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ k, y k = v₀ k + ∑ e, c e * w e k) ∧
      (∀ s : Finset (Fin d), (fun k => (((v₀ + ∑ e ∈ s, w e) k : ℚ) : ℝ)) ∈ Q) := by
  classical
  obtain ⟨d, p, e, a, b, -, hab, rfl⟩ := hQ
  have hba : ∀ i, (0 : ℝ) < (b i : ℝ) - a i := fun i => by
    have := hab i
    have : (a i : ℝ) < b i := by exact_mod_cast this
    linarith
  refine ⟨d, fun k => p k + ∑ i, a i * e i k, fun i k => (b i - a i) * e i k, ?_, ?_⟩
  · rintro y ⟨s, hs, rfl⟩
    refine ⟨fun i => (s i - a i) / ((b i : ℝ) - a i), ⟨fun i => ?_, fun i => ?_⟩, fun k => ?_⟩
    · exact div_nonneg (by linarith [(hs i).1]) (hba i).le
    · exact (div_le_one (hba i)).2 (by linarith [(hs i).2])
    · show (p k : ℝ) + ∑ i, s i * (e i k : ℝ) = ((p k + ∑ i, a i * e i k : ℚ) : ℝ) +
        ∑ i, ((s i - a i) / ((b i : ℝ) - a i)) * (((b i - a i) * e i k : ℚ) : ℝ)
      have h1 : ∀ i, ((s i - a i) / ((b i : ℝ) - a i)) * (((b i - a i) * e i k : ℚ) : ℝ) =
          (s i - a i) * (e i k : ℝ) := fun i => by
        push_cast
        field_simp [(hba i).ne']
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
  · intro s
    refine ⟨fun i => if i ∈ s then (b i : ℝ) else (a i : ℝ), fun i => ?_, ?_⟩
    · by_cases h : i ∈ s
      · simp only [h, if_true]
        exact ⟨by exact_mod_cast (hab i).le, le_rfl⟩
      · simp only [h, if_false]
        exact ⟨le_rfl, by exact_mod_cast (hab i).le⟩
    · funext k
      simp only [Pi.add_apply, Finset.sum_apply]
      push_cast
      have h2 : ∑ i, (if i ∈ s then (b i : ℝ) else (a i : ℝ)) * (e i k : ℝ) =
          ∑ i, (a i : ℝ) * (e i k : ℝ) +
            ∑ i ∈ s, ((b i : ℝ) - a i) * (e i k : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)
          (f := fun i => (a i : ℝ) * (e i k : ℝ))]
        have hf : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
        rw [hf]
        have h3 : ∑ i ∈ s, (if i ∈ s then (b i : ℝ) else (a i : ℝ)) * (e i k : ℝ) =
            ∑ i ∈ s, (b i : ℝ) * (e i k : ℝ) :=
          Finset.sum_congr rfl fun i hi => by simp [hi]
        have h4 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ s),
            (if i ∈ s then (b i : ℝ) else (a i : ℝ)) * (e i k : ℝ) =
            ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ s), (a i : ℝ) * (e i k : ℝ) :=
          Finset.sum_congr rfl fun i hi => by simp at hi; simp [hi]
        rw [h3, h4]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      rw [h2]
      ring

end Polyhedra

section Coords

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]








end Coords

section AdjunctionBoundary



end AdjunctionBoundary

section FreeLift

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

theorem principalDivisor_zpow' (φ : (RationalFunctions X)ˣ) (z : ℤ) :
    principalDivisor (φ ^ z) = z • principalDivisor φ := by
  have := map_zsmul (principalDivisorHom (X := X)) z (Additive.ofMul φ)
  simpa [principalDivisorHom_apply] using this


end FreeLift

section UniformFree


end UniformFree

theorem isVariety_specComplex' :
    AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
  { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
    toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }

theorem isNormalVariety_specComplex' :
    MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
  haveI : IsNormal (Spec (.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  ⟨isVariety_specComplex', inferInstance⟩


end Helpers_prop_bnv_plt_case
