module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.Nef
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafTensor
public import MMP.AlgebraicGeometry.Intersection.AmpleDegreePositive
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.FiniteGeneratingSubspace

/-!
# Nefness from globally generated twisted multiples

Let `T` be a normal scheme over a field `k`, `M` a Cartier divisor on `T` and `N` an invertible
sheaf on `T`. If `𝒪_T(sM) ⊗ N` is globally generated for every integer `s ≥ 1`, then `M` is nef.
Indeed, for a closed curve `C ⊆ T` proper over `k`, the restriction of `𝒪_T(sM) ⊗ N` to `C` is
globally generated and non-zero, so it has a non-zero section and non-negative degree; hence
`s · deg_C 𝒪_T(M) + deg_C N ≥ 0` for every `s ≥ 1`, which forces `(M · C) = deg_C 𝒪_T(M) ≥ 0`.

## Main results

* `Divisor.IsCartier.isNef_of_isGloballyGenerated_nsmul_tensor`: if `𝒪_T(sM) ⊗ N` is globally
  generated for all `s ≥ 1`, then `M` is nef.

## Implementation notes

[KollarMori] states the result for a normal projective variety `T` over `ℂ`. The argument only
uses the curves `C ⊆ T` proper over `k`, which are the curves the definition of nefness quantifies
over, so the statement is made over an arbitrary field `k` for a normal, locally noetherian
`k`-scheme `T` quasi-compact over `k` (the hypotheses under which nefness of `ℚ`-divisors is
defined). The Cartier divisor `M` is a Weil divisor with the Cartier property, `𝒪_T(sM)` is its
divisorial sheaf, and nefness is that of the `ℚ`-divisor `M`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

universe u

namespace MMP.Mori

/-- A globally generated invertible sheaf has non-negative degree along every proper integral
curve. -/
private theorem degreeOn_nonneg_of_isGloballyGenerated {k : Type u} [Field k] {T C : Scheme.{u}}
    (sT : T ⟶ Spec (.of k)) [QuasiCompact sT] (i : C ⟶ T) [IsProper (i ≫ sT)] [IsIntegral C]
    (hdim : topologicalKrullDim C ≤ 1) (L : T.Modules)
    [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L]
    (hL : MMP.Intersection.IsGloballyGenerated L) :
    0 ≤ degreeOn k sT i hdim L := by
  have := QuasiCompact.compactSpace_of_compactSpace sT
  letI : T.Over (Spec (.of k)) := ⟨sT⟩
  obtain ⟨c⟩ : Nonempty C := inferInstance
  haveI : Nonempty T := ⟨i c⟩
  obtain ⟨V, hV⟩ := MMP.Intersection.IsGloballyGenerated.exists_linearSeries_epi_eval k hL
  have hinv : SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      ((Scheme.Modules.pullback i).obj L) :=
    MMP.Mori.isInvertible_pullback_obj i L
  let τ : SheafOfModules.GeneratingSections L := ⟨_, _, hV⟩
  let σ' : ((Scheme.Modules.pullback i).obj L).GeneratingSections := by
    change ((RingedSpaceModuleAdjunction.modulePullback i.toLRSHom.toShHom).obj L).GeneratingSections
    exact Stacks.SheafOfModules.modulePullbackGeneratingSections i.toLRSHom.toShHom _ τ
  haveI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _
    ((Scheme.Modules.pullback i).obj L)
  obtain ⟨j, hj⟩ := Stacks.SheafOfModules.exists_generatingSection_nonvanishing _ σ' c
  exact invertibleCurveDegree_nonneg_of_eval_top_ne_zero (hL := hinv) k (i ≫ sT) hdim _
    (σ'.s j) (eval_top_ne_zero_of_mem_nonvanishingLocus _ _ hj)

/-- **Nefness from globally generated twisted multiples.** Let `T` be a normal, locally
noetherian scheme, quasi-compact over a field `k`, let `M` be a Cartier divisor on `T` and `N` an
invertible sheaf on `T`. If `𝒪_T(sM) ⊗ N` is globally generated for every integer `s ≥ 1`, then
`M` is nef. -/
@[mmp "lem_msp_nef_of_generated_powers"]
public theorem Divisor.IsCartier.isNef_of_isGloballyGenerated_nsmul_tensor
    {k : Type u} [Field k] {T : Scheme.{u}} (sT : T ⟶ Spec (.of k)) [QuasiCompact sT]
    [IsLocallyNoetherian T] [IsNormal T] {M : Divisor T} (hM : M.IsCartier)
    (N : T.Modules) [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 N]
    (hgen : ∀ s : ℕ, 1 ≤ s →
      MMP.Intersection.IsGloballyGenerated ((s • M).divisorialSheaf ⊗ N)) :
    (Divisor.toQDivisor M).IsNef k sT := by
  refine (QDivisor.isNef_toQDivisor_iff M hM).2 ⟨hM, fun C i _ _ _ hC => ?_⟩
  have := QuasiCompact.compactSpace_of_compactSpace sT
  have key : ∀ s : ℕ, 1 ≤ s →
      0 ≤ (s : ℤ) * M.degreeOn k sT i hC.le hM + MMP.Mori.degreeOn k sT i hC.le N := by
    intro s hs
    have hAs := (hM.nsmul s).isInvertibleModule_divisorialSheaf
    have hP : SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2
        (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
          T.toRingedSpace.IsSheaf⟩).obj (s • M).divisorialSheaf).obj N) :=
      Stacks.SheafOfModules.Invertible.tensorProduct_isInvertible _ _ _ _
    have hgg : MMP.Intersection.IsGloballyGenerated
        (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
          T.toRingedSpace.IsSheaf⟩).obj (s • M).divisorialSheaf).obj N) := hgen s hs
    have h0 := degreeOn_nonneg_of_isGloballyGenerated sT i hC.le _ hgg
    rw [degreeOn_tensorSheaf] at h0
    have h1 : MMP.Mori.degreeOn k sT i hC.le (s • M).divisorialSheaf =
        (s : ℤ) * M.degreeOn k sT i hC.le hM := Divisor.degreeOn_nsmul' k sT i hC.le M hM s
    rw [h1] at h0
    exact h0
  by_contra hneg
  push Not at hneg
  have := key (((MMP.Mori.degreeOn k sT i hC.le N).natAbs) + 1) (by omega)
  push_cast at this
  generalize M.degreeOn k sT i hC.le hM = d at hneg this
  generalize MMP.Mori.degreeOn k sT i hC.le N = e at this
  have h2 : 0 ≤ (|e| + 1) * (-1 - d) := mul_nonneg (by positivity) (by omega)
  have h3 := le_abs_self e
  nlinarith

end MMP.Mori
