module
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen

/-!
# Push-forward of a divisorial sheaf along a proper birational morphism

Let `g : W ⟶ X` be a proper birational morphism of normal varieties, `N` an `ℝ`-Cartier divisor
on `X` with pull-back `g^*N`, and `M` a divisor on `W` with `M ≥ ⌊g^*N⌋` and `g_* M = N`.
Identifying the function fields `K(W) = K(X)` through `g`, the push-forward `g_* 𝒪_W(M)` is
`𝒪_X(N)` inside the constant sheaf `K(X)`.

## Main results

* `Divisor.mem_divisorialSubmodule_iff_of_roundDown_le`: `g_* 𝒪_W(M) = 𝒪_X(N)`.

## Implementation notes

The equality `g_* 𝒪_W(M) = 𝒪_X(N)` of subsheaves of `K(X)` is stated section by section: for every
open `U ⊆ X` and every `φ ∈ K(X)`, `φ` is a section of `𝒪_X(N)` over `U` if and only if
`functionFieldMap g φ` is a section of `𝒪_W(M)` over `g⁻¹ U`, that is, a section of `g_* 𝒪_W(M)`
over `U`.

The pull-back `g^*N` is a divisor `P` on `W` with `Flips.IsRCartierPullback g N P`, which presents
`N` as a real combination of Cartier divisors together with their pull-backs, so no separate
`ℚ`-Cartier hypothesis on `N` is imposed. The push-forward `g_*` is the birational transform
`RationalMap.transformDivisor` along `g`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

section Aux

private theorem mem_divisorialSubmodule_iff_ord {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (D : Divisor X) (U : X.Opens) (φ : X.functionField) :
    (rationalFunctionsPresheaf X).map (homOfLE le_top : U ⟶ ⊤).op
        ((rationalFunctionsPresheafTopEquiv X).symm
          ((rationalFunctionsEquivFunctionField X).symm φ)) ∈ D.divisorialSubmodule U ↔
      ∀ E : MMP.Mori.PrimeDivisor X, E.genericPoint ∈ U →
        (φ = 0 ∨ -D.coeff E ≤ X.ord φ E.genericPoint) := by
  rw [Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff']
  exact forall_congr' fun E =>
    ⟨fun h hU => h ((E.genericPoint_mem_iff U).mp hU),
      fun h hne => h (E.genericPoint_mem_of_nonempty hne)⟩

variable {X W : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]

/-- The pull-back of a unit of `K(X)` to a unit of `K(W)` along `g`. -/
private noncomputable def pullbackUnit' (g : W ⟶ X) [IsDominant g] (φ : (RationalFunctions X)ˣ) :
    (RationalFunctions W)ˣ :=
  Units.map ((rationalFunctionsEquivFunctionField W).symm.toRingHom.comp
    ((functionFieldMap g).comp (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ

private theorem equiv_pullbackUnit' (g : W ⟶ X) [IsDominant g] (φ : (RationalFunctions X)ˣ) :
    rationalFunctionsEquivFunctionField W (pullbackUnit' g φ : RationalFunctions W) =
      functionFieldMap g (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)) := by
  simp [pullbackUnit']

private theorem isRCartierPullback_principal' (g : W ⟶ X) [IsDominant g]
    (φ : (RationalFunctions X)ˣ) :
    MMP.Flips.IsRCartierPullback g (Divisor.toRDivisor (principalDivisor φ))
      (Divisor.toRDivisor (principalDivisor (pullbackUnit' g φ))) := by
  have hp : (principalDivisor φ).IsPullback g
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant g _)
      (principalDivisor (pullbackUnit' g φ)) :=
    Divisor.isPullback_principalDivisor_functionFieldMap g φ
  exact ⟨1, fun _ => 1, fun _ => principalDivisor φ,
    fun _ => principalDivisor (pullbackUnit' g φ), fun _ => Divisor.isCartier_principalDivisor φ,
    by simp, fun _ => ⟨_, hp⟩, by simp⟩

/-- If `⌊P⌋ ≤ M` for an `ℝ`-Cartier pull-back `P` of `N`, a nonzero `φ` satisfying the order bounds
of `N` over `U` satisfies those of `M` for its image in `K(W)` over `g⁻¹ U`. -/
public theorem neg_coeff_le_ord_functionFieldMap_of_roundDown_le {g : W ⟶ X} [IsDominant g]
    {N : Divisor X} {P : RDivisor W} (hP : MMP.Flips.IsRCartierPullback g (Divisor.toRDivisor N) P)
    {M : Divisor W} (hM : DivisorWithCoeffs.roundDown P ≤ M) {U : X.Opens} {φ : X.functionField}
    (hφ : φ ≠ 0)
    (h : ∀ E : MMP.Mori.PrimeDivisor X, E.genericPoint ∈ U → -N.coeff E ≤ X.ord φ E.genericPoint) :
    ∀ F : MMP.Mori.PrimeDivisor W, F.genericPoint ∈ g ⁻¹ᵁ U →
      -M.coeff F ≤ W.ord (functionFieldMap g φ) F.genericPoint := by
  intro F hF
  let ψ : (RationalFunctions X)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField X).symm.toRingHom.toMonoidHom
      (Units.mk0 φ hφ)
  have hψ : rationalFunctionsEquivFunctionField X (ψ : RationalFunctions X) = φ := by
    simp [ψ]
  have hG := MMP.Flips.IsRCartierPullback.smul_add_smul
    (isRCartierPullback_principal' g ψ) hP 1 1
  simp only [one_smul] at hG
  have hnn : ∀ P' : MMP.Mori.PrimeDivisor X, (P'.support ∩ (U : Set X)).Nonempty →
      0 ≤ (Divisor.toRDivisor (principalDivisor ψ) + Divisor.toRDivisor N).coeff P' := by
    intro P' hP'
    have h1 := h P' (P'.genericPoint_mem_of_nonempty hP')
    rw [DivisorWithCoeffs.coeff_add]
    change 0 ≤ ((P'.ord ψ : ℤ) : ℝ) + ((N.coeff P' : ℤ) : ℝ)
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
      hψ]
    have : (0 : ℤ) ≤ X.ord φ P'.genericPoint + N.coeff P' := by omega
    exact_mod_cast this
  have hmeet : (F.support ∩ ((g ⁻¹ᵁ U : W.Opens) : Set W)).Nonempty :=
    (F.genericPoint_mem_iff (g ⁻¹ᵁ U)).mp hF
  have key := MMP.Flips.IsRCartierPullback.coeff_nonneg_of_preimage hG hnn F hmeet
  rw [DivisorWithCoeffs.coeff_add] at key
  change 0 ≤ ((F.ord (pullbackUnit' g ψ) : ℤ) : ℝ) + P.coeff F at key
  have hord : F.ord (pullbackUnit' g ψ) = W.ord (functionFieldMap g φ) F.genericPoint := by
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
      equiv_pullbackUnit', hψ]
  rw [hord] at key
  have hfl : -(W.ord (functionFieldMap g φ) F.genericPoint) ≤ ⌊P.coeff F⌋ :=
    Int.le_floor.mpr (by push_cast; linarith)
  have h3 : (DivisorWithCoeffs.roundDown P).coeff F ≤ M.coeff F := Finsupp.le_def.1 hM F
  rw [DivisorWithCoeffs.coeff_roundDown] at h3
  omega

end Aux

/-- **Push-forward of a divisorial sheaf along a proper birational morphism.** Let `g : W ⟶ X` be
a proper birational morphism of normal varieties over `k`, `N` a divisor on `X` with an
`ℝ`-Cartier pull-back `P = g^*N`, and `M` a divisor on `W` with `⌊P⌋ ≤ M` and `g_* M = N`. Then
`g_* 𝒪_W(M) = 𝒪_X(N)` inside `K(X) = K(W)`: for every open `U ⊆ X` and every `φ ∈ K(X)`, `φ` is a
section of `𝒪_X(N)` over `U` if and only if `functionFieldMap g φ` is a section of `𝒪_W(M)` over
`g⁻¹(U)`. -/
@[mmp "lem_bnv_divisorial_pushforward"]
public theorem Divisor.mem_divisorialSubmodule_iff_of_roundDown_le {k : Type u} [Field k]
    {X W : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral W] [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {g : W ⟶ X}
    (hW : IsNormalVariety k (g ≫ sX)) [IsProper g] [IsDominant g] (hg : IsBirationalMorphism g)
    {N : Divisor X} {P : RDivisor W} (hP : MMP.Flips.IsRCartierPullback g (Divisor.toRDivisor N) P)
    {M : Divisor W} (hM : DivisorWithCoeffs.roundDown P ≤ M)
    (hMN : RationalMap.transformDivisor (X := W) g.toRationalMap M = N)
    (U : X.Opens) (φ : X.functionField) :
    (rationalFunctionsPresheaf X).map (homOfLE le_top : U ⟶ ⊤).op
        ((rationalFunctionsPresheafTopEquiv X).symm
          ((rationalFunctionsEquivFunctionField X).symm φ)) ∈ N.divisorialSubmodule U ↔
      (rationalFunctionsPresheaf W).map (homOfLE le_top : g ⁻¹ᵁ U ⟶ ⊤).op
          ((rationalFunctionsPresheafTopEquiv W).symm
            ((rationalFunctionsEquivFunctionField W).symm (functionFieldMap g φ))) ∈
        M.divisorialSubmodule (g ⁻¹ᵁ U) := by
  classical
  rw [mem_divisorialSubmodule_iff_ord, mem_divisorialSubmodule_iff_ord]
  by_cases hφ : φ = 0
  · subst hφ
    simp
  have hfφ : functionFieldMap g φ ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap g).injective).mpr hφ
  simp only [hφ, hfφ, false_or]
  refine ⟨neg_coeff_le_ord_functionFieldMap_of_roundDown_le hP hM hφ, fun h E hE => ?_⟩
  obtain ⟨F, heq, hiso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hW hg E
  have h1 : N.coeff E = M.coeff F := by
    rw [← hMN, DivisorWithCoeffs.coeff_apply, htr M]
    rfl
  have h2 := MMP.Positivity.ord_functionFieldMap_of_isIso g F E heq φ
  rw [h1, ← h2]
  exact h F (show g F.genericPoint ∈ U from heq ▸ hE)

end MMP.Mori
