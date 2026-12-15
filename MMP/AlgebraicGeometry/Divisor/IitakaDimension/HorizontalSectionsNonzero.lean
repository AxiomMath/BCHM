module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.HorizontalSections
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.HorizontalSectionsRankOne

/-!
# An Iitaka fibration has nonzero horizontal sections

Let `(m₀, X', μ, Y, f, A, u)` be an Iitaka fibration of a divisor `L` on a normal integral
scheme `X`, `E' ≥ 0` a `ℚ`-divisor on `X'` and `L' = μ^*L + E'`. Then the space `V(f, m₀L')` of
horizontal sections of `m₀L'` is nonzero.

Indeed, an Iitaka fibration has a nonzero section `s ∈ H⁰(X, 𝒪_X(m₀L))`. Then
`div_X(s) + m₀L` is an effective Cartier divisor, so its pull-back
`div_{X'}(μ^* s) + μ^*(m₀L)` is effective, and adding `m₀E' ≥ 0` keeps it effective. In
particular its coefficients along the horizontal prime divisors are nonnegative, so
`μ^* s ∈ V(f, m₀L')`.

## Main results

* `IsIitakaFibration.horizontalSections_ne_bot`: the space `V(f, m₀L')` of horizontal sections
  is nonzero.

## Implementation notes

* As in `IsIitakaFibration.rank_horizontalSections_le_one`, the pull-back `μ^*L` is a `ℚ`-divisor
  `M` with `Mori.QDivisor.IsPullback` for `L` regarded as a `ℚ`-divisor, and `V(f, m₀L')` is
  `Flips.horizontalSections f (m₀ • (M + E'))`.
* [FujinoMori2000] states the lemma in the situation of
  `IsIitakaFibration.rank_horizontalSections_le_one`, which also assumes `X` a normal variety and
  `μ_*E' = 0`. Neither is needed: the pull-back of the effective Cartier divisor `div_X(s) + m₀L`
  is effective on all of `X'`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.Divisor

open MMP.Flips

/-- **An Iitaka fibration has nonzero horizontal sections.** Let `(m₀, X', μ, Y, f, A, u)` be an
Iitaka fibration of a divisor `L` on `X`, `M` the pull-back `μ^*L`, and `E' ≥ 0` a `ℚ`-divisor
on `X'`. Then the horizontal sections `V(f, m₀(M + E'))` form a nonzero `k(Y)`-subspace of
`k(X')`. -/
@[mmp "lem_iit_horizontal_nonzero"]
public theorem IsIitakaFibration.horizontalSections_ne_bot {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {L : Divisor X} {m₀ : ℕ}
    {X' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] {μ : X' ⟶ X} [IsDominant μ]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {f : X' ⟶ Y} [IsDominant f] {A : Divisor Y} {u : (RationalFunctions X')ˣ}
    (hI : L.IsIitakaFibration sX m₀ sX' μ sY f A u)
    (hL : ∀ Z : irreducibleComponents X',
      μ (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor L).supp)
    {M : QDivisor X'} (hM : (Divisor.toQDivisor L).IsPullback μ hL M)
    {E' : QDivisor X'} (hE' : 0 ≤ E') :
    letI := functionFieldMapAlgebra f
    horizontalSections f (m₀ • (M + E')) ≠ ⊥ := by
  classical
  letI := functionFieldMapAlgebra f
  have hm₀ : 0 < m₀ := hI.one_le
  haveI : IsProper μ := (IsProjectiveMorphism.isProjective hI.isProjectiveMorphism).isProper
  haveI : CompactSpace X := by
    have hrange : Set.range μ = Set.univ := by
      have h1 : IsClosed (Set.range μ) := μ.isClosedMap.isClosed_range
      have h2 : Dense (Set.range μ) := IsDominant.denseRange (f := μ)
      exact h1.closure_eq ▸ h2.closure_eq
    refine ⟨?_⟩
    rw [← hrange]
    exact isCompact_range μ.continuous
  have hr : DivisorWithCoeffs.roundDown (m₀ • Divisor.toRDivisor L) = m₀ • L := by
    ext E
    have h6 : (DivisorWithCoeffs.roundDown (m₀ • Divisor.toRDivisor L)).coeff E =
        m₀ * L.coeff E := by
      simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul,
        Divisor.coeff_toRDivisor, nsmul_eq_mul]
      rw [show ((m₀ : ℝ) * (L.coeff E : ℝ)) = (((m₀ * L.coeff E : ℤ)) : ℝ) by push_cast; ring,
        Int.floor_intCast]
    have h7 : (m₀ • L).coeff E = m₀ * L.coeff E := by
      simp [DivisorWithCoeffs.coeff_smul]
    exact h6.trans h7.symm
  have hne := hI.divisorialSubmodule_ne_bot
  rw [hr] at hne
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  let t : (m₀ • L).divisorialSubmodule ⊤ := ⟨x, hx⟩
  have ht : t ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  set τ := (Divisor.isUnit_sectionToRationalFunctions ht).unit with hτdef
  have hP₀ : 0 ≤ principalDivisor τ + m₀ • L := by
    have := (m₀ • L).zeroDivisor_nonneg t ht
    rwa [Divisor.zeroDivisor_eq] at this
  have hPc : (principalDivisor τ + m₀ • L).IsCartier :=
    (Divisor.isCartier_principalDivisor _).add hI.isCartier_nsmul
  obtain ⟨hLμ, hAf, PP, QQ, hPP, hQQ, h4⟩ := hI.exists_isPullback
  have hnotin : ∀ (D : Divisor X) (Z : irreducibleComponents X'),
      μ (componentGenericPoint X' Z) ∉ D.supp :=
    fun D Z => map_componentGenericPoint_notMem_supp_of_isDominant μ D Z
  have hprc := Divisor.isCartier_principalDivisor τ
  obtain ⟨R₀, hR₀⟩ := hprc.exists_isPullback (f := μ) (hnotin _)
  have hpb : (principalDivisor τ + m₀ • L).IsPullback μ (hnotin _) (R₀ + PP) :=
    IsPullback.add hprc hI.isCartier_nsmul (hnotin _) hR₀ hPP
  have hnn : ∀ Q' : MMP.Mori.PrimeDivisor X', 0 ≤ (R₀ + PP).coeff Q' := fun Q' =>
    MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn (V := ⊤) hPc
      (fun P _ => Finsupp.le_def.1 hP₀ P) hpb Q' ((Q'.genericPoint_mem_iff _).mp trivial)
  set s := rationalFunctionsEquivFunctionField X (τ : RationalFunctions X) with hs
  have hs0 : s ≠ 0 := (τ.isUnit.map (rationalFunctionsEquivFunctionField X)).ne_zero
  have hψ0 : functionFieldMap μ s ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap μ).injective).2 hs0
  have hRc : ∀ Q' : MMP.Mori.PrimeDivisor X', (R₀ + PP).coeff Q' =
      X'.ord (functionFieldMap μ s) Q'.genericPoint + PP.coeff Q' := by
    intro Q'
    have h1 := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' μ hR₀
      (Divisor.isLocalEquation_principalDivisor τ ⊤) Q' trivial
    rw [DivisorWithCoeffs.coeff_add, h1]
  have hPPq : ∀ Q' : MMP.Mori.PrimeDivisor X', (PP.coeff Q' : ℚ) = m₀ * M.coeff Q' := by
    intro Q'
    obtain ⟨D', hD'q, hD'p⟩ := hM m₀ hm₀ (m₀ • L)
      (by rw [map_nsmul, natCast_zsmul]) hI.isCartier_nsmul
    have hD' : D' = PP := hD'p.eq hI.isCartier_nsmul hPP
    subst hD'
    have := congrArg (fun G : QDivisor X' => G.coeff Q') hD'q
    simpa [DivisorWithCoeffs.coeff_smul] using this
  refine (Submodule.ne_bot_iff _).2 ⟨functionFieldMap μ s, ?_, hψ0⟩
  intro Q hQ
  show Q.divisorialValuation _ ≤ _
  rw [Q.divisorialValuation_eq_exp_neg_ord hψ0, WithZero.exp_le_exp]
  refine Int.le_floor.2 ?_
  have h1 : (0 : ℚ) ≤ (((R₀ + PP).coeff Q : ℤ) : ℚ) := by exact_mod_cast hnn Q
  rw [hRc] at h1
  push_cast at h1 ⊢
  rw [hPPq] at h1
  have h3 : (m₀ • (M + E')).coeff Q = m₀ * M.coeff Q + m₀ * E'.coeff Q := by
    simp [DivisorWithCoeffs.coeff_smul, mul_add]
  have hEq : 0 ≤ E'.coeff Q := hE' Q
  rw [h3]
  have : (0 : ℚ) ≤ m₀ * E'.coeff Q := mul_nonneg (Nat.cast_nonneg _) hEq
  linarith

end MMP.Mori.Divisor
