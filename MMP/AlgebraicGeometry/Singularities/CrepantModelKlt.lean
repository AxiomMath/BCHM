module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective

/-!
# Crepant models of klt pairs

Let `X` be a normal variety over a field `k`, `K_X = div_X(Ω)` for a nonzero rational top form
`Ω`, and `Δ` a `ℚ`-divisor with `(X, Δ)` klt and `b₀(K_X + Δ)` Cartier for an integer `b₀ ≥ 1`.
Let `μ : X' ⟶ X` be a proper birational morphism from a normal variety, `K_{X'} = div_{X'}(μ^*Ω)`,
and `G` a divisor on `X'` such that every prime divisor of `X'` which is `μ`-exceptional or
contained in `μ⁻¹(Supp Δ)` is a component of `G`. Then there are effective `ℚ`-divisors `Δ'` and
`E` on `X'` with

* `K_{X'} + Δ' = μ^*(K_X + Δ) + E` and `μ_*E = 0`;
* `Supp Δ' ⊆ Supp G`, every coefficient of `Δ'` is `< 1`, and `b₀Δ'` is integral.

They are the positive and negative parts of `Θ = μ^*(K_X + Δ) - K_{X'}`: the coefficient of `Θ`
along a prime divisor `Q` of `X'` is `-a(ord_Q, X, Δ) < 1`, and it is the coefficient of `Δ`
along `μ(Q)` when `Q` is not `μ`-exceptional.

## Main results

* `Flips.IsKawamataLogTerminal.exists_isPullback_add_exceptional`: for `(X, Δ)` klt and
  `μ : X' ⟶ X` proper birational, there are effective `ℚ`-divisors `Δ'` and `E` on `X'` with
  `K_{X'} + Δ' = μ^*(K_X + Δ) + E`, `μ_*E = 0`, `Supp Δ' ⊆ Supp G`, every coefficient of `Δ'`
  less than `1`, and `b₀Δ'` integral.

## Implementation notes

* [FujinoMori2000] works over `ℂ`, with `X` projective, `μ` projective, `X'` smooth and `G` a
  reduced snc divisor. None of this is needed: here `k` is any field, `μ` is proper, `X'` is a
  normal variety and `G` is any divisor, of which only the support is used.
* Effectivity of `Δ` and normality of `X` are part of `(X, Δ)` being klt
  (`Flips.IsKawamataLogTerminal`: `Δ` is a boundary).
* The pull-back `μ^*(K_X + Δ)` is a `ℚ`-divisor `P` with `Mori.QDivisor.IsPullback`; the
  push-forward `μ_*` is the birational transform `Mori.RationalMap.transformDivisor` along
  `μ`. A prime divisor `Q` of `X'` is `μ`-exceptional when its transform
  `Mori.RationalMap.transformPrimeDivisor` is `none`.
* "`Q` is a component of `G`" is `Q ∈ G.support`, and `Supp Δ' ⊆ Supp G` is stated
  componentwise. "`b₀Δ'` is integral" says that every `b₀ · coeff_Q(Δ')` is an integer.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Aux

/-- If `C = m A` for a divisor `C` and a `ℚ`-divisor `A`, then `m · coeff_Γ A = coeff_Γ C`. -/
private theorem natCast_mul_coeff_eq {Y : Scheme.{u}} {A : QDivisor Y} {m : ℕ}
    {C : Divisor Y} (hC : Divisor.toQDivisor C = (m : ℤ) • A) (Γ : Mori.PrimeDivisor Y) :
    (m : ℚ) * A.coeff Γ = C.coeff Γ := by
  have := congrArg (fun B : QDivisor Y => B.coeff Γ) hC
  simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
    Int.cast_natCast] at this
  exact this.symm

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` with `f` proper is a divisor of the
function field `k(X)`. -/
private theorem isDivisorOfFunctionField_valuation' (E : ProperDivisorOver k sX) :
    IsDivisorOfFunctionField k sX E.valuation := by
  have := E.isIntegral
  have := E.isDominant
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (E.f ≫ sX)
  let := functionFieldMapAlgebra E.f
  have := isScalarTower_functionFieldMap sX E.f
  exact ⟨E.Y, E.f ≫ sX, E.isNormalVariety, E.E, AlgEquiv.ofBijective
    (IsScalarTower.toAlgHom k X.functionField E.Y.functionField)
    E.isBirationalMorphism.functionFieldMap_bijective, rfl⟩

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty center on `X`. -/
private theorem hasNonemptyCenter_valuation' (E : ProperDivisorOver k sX) :
    HasNonemptyCenter k sX E.valuation :=
  ⟨isDivisorOfFunctionField_valuation' E, E, rfl⟩

end Aux

/-- **Crepant models of klt pairs.** Let `(X, Δ)` be klt with `K_X = div_X(Ω)`, `Ω ≠ 0`, and
`b₀(K_X + Δ)` Cartier for an integer `b₀ ≥ 1`, let `μ : X' ⟶ X` be a proper birational morphism
from a normal variety with `K_{X'} = div_{X'}(μ^*Ω)`, and let `G` be a divisor on `X'` having
every `μ`-exceptional prime divisor and every prime divisor contained in `μ⁻¹(Supp Δ)` as a
component. Then there are effective `ℚ`-divisors `Δ'`, `E` on `X'` with
`K_{X'} + Δ' = μ^*(K_X + Δ) + E`, `μ_*E = 0`, `Supp Δ' ⊆ Supp G`, every coefficient of `Δ'`
`< 1`, and `b₀Δ'` integral. -/
@[mmp "lem_iit_crepant_model"]
public theorem IsKawamataLogTerminal.exists_isPullback_add_exceptional {k : Type u} [Field k]
    {X X' : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (Δ : QDivisor X)
    (hklt : IsKawamataLogTerminal sX n (divisorOfForm Ω) (QDivisor.toRDivisor Δ))
    (b₀ : ℕ) (hb₀ : 1 ≤ b₀)
    (hb₀c : ((b₀ : ℤ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).IsCartierDivisor)
    (μ : X' ⟶ X) [IsProper μ] [IsDominant μ] [LocallyOfFiniteType (μ ≫ sX)]
    (hμ : IsBirationalMorphism μ) (hX' : IsNormalVariety k (μ ≫ sX)) (G : Divisor X')
    (hG : ∀ Q : Mori.PrimeDivisor X',
      (RationalMap.transformPrimeDivisor μ.toRationalMap Q = none ∨
        (Q.support : Set X') ⊆ μ ⁻¹' (Δ.supp : Set X)) → Q ∈ G.support) :
    ∃ (Δ' E : QDivisor X'), 0 ≤ Δ' ∧ 0 ≤ E ∧
      (∃ (hB : ∀ Z : irreducibleComponents X',
          μ (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor (divisorOfForm Ω) + Δ).supp)
        (P : QDivisor X'), (Divisor.toQDivisor (divisorOfForm Ω) + Δ).IsPullback μ hB P ∧
        Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ' = P + E) ∧
      RationalMap.transformDivisor (X := X') μ.toRationalMap E = 0 ∧
      (∀ Q, Δ'.coeff Q ≠ 0 → Q ∈ G.support) ∧
      (∀ Q, Δ'.coeff Q < 1) ∧
      ∀ Q, ∃ m : ℤ, (b₀ : ℚ) * Δ'.coeff Q = m := by
  classical
  obtain ⟨hlog, hK, hcc, hdisc⟩ := hklt
  have hXv : IsNormalVariety k sX := hlog.isNormalVariety
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hbij : Function.Bijective (functionFieldMap μ) := hμ.functionFieldMap_bijective
  have hb₀pos : 0 < b₀ := hb₀
  have hb₀q : (b₀ : ℚ) ≠ 0 := by exact_mod_cast hb₀pos.ne'
  have hb₀r : (b₀ : ℝ) ≠ 0 := by exact_mod_cast hb₀pos.ne'
  set K : Divisor X := divisorOfForm Ω with hKdef
  set B : QDivisor X := Divisor.toQDivisor K + Δ with hBdef
  obtain ⟨C, hCB, hCc⟩ := hb₀c
  have hBq : B.IsQCartier := ⟨b₀, by exact_mod_cast hb₀pos.ne', C, hCB, hCc⟩
  have hgen : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ B.supp := by
    intro Z
    rw [← QDivisor.supp_eq_of_toQDivisor_eq (m := (b₀ : ℤ)) (by exact_mod_cast hb₀pos.ne') hCB]
    exact map_componentGenericPoint_notMem_supp_of_isDominant μ C Z
  obtain ⟨P, hP⟩ := (hBq.existsUnique_isPullback hgen).exists
  obtain ⟨D', hD'P, hCD'⟩ := hP b₀ hb₀pos C hCB hCc
  set Θ : QDivisor X' := P - Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω))
    with hΘdef
  have hΘcoeff : ∀ Q : Mori.PrimeDivisor X', Θ.coeff Q =
      P.coeff Q - (Q.ordForm (pullbackRationalPluriForms sX μ Ω) : ℚ) := by
    intro Q
    rw [hΘdef, DivisorWithCoeffs.coeff_sub, Divisor.coeff_toQDivisor, coeff_divisorOfForm]
  have hDP : ∀ Q : Mori.PrimeDivisor X', (b₀ : ℚ) * P.coeff Q = D'.coeff Q :=
    fun Q => natCast_mul_coeff_eq hD'P Q
  have hBcoeff : ∀ P' : Mori.PrimeDivisor X, (b₀ : ℚ) * ((P'.ordForm Ω : ℚ) + Δ.coeff P') =
      C.coeff P' := by
    intro P'
    have := natCast_mul_coeff_eq hCB P'
    rwa [hBdef, DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor, hKdef,
      coeff_divisorOfForm] at this
  have hint : ∀ Q : Mori.PrimeDivisor X', ∃ m : ℤ, (b₀ : ℚ) * Θ.coeff Q = m := fun Q =>
    ⟨D'.coeff Q - b₀ * Q.ordForm (pullbackRationalPluriForms sX μ Ω), by
      rw [hΘcoeff, mul_sub, hDP]; push_cast; ring⟩
  have hlt : ∀ Q : Mori.PrimeDivisor X', Θ.coeff Q < 1 := by
    intro Q
    let EQ : ProperDivisorOver k sX := ⟨⟨X', μ, hX', hμ, Q⟩, inferInstance⟩
    have hcenter := hasNonemptyCenter_valuation' EQ
    have hpres : Divisor.toRDivisor K + QDivisor.toRDivisor Δ =
        ∑ _j : Fin 1, (1 / (b₀ : ℝ)) • Divisor.toRDivisor C := by
      refine DivisorWithCoeffs.ext' fun Γ => ?_
      have h := hBcoeff Γ
      have h' : (b₀ : ℝ) * ((Γ.ordForm Ω : ℝ) + (Δ.coeff Γ : ℝ)) = (C.coeff Γ : ℝ) := by
        exact_mod_cast h
      simp only [Finset.univ_unique, Finset.sum_singleton, DivisorWithCoeffs.coeff_add,
        DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, hKdef, coeff_divisorOfForm]
      have e : (QDivisor.toRDivisor Δ).coeff Γ = (Δ.coeff Γ : ℝ) := rfl
      rw [e, smul_eq_mul, ← h']
      field_simp
    have hord : (EQ.toDivisorOver.ordPullback Ω : ℤ) =
        Q.ordForm (pullbackRationalPluriForms sX μ Ω) := rfl
    have hab : (D'.coeff Q : ℝ) = (b₀ : ℝ) * (P.coeff Q : ℝ) := by
      exact_mod_cast (hDP Q).symm
    have hdisc' := hdisc EQ.valuation hcenter
      (1 + (((Q.ordForm (pullbackRationalPluriForms sX μ Ω) : ℤ) : ℝ) - (P.coeff Q : ℝ)))
      ⟨_, ⟨hK, hcc, hcenter, EQ, Ω, 1, fun _ => 1 / (b₀ : ℝ), fun _ => C, rfl, rfl, hXv, hn, hΩ,
        fun _ => hCc, hpres, fun _ => D', fun _ => ⟨_, hCD'⟩, ?_⟩, rfl⟩
    · have h2 : ((Θ.coeff Q : ℚ) : ℝ) = (P.coeff Q : ℝ) -
          ((Q.ordForm (pullbackRationalPluriForms sX μ Ω) : ℤ) : ℝ) := by
        rw [hΘcoeff]; push_cast; ring
      have : ((Θ.coeff Q : ℚ) : ℝ) < 1 := by rw [h2]; linarith
      exact_mod_cast this
    · simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [hord, hab]
      field_simp
  have hcore : ∀ (Q : Mori.PrimeDivisor X') (P' : Mori.PrimeDivisor X),
      μ Q.genericPoint = P'.genericPoint → IsIso (μ.stalkMap Q.genericPoint) →
      Θ.coeff Q = Δ.coeff P' := by
    intro Q P' heq hiso
    haveI := hiso
    have h1 : D'.coeff Q = C.coeff P' := MMP.Positivity.coeff_eq_of_isPullback Q P' heq hCc hCD'
    have h3 : Q.ordForm (pullbackRationalPluriForms sX μ Ω) = P'.ordForm Ω :=
      MMP.Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_isIso
        μ hbij Q P' heq Ω
    have h2 : P.coeff Q = (P'.ordForm Ω : ℚ) + Δ.coeff P' := by
      apply mul_left_cancel₀ hb₀q
      rw [hDP, h1, hBcoeff]
    rw [hΘcoeff, h2, h3]
    ring
  have hsome : ∀ (Q : Mori.PrimeDivisor X') (P' : Mori.PrimeDivisor X),
      MMP.Mori.RationalMap.transformPrimeDivisor μ.toRationalMap Q = some P' →
      μ Q.genericPoint = P'.genericPoint ∧ IsIso (μ.stalkMap Q.genericPoint) := by
    intro Q P' htr
    obtain ⟨E₀, heq, hiso, hD⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hXv hX' hμ P'
    have h := hD (Finsupp.single Q (1 : ℤ) : DivisorWithCoeffs ℤ X')
    rw [MMP.Mori.RationalMap.transformDivisor_single_of_eq_some htr] at h
    have hE : E₀ = Q := by
      by_contra hne
      have h' : (Finsupp.single Q (1 : ℤ) : DivisorWithCoeffs ℤ X') E₀ = 0 :=
        Finsupp.single_eq_of_ne hne
      rw [← h] at h'
      simp at h'
    subst hE
    exact ⟨heq, hiso⟩
  have hΔ0 : ∀ P' : Mori.PrimeDivisor X, 0 ≤ Δ.coeff P' := by
    intro P'
    have h := (hlog.isBoundary P').1
    have e : (QDivisor.toRDivisor Δ).coeff P' = (Δ.coeff P' : ℝ) := rfl
    rw [e] at h
    exact_mod_cast h
  have hnotG : ∀ Q : Mori.PrimeDivisor X', Q ∉ G.support → Θ.coeff Q ≤ 0 := by
    intro Q hQ
    obtain ⟨hne1, hne2⟩ := not_or.mp (fun h => hQ (hG Q h))
    obtain ⟨P', htr⟩ := Option.ne_none_iff_exists'.mp hne1
    obtain ⟨heq, hiso⟩ := hsome Q P' htr
    rw [hcore Q P' heq hiso]
    by_contra hpos
    have hΔne : Δ.coeff P' ≠ 0 := fun h => hpos (by rw [h])
    apply hne2
    intro x hx
    have hx' : x ∈ closure {Q.genericPoint} := by
      rw [← Q.support_eq_closure]; exact hx
    have h1 : μ Q.genericPoint ⤳ μ x := (specializes_iff_mem_closure.mpr hx').map μ.continuous
    have h2 : μ x ∈ closure {P'.genericPoint} := by
      rw [← heq]; exact specializes_iff_mem_closure.mp h1
    rw [← P'.support_eq_closure] at h2
    exact DivisorWithCoeffs.mem_supp_iff.mpr ⟨P', hΔne, h2⟩
  have hmax : ∀ (D : QDivisor X') (Q : Mori.PrimeDivisor X'),
      (D ⊔ 0).coeff Q = max (D.coeff Q) 0 := by
    intro D Q
    simp [DivisorWithCoeffs.coeff, Finsupp.sup_apply]
  refine ⟨Θ ⊔ 0, (-Θ) ⊔ 0, le_sup_right, le_sup_right, ⟨hgen, P, hP, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine DivisorWithCoeffs.ext' fun Q => ?_
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, hmax, hmax,
      DivisorWithCoeffs.coeff_neg, Divisor.coeff_toQDivisor, coeff_divisorOfForm]
    have := hΘcoeff Q
    rcases le_total (Θ.coeff Q) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; linarith
    · rw [max_eq_left h, max_eq_right (by linarith)]; linarith
  · refine Finsupp.ext fun P₀ => ?_
    obtain ⟨E₀, heq, hiso, hD⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hXv hX' hμ P₀
    rw [hD]
    have h := hcore E₀ P₀ heq hiso
    have h0 := hΔ0 P₀
    change ((-Θ) ⊔ 0).coeff E₀ = DivisorWithCoeffs.coeff 0 P₀
    rw [hmax, DivisorWithCoeffs.coeff_neg, DivisorWithCoeffs.coeff_zero, h]
    exact max_eq_right (by linarith)
  · intro Q hQ
    by_contra hnot
    apply hQ
    rw [hmax]
    exact max_eq_right (hnotG Q hnot)
  · intro Q
    rw [hmax]
    exact max_lt (hlt Q) one_pos
  · intro Q
    obtain ⟨m, hm⟩ := hint Q
    refine ⟨max m 0, ?_⟩
    rw [hmax, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), hm]
    simp

end MMP.Flips
