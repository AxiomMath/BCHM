module
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform

/-!
# The support of the boundaries `R_t` of an unbounded datum

Let `D` be an unbounded datum `(m, x, H, π, F', ε, η, C)` for `(X, Δ, k)` (a term of
`BCHM.UnboundedDatum`), where `Δ = A + B` with `A ≥ 0` and `B ≥ 0`, and let `t ∈ [0, m]`. Then
every component of the divisor `R_t = Ψ_t + (π^*A')_exc + ηF' - π^*A'` (the field `D.R t`) is a
component of the reduced divisor `Σ_Y` (the field `D.S`). Here `A' = (ε/m)A`, `Θ_t` (the field
`D.Θ t`) is the crepant boundary with `K_Y + Θ_t = π^*(K_X + Δ_t)` for
`Δ_t = ((m - t)/m)A + B + (t/m)H`, `Ψ_t = Θ_t⁺`, and the components of `Σ_Y` are those of
`π⁻¹_* Supp(Δ + H)` and the `π`-exceptional primes.

Indeed, `Supp Ψ_t ⊆ Supp Θ_t`, and the crepant boundary `Θ_t` is supported on `π⁻¹_* Supp Δ_t` and
the `π`-exceptional primes; the support of `π^*A'` lies in `π⁻¹_* Supp A` and the exceptional
primes, since `π_* π^*A' = A'`; and `(π^*A')_exc` and `F'` have exceptional components. As
`A, B, H ≥ 0`, both `Supp Δ_t` and `Supp A` lie in `Supp(Δ + H)`, so all of these primes are
components of `Σ_Y`.

## Main results

* `BCHM.UnboundedDatum.support_R_subset_support_S`: `Supp R_t ⊆ Σ_Y`.

## Implementation notes

The support of a divisor is its set of components, the `Finsupp.support` of its coefficient
function. In [BCHM] the parameter is restricted to `t ∈ [0, m - ε]`; the statement holds on all of
`[0, m]`, where the crepant boundaries `Θ_t` are defined. The effectivity of `A` and `B`, part of
the setting of [BCHM], is needed: without it a component of `A` cancelled by `B` in `Δ` would still
be a component of `Δ_t` for `0 < t < m`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §6
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of 𝕜)}
  [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_birationalInverseTransform_of_map_eq' {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety k sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D).coeff E = D.coeff P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q' = some E →
        Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

/-- For an unbounded datum with `A ≥ 0` and `B ≥ 0` and `t ∈ [0, m]`, every component of `R_t`
has coefficient one in `Σ_Y`. -/
public theorem UnboundedDatum.coeff_S_eq_one_of_R_ne_zero {n : ℕ} {K : Divisor X}
    {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X} {π : Y ⟶ X}
    [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.m) (G : Mori.PrimeDivisor Y) (hRG : D.R t G ≠ 0) :
    D.S.coeff G = 1 := by
  classical
  have hX : IsNormalVariety 𝕜 sX := ⟨inferInstance, inferInstance⟩
  have hY : IsNormalVariety 𝕜 (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  have hΘ := D.isCrepantBoundaryWith_Θ t ht
  have hn : topologicalKrullDim X = n := hΘ.1
  rw [D.coeff_S_eq_one_iff G]
  by_cases hex : IsExceptionalPrimeDivisor sX π G
  · exact Or.inr hex
  · left
    have h1 : D.pullbackA'Exc G = 0 := by
      rw [D.pullbackA'Exc_eq, Finsupp.filter_apply_neg _ _ hex]
    have h2 : D.F' G = 0 := by
      by_contra h
      exact hex (D.isExceptionalPrimeDivisor_of_coeff_F' G h)
    obtain ⟨P, hPeq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn π hY
      D.isBirationalMorphism hex
    have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX π hY.1
      D.isBirationalMorphism hPeq
    have e1 := IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY
      D.isBirationalMorphism hΘ hinv
    have e2 := IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY
      D.isBirationalMorphism D.isRCartierPullback_pullbackA' hinv
    have e3 := coeff_birationalInverseTransform_of_map_eq' hX
      (Divisor.toRDivisor (MMP.Intersection.reducedDivisor
        (QDivisor.toRDivisor A + B + D.H))) hY D.isBirationalMorphism G P hPeq
    rw [e3]
    have hA0 : (0 : ℝ) ≤ (A P : ℝ) := by exact_mod_cast hA P
    have hB0 : 0 ≤ B P := hB P
    have hH0 : 0 ≤ D.H P := D.H_nonneg P
    have hcoef : ((((D.m : ℝ) - t) / D.m) • QDivisor.toRDivisor A + B + (t / D.m) • D.H) P =
        ((D.m : ℝ) - t) / D.m * (A P : ℝ) + B P + t / D.m * D.H P := rfl
    have hcoef' : (((D.ε : ℝ) / D.m) • QDivisor.toRDivisor A) P =
        (D.ε : ℝ) / D.m * (A P : ℝ) := rfl
    have e1' : (D.Θ t) G = ((D.m : ℝ) - t) / D.m * (A P : ℝ) + B P + t / D.m * D.H P :=
      e1.trans hcoef
    have e2' : D.pullbackA' G = (D.ε : ℝ) / D.m * (A P : ℝ) := e2.trans hcoef'
    have hRG' : D.R t G = (D.Θ t)⁺ G + D.pullbackA'Exc G +
        (D.η : ℝ) * (D.F' G : ℝ) - D.pullbackA' G := by
      rw [D.R_eq t]
      rfl
    by_cases hmem : P ∈ (QDivisor.toRDivisor A + B + D.H).support
    · have h1' := MMP.Intersection.coeff_reducedDivisorOf
        (QDivisor.toRDivisor A + B + D.H).support P
      change (((MMP.Intersection.reducedDivisorOf
          (QDivisor.toRDivisor A + B + D.H).support).coeff P : ℤ) : ℝ) ≠ 0
      rw [h1', if_pos hmem]
      norm_num
    · exfalso
      have hz : (QDivisor.toRDivisor A + B + D.H) P = 0 := Finsupp.notMem_support_iff.mp hmem
      have hz' : (A P : ℝ) + B P + D.H P = 0 := hz
      have hAz : (A P : ℝ) = 0 := by linarith
      have hBz : B P = 0 := by linarith
      have hHz : D.H P = 0 := by linarith
      have hΘ0 : (D.Θ t) G = 0 := by rw [e1', hAz, hBz, hHz]; ring
      have hpA0 : D.pullbackA' G = 0 := by rw [e2', hAz]; ring
      have hpos0 : (D.Θ t)⁺ G = 0 := by simp [posPart_def, hΘ0]
      exact hRG (by rw [hRG', hpos0, h1, h2, hpA0]; simp)

/-- For an unbounded datum with `A ≥ 0` and `B ≥ 0` and `t ∈ [0, m]`, every component of the
boundary `R_t = Ψ_t + (π^*A')_exc + ηF' - π^*A'` is a component of `Σ_Y`. -/
@[mmp "lem_bnv_unbounded_r_support"]
public theorem UnboundedDatum.support_R_subset_support_S {n : ℕ} {K : Divisor X}
    {A : QDivisor X} {B : RDivisor X} {k : ℕ} {L : Divisor X} {π : Y ⟶ X}
    [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.m) :
    (D.R t).support ⊆ D.S.support := by
  intro G hG
  have hS1 := D.coeff_S_eq_one_of_R_ne_zero hA hB ht G (Finsupp.mem_support_iff.mp hG)
  change G ∈ D.S.support
  rw [Finsupp.mem_support_iff]
  intro h0
  have h0' : D.S.coeff G = 0 := h0
  rw [hS1] at h0'
  exact one_ne_zero h0'

end MMP.BCHM

end
