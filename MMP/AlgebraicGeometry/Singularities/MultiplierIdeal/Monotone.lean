module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.IndependentOfResolution
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Singularities.LogResolution.SmallerSupport

/-!
# Monotonicity of multiplier ideals

Let `X` be a non-singular variety over a field `k` of characteristic zero and `D ≤ D'` effective
`ℝ`-divisors on `X`. Then `𝒥(X, D') ⊆ 𝒥(X, D)`: on a log resolution `μ` of `D'`, which also
resolves `D`, `⌊μ^*D⌋ ≤ ⌊μ^*D'⌋`, so
`μ_*𝒪_{X'}(K_{X'/X} - ⌊μ^*D'⌋) ⊆ μ_*𝒪_{X'}(K_{X'/X} - ⌊μ^*D⌋)`.

## Main results

* `IsMultiplierIdeal.subset_of_isEffective_sub`: multiplier ideals are antitone in the divisor.

## Implementation notes

A multiplier ideal is recorded, as in `IsMultiplierIdeal`, by its sections over the opens of `X`
as subsets of `K(X)`; the inclusion `𝒥(X, D') ⊆ 𝒥(X, D)` is the inclusion of sections over every
open. `D ≤ D'` is effectivity of `D' - D`. Lazarsfeld works over `ℂ`; the statement is over any
field of characteristic zero, where multiplier ideals are well defined
(`existsUnique_isMultiplierIdeal`).

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry II*][lazarsfeld2004], §9.2.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace MMP.Intersection

open MMP.Mori (Divisor RDivisor DivisorWithCoeffs)

section Helpers

variable {X X' : Scheme.{u}}

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant_mono [IsIntegral X] [IsIntegral X']
    [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact notMem_cartierSupport_of_isArtinianRing A (genericPoint X) (hdense (Set.mem_univ _))

/-- Pull-back of Cartier divisors is additive. -/
private theorem isPullback_add_mono {f : X' ⟶ X} {D₁ D₂ : X.CartierDivisor}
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
private noncomputable def pullbackHomMono [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    (f : X' ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) :
    X.CartierDivisor →+ X'.CartierDivisor :=
  AddMonoidHom.mk' (fun A => (exists_isPullback (hf A)).choose) fun A B =>
    (exists_isPullback (hf (A + B))).choose_spec.unique
      (isPullback_add_mono (exists_isPullback (hf A)).choose_spec
        (exists_isPullback (hf B)).choose_spec (hf _))

private theorem isPullback_pullbackHomMono [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    (f : X' ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) (A : X.CartierDivisor) :
    IsPullback f A (pullbackHomMono f hf A) :=
  (exists_isPullback (hf A)).choose_spec

/-- The pull-back `f^* : Div_ℝ(X) → Div_ℝ(X')` of `ℝ`-divisors. -/
private noncomputable def rPullbackMono [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    (f : X' ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) :
    RCartierDivisor X →ₗ[ℤ] RCartierDivisor X' :=
  LinearMap.rTensor ℝ (pullbackHomMono f hf).toIntLinearMap

private theorem rPullbackMono_sum [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    (f : X' ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) {m : ℕ} (c : Fin m → ℝ)
    (A : Fin m → X.CartierDivisor) :
    rPullbackMono f hf (∑ i, A i ⊗ₜ c i) = ∑ i, pullbackHomMono f hf (A i) ⊗ₜ c i :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => LinearMap.rTensor_tmul _ _ _ _)

/-- A Weil divisor of a pull-back of `D` relative to any representation is a Weil divisor of
`rPullbackMono f hf D`. -/
private theorem isWeilRDivisorOf_rPullbackMono [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    {f : X' ⟶ X} (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) {D : RCartierDivisor X}
    {F : RDivisor X'} (h : IsWeilPullback f D F) : IsWeilRDivisorOf (rPullbackMono f hf D) F := by
  obtain ⟨m, c, A, D', ⟨hrep, -, A', hrep', hA'⟩, hD'⟩ := h
  have : D' = rPullbackMono f hf D := by
    unfold CartierDivisorWithCoeffs.IsRepresentation at hrep hrep'
    rw [hrep', hrep, rPullbackMono_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(hA' i).unique (isPullback_pullbackHomMono f hf (A i))]
  rwa [← this]

/-- Every `ℝ`-divisor on a Noetherian integral scheme has a Weil divisor. -/
private theorem exists_isWeilRDivisorOf_mono [IsIntegral X] [IsLocallyNoetherian X]
    [TopologicalSpace.NoetherianSpace X] (D : RCartierDivisor X) : ∃ w, IsWeilRDivisorOf D w := by
  obtain ⟨m, c, A, hA⟩ := CartierDivisorWithCoeffs.exists_isRepresentation D
  choose wA hwA using fun i => exists_isWeilDivisorOfCartier (A i)
  exact ⟨_, m, c, A, wA, hA, hwA, rfl⟩

/-- The order along a prime divisor of an effective `ℝ`-divisor is non-negative. -/
private theorem primeDivisorOrderR_nonneg_mono [IsLocallyNoetherian X]
    (P : MMP.Mori.PrimeDivisor X) {D : RCartierDivisor X}
    (hD : CartierDivisorWithCoeffs.IsEffective D) : 0 ≤ primeDivisorOrderR P D := by
  obtain ⟨m, c, A, hrep, hA⟩ := hD
  rw [hrep, primeDivisorOrderR_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (Int.cast_nonneg ((isOrderAlong_primeDivisorOrder (A i) P).nonneg_of_isEffective (hA i).2))
    (hA i).1

/-- The pull-back of an effective Cartier divisor has non-negative order along every prime
divisor. -/
private theorem primeDivisorOrder_pullbackHomMono_nonneg [IsLocallyNoetherian X]
    [IsLocallyNoetherian X'] (f : X' ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A)
    {B : X.CartierDivisor} (hB : IsEffective B) (P : MMP.Mori.PrimeDivisor X') :
    0 ≤ primeDivisorOrder P (pullbackHomMono f hf B) := by
  have hpb := isPullback_pullbackHomMono f hf B
  set y := P.genericPoint with hy
  obtain ⟨U, hvU, s, hs, hsD⟩ := hB (f y)
  set a : X.presheaf.stalk (f y) := X.presheaf.germ U (f y) hvU s with ha
  have hg : IsLocalEquationAt B (f y) (stalkToTotalQuotient _ a) :=
    ⟨U, hvU, hs.unit, hsD, germ_toTotalQuotient hvU s⟩
  have hab : IsFraction (stalkToTotalQuotient _ a) a 1 :=
    ⟨by rw [map_one]; exact isUnit_one, by rw [map_one, one_mul]⟩
  have h' : IsFraction (stalkToTotalQuotient y (f.stalkMap y a)) (f.stalkMap y a)
      (f.stalkMap y 1) :=
    ⟨by rw [map_one, map_one]; exact isUnit_one, by rw [map_one, map_one, one_mul]⟩
  have hloc := hpb.isLocalEquationAt hg hab h'
  obtain ⟨n, -, hn⟩ := (isOrderAlong_primeDivisorOrder (pullbackHomMono f hf B) P).eq_length
    (V := primeDivisorSubvariety P) hloc
  rw [hn]
  exact Int.natCast_nonneg n

/-- The sections of `μ_*𝒪_{X'}(G)` grow with `G`. -/
private theorem multiplierIdealSections_mono_of_coeff_le [IsIntegral X] [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] (μ : X' ⟶ X) [IsDominant μ] {G G' : Divisor X'}
    (h : ∀ P, G.coeff P ≤ G'.coeff P) (U : X.Opens) :
    multiplierIdealSections μ G U ⊆ multiplierIdealSections μ G' U := by
  rintro g ⟨h0, hg⟩
  exact ⟨h0, fun P hP => (hg P hP).trans (WithZero.exp_le_exp.mpr (h P))⟩

end Helpers

/-- **Monotonicity of multiplier ideals**: for effective `ℝ`-divisors `D ≤ D'` on a
non-singular variety `X` over a field of characteristic zero, `𝒥(X, D') ⊆ 𝒥(X, D)`. -/
@[mmp "lem_ami_multiplier_ideal_monotone"]
public theorem IsMultiplierIdeal.subset_of_isEffective_sub {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}
    (hX : MMP.Mori.IsVariety k sX) (hXs : MMP.Mori.IsSmoothScheme sX)
    {D D' : RCartierDivisor X} (hD : D.IsEffective) (hDD' : (D' - D).IsEffective)
    {J J' : X.Opens → Set X.functionField}
    (hJ : IsMultiplierIdeal sX D J) (hJ' : IsMultiplierIdeal sX D' J') (U : X.Opens) :
    J' U ⊆ J U := by
  classical
  haveI := hX
  haveI : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := {}
  obtain ⟨X₁, μ₁, hJ₁⟩ := hJ
  obtain ⟨X', μ, hlog, hint, hnoe, hnorm, hdom, K, wK, F', hK, hwK, hF', rfl⟩ := hJ'
  obtain ⟨wD, hwD⟩ := exists_isWeilRDivisorOf_mono D
  obtain ⟨wD', hwD'⟩ := exists_isWeilRDivisorOf_mono D'
  have hΦ : ∀ Q, primeDivisorOrderR Q D ≤ primeDivisorOrderR Q D' := fun Q => by
    have h0 := primeDivisorOrderR_nonneg_mono Q hDD'
    have : primeDivisorOrderR Q D' = primeDivisorOrderR Q D + primeDivisorOrderR Q (D' - D) := by
      rw [← map_add, add_sub_cancel]
    linarith
  have hsupp : wD.supp ≤ wD'.supp := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := DivisorWithCoeffs.mem_supp_iff.mp hx
    refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨Q, ?_, hxQ⟩
    have h1 := hΦ Q
    have h0 := primeDivisorOrderR_nonneg_mono Q hD
    rw [← hwD.coeff_eq_primeDivisorOrderR Q, ← hwD'.coeff_eq_primeDivisorOrderR Q] at *
    intro h
    apply hQ
    linarith
  have hlogD : IsLogResolution sX D μ := IsLogResolution.of_supp_le hlog hwD' hwD hsupp
  obtain ⟨-, -, -, -, FD, -, hFD, -, -⟩ := id hlogD
  have hJD : IsMultiplierIdealOn sX D μ
      (multiplierIdealSections μ (wK - WeilRDivisor.roundDown FD)) :=
    ⟨hlogD, hint, hnoe, hnorm, hdom, K, wK, FD, hK, hwK, hFD, rfl⟩
  have hJeq := IsMultiplierIdealOn.unique hX hXs hJ₁ hJD
  subst hJeq
  refine multiplierIdealSections_mono_of_coeff_le μ (fun P => ?_) U
  have hpc := pullbackCondition_of_isDominant_mono μ
  have hFD' := isWeilRDivisorOf_rPullbackMono hpc hFD
  have hF'' := isWeilRDivisorOf_rPullbackMono hpc hF'
  have key : FD.coeff P ≤ F'.coeff P := by
    rw [hFD'.coeff_eq_primeDivisorOrderR P, hF''.coeff_eq_primeDivisorOrderR P]
    have hE : 0 ≤ primeDivisorOrderR P (rPullbackMono μ hpc (D' - D)) := by
      obtain ⟨m, c, A, hrep, hA⟩ := hDD'
      rw [hrep, rPullbackMono_sum, primeDivisorOrderR_sum]
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (Int.cast_nonneg (primeDivisorOrder_pullbackHomMono_nonneg μ hpc (hA i).2 P)) (hA i).1
    have : primeDivisorOrderR P (rPullbackMono μ hpc D') =
        primeDivisorOrderR P (rPullbackMono μ hpc D) +
          primeDivisorOrderR P (rPullbackMono μ hpc (D' - D)) := by
      rw [← map_add, ← map_add, add_sub_cancel]
    linarith
  have hfl : ⌊FD.coeff P⌋ ≤ ⌊F'.coeff P⌋ := Int.floor_le_floor key
  have e : ∀ F : RDivisor X', (wK - WeilRDivisor.roundDown F).coeff P =
      wK.coeff P - ⌊F.coeff P⌋ := fun F => by
    rw [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply, ← DivisorWithCoeffs.coeff_apply,
      ← DivisorWithCoeffs.coeff_apply, WeilRDivisor.coeff_roundDown]
  rw [e, e]
  omega

end MMP.Intersection
