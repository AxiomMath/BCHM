module
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleDivisor
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakModelLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleLc
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LcBoundaryLowering
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective

/-!
# Weak log canonical models transfer to a general ample divisor

Let `U` be a projective variety, `π : X ⟶ U` a projective morphism from a normal variety `X`,
`(f, Σ, G)` a triple on `X` and `A_*` a general ample `ℚ`-divisor over `U` with respect to it. Let
`A ≥ 0` be a `ℚ`-Cartier `ℚ`-divisor with `A ∼_{ℚ,U} A_*`, and `Θ ≥ 0` an `ℝ`-divisor all of whose
components are components of `G`, such that `(X, Θ + A)` is log canonical. Then `(X, Θ + A_*)` is
log canonical, and every weak log canonical model of `K_X + Θ + A` over `U` is a weak log canonical
model of `K_X + Θ + A_*` over `U`.

## Main results

* `BCHM.IsGeneralAmpleDivisor.isLogCanonical_and_isWeakLogCanonicalModel`: `(X, Θ + A_*)` is
  log canonical, and weak log canonical models of `K_X + Θ + A` over `U` are weak log canonical
  models of `K_X + Θ + A_*` over `U`.

## Implementation notes

The general ample divisor may be taken with respect to a whole family of triples `T j`, the
condition on the components of `Θ` being asked of one of them; a single triple is the constant
family indexed by `Unit`. A component of `Θ` is a prime divisor `P` along which `Θ` has nonzero
coefficient, and it is a component of `G` when `G` has nonzero coefficient along `P`.

Projectivity of `π` is `AlgebraicGeometry.IsProjective`, and `π` is a morphism of `k`-schemes,
`π ≫ s_U = s_X`. The normality of `U` is not used, and is not assumed. The base field is an
arbitrary perfect field, as for `BCHM.IsGeneralAmpleFamily.isLogCanonical_add_sum_smul`;
[BCHM] works over `ℂ`. The canonical divisor `K` of `X`, of dimension `n`, is an explicit argument,
as in `Flips.IsLogCanonical`, which contains that the pair is a log pair.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsGeneralAmpleDivisor

open MMP.Mori MMP.Flips

section Aux

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- A sum of `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem cc_add {D₁ D₂ : RDivisor X} (h₁ : IsCartierCombination D₁)
    (h₂ : IsCartierCombination D₂) : IsCartierCombination (D₁ + D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- A real multiple of an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
private theorem cc_smul {D : RDivisor X} (h : IsCartierCombination D) (c : ℝ) :
    IsCartierCombination (c • D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  refine ⟨m, c • r, L, hL, ?_⟩
  simp only [Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul]

/-- If `L = m D` with `m ≠ 0`, then `D = m⁻¹ L` as `ℝ`-divisors. -/
private theorem toRDivisor_eq_inv_smul' {D : QDivisor X} {m : ℤ} (hm : m ≠ 0) {L : Divisor X}
    (hL : Divisor.toQDivisor L = m • D) :
    QDivisor.toRDivisor D = ((m : ℝ)⁻¹) • Divisor.toRDivisor L := by
  ext E
  have h := congrArg (fun D : QDivisor X => D.coeff E) hL
  simp only [Divisor.coeff_toQDivisor] at h
  simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
    smul_eq_mul]
  rw [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul] at h
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp
  rw [mul_comm]
  exact_mod_cast h.symm

/-- A `ℚ`-Cartier `ℚ`-divisor is `ℝ`-Cartier. -/
private theorem cc_toRDivisor {D : QDivisor X} (h : D.IsQCartier) :
    IsCartierCombination (QDivisor.toRDivisor D) := by
  obtain ⟨m, hm, L, hL, hLc⟩ := h
  exact ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => L, fun _ => hLc, by
    rw [Fin.sum_univ_one]; exact toRDivisor_eq_inv_smul' hm hL⟩

end Aux

/-- **Models transfer to a general ample divisor.** Let `U` be a projective variety,
`π : X ⟶ U` a projective morphism of `k`-schemes from a normal variety `X`, `A_*` a general ample
`ℚ`-divisor over `U` with respect to triples `T`, `A ≥ 0` a `ℚ`-Cartier `ℚ`-divisor with
`A ∼_{ℚ,U} A_*`, and `Θ ≥ 0` an `ℝ`-divisor whose components are components of `G_j` for a triple
`T j = (f_j, Σ_j, G_j)`, with `(X, Θ + A)` log canonical. Then `(X, Θ + A_*)` is log canonical, and
every weak log canonical model of `K_X + Θ + A` over `U` is a weak log canonical model of
`K_X + Θ + A_*` over `U`. -/
@[mmp "lem_bsl_general_transfer"]
public theorem isLogCanonical_and_isWeakLogCanonicalModel {k : Type u} [Field k] [PerfectField k]
    {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hU : Mori.IsProjectiveVariety k sU) {π : X ⟶ U} (hπ : IsProjective π) (hπU : π ≫ sU = sX)
    {J : Type*} {T : J → LogResolutionTriple sX} {Aₛ : QDivisor X}
    (hAₛ : IsGeneralAmpleDivisor sX π T Aₛ) {A : QDivisor X} (hA₀ : A.IsEffective)
    (hAq : A.IsQCartier)
    (hAA : RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor A) (QDivisor.toRDivisor Aₛ))
    {Θ : RDivisor X} (hΘ₀ : Θ.IsEffective) (j : J)
    (hΘG : ∀ P : Mori.PrimeDivisor X, Θ.coeff P ≠ 0 → (T j).G.coeff P ≠ 0) {n : ℕ}
    {K : Divisor X} (hlc : IsLogCanonical sX n K (Θ + QDivisor.toRDivisor A)) :
    IsLogCanonical sX n K (Θ + QDivisor.toRDivisor Aₛ) ∧
      ∀ {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsLocallyNoetherian Y] [IsNormal Y]
        (πY : Y ⟶ U) (φ : X.RationalMap Y),
        RationalMap.IsWeakLogCanonicalModel sX sY π πY n K (Θ + QDivisor.toRDivisor A) φ →
          RationalMap.IsWeakLogCanonicalModel sX sY π πY n K (Θ + QDivisor.toRDivisor Aₛ) φ := by
  classical
  have hXp : Mori.IsProjectiveVariety k sX := Mori.IsProjectiveVariety.of_isProjective hU hπ hπU
  haveI : AlgebraicGeometry.IsProjectiveVariety k sX := hXp
  have hXq : Mori.IsQuasiProjectiveVariety k sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sX
  have hAcc : IsCartierCombination (QDivisor.toRDivisor A) := cc_toRDivisor hAq
  have hA0 : (0 : RDivisor X) ≤ QDivisor.toRDivisor A := fun P => by
    rw [Finsupp.zero_apply]
    have h := hA₀ P
    have h2 : (0 : ℝ) ≤ ((A.coeff P : ℚ) : ℝ) := by exact_mod_cast h
    have h3 := QDivisor.coeff_toRDivisor A P
    rw [DivisorWithCoeffs.coeff_apply] at h3
    rw [h3]
    exact h2
  have hΘ0 : (0 : RDivisor X) ≤ Θ := fun P => by
    rw [Finsupp.zero_apply]; exact hΘ₀ P
  have hcc : IsCartierCombination (Divisor.toRDivisor K + Θ) := by
    have h1 := cc_add hlc.2.2.1 (cc_smul hAcc (-1))
    have e : Divisor.toRDivisor K + (Θ + QDivisor.toRDivisor A) +
        (-1 : ℝ) • QDivisor.toRDivisor A = Divisor.toRDivisor K + Θ := by
      rw [neg_one_smul]; abel
    rwa [e] at h1
  have hlcΘ : IsLogCanonical sX n K Θ :=
    IsLogCanonical.of_le hlc hΘ0 (le_add_of_nonneg_right hA0) hcc
  have hlc' : IsLogCanonical sX n K (Θ + QDivisor.toRDivisor Aₛ) := by
    have := IsGeneralAmpleFamily.isLogCanonical_add_sum_smul hAₛ hlcΘ j hΘG
      (s := fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)
    simpa using this
  refine ⟨hlc', fun {Y} sY _ _ πY φ hφ => ?_⟩
  have hrel : RDivisor.RLinearlyEquivalentOver π
      (Divisor.toRDivisor K + (Θ + QDivisor.toRDivisor Aₛ))
      ((1 : ℝ) • (Divisor.toRDivisor K + (Θ + QDivisor.toRDivisor A))) := by
    obtain ⟨k₀, l, r, φ', s, L, hL, e⟩ := hAA
    refine ⟨k₀, l, fun i => -(r i : ℝ), φ', fun i => -(s i : ℝ), L, hL, ?_⟩
    have key : Divisor.toRDivisor K + (Θ + QDivisor.toRDivisor Aₛ) -
        (1 : ℝ) • (Divisor.toRDivisor K + (Θ + QDivisor.toRDivisor A)) =
        -(QDivisor.toRDivisor A - QDivisor.toRDivisor Aₛ) := by
      rw [one_smul]; abel
    rw [key, e]
    simp only [neg_smul, Finset.sum_neg_distrib, neg_add]
  exact (RationalMap.isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver hXq hlc hlc'
    one_pos hrel φ).1 hφ

end MMP.BCHM.IsGeneralAmpleDivisor

end
