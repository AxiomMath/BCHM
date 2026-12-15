module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAdjointQCartier
public import MMP.Analysis.Convex.Polyhedron.RationalAffineExtension
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear

/-!
# Crepant pull-back coefficients are rational affine

Let `Y` be a normal scheme, `𝒬` a finite set of prime divisors of `Y` and `W` a rational affine
subspace of `ℝ`-divisors on `Y` supported on `𝒬`, such that `K_Y + Γ` is `ℝ`-Cartier for every
`Γ ∈ W`. Let `q : Z ⟶ Y` be a dominant morphism from a normal integral scheme, `K_Z` a divisor on
`Z` and `G` a prime divisor of `Z`. The coefficient of `G` in `q^*(K_Y + Γ) - K_Z` is a rational
affine function of the coefficients `(Γ_P)_{P ∈ 𝒬}` of `Γ ∈ W`: there are rationals `a_P`
(`P ∈ 𝒬`) and `c` with `coeff_G (q^*(K_Y + Γ) - K_Z) = ∑_{P ∈ 𝒬} a_P Γ_P + c` for all `Γ ∈ W`.

The function `Γ ↦ coeff_G (q^*(K_Y + Γ)) - coeff_G K_Z` respects affine combinations, because
pull-backs of `ℝ`-Cartier divisors along a dominant morphism are unique and additive, and it takes
rational values at the `ℚ`-divisors `Γ` of `W`, because `K_Y + Γ` is `ℚ`-Cartier for such `Γ` and
its pull-back is a `ℚ`-divisor. A function on `W` respecting affine combinations and rational at
the `ℚ`-divisors of `W` extends to a rational affine function.

## Main results

* `Mori.RDivisor.IsRationalAffineSubspace.exists_rat_coeff_isRCartierPullback_sub_eq`: the
  coefficient of `G` in `q^*(K_Y + Γ) - K_Z` is a rational affine function of `Γ ∈ W`.

## Implementation notes

In [BCHM], `Y` and `Z` are normal varieties, `q` is projective and birational and `K_Y`, `K_Z`
are canonical divisors. The theorem `exists_rat_coeff_isRCartierPullback_sub_eq` only requires
that pull-backs of `ℝ`-Cartier divisors along `q` exist and are unique
(`Flips.existsUnique_isRCartierPullback`), for which `q` dominant, `Z` integral, normal and
quasi-compact, and `Y` normal suffice, and `K_Y`, `K_Z` are arbitrary divisors.

The pull-back `q^*(K_Y + Γ)` is any `ℝ`-divisor `G'` with
`Flips.IsRCartierPullback q (K_Y + Γ) G'`; the coefficient identity holds for every such
`G'`. The ambient space `ℝ^𝒬` is the space of `ℝ`-divisors supported on the finset `𝒬`, and a
rational affine function on it is `Γ ↦ ∑_{P ∈ 𝒬} a_P Γ_P + c` with `a_P, c ∈ ℚ`. Nonemptiness of
`W` is not assumed: a rational affine subspace `{D₀ + ∑ tᵢ Dᵢ}` always contains `D₀`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor.IsRationalAffineSubspace

open MMP.Flips MMP.Mori

section Aux

/-- The divisor with coefficient `x P` along each `P ∈ 𝒬` and `0` elsewhere. -/
private noncomputable def extByZero {Y : Scheme.{u}} {R : Type*} [AddCommMonoid R]
    (Q : Finset (PrimeDivisor Y)) (x : Q → R) : DivisorWithCoeffs R Y :=
  ∑ P : Q, Finsupp.single (P : PrimeDivisor Y) (x P)

private theorem toRDivisor_apply {Y : Scheme.{u}} (D : QDivisor Y) (P : PrimeDivisor Y) :
    (QDivisor.toRDivisor D : RDivisor Y) P = (D P : ℝ) := rfl

private theorem divisor_toRDivisor_apply {Y : Scheme.{u}} (D : Divisor Y) (P : PrimeDivisor Y) :
    (Divisor.toRDivisor D : RDivisor Y) P = (D P : ℝ) := rfl

open scoped Classical in
private theorem extByZero_apply {Y : Scheme.{u}} {R : Type*} [AddCommMonoid R]
    (Q : Finset (PrimeDivisor Y)) (x : Q → R) (P : PrimeDivisor Y) :
    extByZero Q x P = if h : P ∈ Q then x ⟨P, h⟩ else 0 := by
  classical
  unfold extByZero
  rw [Finsupp.finset_sum_apply]
  by_cases h : P ∈ Q
  · rw [dif_pos h, Finset.sum_eq_single ⟨P, h⟩]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro e
      exact hb (Subtype.ext e)
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finsupp.single_apply, if_neg]
    intro e
    exact h (e ▸ b.2)

private theorem extByZero_sum {Y : Scheme.{u}} (Q : Finset (PrimeDivisor Y)) {m : ℕ}
    (a : Fin m → ℝ) (x : Fin m → Q → ℝ) :
    (extByZero Q (∑ j, a j • x j) : RDivisor Y) = ∑ j, a j • extByZero Q (x j) := by
  ext P
  by_cases h : P ∈ Q
  · simp [DivisorWithCoeffs.coeff_apply, extByZero_apply, h, Finsupp.finset_sum_apply,
      Finset.sum_apply]
  · simp [DivisorWithCoeffs.coeff_apply, extByZero_apply, h, Finsupp.finset_sum_apply]

private theorem extByZero_restrict {Y : Scheme.{u}} (Q : Finset (PrimeDivisor Y)) (Γ : RDivisor Y)
    (h : Γ.support ⊆ Q) : (extByZero Q (fun P : Q => Γ P) : RDivisor Y) = Γ := by
  ext P
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply, extByZero_apply]
  by_cases hP : P ∈ Q
  · simp [hP]
  · rw [dif_neg hP]
    by_contra hne
    exact hP (h (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

private theorem toRDivisor_extByZero {Y : Scheme.{u}} (Q : Finset (PrimeDivisor Y)) (r : Q → ℚ) :
    QDivisor.toRDivisor (extByZero Q r) = extByZero Q (fun P => (r P : ℝ)) := by
  ext P
  rw [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply,
    extByZero_apply, extByZero_apply]
  by_cases h : P ∈ Q <;> simp [h]

private theorem isRCartierPullback_sum {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian Z] [IsNormal Z] {q : Z ⟶ Y} {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (D : ι → RDivisor Y) (G : ι → RDivisor Z) (h : ∀ j ∈ s, IsRCartierPullback q (D j) (G j)) :
    IsRCartierPullback q (∑ j ∈ s, a j • D j) (∑ j ∈ s, a j • G j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0,
      by simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have := IsRCartierPullback.smul_add_smul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (a j) 1
    simpa only [one_smul] using this

end Aux

/-- **Crepant pull-back coefficients are rational affine.** Let `W` be a rational affine subspace
of `ℝ`-divisors on a normal scheme `Y`, all supported on the finite set `𝒬` of prime divisors,
with `K_Y + Γ` `ℝ`-Cartier for every `Γ ∈ W`. For a dominant morphism `q : Z ⟶ Y` from a normal
integral scheme, a divisor `K_Z` and a prime divisor `G` of `Z`, there are `a : 𝒬 → ℚ` and
`c ∈ ℚ` such that the coefficient of `G` in `q^*(K_Y + Γ) - K_Z` is `∑_{P ∈ 𝒬} a_P Γ_P + c` for
every `Γ ∈ W`. -/
@[mmp "lem_bcv_poly_pullback_coefficient_affine"]
public theorem exists_rat_coeff_isRCartierPullback_sub_eq
    {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    {Q : Finset (PrimeDivisor Y)} {W : Set (RDivisor Y)} (hW : IsRationalAffineSubspace W)
    (hWQ : ∀ Γ ∈ W, Γ.support ⊆ Q) (K_Y : Divisor Y)
    (hK : ∀ Γ ∈ W, IsCartierCombination (Divisor.toRDivisor K_Y + Γ))
    (q : Z ⟶ Y) [IsDominant q] (K_Z : Divisor Z) (G : PrimeDivisor Z) :
    ∃ (a : PrimeDivisor Y → ℚ) (c : ℚ), ∀ Γ ∈ W, ∀ G' : RDivisor Z,
      IsRCartierPullback q (Divisor.toRDivisor K_Y + Γ) G' →
        (G' - Divisor.toRDivisor K_Z).coeff G = ∑ P ∈ Q, (a P : ℝ) * Γ.coeff P + c := by
  classical
  have hW'rat : MMP.BCHM.IsRationalAffineSubspace
      ((fun (Γ : RDivisor Y) (P : Q) => Γ P) '' W) := by
    obtain ⟨p, D₀, D, hWeq⟩ := hW
    refine ⟨p, fun P => D₀ P, fun i P => D i P, ?_⟩
    rw [hWeq, ← Set.range_comp]
    congr 1
    funext t P
    simp [toRDivisor_apply, Finsupp.finset_sum_apply, Finset.sum_apply]
  set W' : Set (Q → ℝ) := (fun (Γ : RDivisor Y) (P : Q) => Γ P) '' W
  have hmem : ∀ x ∈ W', (extByZero Q x : RDivisor Y) ∈ W := by
    rintro x ⟨Γ, hΓ, rfl⟩
    rw [extByZero_restrict Q Γ (hWQ Γ hΓ)]
    exact hΓ
  let Gx : (Q → ℝ) → RDivisor Z := fun x =>
    if h : ∃ G', IsRCartierPullback q (Divisor.toRDivisor K_Y + extByZero Q x) G' then
      h.choose else 0
  have hGx : ∀ x G', IsRCartierPullback q (Divisor.toRDivisor K_Y + extByZero Q x) G' →
      Gx x = G' := by
    intro x G' hG'
    have h : ∃ G', IsRCartierPullback q (Divisor.toRDivisor K_Y + extByZero Q x) G' := ⟨G', hG'⟩
    simp only [Gx, dif_pos h]
    exact IsRCartierPullback.eq q h.choose_spec hG'
  let ℓ : (Q → ℝ) → ℝ := fun x => (Gx x - Divisor.toRDivisor K_Z).coeff G
  have hex : ∀ x ∈ W', ∃ G', IsRCartierPullback q (Divisor.toRDivisor K_Y + extByZero Q x) G' :=
    fun x hx => (existsUnique_isRCartierPullback q (hK _ (hmem x hx))).exists
  have hℓ : ∀ (m : ℕ) (x : Fin m → Q → ℝ) (a : Fin m → ℝ), (∀ j, x j ∈ W') → ∑ j, a j = 1 →
      ℓ (∑ j, a j • x j) = ∑ j, a j * ℓ (x j) := by
    intro m x a hx ha
    choose G' hG' using fun j => hex (x j) (hx j)
    have hsum := isRCartierPullback_sum (q := q) Finset.univ a
      (fun j => Divisor.toRDivisor K_Y + extByZero Q (x j)) G' (fun j _ => hG' j)
    have hD : ∑ j, a j • (Divisor.toRDivisor K_Y + extByZero Q (x j)) =
        Divisor.toRDivisor K_Y + extByZero Q (∑ j, a j • x j) := by
      rw [extByZero_sum]
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ha, one_smul]
    rw [hD] at hsum
    have h1 := hGx _ _ hsum
    have h2 : ∀ j, Gx (x j) = G' j := fun j => hGx _ _ (hG' j)
    simp only [ℓ, h1, h2]
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ha, one_mul]
  have hℓℚ : ∀ r : Q → ℚ, (fun j => (r j : ℝ)) ∈ W' → ∃ s : ℚ, ℓ (fun j => (r j : ℝ)) = s := by
    intro r hr
    have hE : QDivisor.toRDivisor (extByZero Q r) = extByZero Q (fun j => (r j : ℝ)) :=
      toRDivisor_extByZero Q r
    have hΓ : IsCartierCombination
        (Divisor.toRDivisor K_Y + QDivisor.toRDivisor (extByZero Q r)) := by
      rw [hE]; exact hK _ (hmem _ hr)
    have hQ := QDivisor.isQCartier_toQDivisor_add_of_isCartierCombination K_Y _ hΓ
    obtain ⟨m, hm, L, hL, hLc⟩ := hQ.exists_pos
    have hp := isRCartierPullback_of_zsmul_eq q hm hLc hL.symm
      ⟨map_componentGenericPoint_notMem_supp_of_isDominant q L,
        Divisor.isPullback_pullback hLc _⟩
    rw [map_add, QDivisor.toRDivisor_toQDivisor, hE] at hp
    have h3 := hGx _ _ hp
    refine ⟨(1 / (m : ℚ)) * (L.pullback hLc
      (map_componentGenericPoint_notMem_supp_of_isDominant q L)).coeff G - K_Z.coeff G, ?_⟩
    simp only [ℓ, h3]
    simp [DivisorWithCoeffs.coeff_apply, divisor_toRDivisor_apply]
  obtain ⟨c, c₀, hc⟩ := MMP.BCHM.IsRationalAffineSubspace.exists_rat_eq_dotProduct_add
    hW'rat ℓ hℓ hℓℚ
  refine ⟨fun P => if h : P ∈ Q then c ⟨P, h⟩ else 0, c₀, fun Γ hΓ G' hG' => ?_⟩
  have hx : (fun P : Q => Γ P) ∈ W' := ⟨Γ, hΓ, rfl⟩
  have h1 := hc _ hx
  have h2 : ℓ (fun P : Q => Γ P) = (G' - Divisor.toRDivisor K_Z).coeff G := by
    simp only [ℓ]
    rw [hGx _ G' (by rwa [extByZero_restrict Q Γ (hWQ Γ hΓ)])]
  rw [← h2, h1, dotProduct]
  congr 1
  rw [← Finset.sum_coe_sort Q]
  refine Finset.sum_congr rfl fun P _ => ?_
  show (c P : ℝ) * Γ P = ((if h : (P : PrimeDivisor Y) ∈ Q then c ⟨P, h⟩ else 0 : ℚ) : ℝ) * Γ P
  rw [dif_pos P.2]

end MMP.Mori.RDivisor.IsRationalAffineSubspace
