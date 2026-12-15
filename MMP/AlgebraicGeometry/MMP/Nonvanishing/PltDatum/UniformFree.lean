module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Positivity.Big.BigAddEffective
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.RestrictionBig
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionNonneg
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentEffective
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentAdditive
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.MMP.BasepointFree.KltRationalSemiample
public import MMP.AlgebraicGeometry.Positivity.Ample.QSemiampleOver
public import MMP.AlgebraicGeometry.Singularities.GenericSurfacePlaces
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor

/-!
# Uniform freeness of the adjoint divisors on a rational parallelotope

Let `X` be a smooth projective complex variety of dimension `n + 1` with structure morphism
`sX : X ⟶ Spec ℂ` and canonical divisor `K`, let `S` be a prime divisor of `X`, `B` an `ℝ`-divisor
and `A₀` a `ℚ`-divisor on `X`, and fix a plt datum `D : BCHM.NonvanishingPltDatum sX n K S B A₀`;
write `A` and `H` for its ample divisors (`BCHM.NonvanishingPltDatum.A` and
`BCHM.NonvanishingPltDatum.H`) and `α` for its constant (`BCHM.NonvanishingPltDatum.α`). Let `t` be
a real number, `B'` an `ℝ`-divisor with `Supp B' ⊆ Supp B` and `‖B' - B‖ < α t`, and let
`ψ : X ⤏ Z` be a log terminal model of `K + S + A + B' + t H` such that `T = ψ_* S` is a normal
prime divisor. For a point `x ∈ ℝ^r` and prime divisors `P₁, …, P_r` of `X`, let
`Ψ(x) = Diff_T(ψ_*(A + ∑ₖ xₖ Pₖ))` be the different on `T`.

Let `Q = {v₀ + ∑ₑ λₑ wₑ : λ ∈ [0, 1]^d} ⊆ ℝ^r` be a parallelotope with `v₀, wₑ ∈ ℚ^r`, and fix a
canonical divisor `K_T` of `T`. Assume that every vertex `w = v₀ + ∑_{e ∈ s} wₑ` of `Q` is `≥ 0`,
that `(T, Ψ(w))` is klt and that `K_T + Ψ(w)` is nef. Then there is an integer `b ≥ 1` such that
for every rational point `B'' ∈ Q` and every integer `s ≥ 1` for which `s (K_T + Ψ(B''))` is a
Cartier divisor, `b s (K_T + Ψ(B''))` is free.

At a vertex `w`, `Ψ(w) = (ψ_* A)|_T + (Diff_T(0) + (ψ_* w)|_T)` is big plus effective, hence big,
and `K_T + Ψ(w)` is a `ℚ`-Cartier `ℚ`-divisor; by `Flips.IsKawamataLogTerminal.isQSemiampleOver`
some multiple `H_w = c_w (K_T + Ψ(w))` is a free Cartier divisor. Since `Ψ` is affine,
`K_T + Ψ(B'') = ∑_w (λ_w / c_w) H_w` for convex weights `λ_w`, so every Cartier multiple
`s (K_T + Ψ(B''))` lies in the cone spanned by the `H_w` and is supported in a fixed finite set of
prime divisors; `Fourfold.exists_pos_isRelativelyFreeDivisor_nsmul_of_mem_cone` then gives `b`.

## Main results

* `BCHM.NonvanishingPltDatum.exists_pos_isRelativelyFreeDivisor_nsmul_of_isCartier`: there is an
  integer `b ≥ 1` such that `b s (K_T + Ψ(B''))` is free for every rational point `B'' ∈ Q` and
  every integer `s ≥ 1` with `s (K_T + Ψ(B''))` Cartier.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}` with structure morphisms to `Spec ℂ`. The prime
divisor `T` of `Z` carries its reduced structure, the closed subscheme
(`AlgebraicGeometry.Scheme.IdealSheafData.subscheme`) cut out by its ideal sheaf, with structure
morphism `T ⟶ Z ⟶ Spec ℂ`, and `T = ψ_* S` is the equation
`Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1) = Finsupp.single T 1`. The
scheme-theoretic properties of `Z` and of `T` needed to speak of divisors, differents, klt pairs
and nefness are instance arguments; they all follow from `ψ` being a log terminal model and `T`
being a prime divisor.

The coordinates of `ℝ^r` are attached to prime divisors `P : Fin r → Mori.PrimeDivisor X`, a point
`x` being the divisor `∑ₖ xₖ Pₖ`; no condition on `P` is needed. The adjunction boundary `Ψ(x)` is
the form-independent different `Mori.RDivisor.IsFormIndependentDifferent` of `ψ_*(A + ∑ₖ xₖ Pₖ)`;
at the vertices its existence is part of the hypothesis, and in the conclusion every different `Θ`
of a rational point is treated. The vertices of `Q` are the points `v₀ + ∑_{e ∈ s} wₑ` for
`s ⊆ {1, …, d}`. The canonical divisor `K_T` is fixed in advance; that it is a canonical divisor is
part of the klt condition at the vertices. That `s (K_T + Ψ(B''))` is Cartier is the existence of
a Cartier divisor `M` equal to it as an `ℝ`-divisor, and freeness is
`Fourfold.IsRelativelyFreeDivisor` over `Spec ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips MMP.Fourfold

section Aux

private theorem toRDivisor_eq_mapCoeffs_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] (L : Divisor X) :
    Divisor.toRDivisor L = L.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero := by
  ext E
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_mapCoeffs]

private theorem isCartierCombination_of_isRestriction_aux {X S : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S]
    {j : S ⟶ X} {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S}
    (h : D.IsRestriction j P G) : IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, -, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs_aux]⟩

private theorem coeff_eq_zero_of_isRestriction_aux {X S : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S]
    {j : S ⟶ X} {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S}
    (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, h0, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor,
    h0 i]
  simp

/-- A divisor with coefficient zero along `P` does not contain the image of a generic point of
`S` in its support. -/
private theorem map_componentGenericPoint_notMem_supp_aux {X S : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] {R : Type*} [Zero R] (j : S ⟶ X)
    {P : Mori.PrimeDivisor X} (hP' : j (genericPoint S) = P.genericPoint)
    {G : DivisorWithCoeffs R X} (hG : G.coeff P = 0) (Z : irreducibleComponents S) :
    j (componentGenericPoint S Z) ∉ G.supp := by
  rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint, hP']
  intro h
  obtain ⟨E, hE, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  obtain rfl := MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hmem
  exact hE hG

/-- The pull-back of a `ℚ`-Cartier divisor with coefficient zero along `P` is its restriction. -/
private theorem isRestriction_toRDivisor_of_isPullback_aux {X S : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ X) (P : Mori.PrimeDivisor X)
    {C : QDivisor X} (hC : C.IsQCartier) (hCP : C.coeff P = 0)
    {hB : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ C.supp}
    {C' : QDivisor S} (h : C.IsPullback j hB C') :
    (QDivisor.toRDivisor C).IsRestriction j P (QDivisor.toRDivisor C') := by
  obtain ⟨m, hm, D, hD, hDc⟩ := hC.exists_pos
  obtain ⟨D', hD', hp⟩ := h m hm D hD hDc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hDP : D.coeff P = 0 := by
    have := congrArg (fun G : QDivisor X => G.coeff P) hD
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, hCP,
      mul_zero] at this
    exact_mod_cast this
  refine ⟨1, fun _ => 1 / (m : ℝ), fun _ => D, fun _ => D', fun _ => hDc, fun _ => hDP, ?_,
    fun _ => ⟨_, hp⟩, ?_⟩ <;> rw [Fin.sum_univ_one] <;> ext E
  · have := congrArg (fun G : QDivisor X => G.coeff E) hD
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D.coeff E : ℤ) : ℝ) = ((D.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp
  · have := congrArg (fun G : QDivisor S => G.coeff E) hD'
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D'.coeff E : ℤ) : ℝ) = ((D'.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp

/-- A closed immersion from an integral scheme with image the prime divisor `P` sends the
generic point to that of `P`. -/
private theorem map_genericPoint_eq_of_range_aux {Z S : Scheme.{0}}
    [IsIntegral Z] [IsIntegral S] (j : S ⟶ Z) [IsClosedImmersion j] {P : Mori.PrimeDivisor Z}
    (hP : Set.range j.base = (P.support : Set Z)) : j (genericPoint S) = P.genericPoint := by
  have h1 := (genericPoint_spec S).image j.base.hom.continuous
  rw [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq, hP] at h1
  have h2 : IsGenericPoint P.genericPoint (P.support : Set Z) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isGenericPoint_closure
  exact h1.eq h2

/-- **A restriction of a `ℚ`-divisor is a `ℚ`-divisor.** On a `ℚ`-factorial variety `Z`, every
restriction to a normal prime divisor of the `ℝ`-divisor of a `ℚ`-divisor has rational
coefficients. -/
private theorem exists_qDivisor_of_isRestriction {Z S : Scheme.{0}}
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    {sZ : Z ⟶ Spec (.of ℂ)} (hQ : Fourfold.IsQFactorial sZ) (j : S ⟶ Z) [IsClosedImmersion j]
    {P : Mori.PrimeDivisor Z} (hP : Set.range j.base = (P.support : Set Z))
    {Dq : QDivisor Z} {G : RDivisor S} (hG : (QDivisor.toRDivisor Dq).IsRestriction j P G) :
    ∃ Gq : QDivisor S, QDivisor.toRDivisor Gq = G := by
  classical
  have hDP' : (QDivisor.toRDivisor Dq).coeff P = 0 := coeff_eq_zero_of_isRestriction_aux hG
  have hDP : Dq.coeff P = 0 := by
    rw [QDivisor.coeff_toRDivisor] at hDP'
    exact_mod_cast hDP'
  have hP' : j (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range_aux j hP
  have hgen := map_componentGenericPoint_notMem_supp_aux j hP' hDP
  have hCq := Fourfold.isQCartier_of_isQFactorial sZ hQ Dq
  have hpb := QDivisor.isPullback_pullback (f := j) hCq hgen
  have h1 := isRestriction_toRDivisor_of_isPullback_aux j P hCq hDP hpb
  have := (RDivisor.existsUnique_isRestriction j P hP _ (hQ.isCartierCombination _) hDP').unique
    hG h1
  exact ⟨_, this.symm⟩

private theorem isRestriction_zero_aux {X S : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X} :
    (0 : RDivisor X).IsRestriction j P (0 : RDivisor S) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp,
    fun i => i.elim0, by simp⟩

/-- Restrictions are compatible with finite real linear combinations. -/
private theorem isRestriction_sum_smul_aux {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {ι : Type*} (s : Finset ι) (E : ι → RDivisor X) (G : ι → RDivisor S) (a : ι → ℝ)
    (h : ∀ i ∈ s, (E i).IsRestriction j P (G i)) :
    (∑ i ∈ s, a i • E i).IsRestriction j P (∑ i ∈ s, a i • G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestriction_zero_aux (j := j) (P := P)
  | insert u s hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu]
    have := RDivisor.IsRestriction.smul_add_smul (h u (Finset.mem_insert_self u s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (a u) 1
    simpa using this

private theorem sum_powerset_weight_aux {d : ℕ} (c : Fin d → ℝ) (U : Finset (Fin d)) :
    ∑ t ∈ U.powerset, (∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e) = 1 := by
  classical
  have := Finset.prod_add c (fun e => 1 - c e) U
  simpa using this.symm

private theorem sum_powerset_weight_mul_aux {d : ℕ} (c a : Fin d → ℝ) (U : Finset (Fin d)) :
    ∑ t ∈ U.powerset, ((∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e)) * ∑ e ∈ t, a e =
      ∑ e ∈ U, c e * a e := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert u U hu ih =>
    rw [Finset.sum_powerset_insert hu, Finset.sum_insert hu, ← ih]
    have h1 : ∀ t ∈ U.powerset, ((∏ e ∈ t, c e) * ∏ e ∈ insert u U \ t, (1 - c e)) *
        ∑ e ∈ t, a e = (1 - c u) * (((∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e)) *
        ∑ e ∈ t, a e) := by
      intro t ht
      have hut : u ∉ t := fun h => hu (Finset.mem_powerset.mp ht h)
      rw [Finset.insert_sdiff_of_notMem U hut, Finset.prod_insert (by simp [hu])]
      ring
    have h2 : ∀ t ∈ U.powerset, ((∏ e ∈ insert u t, c e) *
        ∏ e ∈ insert u U \ insert u t, (1 - c e)) * ∑ e ∈ insert u t, a e =
        c u * (((∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e)) * (a u + ∑ e ∈ t, a e)) := by
      intro t ht
      have hut : u ∉ t := fun h => hu (Finset.mem_powerset.mp ht h)
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hu, Finset.prod_insert hut,
        Finset.sum_insert hut]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := sum_powerset_weight_aux c U
    have h4 : ∑ t ∈ U.powerset, ((∏ e ∈ t, c e) * ∏ e ∈ U \ t, (1 - c e)) *
        (a u + ∑ e ∈ t, a e) = a u + ∑ t ∈ U.powerset, ((∏ e ∈ t, c e) *
        ∏ e ∈ U \ t, (1 - c e)) * ∑ e ∈ t, a e := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h3]; ring
    rw [h4]; ring

/-- **Convex weights on the vertices of a parallelotope.** A point `v₀ + ∑ cₑ wₑ` with
`c ∈ [0,1]^d` is the convex combination of the vertices `v₀ + ∑_{e ∈ u} wₑ`, `u ⊆ {1, …, d}`. -/
private theorem exists_vertex_weights_aux {d : ℕ} {c : Fin d → ℝ}
    (hc : c ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    ∃ l : Finset (Fin d) → ℝ, (∀ u, 0 ≤ l u) ∧ ∑ u, l u = 1 ∧
      ∀ a : Fin d → ℝ, ∑ u, l u * ∑ e ∈ u, a e = ∑ e, c e * a e := by
  classical
  have h0 : ∀ e, 0 ≤ c e := fun e => hc.1 e
  have h1 : ∀ e, 0 ≤ 1 - c e := fun e => sub_nonneg.2 (hc.2 e)
  refine ⟨fun u => (∏ e ∈ u, c e) * ∏ e ∈ Finset.univ \ u, (1 - c e), fun u => ?_, ?_,
    fun a => ?_⟩
  · exact mul_nonneg (Finset.prod_nonneg fun e _ => h0 e) (Finset.prod_nonneg fun e _ => h1 e)
  · calc _ = ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset,
          (∏ e ∈ u, c e) * ∏ e ∈ Finset.univ \ u, (1 - c e) := by rw [Finset.powerset_univ]
      _ = 1 := sum_powerset_weight_aux c Finset.univ
  · calc _ = ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset,
          ((∏ e ∈ u, c e) * ∏ e ∈ Finset.univ \ u, (1 - c e)) * ∑ e ∈ u, a e := by
          rw [Finset.powerset_univ]
      _ = _ := sum_powerset_weight_mul_aux c a Finset.univ

/-- The coefficient change `ℚ → ℝ` commutes with the birational transform. -/
private theorem transformDivisor_mapCoeffs_aux {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_q_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : QDivisor X') :
    Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor D) =
      QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux _ φ D

private theorem toRDivisor_single_q_aux {Z : Scheme.{0}} (Q : Mori.PrimeDivisor Z) (r : ℚ) :
    QDivisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := by
  rw [QDivisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
  exact Finsupp.mapRange_single

/-- From `ψ_* (single S 1) = single T 1` one reads off `ψ_* S = T`. -/
private theorem transformPrimeDivisor_eq_some_of_single_aux {X Z : Scheme.{0}}
    {ψ : X.RationalMap Z} {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1) :
    Mori.RationalMap.transformPrimeDivisor ψ S = some T := by
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ S with _ | T3
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_none h] at hT
    have := congrArg (fun F => F T) hT
    simp at this
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_some h] at hT
    have := Finsupp.single_left_injective (one_ne_zero (α := ℝ)) hT
    rw [this]

/-- The boundary `ψ_*(A + ∑ₖ yₖ Pₖ)` on the model. -/
private noncomputable def bdiv {X Z : Scheme.{0}} (ψ : Mori.RationalMap X Z) (A : RDivisor X)
    {r : ℕ} (P : Fin r → Mori.PrimeDivisor X) (y : Fin r → ℝ) : RDivisor Z :=
  Mori.RationalMap.transformDivisor ψ (A + ∑ k, Finsupp.single (P k) (y k))

private theorem bdiv_affine_aux {X Z : Scheme.{0}} (ψ : Mori.RationalMap X Z) (A : RDivisor X)
    {r : ℕ} (P : Fin r → Mori.PrimeDivisor X) {ι : Type*} (s : Finset ι) (l : ι → ℝ)
    (hl : ∑ u ∈ s, l u = 1) (y : ι → Fin r → ℝ) :
    bdiv ψ A P (fun k => ∑ u ∈ s, l u * y u k) = ∑ u ∈ s, l u • bdiv ψ A P (y u) := by
  classical
  have hX : A + ∑ k, Finsupp.single (P k) (∑ u ∈ s, l u * y u k) =
      ∑ u ∈ s, l u • (A + ∑ k, Finsupp.single (P k) (y u k)) := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hl, one_smul,
      Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.single_finset_sum]
  unfold bdiv
  rw [hX]
  have h1 : ∀ D : RDivisor X, Mori.RationalMap.transformDivisor ψ D =
      Mori.RationalMap.transformDivisorₗ ℝ ψ D := fun _ => rfl
  simp only [h1, map_sum, map_smul]

end Aux

/-- **Uniform freeness on a rational parallelotope.** Let `X` be a smooth projective complex
variety of dimension `n + 1` with canonical divisor `K`, and `D` a plt datum for a prime divisor
`S`, an `ℝ`-divisor `B` and a `ℚ`-divisor `A₀` on `X`, with ample divisors `A = D.A`, `H = D.H` and
constant `α = D.α`. Let `t ∈ ℝ`, `B'` an `ℝ`-divisor with `Supp B' ⊆ Supp B` and `‖B' - B‖ < α t`,
`ψ : X ⤏ Z` a log terminal model of `K + S + A + B' + t H`, `T = ψ_* S` normal, `P₁, …, P_r` prime
divisors of `X`, and `Ψ(x) = Diff_T(ψ_*(A + ∑ₖ xₖ Pₖ))`. Let `Q = {v₀ + ∑ₑ λₑ wₑ : λ ∈ [0,1]^d}`
with `v₀, wₑ` rational, and `K_T` a divisor on `T` such that at every vertex `w` of `Q`, `w ≥ 0`,
`(T, Ψ(w))` is klt and `K_T + Ψ(w)` is nef. Then there is an integer `b ≥ 1` such that, for every
rational point `B''` of `Q` and every integer `s ≥ 1` with `M = s (K_T + Ψ(B''))` Cartier, `b M` is
free. -/
@[mmp "lem_bnv_plt_uniform_free"]
public theorem exists_pos_isRelativelyFreeDivisor_nsmul_of_isCartier {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    {sZ : Z ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sZ] {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [IsNormal T.idealSheaf.subscheme] [CompactSpace T.idealSheaf.subscheme]
    {r d : ℕ} (P : Fin r → Mori.PrimeDivisor X) (v₀ : Fin r → ℚ) (w : Fin d → Fin r → ℚ)
    (K_T : Divisor T.idealSheaf.subscheme)
    (hvert : ∀ x : Fin r → ℚ, (∃ s : Finset (Fin d), x = v₀ + ∑ e ∈ s, w e) →
      0 ≤ x ∧ ∃ Θ : RDivisor T.idealSheaf.subscheme,
        RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
          (Mori.RationalMap.transformDivisor ψ
            (D.A.toRDivisor + ∑ k, Finsupp.single (P k) ((x k : ℚ) : ℝ))) Θ ∧
        IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sZ) n K_T Θ ∧
        IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ)
          (Divisor.toRDivisor K_T + Θ)) :
    ∃ b : ℕ, 0 < b ∧ ∀ q : Fin r → ℚ,
      (∃ c ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ k, (q k : ℝ) = v₀ k + ∑ e, c e * w e k) →
      ∀ Θ : RDivisor T.idealSheaf.subscheme,
        RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
          (Mori.RationalMap.transformDivisor ψ
            (D.A.toRDivisor + ∑ k, Finsupp.single (P k) ((q k : ℚ) : ℝ))) Θ →
        ∀ s : ℕ, 0 < s → ∀ M : Divisor T.idealSheaf.subscheme,
          Divisor.toRDivisor M = (s : ℝ) • (Divisor.toRDivisor K_T + Θ) → M.IsCartier →
          IsRelativelyFreeDivisor (T.idealSheaf.subschemeι ≫ sZ) (b • M) := by
  classical
  have hZq := hψ.isQuasiProjectiveVariety_target
  have hZv : Mori.IsVariety ℂ sZ := hZq.toIsVariety
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  have hZn : Mori.IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  have hψb : RationalMap.IsBirationalContractionOver sX sZ ψ :=
    hψ.isNegative.isBirationalContractionOver
  have hQ : IsQFactorial sZ := hψ.isQFactorial_target
  have hCC : ∀ E : RDivisor Z, IsCartierCombination E := fun E => hQ.isCartierCombination E
  have hP : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hTvar : Mori.IsVariety ℂ (T.idealSheaf.subschemeι ≫ sZ) :=
    (Mori.isVariety_iff _ _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hTn : Mori.IsNormalVariety ℂ (T.idealSheaf.subschemeι ≫ sZ) := ⟨hTvar, inferInstance⟩
  have hP' : T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme) = T.genericPoint :=
    map_genericPoint_eq_of_range_aux _ hP
  have hTS := transformPrimeDivisor_eq_some_of_single_aux hT
  haveI hXv : Mori.IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hnX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    D.isCanonicalDivisor.topologicalKrullDim_eq
  have hnZ : topologicalKrullDim Z = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    obtain ⟨W, p, q, hpq, -⟩ := hψ.isNegative.exists_commonResolution
    haveI := hXv.1
    haveI := hpq.isNormalVariety.1
    have hWq : Mori.IsVariety ℂ (q ≫ sZ) := by
      rw [hpq.comp_eq_comp]; exact hpq.isNormalVariety.1
    haveI := hWq
    have hdW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
      (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
        hpq.isBirationalMorphism_fst).symm.trans hnX
    haveI : Mori.IsVariety ℂ sZ := hZv
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sZ (q ≫ sZ)
      hpq.isBirationalMorphism_snd).trans hdW
  have hA'S : D.A'.coeff S = 0 := by
    by_contra h
    exact (D.ne_and_coeff_eq_zero_of_coeff_A' S h).1 rfl
  have hAS : D.A.coeff S = 0 := by
    rw [D.A_eq, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, hA'S]
    simp
  have hA'T : (Mori.RationalMap.transformDivisor ψ D.A.toRDivisor).coeff T = 0 := by
    rw [BCHM.RationalMap.IsBirationalContractionOver.coeff_transformDivisor hXv.1 hZn hψb hTS,
      QDivisor.coeff_toRDivisor, hAS]
    simp
  have hprojT : IsProjective (T.idealSheaf.subschemeι ≫ sZ) :=
    IsProjective.comp (Stacks.FiniteMorphismProjective.isProjective_of_isFinite _)
      hψb.isGrothendieckProjective_target
  have hXproj : Mori.IsProjectiveVariety ℂ (T.idealSheaf.subschemeι ≫ sZ) :=
    (isProjectiveVariety_iff_isProjective' ℂ _).2 ⟨hTvar, hprojT⟩
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed ℂ
  have hUproj : Mori.IsProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) := by
    rw [Mori.isProjectiveVariety_iff]
    refine ⟨{ }, ?_⟩
    exact isProjectiveMorphism_of_isProjective _ (Stacks.Ample.unitModule (Spec (.of ℂ)))
      (Stacks.Ample.isAmple_unitModule_of_isAffine (Spec (.of ℂ)))
      (Stacks.FiniteMorphismProjective.isProjective_of_isFinite_of_isAffine
        (𝟙 (Spec (.of ℂ))))
  choose hx0 Θv hΘdiff hΘklt hΘnef using
    fun u : Finset (Fin d) => hvert (v₀ + ∑ e ∈ u, w e) ⟨u, rfl⟩
  obtain ⟨σ, ρ, hσ, hρ, hres, -⟩ := (hΘdiff ∅).1
  obtain ⟨C_A, hCA, -⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP
    (Mori.RationalMap.transformDivisor ψ D.A.toRDivisor) (hCC _) hA'T
  have hCAbig : RDivisor.IsBigOver (T.idealSheaf.subschemeι ≫ sZ) C_A :=
    isBigOver_of_isRestriction_transformDivisor_A D hB' hB'B hψ hT hCA
  have hres_of : ∀ (x : Fin r → ℚ) (Θ : RDivisor T.idealSheaf.subscheme),
      RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
        (bdiv ψ D.A.toRDivisor P (fun k => ((x k : ℚ) : ℝ))) Θ →
      RDivisor.IsRestriction T.idealSheaf.subschemeι T
        (Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T 1 +
          bdiv ψ D.A.toRDivisor P (fun k => ((x k : ℚ) : ℝ)))
        (Θ + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ)) :=
    fun x Θ h => h.2 σ ρ hσ hρ hres (hCC _)
  have hrat : ∀ (x : Fin r → ℚ) (Θ : RDivisor T.idealSheaf.subscheme),
      RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
        (bdiv ψ D.A.toRDivisor P (fun k => ((x k : ℚ) : ℝ))) Θ →
      ∃ Δ : QDivisor T.idealSheaf.subscheme, QDivisor.toRDivisor Δ = Θ := by
    intro x Θ h
    have hr := hres_of x Θ h
    have hDq : Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T 1 +
        bdiv ψ D.A.toRDivisor P (fun k => ((x k : ℚ) : ℝ)) =
        QDivisor.toRDivisor (Divisor.toQDivisor (formDivisor sZ σ) + Finsupp.single T 1 +
          Mori.RationalMap.transformDivisor ψ (D.A + ∑ k, Finsupp.single (P k) (x k))) := by
      simp only [bdiv, map_add, map_sum, QDivisor.toRDivisor_toQDivisor, toRDivisor_single_q_aux,
        Rat.cast_one, ← transformDivisor_toRDivisor_q_aux]
    rw [hDq] at hr
    obtain ⟨Gq, hGq⟩ := exists_qDivisor_of_isRestriction hQ T.idealSheaf.subschemeι hP hr
    refine ⟨Gq - Divisor.toQDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ), ?_⟩
    rw [map_sub, hGq, QDivisor.toRDivisor_toQDivisor, add_sub_cancel_right]
  have hbig : ∀ (x : Fin r → ℚ), 0 ≤ x → ∀ (Θ : RDivisor T.idealSheaf.subscheme),
      RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
        (bdiv ψ D.A.toRDivisor P (fun k => ((x k : ℚ) : ℝ))) Θ →
      RDivisor.IsBigOver (T.idealSheaf.subschemeι ≫ sZ) Θ := by
    intro x hx Θ h
    have hr := hres_of x Θ h
    have hdecomp : bdiv ψ D.A.toRDivisor P (fun k => ((x k : ℚ) : ℝ)) =
        Mori.RationalMap.transformDivisor ψ D.A.toRDivisor +
          Mori.RationalMap.transformDivisor ψ
            (∑ k, Finsupp.single (P k) ((x k : ℚ) : ℝ)) := by
      unfold bdiv; rw [map_add]
    have hE0 : 0 ≤ Mori.RationalMap.transformDivisor ψ
        (∑ k, Finsupp.single (P k) ((x k : ℚ) : ℝ)) :=
      Mori.RationalMap.transformDivisor_nonneg ψ
        (Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.2 (Rat.cast_nonneg.2 (hx k)))
    have hcoeffD := coeff_eq_zero_of_isRestriction_aux hr
    have hEcoeff : (Mori.RationalMap.transformDivisor ψ
        (∑ k, Finsupp.single (P k) ((x k : ℚ) : ℝ))).coeff T = 0 := by
      have hneg1 := IsTopFormResidue.coeff_formDivisor_eq_neg_one hres hP'
      have hsingle : DivisorWithCoeffs.coeff (Finsupp.single T (1 : ℝ) : RDivisor Z) T = 1 := by
        rw [DivisorWithCoeffs.coeff_apply, Finsupp.single_eq_same]
      rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
        hneg1, hsingle, hdecomp, DivisorWithCoeffs.coeff_add, hA'T] at hcoeffD
      push_cast at hcoeffD
      linarith
    have hnegres : RDivisor.IsRestriction T.idealSheaf.subschemeι T
        ((-1 : ℝ) • Mori.RationalMap.transformDivisor ψ D.A.toRDivisor) ((-1 : ℝ) • C_A) := by
      have := RDivisor.IsRestriction.smul_add_smul hCA hCA (-1) 0
      simpa only [zero_smul, add_zero] using this
    have hΘ' := (RDivisor.IsFormIndependentDifferent.isFormIndependentDifferent_add_iff hP h
      hnegres (Θ + (-1 : ℝ) • C_A)).2 rfl
    have hB : bdiv ψ D.A.toRDivisor P (fun k => ((x k : ℚ) : ℝ)) +
        (-1 : ℝ) • Mori.RationalMap.transformDivisor ψ D.A.toRDivisor =
        Mori.RationalMap.transformDivisor ψ (∑ k, Finsupp.single (P k) ((x k : ℚ) : ℝ)) := by
      rw [hdecomp, neg_smul, one_smul]; abel
    rw [hB] at hΘ'
    have hnn := RDivisor.IsFormIndependentDifferent.nonneg hZn hP hnZ hE0 hEcoeff hΘ'
    have hΘeq : Θ = C_A + (Θ + (-1 : ℝ) • C_A) := by
      rw [neg_smul, one_smul]; abel
    rw [hΘeq]
    exact hCAbig.add_of_nonneg hnn
  have hsemi : ∀ u : Finset (Fin d), ∃ m : ℕ, 0 < m ∧ ∃ M : Divisor T.idealSheaf.subscheme,
      Divisor.toRDivisor M = (m : ℝ) • (Divisor.toRDivisor K_T + Θv u) ∧ M.IsCartier ∧
      IsRelativelyFreeDivisor (T.idealSheaf.subschemeι ≫ sZ) M := by
    intro u
    obtain ⟨Δ, hΔ⟩ := hrat _ (Θv u) (hΘdiff u)
    have hbigΔ : (QDivisor.toRDivisor Δ).IsBigOver (T.idealSheaf.subschemeι ≫ sZ) := by
      rw [hΔ]; exact hbig _ (hx0 u) _ (hΘdiff u)
    have hkltΔ : IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sZ) n K_T
        (QDivisor.toRDivisor Δ) := by
      rw [hΔ]; exact hΘklt u
    have hnefΔ : IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ)
        (Divisor.toRDivisor K_T + QDivisor.toRDivisor Δ) := by
      rw [hΔ]; exact hΘnef u
    obtain ⟨m, hm, M, hM, hMc, hMf⟩ := IsKawamataLogTerminal.isQSemiampleOver hXproj hUproj
      (π := T.idealSheaf.subschemeι ≫ sZ) (Category.comp_id _) hkltΔ hbigΔ hnefΔ
    refine ⟨m, hm, M, ?_, hMc, hMf⟩
    have := congrArg QDivisor.toRDivisor hM
    rw [QDivisor.toRDivisor_toQDivisor, map_zsmul, map_add, QDivisor.toRDivisor_toQDivisor,
      hΔ] at this
    rw [this, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  choose m hm Mv hMv hMc hMf using hsemi
  have hf : (T.idealSheaf.subschemeι ≫ sZ) ≫ 𝟙 (Spec (.of ℂ)) = T.idealSheaf.subschemeι ≫ sZ :=
    Category.comp_id _
  have hsuppP : ∀ u, (Mv u).support ⊆ Finset.univ.biUnion fun u => (Mv u).support := fun u =>
    Finset.subset_biUnion_of_mem (fun u => (Mv u).support) (Finset.mem_univ u)
  obtain ⟨b, hb, hbfree⟩ := exists_pos_isRelativelyFreeDivisor_nsmul_of_mem_cone hTn
    hUproj.toIsVariety (T.idealSheaf.subschemeι ≫ sZ) hf Mv hMc
    (fun u => ⟨1, one_pos, by simpa using hMf u⟩)
    (Finset.univ.biUnion fun u => (Mv u).support) hsuppP
  refine ⟨b, hb, ?_⟩
  rintro q ⟨c, hc, hq⟩ Θ hΘ s hs M hM hMcart
  obtain ⟨l, hl0, hl1, hl⟩ := exists_vertex_weights_aux hc
  set y : Finset (Fin d) → Fin r → ℝ := fun u k => (((v₀ + ∑ e ∈ u, w e) k : ℚ) : ℝ) with hy
  have hq' : (fun k => ((q k : ℚ) : ℝ)) = fun k => ∑ u ∈ Finset.univ, l u * y u k := by
    funext k
    have h1 : ∀ u : Finset (Fin d), y u k = (v₀ k : ℝ) + ∑ e ∈ u, (w e k : ℝ) := by
      intro u; simp [hy, Finset.sum_apply]
    simp only [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mem_univ,
      hl1, one_mul]
    rw [hq k, hl (fun e => (w e k : ℝ))]
  have hbq : bdiv ψ D.A.toRDivisor P (fun k => ((q k : ℚ) : ℝ)) =
      ∑ u ∈ Finset.univ, l u • bdiv ψ D.A.toRDivisor P (y u) := by
    rw [hq']; exact bdiv_affine_aux ψ D.A.toRDivisor P Finset.univ l hl1 y
  have hrq := hres_of q Θ hΘ
  have hΘsum : Θ = ∑ u, l u • Θv u := by
    have hsum := isRestriction_sum_smul_aux (j := T.idealSheaf.subschemeι) (P := T)
      Finset.univ
      (fun u => Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T 1 +
        bdiv ψ D.A.toRDivisor P (y u))
      (fun u => Θv u + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ)) l
      (fun u _ => hres_of _ (Θv u) (hΘdiff u))
    have hE : ∑ u ∈ Finset.univ, l u • (Divisor.toRDivisor (formDivisor sZ σ) +
        Finsupp.single T 1 + bdiv ψ D.A.toRDivisor P (y u)) =
        Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T 1 +
          bdiv ψ D.A.toRDivisor P (fun k => ((q k : ℚ) : ℝ)) := by
      rw [hbq]
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hl1, one_smul]
    rw [hE] at hsum
    have hcoeff := coeff_eq_zero_of_isRestriction_aux hrq
    have huniq := (RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP _ (hCC _)
      hcoeff).unique hrq hsum
    have hG : ∑ u ∈ Finset.univ, l u • (Θv u + Divisor.toRDivisor
        (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ)) =
        (∑ u, l u • Θv u) + Divisor.toRDivisor
        (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hl1, one_smul]
    rw [hG] at huniq
    exact add_right_cancel huniq
  have hKΘ : ∀ u, Divisor.toRDivisor K_T + Θv u = (1 / (m u : ℝ)) • Divisor.toRDivisor (Mv u) := by
    intro u
    have hm0 : (m u : ℝ) ≠ 0 := by exact_mod_cast (hm u).ne'
    rw [hMv u, smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul]
  have hM' : Divisor.toRDivisor M =
      ∑ u, (((s : ℝ) * l u / (m u : ℝ))) • Divisor.toRDivisor (Mv u) := by
    rw [hM, hΘsum]
    have h1 : Divisor.toRDivisor K_T + ∑ u, l u • Θv u =
        ∑ u, l u • (Divisor.toRDivisor K_T + Θv u) := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hl1, one_smul]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hKΘ u, smul_smul, smul_smul]
    congr 1
    ring
  have hsupp : M.support ⊆ Finset.univ.biUnion fun u => (Mv u).support := by
    intro E hE
    by_contra hEP
    have h0 : ∀ u, (Mv u) E = 0 := fun u =>
      Finsupp.notMem_support_iff.mp fun h => hEP (hsuppP u h)
    have := congrArg (fun R : RDivisor T.idealSheaf.subscheme => R E) hM'
    simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul] at this
    have hME : (Divisor.toRDivisor M) E = (M E : ℝ) := rfl
    have hMvE : ∀ u, (Divisor.toRDivisor (Mv u)) E = 0 := fun u => by
      have : (Divisor.toRDivisor (Mv u)) E = ((Mv u E : ℤ) : ℝ) := rfl
      rw [this, h0 u]; simp
    simp only [hMvE, mul_zero, Finset.sum_const_zero] at this
    exact (Finsupp.mem_support_iff.mp hE) (by exact_mod_cast hME.symm.trans this)
  have hfree := hbfree M hMcart hsupp
    ⟨fun u => (s : ℝ) * l u / (m u : ℝ), fun u => by
      have := hl0 u; have := (hm u); positivity, hM'⟩
  rw [natCast_zsmul] at hfree
  exact hfree

end MMP.BCHM.NonvanishingPltDatum
