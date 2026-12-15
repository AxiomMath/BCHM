module
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# An effective divisor has positive multiplicity along a centre inside its support

Let `X` be a smooth variety over a field `k`, `G ≥ 0` an `ℝ`-Cartier divisor on `X` and `ν` a
divisor of `k(X)` with nonempty centre on `X`, realized by a divisor `(Y, f, E)` over `X`. If the
centre `Center_X(ν) = f(E)` is contained in `Supp G`, then the multiplicity `mult_ν(G)` is
positive.

On a smooth variety every prime divisor is Cartier, so `G = ∑ e_P P` (over the components `P` of
`G`, with `e_P > 0`) is a presentation of `G` by Cartier divisors, and
`mult_ν(G) = ∑ e_P ν(g_P)` for local equations `g_P` of `P` at the generic point `c` of the centre.
The valuation ring of `ν` dominates `𝒪_{X,c}`, so each `ν(g_P) ≥ 0`, with `ν(g_P) > 0` when
`c ∈ P`; and `c` lies in some component of `G` because the centre lies in `Supp G`.

## Main results

* `IsMultiplicityAlong.pos_of_center_subset_supp`: every multiplicity of an effective `ℝ`-Cartier
  divisor `G` on a smooth variety along a divisor whose centre lies in `Supp G` is positive.

## Implementation notes

* The multiplicity `mult_ν(G)` is `IsMultiplicityAlong`, a relation between a chosen presentation
  `G = ∑ r_j L_j` by Cartier divisors, a chosen realization `E` of `ν`, and the value `μ`. The
  statement is that the value is positive for every presentation and realization; the existence of
  a presentation is the `ℝ`-Cartier hypothesis on `G`.
* [BCHM] works over `ℂ`; nothing in the argument uses the field, so `k` is arbitrary.
* Smoothness is `AlgebraicGeometry.IsSmoothVariety k sX`, which provides `IsIntegral X` and
  `LocallyOfFiniteType sX`. The instances `IsLocallyNoetherian X`, `IsNormal X` and
  `CompactSpace X` also follow from smoothness and are assumed because `IsMultiplicityAlong` is
  stated under them.
* The centre `Center_X(ν)` is `ProperDivisorOver.center` of the realization, `f(E)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

/-- A section `g` generating the ideal of a prime divisor `P` on an affine open `U ∋ x` is a
non-unit at `x` exactly when `x ∈ P`. -/
private lemma mem_support_iff_not_isUnit_germ {X : Scheme.{u}} (P : MMP.Mori.PrimeDivisor X)
    (U : X.affineOpens) (g : Γ(X, U)) (hg : P.idealSheaf.ideal U = Ideal.span {g}) {x : X}
    (hx : x ∈ (U : X.Opens)) :
    x ∈ P.support ↔ ¬ IsUnit (X.presheaf.germ U x hx g) := by
  change x ∈ P.idealSheaf.support ↔ _
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, hg, Scheme.mem_zeroLocus_iff,
    ← Scheme.mem_basicOpen X g x hx]
  refine ⟨fun h => h g (Ideal.subset_span rfl), fun h f hf => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  rw [Scheme.basicOpen_mul]
  exact fun h' => h h'.2

/-- The algebra map from the local ring at `x` to the function field sends the germ of `g` at
`x` to its germ at the generic point. -/
private lemma algebraMap_germ {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) (g : Γ(X, U)) {x : X}
    (hx : x ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx g) =
      X.presheaf.germ U (genericPoint X) (((genericPoint_spec X).specializes trivial).mem_open
        U.isOpen hx) g := by
  change (X.presheaf.germ U x hx ≫ X.presheaf.stalkSpecializes _).hom g = _
  rw [TopCat.Presheaf.germ_stalkSpecializes]

/-- An `ℝ`-divisor is the sum of its coefficients times its prime components, enumerated by `e`. -/
private lemma eq_sum_smul_toRDivisor {X : Scheme.{u}} (N : RDivisor X) {m : ℕ}
    (e : N.support ≃ Fin m) :
    N = ∑ j, N.coeff (e.symm j) •
      Divisor.toRDivisor (Finsupp.single (e.symm j : MMP.Mori.PrimeDivisor X) 1) := by
  ext Γ
  rw [MMP.Flips.coeff_sum_smul_toRDivisor,
    Equiv.sum_comp e.symm (fun P : N.support => N.coeff P *
      ((DivisorWithCoeffs.coeff (Finsupp.single (P : MMP.Mori.PrimeDivisor X) (1 : ℤ)) Γ : ℤ) : ℝ)),
    Finset.sum_coe_sort N.support (fun P => N.coeff P *
      ((DivisorWithCoeffs.coeff (Finsupp.single P (1 : ℤ)) Γ : ℤ) : ℝ))]
  by_cases hΓ : Γ ∈ N.support
  · rw [Finset.sum_eq_single Γ (fun P _ hP => by
      rw [DivisorWithCoeffs.coeff_single_of_ne hP]; simp) (absurd hΓ),
      DivisorWithCoeffs.coeff_single_self]
    simp
  · rw [Finset.sum_eq_zero (fun P hP => by
      rw [DivisorWithCoeffs.coeff_single_of_ne (by rintro rfl; exact hΓ hP)]; simp)]
    exact Finsupp.notMem_support_iff.mp hΓ

section

variable {k : Type u} [Field k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y]
  [IsLocallyNoetherian Y] [IsNormal Y]

/-- The pullback of a prime divisor `P` along `ν.f` has nonnegative coefficient along `ν.E`, and
that coefficient vanishes exactly when the centre of `ν` is not contained in `P`. -/
private lemma coeff_isPullback_nonneg_and_eq_zero_iff (ν : ProperDivisorOver k sY)
    (P : MMP.Mori.PrimeDivisor Y) (U : Y.affineOpens) (g : Γ(Y, U))
    (φ : (MMP.Mori.RationalFunctions Y)ˣ)
    (hφg : ∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ (U : Y.Opens)),
      (φ : MMP.Mori.RationalFunctions Y) Z = Y.presheaf.germ U _ hZ g)
    (hφ : Divisor.IsLocalEquation (Finsupp.single P 1) U φ)
    (hg : P.idealSheaf.ideal U = Ideal.span {g})
    (hxU : ν.f ν.E.genericPoint ∈ (U : Y.Opens))
    (M : Divisor ν.Y)
    (hM : haveI := ν.isLocallyNoetherian; haveI := ν.isNormal; haveI := ν.isIntegral
      haveI := ν.isDominant
      ∃ hC, MMP.Mori.Divisor.IsPullback (f := ν.f) (Finsupp.single P 1 : Divisor Y) hC M) :
    0 ≤ M.coeff ν.E ∧ (M.coeff ν.E = 0 ↔ ν.f ν.E.genericPoint ∉ P.support) := by
  have := ν.isLocallyNoetherian
  have := ν.isNormal
  have := ν.isIntegral
  have := ν.isDominant
  obtain ⟨_, hM⟩ := hM
  set x := ν.f ν.E.genericPoint
  obtain ⟨Z⟩ : Nonempty (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have hcoef := MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hM hφ ν.E hxU Z
  set t := algebraMap (Y.presheaf.stalk x) Y.functionField (Y.presheaf.germ U x hxU g) with ht
  have hZU : componentGenericPoint Y Z ∈ (U : Y.Opens) := by
    rw [MMP.Threefold.Mori.CanonUniq.componentGenericPoint_eq]
    exact ((genericPoint_spec Y).specializes trivial).mem_open U.1.isOpen hxU
  have hev : MMP.Threefold.Mori.Helpers.evalFF Z (φ : MMP.Mori.RationalFunctions Y) = t := by
    rw [ht, algebraMap_germ]
    unfold MMP.Threefold.Mori.Helpers.evalFF
    simp only [RingHom.comp_apply, MMP.Mori.RationalFunctions.component, Pi.evalRingHom_apply]
    rw [hφg Z hZU]
    change (Y.presheaf.germ U _ hZU ≫ Y.presheaf.stalkSpecializes _).hom g = _
    rw [TopCat.Presheaf.germ_stalkSpecializes]
  have ht0 : t ≠ 0 := by
    rw [← hev]
    exact (φ.isUnit.map _).ne_zero
  set h := functionFieldMap ν.f t with hh
  have hh0 : h ≠ 0 := (map_ne_zero _).mpr ht0
  rw [hev, ← hh] at hcoef
  have hval : ν.valuation t = WithZero.exp (-ν.Y.ord h ν.E.genericPoint) := by
    rw [← MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord ν.E hh0]
    rfl
  have hle := MMP.Positivity.DivisorOver.valuation_algebraMap_le_one ν.toDivisorOver x rfl
    (Y.presheaf.germ U x hxU g)
  rw [← ht] at hle
  change ν.valuation t ≤ 1 at hle
  rw [hval, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  rw [hcoef]
  refine ⟨by omega, ?_⟩
  rw [mem_support_iff_not_isUnit_germ P U g hg hxU, not_not]
  refine ⟨fun h0 => ?_, ?_⟩
  · by_contra hu
    have hlt := MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one ν.toDivisorOver x rfl
      (Y.presheaf.germ U x hxU g) ((IsLocalRing.mem_maximalIdeal _).mpr hu)
    rw [← ht] at hlt
    change ν.valuation t < 1 at hlt
    rw [hval, h0, neg_zero, WithZero.exp_zero] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨u, hu⟩
    have hle' := MMP.Positivity.DivisorOver.valuation_algebraMap_le_one ν.toDivisorOver x rfl
      (↑u⁻¹ : Y.presheaf.stalk x)
    change ν.valuation _ ≤ 1 at hle'
    have hmul : ν.valuation t * ν.valuation (algebraMap _ Y.functionField
        (↑u⁻¹ : Y.presheaf.stalk x)) = 1 := by
      rw [← map_mul, ht, ← hu, ← map_mul, Units.mul_inv, map_one, map_one]
    have h1 : 1 ≤ ν.valuation t := hmul ▸ mul_le_of_le_one_right' hle'
    rw [hval, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    omega

end

/-- **Positive multiplicity along a centre inside the support.** Let `X` be a smooth variety over
`k`, `G` an effective `ℝ`-divisor on `X` with a presentation `G = ∑ r_j L_j` by Cartier divisors,
and `F` a divisor of `k(X)` realized by a divisor `E` over `X` whose centre `Center_X(E)` lies in
`Supp G`. Then the multiplicity `μ = mult_F(G)` is positive. -/
@[mmp "lem_bcv_scaling_positive_multiplicity"]
public theorem IsMultiplicityAlong.pos_of_center_subset_supp {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {G : RDivisor X} {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X}
    {F : Valuation X.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX} {μ : ℝ}
    (h : IsMultiplicityAlong sX G r L F E μ) (hG : G.IsEffective)
    (hsupp : (E.center : Set X) ⊆ G.supp) : 0 < μ := by
  classical
  obtain ⟨hcart, hloc, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isIntegral
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  obtain ⟨hXv, hF, hE, -⟩ := id h
  choose U hxU g φ hφg hφ hg using fun P => hloc P (E.f E.E.genericPoint)
  choose M hM using fun P : MMP.Mori.PrimeDivisor X =>
    MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hcart (Finsupp.single P 1))
  have hn := fun P => coeff_isPullback_nonneg_and_eq_zero_iff E P (U P) (g P) (φ P) (hφg P)
    (hφ P) (hg P) (hxU P) (M P) ⟨_, hM P⟩
  have hx : E.f E.E.genericPoint ∈ (G.supp : Set X) := by
    refine hsupp ?_
    rw [ProperDivisorOver.coe_center]
    refine ⟨_, ?_, rfl⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨P₀, hP₀, hxP₀⟩ := DivisorWithCoeffs.mem_supp_iff.1 hx
  let e := G.support.equivFin
  have hpos : 0 < ∑ j, G.coeff (e.symm j) * (M (e.symm j)).coeff E.E := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hG _) (by exact_mod_cast (hn _).1))
      ⟨e ⟨P₀, Finsupp.mem_support_iff.2 hP₀⟩, Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    have h2 : 0 < (M P₀).coeff E.E :=
      lt_of_le_of_ne (hn P₀).1 fun h0 => (hn P₀).2.1 h0.symm hxP₀
    exact mul_pos (lt_of_le_of_ne (hG P₀) (Ne.symm hP₀)) (by exact_mod_cast h2)
  have hpres : IsMultiplicityAlong sX G (fun j => G.coeff (e.symm j))
      (fun j => Finsupp.single (e.symm j : MMP.Mori.PrimeDivisor X) 1) F E
      (∑ j, G.coeff (e.symm j) * (M (e.symm j)).coeff E.E) :=
    ⟨hXv, hF, hE, fun j => hcart _, eq_sum_smul_toRDivisor G e,
      fun j => M (e.symm j), fun j => ⟨_, hM _⟩, rfl⟩
  rw [(IsMultiplicityAlong.eq_and_eq_neg_log sX F).1 G r L _ _ E E μ _ h hpres]
  exact hpos

end MMP.Flips
