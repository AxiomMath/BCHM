module

public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.DivisorOver
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison

/-!
# Pull-backs of prime divisors along a divisor over a variety

Let `Y` be a normal integral scheme, `ν = (Y', f, E)` a divisor over `Y` with centre
`T = f(E)`, and `P` a prime divisor of `Y` with a principal local equation `g` near the image
`x = f(η_E)` of the generic point of `E`. The coefficient of `E` in the pull-back `f^*P` is the
order along `E` of `g`, that is `-log ν(g)`. Since `g` lies in the local ring `𝒪_{Y,x}`, on which
`ν` is at most `1` and less than `1` exactly on the maximal ideal, this coefficient is
nonnegative, and it vanishes exactly when `g` is a unit at `x`, that is when `x ∉ P`, that is
when `T ⊄ P`.

We also record that an `ℝ`-divisor is the combination of its prime components, which presents
it by Cartier divisors as soon as every prime divisor is Cartier.

## Main results

* `MMP.Mori.RDivisor.eq_sum_smul_toRDivisor`: `N = ∑ⱼ N(Pⱼ) Pⱼ` for an enumeration `Pⱼ` of
  the support of `N`.
* `MMP.Flips.ProperDivisorOver.coeff_isPullback_single_nonneg_and_eq_zero_iff`: the coefficient
  of `E` in `f^*P` is nonnegative, and zero exactly when `f(η_E) ∉ P`.
* `MMP.Flips.ProperDivisorOver.center_subset_support_iff`: `Center_Y(ν) ⊆ P` exactly when
  `f(η_E) ∈ P`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Mori.RDivisor

/-- An `ℝ`-divisor is the sum of its coefficients times its prime components, enumerated by `e`. -/
lemma eq_sum_smul_toRDivisor {X : Scheme.{u}} (N : RDivisor X) {m : ℕ}
    (e : N.support ≃ Fin m) :
    N = ∑ j, N.coeff (e.symm j) •
      Divisor.toRDivisor (Finsupp.single (e.symm j : MMP.Mori.PrimeDivisor X) 1) := by
  ext Γ
  rw [MMP.Flips.coeff_sum_smul_toRDivisor,
    Equiv.sum_comp e.symm (fun P : N.support => N.coeff P *
      ((DivisorWithCoeffs.coeff (Finsupp.single (P : MMP.Mori.PrimeDivisor X) (1 : ℤ)) Γ : ℤ) :
        ℝ)),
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

end MMP.Mori.RDivisor

/-- A section `g` generating the ideal of a prime divisor `P` on an affine open `U ∋ x` is a
non-unit at `x` exactly when `x ∈ P`. -/
private lemma MMP.Mori.PrimeDivisor.mem_support_iff_not_isUnit_germ {X : Scheme.{u}}
    (P : MMP.Mori.PrimeDivisor X) (U : X.affineOpens) (g : Γ(X, U))
    (hg : P.idealSheaf.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ (U : X.Opens)) :
    x ∈ P.support ↔ ¬ IsUnit (X.presheaf.germ U x hx g) := by
  change x ∈ P.idealSheaf.support ↔ _
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, hg, Scheme.mem_zeroLocus_iff,
    ← Scheme.mem_basicOpen X g x hx]
  refine ⟨fun h => h g (Ideal.subset_span rfl), fun h f hf => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  rw [Scheme.basicOpen_mul]
  exact fun h' => h h'.2

/-- The valuation of a divisor `D` over `X` is less than `1` on an element of the local ring at
the image of the generic point of `D.E` exactly when that element is not a unit. -/
private lemma MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one_iff {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] (D : MMP.Mori.DivisorOver k sX)
    (a : X.presheaf.stalk (D.f D.E.genericPoint)) :
    D.valuation (algebraMap _ X.functionField a) < 1 ↔ ¬ IsUnit a := by
  refine ⟨fun h ⟨u, hu⟩ => ?_, fun ha =>
    valuation_algebraMap_lt_one D _ rfl a ((IsLocalRing.mem_maximalIdeal _).mpr ha)⟩
  have hmul : D.valuation (algebraMap _ X.functionField a) *
      D.valuation (algebraMap _ X.functionField
        (↑u⁻¹ : X.presheaf.stalk (D.f D.E.genericPoint))) = 1 := by
    rw [← map_mul, ← map_mul, ← hu, Units.mul_inv, map_one, map_one]
  exact (hmul ▸ mul_le_of_le_one_right' (valuation_algebraMap_le_one D _ rfl _)).not_gt h

namespace MMP.Flips.ProperDivisorOver

open MMP.Mori

variable {k : Type u} [Field k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}

/-- Let `g` be a generator of the ideal of a prime divisor `P` on an affine open `U` containing
the image `f(η_E)` of the generic point of the divisor `ν = (Y', f, E)` over `Y`, and `φ` the
rational function it defines, a local equation of `P` on `U`. The coefficient of `E` in the
pull-back `f^*P` is nonnegative, and it vanishes exactly when `f(η_E) ∉ P`. -/
lemma coeff_isPullback_single_nonneg_and_eq_zero_iff [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] (ν : ProperDivisorOver k sY) (P : Mori.PrimeDivisor Y) (U : Y.affineOpens)
    (g : Γ(Y, U)) (φ : (RationalFunctions Y)ˣ)
    (hφg : ∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ (U : Y.Opens)),
      (φ : RationalFunctions Y) Z = Y.presheaf.germ U _ hZ g)
    (hφ : Divisor.IsLocalEquation (Finsupp.single P 1) U φ)
    (hg : P.idealSheaf.ideal U = Ideal.span {g})
    (hxU : ν.f ν.E.genericPoint ∈ (U : Y.Opens))
    (M : Divisor ν.Y)
    (hM : haveI := ν.isLocallyNoetherian; haveI := ν.isNormal; haveI := ν.isIntegral
      haveI := ν.isDominant
      ∃ hC, Divisor.IsPullback (f := ν.f) (Finsupp.single P 1 : Divisor Y) hC M) :
    0 ≤ M.coeff ν.E ∧ (M.coeff ν.E = 0 ↔ ν.f ν.E.genericPoint ∉ P.support) := by
  have := ν.isLocallyNoetherian
  have := ν.isNormal
  have := ν.isIntegral
  have := ν.isDominant
  obtain ⟨_, hM⟩ := hM
  set x := ν.f ν.E.genericPoint
  obtain ⟨Z⟩ : Nonempty (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; exact ⟨⟨_, rfl⟩⟩
  have hcoef := MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hM hφ ν.E hxU Z
  have : Nonempty (U : Y.Opens) := ⟨⟨x, hxU⟩⟩
  set t := algebraMap (Y.presheaf.stalk x) Y.functionField (Y.presheaf.germ U x hxU g) with ht
  have hZU : componentGenericPoint Y Z ∈ (U : Y.Opens) := by
    rw [MMP.Threefold.Mori.CanonUniq.componentGenericPoint_eq]
    exact ((genericPoint_spec Y).specializes trivial).mem_open U.1.isOpen hxU
  have hev : MMP.Threefold.Mori.Helpers.evalFF Z (φ : RationalFunctions Y) = t := by
    rw [ht, Scheme.algebraMap_germ_eq_germToFunctionField]
    unfold MMP.Threefold.Mori.Helpers.evalFF
    simp only [RingHom.comp_apply, RationalFunctions.component, Pi.evalRingHom_apply]
    rw [hφg Z hZU]
    change (Y.presheaf.germ U _ hZU ≫ Y.presheaf.stalkSpecializes _).hom g = _
    rw [TopCat.Presheaf.germ_stalkSpecializes]
  have hh0 : functionFieldMap ν.f t ≠ 0 :=
    (map_ne_zero _).mpr (hev ▸ (φ.isUnit.map _).ne_zero)
  rw [hev] at hcoef
  have hval : ν.valuation t =
      WithZero.exp (-ν.Y.ord (functionFieldMap ν.f t) ν.E.genericPoint) := by
    rw [← Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord ν.E hh0]; rfl
  have hle : ν.valuation t ≤ 1 :=
    Positivity.DivisorOver.valuation_algebraMap_le_one ν.toDivisorOver x rfl _
  have hlt : ν.valuation t < 1 ↔ _ :=
    Positivity.DivisorOver.valuation_algebraMap_lt_one_iff ν.toDivisorOver
      (Y.presheaf.germ U x hxU g)
  rw [hval, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  rw [hcoef, Mori.PrimeDivisor.mem_support_iff_not_isUnit_germ P U g hg hxU, not_not,
    ← not_iff_not, ← hlt]
  omega

/-- The centre of a divisor `ν = (Y', f, E)` over `Y` lies in a prime divisor `P` exactly when
the image `f(η_E)` of the generic point of `E` does. -/
lemma center_subset_support_iff (ν : ProperDivisorOver k sY) (P : Mori.PrimeDivisor Y) :
    (ν.center : Set Y) ⊆ P.support ↔ ν.f ν.E.genericPoint ∈ P.support := by
  rw [coe_center]
  refine ⟨fun h => h ⟨_, ?_, rfl⟩, ?_⟩
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  · rintro hx _ ⟨y, hy, rfl⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hy
    exact ((specializes_iff_mem_closure.mpr hy).map ν.f.continuous).mem_closed
      P.idealSheaf.support.isClosed hx

end MMP.Flips.ProperDivisorOver
