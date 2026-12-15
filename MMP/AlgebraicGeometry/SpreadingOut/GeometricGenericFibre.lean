module

public import Mathlib
public import MMP.AlgebraicGeometry.Resolution.CommonNormalModel
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre

/-!
# Restriction of divisors to the geometric generic fibre

Let `f : X ⟶ Y` be a dominant morphism from an irreducible Noetherian scheme. The restriction
`f^♮ D` of a divisor `D = ∑ d_P P` on `Y` has coefficient `d_P` at a prime divisor `Q` of `X` when
the closure `P` of `f(ξ_Q)` is a prime divisor, and `0` otherwise. This file records that `f^♮`
is additive, commutes with scalar multiplication and with change of coefficients, hence with
finite sums and with the passage from divisors to `ℝ`-divisors.

It also collects the facts about the geometric generic fibre `Y = X_η ×_{K'} Spec L` of a
morphism `π : X ⟶ U` used to restrict klt pairs to it: the projection `Y ⟶ X_η` is dominant, an
embedding `ι : K' → L` of the Stein field over which `L` is algebraic makes `L` algebraic over
`ι(K')` and over any intermediate field, a morphism of irreducible schemes sending generic point
to generic point is dominant, and projectivity passes along projective morphisms of projective
varieties.

## Main results

* `MMP.Mori.DivisorWithCoeffs.coeff_restrictAlong`: the coefficients of `f^♮ D`.
* `MMP.Mori.DivisorWithCoeffs.restrictAlong_add`, `restrictAlong_smul`, `restrictAlong_sum`,
  `restrictAlong_toRDivisor`: `f^♮` is linear and commutes with `Div(Y) → Div(Y)_ℝ`.
* `AlgebraicGeometry.Scheme.Hom.isDominant_geometricGenericFibre_fst`: the projection from the
  geometric generic fibre to the generic fibre is dominant.
* `AlgebraicGeometry.isDominant_of_map_genericPoint_eq`: a morphism of irreducible schemes
  sending the generic point to the generic point is dominant.
* `MMP.Mori.IsProjectiveVariety.hasAmpleInvertibleSheaf`,
  `MMP.Mori.IsProjectiveVariety.comp_of_isProjectiveMorphism`: a projective variety carries an
  ample invertible sheaf, and a variety projective over a projective variety is projective.
* `RingHom.isAlgebraic_range`, `RingHom.isAlgebraic_of_comp_eq`: algebraicity of a field
  extension `ι : K →+* L` passes to the image of `ι` and to intermediate fields.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori.DivisorWithCoeffs

variable {X Y : Scheme.{u}} [NoetherianSpace X] [IrreducibleSpace X] (f : X ⟶ Y) [IsDominant f]

open scoped Classical in
/-- The coefficient of `f^♮ D` at `Q` is the coefficient of `D` at the closure of `f(ξ_Q)` when
that point has codimension one, and `0` otherwise. -/
theorem coeff_restrictAlong {R : Type*} [Zero R] (D : DivisorWithCoeffs R Y)
    (Q : PrimeDivisor X) :
    (restrictAlong f D).coeff Q =
      if hQ : Order.coheight (f Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := by
  rw [restrictAlong, coeff, Finsupp.ofSupportFinite_coe]

/-- Restriction commutes with changing the coefficients along a map `g` with `g 0 = 0`. -/
theorem restrictAlong_mapCoeffs {R S : Type*} [Zero R] [Zero S] (g : R → S) (hg : g 0 = 0)
    (D : DivisorWithCoeffs R Y) :
    restrictAlong f (D.mapCoeffs g hg) = (restrictAlong f D).mapCoeffs g hg := by
  ext Q
  rw [coeff_mapCoeffs, coeff_restrictAlong, coeff_restrictAlong]
  split_ifs <;> simp [hg]

/-- The restriction of the zero divisor is zero. -/
@[simp]
theorem restrictAlong_zero {R : Type*} [Zero R] :
    restrictAlong f (0 : DivisorWithCoeffs R Y) = 0 := by
  ext Q
  rw [coeff_restrictAlong]
  split_ifs <;> rfl

/-- Restriction is additive. -/
@[simp]
theorem restrictAlong_add {R : Type*} [AddCommMonoid R] (D D' : DivisorWithCoeffs R Y) :
    restrictAlong f (D + D') = restrictAlong f D + restrictAlong f D' := by
  ext Q
  rw [coeff_add, coeff_restrictAlong, coeff_restrictAlong, coeff_restrictAlong]
  split_ifs <;> simp

/-- Restriction commutes with scalar multiplication. -/
@[simp]
theorem restrictAlong_smul {R S : Type*} [Semiring R] [AddCommMonoid S] [Module R S] (r : R)
    (D : DivisorWithCoeffs S Y) : restrictAlong f (r • D) = r • restrictAlong f D := by
  ext Q
  rw [coeff_smul, coeff_restrictAlong, coeff_restrictAlong]
  split_ifs <;> simp

/-- Restriction commutes with finite sums. -/
theorem restrictAlong_sum {R ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (D : ι → DivisorWithCoeffs R Y) :
    restrictAlong f (∑ i ∈ s, D i) = ∑ i ∈ s, restrictAlong f (D i) :=
  map_sum (⟨⟨restrictAlong f, restrictAlong_zero f⟩, restrictAlong_add f⟩ :
    DivisorWithCoeffs R Y →+ DivisorWithCoeffs R X) D s

/-- Restriction commutes with regarding a divisor as an `ℝ`-divisor. -/
@[simp]
theorem restrictAlong_toRDivisor (L : Divisor Y) :
    restrictAlong f (Divisor.toRDivisor L) = Divisor.toRDivisor (restrictAlong f L) :=
  restrictAlong_mapCoeffs f _ (map_zero _) L

/-- Restricting `K + Δ`, for a divisor `K` and an `ℝ`-divisor `Δ`, along two dominant morphisms
in turn gives the sum of the restrictions of `K` and of `Δ`. -/
theorem restrictAlong_restrictAlong_toRDivisor_add {W : Scheme.{u}} [NoetherianSpace W]
    [IrreducibleSpace W] (p : W ⟶ X) [IsDominant p] (K : Divisor Y) (Δ : RDivisor Y) :
    restrictAlong p (restrictAlong f (Divisor.toRDivisor K + Δ)) =
      Divisor.toRDivisor (restrictAlong p (restrictAlong f K)) +
        restrictAlong p (restrictAlong f Δ) := by
  simp

end MMP.Mori.DivisorWithCoeffs

namespace AlgebraicGeometry

/-- A morphism of irreducible schemes sending the generic point to the generic point is
dominant. -/
theorem isDominant_of_map_genericPoint_eq {A B : Scheme.{u}} [IrreducibleSpace A]
    [IrreducibleSpace B] (g : A ⟶ B) (h : g (genericPoint A) = genericPoint B) :
    IsDominant g :=
  ⟨Dense.mono (s₁ := {genericPoint B}) (by rintro _ rfl; exact ⟨_, h⟩)
    (dense_iff_closure_eq.2 (genericPoint_spec B).def)⟩

/-- The projection `Y ⟶ X_η` from the geometric generic fibre of `π` along a field embedding of
its Stein field to the generic fibre is dominant. -/
theorem Scheme.Hom.isDominant_geometricGenericFibre_fst {X U : Scheme.{u}} (π : X ⟶ U)
    [IrreducibleSpace U] (hK : IsField π.steinField) {L : Type u} [Field L]
    (ι : π.steinField →+* L) :
    IsDominant (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)) := by
  letI : Field π.steinField := hK.toField
  haveI : Surjective (Spec.map (CommRingCat.ofHom ι)) := inferInstance
  infer_instance

end AlgebraicGeometry

namespace MMP.Mori.IsProjectiveVariety

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

/-- A projective variety carries an ample invertible sheaf. -/
theorem hasAmpleInvertibleSheaf (hX : IsProjectiveVariety k sX) : HasAmpleInvertibleSheaf X := by
  haveI := hX
  exact (hasAmpleInvertibleSheaf_iff X).2
    (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sX
      ((isQuasiProjectiveVariety_iff k sX).1
        (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sX)).2)

/-- A variety with a projective morphism to a projective variety is a projective variety. -/
theorem comp_of_isProjectiveMorphism (hX : IsProjectiveVariety k sX) {X' : Scheme.{u}}
    {f : X' ⟶ X} (hX' : IsVariety k (f ≫ sX)) (hf : IsProjectiveMorphism f) :
    IsProjectiveVariety k (f ≫ sX) :=
  (isProjectiveVariety_iff k (f ≫ sX)).2 ⟨hX', hf.comp ((isProjectiveVariety_iff k sX).1 hX).2⟩

end MMP.Mori.IsProjectiveVariety

namespace RingHom

/-- If `L` is algebraic over `K` through a field embedding `ι : K →+* L`, then it is algebraic
over the image of `ι`. -/
theorem isAlgebraic_range {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (h : letI := ι.toAlgebra; Algebra.IsAlgebraic K L) : Algebra.IsAlgebraic ι.range L := by
  letI := ι.toAlgebra
  letI : Algebra K ι.range := ι.rangeRestrict.toAlgebra
  haveI : IsScalarTower K ι.range L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp0, hp⟩ := h.isAlgebraic x
  exact ⟨p.map (algebraMap K ι.range),
    (Polynomial.map_ne_zero_iff (algebraMap K ι.range).injective).2 hp0,
    by rwa [Polynomial.aeval_map_algebraMap]⟩

/-- If `L` is algebraic over `K` through `ι : K →+* L` and `ι` factors as `ι' ∘ a` through a
field `K''`, then `L` is algebraic over `K''` through `ι'`. -/
theorem isAlgebraic_of_comp_eq {K K'' L : Type*} [Field K] [Field K''] [Field L]
    (a : K →+* K'') (ι : K →+* L) (ι' : K'' →+* L) (h : ι'.comp a = ι)
    (hι : letI := ι.toAlgebra; Algebra.IsAlgebraic K L) :
    letI := ι'.toAlgebra; Algebra.IsAlgebraic K'' L := by
  letI := ι.toAlgebra
  letI := ι'.toAlgebra
  letI := a.toAlgebra
  haveI : IsScalarTower K K'' L := IsScalarTower.of_algebraMap_eq fun x => by
    simp [← h, RingHom.algebraMap_toAlgebra]
  exact Algebra.IsAlgebraic.tower_top (K := K) K''

end RingHom

end

@[deprecated AlgebraicGeometry.isDominant_of_map_genericPoint_eq (since := "2026-11-28")]
public alias Helpers_lem_bfd_geometric_generic_fibre_klt.isDominant_of_map_genericPoint_eq :=
  AlgebraicGeometry.isDominant_of_map_genericPoint_eq
