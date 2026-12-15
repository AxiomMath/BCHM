module
public import MMP.AlgebraicGeometry.Chow.PushforwardDivCycleNormAux

/-!
# Finiteness of integral closure for algebras of finite type over a field

Let `D` be a domain which is a finitely generated algebra over a field `k` of characteristic
zero, with fraction field `K`, and let `L` be a finite field extension of `K`. Then the integral
closure of `D` in `L` is a finite `D`-module.

## Main results

* `finite_integralClosure_of_finiteType`: the integral closure of `D` in `L` is a finite
  `D`-module.

## Implementation notes

In characteristic zero the extension `L / K` is separable, and finiteness follows from Noether
normalization: `D` is finite over a polynomial ring `A = k[x₁, …, xₙ]`, a noetherian integrally
closed domain, the integral closures of `D` and of `A` in `L` coincide, and `L` is a finite
separable extension of the fraction field of `A`. The statement remains true over an arbitrary
field; the hypothesis `CharZero k` is used only for separability of `L / K`.

## References

* [Stacks Project, Tag 0335](https://stacks.math.columbia.edu/tag/0335)
-/

namespace MMP

/-- **Finiteness of integral closure.** Let `D` be a domain of finite type over a field `k` of
characteristic zero, `K` its fraction field and `L` a finite extension of `K`. Then the integral
closure of `D` in `L` is a finite `D`-module. -/
@[mmp "lem_tzn1_qt_integral_closure_finite"]
public theorem finite_integralClosure_of_finiteType {k D K L : Type*} [Field k] [CharZero k]
    [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower D K L] [FiniteDimensional K L] :
    Module.Finite D (integralClosure D L) := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k D
  let A := MvPolynomial (Fin s) k
  letI : Algebra A D := g.toRingHom.toAlgebra
  haveI : Module.Finite A D := hfin
  haveI : Algebra.IsIntegral A D := Algebra.IsIntegral.of_finite A D
  haveI : Algebra.FiniteType A D := inferInstance
  have hinj : Function.Injective (algebraMap A D) := hg
  haveI : FaithfulSMul A D := (faithfulSMul_iff_algebraMap_injective A D).2 hinj
  letI : Algebra A K := ((algebraMap D K).comp (algebraMap A D)).toAlgebra
  haveI : IsScalarTower A D K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FaithfulSMul A K := FaithfulSMul.trans A D K
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A D L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A D K,
      ← IsScalarTower.algebraMap_apply D K L])
  letI : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  haveI : IsScalarTower A (FractionRing A) K := FractionRing.isScalarTower_liftAlgebra A K
  letI : Algebra (FractionRing A) L :=
    ((algebraMap K L).comp (algebraMap (FractionRing A) K)).toAlgebra
  haveI : IsScalarTower (FractionRing A) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A (FractionRing A) L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A (FractionRing A) K]
    rfl)
  haveI : Algebra.IsAlgebraic (FractionRing A) K :=
    isAlgebraic_of_isFractionRing A D (FractionRing A) K
  haveI : Module.Finite (FractionRing A) K :=
    Helpers_prop_c01_pushforward_div_norm.finite_fractionRing_of_finiteType_of_isAlgebraic'
      (A := A) (B := D) (K := FractionRing A) (L := K)
  haveI : Module.Finite (FractionRing A) L := Module.Finite.trans K L
  haveI : CharZero (FractionRing A) := inferInstance
  haveI : Algebra.IsSeparable (FractionRing A) L := inferInstance
  letI : Algebra A (integralClosure D L) :=
    ((algebraMap D (integralClosure D L)).comp (algebraMap A D)).toAlgebra
  haveI : IsScalarTower A D (integralClosure D L) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A (integralClosure D L) L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A D L,
      IsScalarTower.algebraMap_apply D (integralClosure D L) L]
    rfl)
  haveI : IsIntegralClosure (integralClosure D L) A L := by
    refine ⟨IsIntegralClosure.algebraMap_injective _ D L, fun {x} => ?_⟩
    rw [← IsIntegralClosure.isIntegral_iff (A := integralClosure D L) (R := D)]
    exact ⟨IsIntegral.tower_top, fun h => isIntegral_trans _ h⟩
  haveI : Module.Finite A (integralClosure D L) :=
    IsIntegralClosure.finite A (FractionRing A) L (integralClosure D L)
  exact Module.Finite.of_restrictScalars_finite A D _

end MMP
