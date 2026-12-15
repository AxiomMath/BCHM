module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfForm
public import MMP.AlgebraicGeometry.MMP.Flip.FlippedCurveDiscrepancy

/-!
Helpers of card `lem_bsl_morphism_near_divisor`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_morphism_near_divisor` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_morphism_near_divisor

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





/-- A dominant morphism of integral `k`-schemes whose map of function fields is `k`-linear is a
morphism over `k`. -/
theorem comp_eq_of_functionFieldMap_comp {k : Type u} [Field k] {A B : Scheme.{u}}
    [IsIntegral A] [IsIntegral B] (sA : A ⟶ Spec (.of k)) (sB : B ⟶ Spec (.of k))
    (f : A ⟶ B) [IsDominant f]
    (h : letI := functionFieldAlgebra sA; letI := functionFieldAlgebra sB
      (functionFieldMap f).comp (algebraMap k B.functionField) = algebraMap k A.functionField) :
    f ≫ sB = sA := by
  have e1 : (@algebraMap k A.functionField _ _ (functionFieldAlgebra (f ≫ sB))) =
      (functionFieldMap f).comp (@algebraMap k B.functionField _ _ (functionFieldAlgebra sB)) := by
    letI := functionFieldAlgebra sB
    letI := functionFieldAlgebra (f ≫ sB)
    letI := functionFieldMapAlgebra f
    haveI := isScalarTower_functionFieldMap sB f
    exact IsScalarTower.algebraMap_eq k B.functionField A.functionField
  have e2 : (@algebraMap k A.functionField _ _ (functionFieldAlgebra (f ≫ sB))) =
      (@algebraMap k A.functionField _ _ (functionFieldAlgebra sA)) := e1.trans h
  apply ext_to_Spec
  haveI : Nonempty (⊤ : A.Opens) := ⟨⟨genericPoint A, trivial⟩⟩
  haveI : Mono (A.germToFunctionField ⊤) :=
    ConcreteCategory.mono_of_injective _ (Scheme.germToFunctionField_injective A ⊤)
  refine (cancel_mono (A.germToFunctionField ⊤)).1 ?_
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  exact congrArg (fun r => r x) e2

theorem topFormsMap_topFormsMap_of_leftInverse {k : Type*} [CommRing k] {K L : Type*}
    [Field K] [Field L] [Algebra k K] [Algebra k L] (θ : K →+* L) (θ' : L →+* K)
    (h : ∀ a, θ' (θ a) = a) (hk : θ.comp (algebraMap k K) = algebraMap k L) {d : ℕ}
    (ω : ⋀[K]^d Ω[K⁄k]) :
    letI := θ.toAlgebra
    letI := θ'.toAlgebra
    haveI : IsScalarTower k K L := .of_algebraMap_eq' hk.symm
    haveI : IsScalarTower k L K := .of_algebraMap_eq fun c => by
      change algebraMap k K c = θ' (algebraMap k L c)
      rw [← hk]; exact (h _).symm
    topFormsMap k L K d (topFormsMap k K L d ω) = ω := by
  letI := θ.toAlgebra
  letI := θ'.toAlgebra
  haveI : IsScalarTower k K L := .of_algebraMap_eq' hk.symm
  haveI : IsScalarTower k L K := .of_algebraMap_eq fun c => by
    change algebraMap k K c = θ' (algebraMap k L c)
    rw [← hk]; exact (h _).symm
  haveI : IsScalarTower K L K := IsScalarTower.of_algebraMap_eq fun c => (h c).symm
  rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp]
  exact topFormsMap_eq_self (k := k) (RingHom.id K) (fun _ => rfl) ω



/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
theorem toPluriForms_ne_zero_aux {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''


end Helpers_lem_bsl_morphism_near_divisor
