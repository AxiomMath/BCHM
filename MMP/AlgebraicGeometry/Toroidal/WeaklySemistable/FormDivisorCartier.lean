module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponent
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Prod
public import MMP.AlgebraicGeometry.Toric.Product
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Toroidal.Chart.EtaleNormal
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.CanonicalPrincipal
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormOrder
public import MMP.AlgebraicGeometry.Morphisms.Etale.PrimeDivisorImage
public import MMP.AlgebraicGeometry.Divisor.EtaleCartierDescent
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Toric.Canonical.CanonicalDivisor
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormDivisor
public import MMP.AlgebraicGeometry.Toric.FunctionField
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain
public import MMP.AlgebraicGeometry.Toric.Dimension
public import MMP.AlgebraicGeometry.Morphisms.Etale.DominantSameDimension
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormPullbackNeZero
public import MMP.RingTheory.Kaehler.PluriformProduct

/-!
# Divisors of rational forms on weakly semistable varieties are Cartier

Let `B` be a variety with a divisor `D_B`, and let `f : X → B` be weakly semistable over
`(B, D_B)` (`IsWeaklySemistable`), with `X` a normal variety of dimension `n` over a perfect field
`k`. Let `τ` be a rational `m`-canonical form on `X`. Then its divisor `div(τ) = ∑_Γ ord_Γ(τ) Γ`
(`Mori.divisorOfForm`) is a Cartier divisor.

At a closed point `x` of `X`, weak semistability provides a toroidal chart (`ToroidalChart`):
étale morphisms `g : W → X` and `c : W → X_σ̃` to an affine toric variety with weakly semistable
cone `(σ̃, φ̃)`, with `x ∈ g(W)`, built over an snc chart of `(B, D_B)`. Let `θ` be the
torus-invariant logarithmic top form on `X_σ̃` and `χ^ψ` the boundary monomial of `φ̃`. The
rational top form `θ̃ = χ^ψ θ` has order `0` along every prime divisor of `X_σ̃`, so the ratio
`ρ = g^*τ / (c^*θ̃)^{⊗m}` is a rational function on `W` whose order along every prime divisor `Γ'`
is the coefficient of `div(τ)` along the image `Γ` of `Γ'` in `X`. Étale descent of the Cartier
property then makes `div(τ)` Cartier near `x`, and every point of `X` specializes to a closed
point.

## Main results

* `IsWeaklySemistable.isCartier_divisorOfForm`: the divisor of a rational `m`-canonical form on
  the source of a weakly semistable morphism is Cartier.

## Implementation notes

* Abramovich and Karu [AK00] state the result for a nonzero rational `1`-canonical form. The
  statement is made for rational `m`-canonical forms with any `m : ℤ`, and the form may be `0`,
  whose divisor is `0`.
* Abramovich and Karu work over `ℂ`; the statement is made over a perfect field, as for
  `Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale`. The normal variety `X` is
  replaced by the instances under which `Mori.divisorOfForm` and `Mori.Divisor.IsCartier` are
  defined: `X` integral, locally Noetherian, normal and quasi-compact, locally of finite type over
  `k`, of dimension `n`. Separatedness plays no role.
* No hypothesis that `(B, D_B)` is an snc pair is needed: the snc chart of `(B, D_B)` over which
  the étale map `c : W → X_σ̃` is built is part of each toroidal chart.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace AbsChartC

/-! ### Ring-level core: étaleness over `k[P_σ] ⊗ k[M]` -/

section SqB

variable {k R S L : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing L]
  [Algebra k R] [Algebra k S] [Algebra k L] [Algebra R S] [IsScalarTower k R S]

/-- The map `R ⊗ L → S ⊗ L`. -/
private noncomputable abbrev mapTensor : R ⊗[k] L →+* S ⊗[k] L :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S) (AlgHom.id k L)).toRingHom

private theorem isPushout_sqB :
    IsPushout (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] L))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[k] L))
      (CommRingCat.ofHom (mapTensor (k := k) (R := R) (S := S) (L := L))) := by
  have h1 := CommRingCat.isPushout_tensorProduct k R L
  have h2 := CommRingCat.isPushout_tensorProduct k S L
  refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (algebraMap k R))
    (h₂₁ := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    (v₁₁ := CommRingCat.ofHom (algebraMap k L)) ?_ ?_ h1
  · have e1 : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom (algebraMap R S) =
        CommRingCat.ofHom (algebraMap k S) := by
      ext x
      simp [IsScalarTower.algebraMap_apply k R S]
    have e2 : CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : L →+* R ⊗[k] L) ≫
        CommRingCat.ofHom (mapTensor (k := k) (R := R) (S := S) (L := L)) =
        CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : L →+* S ⊗[k] L) := by
      ext x
      simp
    rw [e1, e2]
    exact h2
  · ext x
    simp

end SqB

private theorem etale_of_isPushout {E K A C : Type u} [CommRing E] [CommRing K] [CommRing A]
    [CommRing C] (f : E →+* K) (g : E →+* A) (inl : K →+* C) (inr : A →+* C)
    (h : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom inl)
      (CommRingCat.ofHom inr))
    (hg : g.Etale) : inl.Etale := by
  have hp := isPullback_SpecMap_of_isPushout _ _ _ _ h
  have : Etale (Spec.map (CommRingCat.ofHom g)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]; exact hg
  have := MorphismProperty.of_isPullback (P := @Etale) hp.flip this
  rwa [HasRingHomProperty.Spec_iff (P := @Etale)] at this

section LemA

variable {k R S A C L : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing L]
  [CommRing A] [CommRing C]
  [Algebra k R] [Algebra k S] [Algebra k L] [Algebra R S] [IsScalarTower k R S]
  [Algebra k A] [Algebra k C]

private theorem etale_tensor_of_pushout (rA : R →ₐ[k] A) (sC : S →ₐ[k] C) (aC : A →ₐ[k] C)
    (lam : L →ₐ[k] A)
    (hpo : IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom rA.toRingHom)
      (CommRingCat.ofHom sC.toRingHom) (CommRingCat.ofHom aC.toRingHom))
    (hε : (Algebra.TensorProduct.lift rA lam (fun _ _ => Commute.all _ _)).toRingHom.Etale) :
    (Algebra.TensorProduct.lift sC (aC.comp lam) (fun _ _ => Commute.all _ _)).toRingHom.Etale := by
  have hB := isPushout_sqB (k := k) (R := R) (S := S) (L := L)
  refine etale_of_isPushout (mapTensor (k := k) (R := R) (S := S) (L := L))
    (Algebra.TensorProduct.lift rA lam (fun _ _ => Commute.all _ _)).toRingHom
    (Algebra.TensorProduct.lift sC (aC.comp lam) (fun _ _ => Commute.all _ _)).toRingHom
    aC.toRingHom ?_ hε
  refine IsPushout.of_top (h₁₁ := CommRingCat.ofHom (algebraMap R S))
    (v₁₁ := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] L))
    (v₁₂ := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[k] L))
    (h₂₁ := CommRingCat.ofHom (mapTensor (k := k) (R := R) (S := S) (L := L))) ?_ ?_ hB
  · have e1 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] L) ≫
        CommRingCat.ofHom (Algebra.TensorProduct.lift rA lam (fun _ _ => Commute.all _ _)).toRingHom
        = CommRingCat.ofHom rA.toRingHom := by
      ext x
      simp
    have e2 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[k] L) ≫
        CommRingCat.ofHom (Algebra.TensorProduct.lift sC (aC.comp lam)
          (fun _ _ => Commute.all _ _)).toRingHom = CommRingCat.ofHom sC.toRingHom := by
      ext x
      simp
    rw [e1, e2]
    exact hpo
  · refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      have hc : sC (algebraMap R S a) = aC (rA a) :=
        congrArg (fun f => f a) (congrArg CommRingCat.Hom.hom hpo.w)
      simp [hc]

end LemA

/-! ### The torus `𝔾_m^r` -/

/-- The character lattice of the torus `𝔾_m^r`. -/
private abbrev Mon (r : ℕ) : Type := Module.Dual ℤ (Fin r → ℤ)

private noncomputable def bas (r : ℕ) : Module.Basis (Fin r) ℤ (Mon r) :=
  (Pi.basisFun ℤ (Fin r)).dualBasis

private noncomputable def charHom {A : Type u} [CommRing A] {r : ℕ} (y : Fin r → Aˣ) :
    Multiplicative (Mon r) →* A where
  toFun m := ((∏ l, y l ^ ((bas r).repr (Multiplicative.toAdd m) l : ℤ) : Aˣ) : A)
  map_one' := by simp
  map_mul' m n := by
    simp only [toAdd_mul, map_add, Finsupp.add_apply, zpow_add, Finset.prod_mul_distrib,
      Units.val_mul]

/-- The `k`-algebra map `k[M] → A` sending `χ^{b_l}` to the unit `y_l`. -/
private noncomputable def lamOf (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
    (y : Fin r → Aˣ) : AddMonoidAlgebra k (Mon r) →ₐ[k] A :=
  AddMonoidAlgebra.lift k A (Mon r) (charHom y)

private theorem lamOf_of' (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
    (y : Fin r → Aˣ) (l : Fin r) :
    lamOf k y (AddMonoidAlgebra.of' k (Mon r) (bas r l)) = y l := by
  classical
  simp [lamOf, charHom, AddMonoidAlgebra.of', AddMonoidAlgebra.lift_apply]
  rw [Finset.prod_eq_single l]
  · simp
  · intro x _ hx; simp [Finsupp.single_apply, hx]
  · simp

private theorem lamOf_aeval (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    {r : ℕ} (y : Fin r → Aˣ) :
    (lamOf k y).comp (MvPolynomial.aeval (R := k) fun l => AddMonoidAlgebra.of' k (Mon r) (bas r l))
      = MvPolynomial.aeval (R := k) (fun l => (y l : A)) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
  exact lamOf_of' k y l

section LemB

variable {k R A : Type u} [Field k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]

private theorem etale_laurent {r : ℕ} (rA : R →ₐ[k] A) (y : Fin r → Aˣ)
    (hρ : (Algebra.TensorProduct.lift rA (MvPolynomial.aeval (R := k) fun l => (y l : A))
      (fun _ _ => Commute.all _ _)).toRingHom.Etale) :
    (Algebra.TensorProduct.lift rA (lamOf k y) (fun _ _ => Commute.all _ _)).toRingHom.Etale := by
  classical
  letI : Algebra (MvPolynomial (Fin r) k) (AddMonoidAlgebra k (Mon r)) :=
    (MvPolynomial.aeval (R := k) fun l => AddMonoidAlgebra.of' k (Mon r) (bas r l)).toRingHom.toAlgebra
  haveI hloc : IsLocalization.Away (∏ l : Fin r, MvPolynomial.X l : MvPolynomial (Fin r) k)
      (AddMonoidAlgebra k (Mon r)) :=
    (MMP.isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k)
      (bas r)).1
  haveI : IsScalarTower k (MvPolynomial (Fin r) k) (AddMonoidAlgebra k (Mon r)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [RingHom.algebraMap_toAlgebra]
  set g : MvPolynomial (Fin r) k := ∏ l : Fin r, MvPolynomial.X l with hg
  let e := IsLocalization.Away.tensorProductEquivTMulRight k R g (AddMonoidAlgebra k (Mon r))
  let ι : R ⊗[k] MvPolynomial (Fin r) k →+* R ⊗[k] AddMonoidAlgebra k (Mon r) :=
    (Algebra.TensorProduct.map (AlgHom.id k R)
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) (AddMonoidAlgebra k (Mon r)))).toRingHom
  have hι : ∀ x, e (ι x) = algebraMap _ _ x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      have := IsLocalization.Away.tensorProductEquivTMulRight_tmul (R := k) (S := R)
        (MvPolynomial (Fin r) k) g (AddMonoidAlgebra k (Mon r)) a b
      change e (a ⊗ₜ[k] (algebraMap (MvPolynomial (Fin r) k) (AddMonoidAlgebra k (Mon r)) b)) = _
      exact this
  letI : Algebra (R ⊗[k] MvPolynomial (Fin r) k) (R ⊗[k] AddMonoidAlgebra k (Mon r)) :=
    ι.toAlgebra
  haveI hlocE : IsLocalization.Away ((1 : R) ⊗ₜ[k] g) (R ⊗[k] AddMonoidAlgebra k (Mon r)) := by
    refine IsLocalization.isLocalization_of_algEquiv (S := Localization.Away ((1 : R) ⊗ₜ[k] g))
      (Submonoid.powers ((1 : R) ⊗ₜ[k] g)) (AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) ?_)
    intro x
    exact e.symm_apply_eq.2 (hι x).symm
  haveI : Algebra.Etale (R ⊗[k] MvPolynomial (Fin r) k) (R ⊗[k] AddMonoidAlgebra k (Mon r)) :=
    Algebra.Etale.of_isLocalizationAway ((1 : R) ⊗ₜ[k] g)
  let ρ : R ⊗[k] MvPolynomial (Fin r) k →ₐ[k] A :=
    Algebra.TensorProduct.lift rA (MvPolynomial.aeval (R := k) fun l => (y l : A))
      (fun _ _ => Commute.all _ _)
  let ε : R ⊗[k] AddMonoidAlgebra k (Mon r) →ₐ[k] A :=
    Algebra.TensorProduct.lift rA (lamOf k y) (fun _ _ => Commute.all _ _)
  letI : Algebra (R ⊗[k] MvPolynomial (Fin r) k) A := ρ.toRingHom.toAlgebra
  letI : Algebra (R ⊗[k] AddMonoidAlgebra k (Mon r)) A := ε.toRingHom.toAlgebra
  haveI : IsScalarTower (R ⊗[k] MvPolynomial (Fin r) k) (R ⊗[k] AddMonoidAlgebra k (Mon r)) A := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      have h1 : lamOf k y (algebraMap (MvPolynomial (Fin r) k) (AddMonoidAlgebra k (Mon r)) b) =
          MvPolynomial.aeval (R := k) (fun l => (y l : A)) b := by
        exact congrArg (fun f => f b) (lamOf_aeval k y)
      simp only [RingHom.algebraMap_toAlgebra]
      change ρ (a ⊗ₜ b) = ε (a ⊗ₜ[k] (algebraMap (MvPolynomial (Fin r) k) (AddMonoidAlgebra k (Mon r)) b))
      simp [ρ, ε, h1]
  haveI : Algebra.Etale (R ⊗[k] MvPolynomial (Fin r) k) A := hρ
  haveI := Algebra.Etale.of_restrictScalars (R ⊗[k] MvPolynomial (Fin r) k)
    (R ⊗[k] AddMonoidAlgebra k (Mon r)) A
  exact this

end LemB

section LemC

variable {k R A : Type u} [Field k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]

/-- The translation automorphism `X_l ↦ X_l + c_l` of a polynomial ring. -/
private noncomputable def translate {d : ℕ} (c : Fin d → R) :
    MvPolynomial (Fin d) R ≃ₐ[R] MvPolynomial (Fin d) R :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun l => MvPolynomial.X l + MvPolynomial.C (c l))
    (MvPolynomial.aeval fun l => MvPolynomial.X l - MvPolynomial.C (c l))
    (MvPolynomial.algHom_ext fun l => by simp)
    (MvPolynomial.algHom_ext fun l => by simp)

private theorem translate_X {d : ℕ} (c : Fin d → R) (l : Fin d) :
    translate c (MvPolynomial.X l) = MvPolynomial.X l + MvPolynomial.C (c l) := by
  simp [translate]

private theorem translate_C {d : ℕ} (c : Fin d → R) (a : R) :
    translate c (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [translate]

private theorem etale_tensor_polynomial {d : ℕ} (rA : R →ₐ[k] A) (ρ : MvPolynomial (Fin d) R →+* A)
    (hρ : ρ.Etale) (hρC : ∀ a, ρ (MvPolynomial.C a) = rA a) (c : Fin d → R) (y : Fin d → Aˣ)
    (hy : ∀ l, (y l : A) = ρ (MvPolynomial.X l) + rA (c l)) :
    (Algebra.TensorProduct.lift rA (MvPolynomial.aeval (R := k) fun l => (y l : A))
      (fun _ _ => Commute.all _ _)).toRingHom.Etale := by
  let Tens : R ⊗[k] MvPolynomial (Fin d) k ≃ₐ[R] MvPolynomial (Fin d) R :=
    MvPolynomial.algebraTensorAlgEquiv k R
  have h1 : (Algebra.TensorProduct.lift rA (MvPolynomial.aeval (R := k) fun l => (y l : A))
      (fun _ _ => Commute.all _ _)).toRingHom =
      (ρ.comp (translate c).toRingEquiv.toRingHom).comp Tens.toRingEquiv.toRingHom := by
    have hc : ∀ x : k, ρ (algebraMap k (MvPolynomial (Fin d) R) x) = algebraMap k A x := by
      intro x
      have : algebraMap k (MvPolynomial (Fin d) R) x = MvPolynomial.C (algebraMap k R x) := rfl
      rw [this, hρC]
      exact rA.commutes x
    let ρk : MvPolynomial (Fin d) R →ₐ[k] A := { toRingHom := ρ, commutes' := hc }
    have key : Algebra.TensorProduct.lift rA (MvPolynomial.aeval (R := k) fun l => (y l : A))
        (fun _ _ => Commute.all _ _) =
        (ρk.comp ((translate c).toAlgHom.restrictScalars k)).comp
          (Tens.toAlgHom.restrictScalars k) := by
      refine Algebra.TensorProduct.ext ?_ ?_
      · refine AlgHom.ext fun a => ?_
        simp [ρk, Tens, translate_C, hρC]
        rw [MvPolynomial.smul_eq_C_mul, mul_one, hρC]
      · refine MvPolynomial.algHom_ext fun l => ?_
        simp [ρk, Tens, translate_X, hy]
        exact (hρC _).symm
    refine RingHom.ext fun x => ?_
    exact congrArg (fun f => f x) key
  rw [h1]
  have h2 := RingHom.Etale.respectsIso.2 ρ (translate c).toRingEquiv hρ
  exact RingHom.Etale.respectsIso.2 _ Tens.toRingEquiv h2

end LemC

section Final

variable {k R S A C : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing C]
  [Algebra k R] [Algebra k S] [Algebra k A] [Algebra k C]

/-- **Ring-level core.** If `S ⊗_R A = C` is a pushout, `ρ : R[X_1..X_d] → A` is étale and
`y_l = ρ(X_l) + c_l` are units, then `S ⊗_k k[M] → C` is étale. -/
private theorem etale_laurent_pushout (rS : R →ₐ[k] S) (rA : R →ₐ[k] A) (sC : S →ₐ[k] C)
    (aC : A →ₐ[k] C)
    (hpo : IsPushout (CommRingCat.ofHom rS.toRingHom) (CommRingCat.ofHom rA.toRingHom)
      (CommRingCat.ofHom sC.toRingHom) (CommRingCat.ofHom aC.toRingHom))
    {d : ℕ} (ρ : MvPolynomial (Fin d) R →+* A) (hρ : ρ.Etale)
    (hρC : ∀ a, ρ (MvPolynomial.C a) = rA a) (c : Fin d → R) (y : Fin d → Aˣ)
    (hy : ∀ l, (y l : A) = ρ (MvPolynomial.X l) + rA (c l)) :
    (Algebra.TensorProduct.lift sC (aC.comp (lamOf k y))
      (fun _ _ => Commute.all _ _)).toRingHom.Etale := by
  letI : Algebra R S := rS.toRingHom.toAlgebra
  haveI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (rS.commutes x).symm
  exact etale_tensor_of_pushout rA sC aC (lamOf k y) hpo
    (etale_laurent rA y (etale_tensor_polynomial rA ρ hρ hρC c y hy))

end Final

/-! ### The zero cone -/

section Bot

variable {N : Type*} [AddCommGroup N]

private theorem isRationalPolyhedral_bot :
    MMP.PointedCone.IsRationalPolyhedral (⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :=
  ⟨∅, by simp⟩

private theorem salient_bot :
    ((⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient := by
  intro x hx hx0 _
  exact hx0 (by simpa using hx)

private theorem not_isRayOf_bot {M : Type*} [AddCommGroup M] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : ¬ MMP.PointedCone.IsRayOf p ρ ⊥ := by
  rintro ⟨⟨m, -, hm⟩, hrk⟩
  have hsub : (ρ : Set (ℝ ⊗[ℤ] N)) ⊆ {0} := by
    intro x hx
    rw [hm] at hx
    simpa using hx.1
  have : Submodule.span ℝ (ρ : Set (ℝ ⊗[ℤ] N)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro x hx
    simpa using hsub hx
  rw [this] at hrk
  simp at hrk

private theorem isWS_bot {M ι : Type*} [AddCommGroup M] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) [IsEmpty ι] :
    MMP.PointedCone.IsWeaklySemistable p (⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) φ := by
  refine ⟨⟨fun ρ hρ => absurd hρ (not_isRayOf_bot p ρ), fun j => isEmptyElim j⟩,
    fun ρ hρ => absurd hρ (not_isRayOf_bot p ρ)⟩

end Bot

/-! ### Product cones -/

section Prod

private lemma prodBaseChange_mem_iff {𝕜 N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N₁] [AddCommGroup N₂]
    (σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)) (σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂))
    (u : 𝕜 ⊗[ℤ] (N₁ × N₂)) :
    u ∈ MMP.PointedCone.prodBaseChange σ₁ σ₂ ↔
      (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ u).1 ∈ σ₁ ∧
        (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ u).2 ∈ σ₂ :=
  Iff.rfl

private lemma prodBaseChange_tmul_mem_iff {𝕜 N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N₁] [AddCommGroup N₂]
    (σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)) (σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂))
    (a : N₁) (b : N₂) :
    (1 : 𝕜) ⊗ₜ[ℤ] (a, b) ∈ MMP.PointedCone.prodBaseChange σ₁ σ₂ ↔
      (1 : 𝕜) ⊗ₜ[ℤ] a ∈ σ₁ ∧ (1 : 𝕜) ⊗ₜ[ℤ] b ∈ σ₂ := by
  rw [prodBaseChange_mem_iff]
  simp

private lemma prodBaseChange_eq_hull {𝕜 N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂)}
    (G₁ : Set N₁) (G₂ : Set N₂)
    (h₁ : σ₁ = _root_.PointedCone.hull 𝕜 ((fun g => (1 : 𝕜) ⊗ₜ[ℤ] g) '' G₁))
    (h₂ : σ₂ = _root_.PointedCone.hull 𝕜 ((fun g => (1 : 𝕜) ⊗ₜ[ℤ] g) '' G₂)) :
    MMP.PointedCone.prodBaseChange σ₁ σ₂ = _root_.PointedCone.hull 𝕜
      ((fun g : N₁ × N₂ => (1 : 𝕜) ⊗ₜ[ℤ] g) ''
        ((fun a => (a, (0 : N₂))) '' G₁ ∪ (fun b => ((0 : N₁), b)) '' G₂)) := by
  apply le_antisymm
  · intro u hu
    rw [prodBaseChange_mem_iff] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have e : u = (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂).symm
          ((TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ u).1, 0) +
        (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂).symm
          (0, (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ u).2) := by
      rw [← map_add]; simp
    rw [e]
    refine add_mem ?_ ?_
    · generalize (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ u).1 = x at hu1
      rw [h₁] at hu1
      induction hu1 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        refine _root_.PointedCone.subset_hull ⟨(g, 0), Or.inl ⟨g, hg, rfl⟩, ?_⟩
        apply (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂).injective
        simp
      | zero =>
        have : ((0 : 𝕜 ⊗[ℤ] N₁), (0 : 𝕜 ⊗[ℤ] N₂)) = 0 := rfl
        rw [this, map_zero]; exact zero_mem _
      | add x y _ _ hx hy =>
        have : ((x + y, (0 : 𝕜 ⊗[ℤ] N₂))) = (x, 0) + (y, 0) := by simp
        rw [this, map_add]; exact add_mem hx hy
      | smul c x _ hx =>
        have : (((c • x : 𝕜 ⊗[ℤ] N₁), (0 : 𝕜 ⊗[ℤ] N₂))) =
            (c : 𝕜) • ((x, 0) : (𝕜 ⊗[ℤ] N₁) × (𝕜 ⊗[ℤ] N₂)) :=
          Prod.ext rfl (smul_zero (c : 𝕜)).symm
        rw [this, map_smul]; exact Submodule.smul_mem _ c hx
    · generalize (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ u).2 = x at hu2
      rw [h₂] at hu2
      induction hu2 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        refine _root_.PointedCone.subset_hull ⟨(0, g), Or.inr ⟨g, hg, rfl⟩, ?_⟩
        apply (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂).injective
        simp
      | zero =>
        have : ((0 : 𝕜 ⊗[ℤ] N₁), (0 : 𝕜 ⊗[ℤ] N₂)) = 0 := rfl
        rw [this, map_zero]; exact zero_mem _
      | add x y _ _ hx hy =>
        have : (((0 : 𝕜 ⊗[ℤ] N₁), x + y)) = (0, x) + (0, y) := by simp
        rw [this, map_add]; exact add_mem hx hy
      | smul c x _ hx =>
        have : (((0 : 𝕜 ⊗[ℤ] N₁), (c • x : 𝕜 ⊗[ℤ] N₂))) =
            (c : 𝕜) • (((0 : 𝕜 ⊗[ℤ] N₁), x) : (𝕜 ⊗[ℤ] N₁) × (𝕜 ⊗[ℤ] N₂)) :=
          Prod.ext (smul_zero (c : 𝕜)).symm rfl
        rw [this, map_smul]; exact Submodule.smul_mem _ c hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), rfl⟩
    · show _ ∈ MMP.PointedCone.prodBaseChange σ₁ σ₂
      rw [prodBaseChange_tmul_mem_iff]
      refine ⟨?_, by simp⟩
      rw [h₁]; exact _root_.PointedCone.subset_hull ⟨a, ha, rfl⟩
    · show _ ∈ MMP.PointedCone.prodBaseChange σ₁ σ₂
      rw [prodBaseChange_tmul_mem_iff]
      refine ⟨by simp, ?_⟩
      rw [h₂]; exact _root_.PointedCone.subset_hull ⟨b, hb, rfl⟩

private theorem isRationalPolyhedral_prodBaseChange {𝕜 N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂)}
    (hσ₁ : MMP.PointedCone.IsRationalPolyhedral σ₁)
    (hσ₂ : MMP.PointedCone.IsRationalPolyhedral σ₂) :
    MMP.PointedCone.IsRationalPolyhedral (MMP.PointedCone.prodBaseChange σ₁ σ₂) := by
  classical
  obtain ⟨S₁, hS₁⟩ := hσ₁
  obtain ⟨S₂, hS₂⟩ := hσ₂
  refine ⟨S₁.image (fun a => (a, (0 : N₂))) ∪ S₂.image (fun b => ((0 : N₁), b)), ?_⟩
  rw [prodBaseChange_eq_hull (S₁ : Set N₁) (S₂ : Set N₂) hS₁ hS₂]
  simp [Finset.coe_union, Finset.coe_image]

private theorem salient_prodBaseChange {𝕜 N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂)}
    (hσ₁s : (σ₁ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N₁)).Salient)
    (hσ₂s : (σ₂ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N₂)).Salient) :
    ((MMP.PointedCone.prodBaseChange σ₁ σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] (N₁ × N₂))) :
      ConvexCone 𝕜 (𝕜 ⊗[ℤ] (N₁ × N₂))).Salient := by
  intro x hx hx0 hneg
  have hx' : x ∈ MMP.PointedCone.prodBaseChange σ₁ σ₂ := hx
  have hneg' : -x ∈ MMP.PointedCone.prodBaseChange σ₁ σ₂ := hneg
  rw [prodBaseChange_mem_iff] at hx' hneg'
  rw [map_neg] at hneg'
  apply hx0
  apply (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂).injective
  rw [map_zero]
  refine Prod.ext ?_ ?_
  · by_contra h
    exact hσ₁s _ hx'.1 h hneg'.1
  · by_contra h
    exact hσ₂s _ hx'.2 h hneg'.2

end Prod

/-! ### Changing the pairing by an isomorphism -/

section Transfer

variable {M M' N : Type*} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N]

private theorem pairingBaseChange_tmul_tmul (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (a b : ℝ) (m : M) (n : N) :
    MMP.pairingBaseChange ℝ p (a ⊗ₜ m) (b ⊗ₜ n) = a * b * (p m n : ℝ) := by
  simp [MMP.pairingBaseChange]
  ring

private theorem pairingBaseChange_flip_comp (e : M ≃ₗ[ℤ] M') (p' : M' →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (u : ℝ ⊗[ℤ] N) (m : ℝ ⊗[ℤ] M) :
    MMP.pairingBaseChange ℝ (p'.comp e.toLinearMap).flip u m =
      MMP.pairingBaseChange ℝ p'.flip u (e.toLinearMap.baseChange ℝ m) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul b n =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m₀ =>
      simp [pairingBaseChange_tmul_tmul]

private theorem isExposedFaceOf_comp_equiv (e : M ≃ₗ[ℤ] M') (p' : M' →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (τ σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :
    MMP.PointedCone.IsExposedFaceOf (p'.comp e.toLinearMap) τ σ ↔
      MMP.PointedCone.IsExposedFaceOf p' τ σ := by
  let eb : ℝ ⊗[ℤ] M ≃ₗ[ℝ] ℝ ⊗[ℤ] M' := e.baseChange ℤ ℝ M M'
  have hb : ∀ m, eb m = e.toLinearMap.baseChange ℝ m := fun m => rfl
  constructor
  · rintro ⟨m, hm, hτ⟩
    refine ⟨eb m, fun u hu => ?_, ?_⟩
    · have := hm hu
      rwa [pairingBaseChange_flip_comp, ← hb] at this
    · rw [hτ]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      rw [pairingBaseChange_flip_comp, ← hb]
  · rintro ⟨m, hm, hτ⟩
    refine ⟨eb.symm m, fun u hu => ?_, ?_⟩
    · have := hm hu
      rwa [pairingBaseChange_flip_comp, ← hb, LinearEquiv.apply_symm_apply] at *
    · rw [hτ]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      rw [pairingBaseChange_flip_comp, ← hb, LinearEquiv.apply_symm_apply]

private theorem isRayOf_comp_equiv (e : M ≃ₗ[ℤ] M') (p' : M' →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (ρ σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :
    MMP.PointedCone.IsRayOf (p'.comp e.toLinearMap) ρ σ ↔ MMP.PointedCone.IsRayOf p' ρ σ := by
  unfold MMP.PointedCone.IsRayOf
  rw [isExposedFaceOf_comp_equiv]

private theorem isWS_comp_equiv (e : M ≃ₗ[ℤ] M') (p' : M' →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {ι : Type*} [DecidableEq ι] (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) :
    MMP.PointedCone.IsWeaklySemistable (p'.comp e.toLinearMap) σ φ ↔
      MMP.PointedCone.IsWeaklySemistable p' σ φ := by
  simp only [MMP.PointedCone.IsWeaklySemistable, MMP.PointedCone.IsVertical, isRayOf_comp_equiv]

private theorem isWS_of_reindex {M : Type*} [AddCommGroup M] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (θ : ι ≃ ι')
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) (φ' : N →ₗ[ℤ] (ι' → ℤ))
    (h : ∀ v j, φ' v (θ j) = φ v j) (hws : MMP.PointedCone.IsWeaklySemistable p σ φ) :
    MMP.PointedCone.IsWeaklySemistable p σ φ' := by
  have key : ∀ v j (m : ℤ), φ v = Pi.single j m → φ' v = Pi.single (θ j) m := by
    intro v j m hv
    funext j'
    obtain ⟨i, rfl⟩ := θ.surjective j'
    rw [h, hv]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_apply, hij, θ.injective.eq_iff]
  obtain ⟨⟨h1, h2⟩, h3⟩ := hws
  refine ⟨⟨fun ρ hρ v hl hh => ?_, fun j' => ?_⟩, fun ρ hρ v hl hh => ?_⟩
  · obtain ⟨j, m, hm, hv⟩ := h1 ρ hρ v hl hh
    exact ⟨θ j, m, hm, key v j m hv⟩
  · obtain ⟨ρ, v, hρ, hl, hh, m, hm, hv⟩ := h2 (θ.symm j')
    refine ⟨ρ, v, hρ, hl, hh, m, hm, ?_⟩
    have := key v _ m hv
    simpa using this
  · obtain ⟨j, hv⟩ := h3 ρ hρ v hl hh
    exact ⟨θ j, key v j 1 hv⟩

end Transfer

/-! ### The cone `σ × {0}` -/

section Assembly

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]

/-- The cone `σ × {0} ⊆ (N ⊕ ℤ^r)_ℝ`. -/
private noncomputable abbrev coneProd (r : ℕ) (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :
    _root_.PointedCone ℝ (ℝ ⊗[ℤ] (N × (Fin r → ℤ))) :=
  MMP.PointedCone.prodBaseChange σ (⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin r → ℤ)))

private theorem coneProd_ws {n : ℕ} (r : ℕ) {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (Fin n → ℤ)} (hrp : MMP.PointedCone.IsRationalPolyhedral σ)
    (hs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (hws : MMP.PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ) :
    MMP.PointedCone.IsRationalPolyhedral (coneProd r σ) ∧
      ((coneProd r σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))) :
        ConvexCone ℝ (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))).Salient ∧
      MMP.PointedCone.IsWeaklySemistable
        (LinearMap.id : Module.Dual ℤ (N × (Fin r → ℤ)) →ₗ[ℤ] Module.Dual ℤ (N × (Fin r → ℤ)))
        (coneProd r σ) (φ ∘ₗ LinearMap.fst ℤ N (Fin r → ℤ)) := by
  classical
  have h2 : MMP.PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ))
      (⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin r → ℤ))) (0 : (Fin r → ℤ) →ₗ[ℤ] (Fin 0 → ℤ)) :=
    isWS_bot _ _
  refine ⟨isRationalPolyhedral_prodBaseChange hrp isRationalPolyhedral_bot,
    salient_prodBaseChange hs salient_bot, ?_⟩
  have h3 := MMP.PointedCone.IsWeaklySemistable.prodBaseChange hws h2 hrp hs
    isRationalPolyhedral_bot salient_bot
  have hP : ((LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).compl₁₂
        (LinearMap.fst ℤ (Module.Dual ℤ N) (Module.Dual ℤ (Fin r → ℤ)))
          (LinearMap.fst ℤ N (Fin r → ℤ)) +
      (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ)).compl₁₂
        (LinearMap.snd ℤ (Module.Dual ℤ N) (Module.Dual ℤ (Fin r → ℤ)))
        (LinearMap.snd ℤ N (Fin r → ℤ))) =
      (LinearMap.id : Module.Dual ℤ (N × (Fin r → ℤ)) →ₗ[ℤ] Module.Dual ℤ (N × (Fin r → ℤ))).comp
        (Module.dualProdDualEquivDual ℤ N (Fin r → ℤ)).toLinearMap := by
    ext x y <;> simp
  rw [hP, isWS_comp_equiv] at h3
  refine isWS_of_reindex _ (Equiv.sumEmpty (Fin n) (Fin 0)) _ _ _ ?_ h3
  intro v j
  rcases j with j | j
  · simp [LinearEquiv.sumArrowLequivProdArrow]
  · exact j.elim0

end Assembly

/-! ### Transport of supported subalgebras along an isomorphism of lattices -/

section SuppTransport

variable {k : Type*} [CommRing k] {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']

private theorem exists_algEquiv_supported (E : M ≃+ M') (Q : AddSubmonoid M)
    (Q' : AddSubmonoid M') (hQ : ∀ m, m ∈ Q ↔ E m ∈ Q') :
    ∃ f : MMP.supportedSubalgebra k Q ≃ₐ[k] MMP.supportedSubalgebra k Q',
      ∀ x, ((f x : MMP.supportedSubalgebra k Q') : AddMonoidAlgebra k M') =
        AddMonoidAlgebra.domCongr k k E (x : AddMonoidAlgebra k M) := by
  classical
  have hmap : (MMP.supportedSubalgebra k Q).map (AddMonoidAlgebra.domCongr k k E).toAlgHom =
      MMP.supportedSubalgebra k Q' := by
    ext y
    simp only [Subalgebra.mem_map, Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro m' hm'
      have := AddMonoidAlgebra.domCongr_support (R := k) (A := k) E x
      have hm'' : m' ∈ (AddMonoidAlgebra.domCongr k k E x).coeff.support := hm'
      rw [this, Finset.mem_map] at hm''
      obtain ⟨m, hm, rfl⟩ := hm''
      exact (hQ m).1 (hx hm)
    · intro hy
      refine ⟨AddMonoidAlgebra.domCongr k k E.symm y, ?_, ?_⟩
      · intro m hm
        have := AddMonoidAlgebra.domCongr_support (R := k) (A := k) E.symm y
        have hm'' : m ∈ (AddMonoidAlgebra.domCongr k k E.symm y).coeff.support := hm
        rw [this, Finset.mem_map] at hm''
        obtain ⟨m', hm', rfl⟩ := hm''
        have := hy hm'
        exact (hQ _).2 (by simpa using this)
      · rw [← AddMonoidAlgebra.domCongr_symm]
        exact AlgEquiv.apply_symm_apply _ _
  refine ⟨((AddMonoidAlgebra.domCongr k k E).subalgebraMap
    (MMP.supportedSubalgebra k Q)).trans (Subalgebra.equivOfEq _ _ hmap), fun x => rfl⟩

end SuppTransport

/-! ### The coordinate ring of `X_σ × 𝔾_m^r` -/

section ToricRing

private theorem toricMonoid_bot {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) :
    MMP.toricMonoid ℝ p (((⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))) = ⊤ := by
  refine top_unique fun m _ => ?_
  intro u hu
  have : u = 0 := by simpa using hu
  subst this
  simp

private theorem supportedSubalgebra_top {k M : Type*} [CommRing k] [AddCommMonoid M] :
    MMP.supportedSubalgebra k (⊤ : AddSubmonoid M) = ⊤ := by
  classical
  ext x
  simp [AddMonoidAlgebra.mem_supported]

private theorem exists_algEquiv_bot (k : Type*) [CommRing k] {N : Type*} [AddCommGroup N] :
    ∃ ℓ : MMP.supportedSubalgebra k (MMP.toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (((⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) ≃ₐ[k]
        AddMonoidAlgebra k (Module.Dual ℤ N),
      ∀ x, (ℓ x : AddMonoidAlgebra k (Module.Dual ℤ N)) = x := by
  refine ⟨(Subalgebra.equivOfEq _ ⊤ ?_).trans Subalgebra.topEquiv, fun x => rfl⟩
  rw [toricMonoid_bot, supportedSubalgebra_top]

private theorem mem_toricMonoid_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (ℝ ⊗[ℤ] N)) (m : M) :
    m ∈ MMP.toricMonoid ℝ p σ ↔
      ∀ u ∈ σ, 0 ≤ MMP.pairingBaseChange ℝ p.flip u ((1 : ℝ) ⊗ₜ[ℤ] m) :=
  Iff.rfl

/-- The character `χ^m` as an element of `k[P]`. -/
private noncomputable def chiOf {k M : Type*} [CommRing k] [AddCommMonoid M] (Q : AddSubmonoid M)
    (m : M) (hm : m ∈ Q) : MMP.supportedSubalgebra k Q :=
  ⟨AddMonoidAlgebra.single m 1, by
    classical
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.coeff_single]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)⟩

private theorem coe_chiOf {k M : Type*} [CommRing k] [AddCommMonoid M] (Q : AddSubmonoid M)
    (m : M) (hm : m ∈ Q) :
    (chiOf (k := k) Q m hm : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m 1 :=
  rfl

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]

private theorem exists_algEquiv_toric (k : Type*) [Field k] (r : ℕ)
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :
    ∃ Θ : MMP.supportedSubalgebra k (MMP.toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) ⊗[k]
        AddMonoidAlgebra k (Mon r) ≃ₐ[k]
        MMP.supportedSubalgebra k (MMP.toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (N × (Fin r → ℤ)) →ₗ[ℤ] Module.Dual ℤ (N × (Fin r → ℤ)))
          ((coneProd r σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))) :
            Set (ℝ ⊗[ℤ] (N × (Fin r → ℤ))))),
      ∀ (m₁ : Module.Dual ℤ N) (hm₁ : m₁ ∈ MMP.toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))
        (m₂ : Mon r),
        ((Θ (chiOf _ m₁ hm₁ ⊗ₜ[k] AddMonoidAlgebra.single m₂ (1 : k)) :
          MMP.supportedSubalgebra k (MMP.toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ (N × (Fin r → ℤ)) →ₗ[ℤ]
              Module.Dual ℤ (N × (Fin r → ℤ)))
            ((coneProd r σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))) :
              Set (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))))) :
          AddMonoidAlgebra k (Module.Dual ℤ (N × (Fin r → ℤ)))) =
        AddMonoidAlgebra.single (Module.dualProdDualEquivDual ℤ N (Fin r → ℤ) (m₁, m₂)) 1 := by
  classical
  obtain ⟨e₁, he₁⟩ := MMP.exists_algEquiv_tensorProduct_supportedSubalgebra_prodBaseChange
    (k := k) (R := ℤ) (𝕜 := ℝ)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ)) σ ⊥
  obtain ⟨ℓ, hℓ⟩ := exists_algEquiv_bot k (N := Fin r → ℤ)
  have hP : ((LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).compl₁₂
        (LinearMap.fst ℤ (Module.Dual ℤ N) (Module.Dual ℤ (Fin r → ℤ)))
          (LinearMap.fst ℤ N (Fin r → ℤ)) +
      (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ)).compl₁₂
        (LinearMap.snd ℤ (Module.Dual ℤ N) (Module.Dual ℤ (Fin r → ℤ)))
        (LinearMap.snd ℤ N (Fin r → ℤ))) =
      (LinearMap.id : Module.Dual ℤ (N × (Fin r → ℤ)) →ₗ[ℤ] Module.Dual ℤ (N × (Fin r → ℤ))).comp
        (Module.dualProdDualEquivDual ℤ N (Fin r → ℤ)).toLinearMap := by
    ext x y <;> simp
  have hQ : ∀ m, m ∈ MMP.toricMonoid ℝ ((LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).compl₁₂
        (LinearMap.fst ℤ (Module.Dual ℤ N) (Module.Dual ℤ (Fin r → ℤ)))
          (LinearMap.fst ℤ N (Fin r → ℤ)) +
      (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ)).compl₁₂
        (LinearMap.snd ℤ (Module.Dual ℤ N) (Module.Dual ℤ (Fin r → ℤ)))
        (LinearMap.snd ℤ N (Fin r → ℤ)))
      ((coneProd r σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))) :
        Set (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))) ↔
      (Module.dualProdDualEquivDual ℤ N (Fin r → ℤ)) m ∈ MMP.toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (N × (Fin r → ℤ)) →ₗ[ℤ] Module.Dual ℤ (N × (Fin r → ℤ)))
        ((coneProd r σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))) :
          Set (ℝ ⊗[ℤ] (N × (Fin r → ℤ)))) := by
    intro m
    rw [hP, mem_toricMonoid_iff, mem_toricMonoid_iff]
    refine forall₂_congr fun u hu => ?_
    rw [pairingBaseChange_flip_comp]
    rfl
  obtain ⟨f, hf⟩ := exists_algEquiv_supported (k := k)
    (Module.dualProdDualEquivDual ℤ N (Fin r → ℤ)).toAddEquiv _ _ hQ
  refine ⟨((Algebra.TensorProduct.congr (AlgEquiv.refl) ℓ).symm).trans (e₁.trans f), ?_⟩
  intro m₁ hm₁ m₂
  have hm₂ : m₂ ∈ MMP.toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ))
      (((⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin r → ℤ))) : Set (ℝ ⊗[ℤ] (Fin r → ℤ)))) := by
    rw [toricMonoid_bot]; trivial
  have hx₂ : ℓ.symm (AddMonoidAlgebra.single m₂ 1) = chiOf _ m₂ hm₂ := by
    rw [AlgEquiv.symm_apply_eq]
    exact ((hℓ _).trans (coe_chiOf _ _ _)).symm
  have hc : (Algebra.TensorProduct.congr (AlgEquiv.refl (R := k)
        (A₁ := MMP.supportedSubalgebra k (MMP.toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))))) ℓ).symm
      (chiOf _ m₁ hm₁ ⊗ₜ[k] AddMonoidAlgebra.single m₂ (1 : k)) =
      chiOf _ m₁ hm₁ ⊗ₜ[k] chiOf _ m₂ hm₂ := by
    rw [AlgEquiv.symm_apply_eq, Algebra.TensorProduct.congr_apply]
    simp [hℓ, coe_chiOf]
  have h' : ((e₁ (chiOf _ m₁ hm₁ ⊗ₜ[k] chiOf _ m₂ hm₂)) : AddMonoidAlgebra k
      (Module.Dual ℤ N × Module.Dual ℤ (Fin r → ℤ))) = AddMonoidAlgebra.single (m₁, m₂) 1 :=
    he₁ m₁ hm₁ m₂ hm₂
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hc, hf, h']
  simp [AddMonoidAlgebra.of', AddMonoidAlgebra.domCongr_single]

end ToricRing

/-! ### From schemes to rings: the bridge -/

section Bridge

/-- The ring homomorphism `R → Γ(P, ⊤)` attached to a morphism `P ⟶ Spec R`. -/
private noncomputable def ringOf {P : Scheme.{u}} {R : Type u} [CommRing R]
    (f : P ⟶ Spec (.of R)) : R →+* Γ(P, ⊤) :=
  (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop))

private theorem ringOf_comp {P Q : Scheme.{u}} {R : Type u} [CommRing R] (h : P ⟶ Q)
    (f : Q ⟶ Spec (.of R)) :
    ringOf (h ≫ f) = (CommRingCat.Hom.hom h.appTop).comp (ringOf f) := by
  refine RingHom.ext fun x => ?_
  rfl

variable {k : Type u} [Field k]

private theorem commutes_appTop {Y Y' : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    (s' : Y' ⟶ Spec (.of k)) (h : Y ⟶ Y') (hs : h ≫ s' = s) (x : k) :
    h.appTop.hom (ringOf s' x) = ringOf s x := by
  rw [← hs, ringOf_comp]
  rfl

private theorem bridge {T A₀ V₂ W : Scheme.{u}} [IsAffine T] [IsAffine A₀] [IsAffine V₂]
    [IsAffine W]
    (sT : T ⟶ Spec (.of k)) (sA : A₀ ⟶ Spec (.of k)) (sV : V₂ ⟶ Spec (.of k))
    (sW : W ⟶ Spec (.of k)) (xφ : T ⟶ A₀) (z₂ : V₂ ⟶ A₀) (hxφ : xφ ≫ sA = sT) (hz : z₂ ≫ sA = sV)
    (a : W ⟶ T) (v : W ⟶ V₂) (hav : a ≫ xφ = v ≫ z₂) (haW : a ≫ sT = sW) (hvW : v ≫ sV = sW)
    [Etale (pullback.lift a v hav)]
    {d : ℕ} (ρ : MvPolynomial (Fin d) Γ(A₀, ⊤) →+* Γ(V₂, ⊤)) (hρ : ρ.Etale)
    (hρC : ∀ r, ρ (MvPolynomial.C r) = z₂.appTop r) (cc : Fin d → Γ(A₀, ⊤))
    (y : Fin d → Γ(V₂, ⊤)ˣ)
    (hy : ∀ l, (y l : Γ(V₂, ⊤)) = ρ (MvPolynomial.X l) + z₂.appTop (cc l)) :
    letI : Algebra k Γ(T, ⊤) := (ringOf sT).toAlgebra
    letI : Algebra k Γ(W, ⊤) := (ringOf sW).toAlgebra
    letI : Algebra k Γ(V₂, ⊤) := (ringOf sV).toAlgebra
    ∃ Φ : Γ(T, ⊤) ⊗[k] AddMonoidAlgebra k (Mon d) →ₐ[k] Γ(W, ⊤),
      Φ.toRingHom.Etale ∧ (∀ s, Φ (s ⊗ₜ 1) = a.appTop s) ∧
        (∀ ℓ, Φ (1 ⊗ₜ ℓ) = v.appTop (lamOf k y ℓ)) := by
  classical
  letI : Algebra k Γ(T, ⊤) := (ringOf sT).toAlgebra
  letI : Algebra k Γ(A₀, ⊤) := (ringOf sA).toAlgebra
  letI : Algebra k Γ(V₂, ⊤) := (ringOf sV).toAlgebra
  letI : Algebra k Γ(W, ⊤) := (ringOf sW).toAlgebra
  let P := pullback xφ z₂
  let sP : P ⟶ Spec (.of k) := pullback.fst xφ z₂ ≫ sT
  letI : Algebra k Γ(P, ⊤) := (ringOf sP).toAlgebra
  let rS : Γ(A₀, ⊤) →ₐ[k] Γ(T, ⊤) :=
    { toRingHom := xφ.appTop.hom, commutes' := commutes_appTop sT sA xφ hxφ }
  let rA : Γ(A₀, ⊤) →ₐ[k] Γ(V₂, ⊤) :=
    { toRingHom := z₂.appTop.hom, commutes' := commutes_appTop sV sA z₂ hz }
  let sC : Γ(T, ⊤) →ₐ[k] Γ(P, ⊤) :=
    { toRingHom := (pullback.fst xφ z₂).appTop.hom,
      commutes' := commutes_appTop sP sT (pullback.fst xφ z₂) rfl }
  let aC : Γ(V₂, ⊤) →ₐ[k] Γ(P, ⊤) :=
    { toRingHom := (pullback.snd xφ z₂).appTop.hom,
      commutes' := commutes_appTop sP sV (pullback.snd xφ z₂)
        (by simp only [sP]; rw [← hz, ← hxφ, ← Category.assoc, ← Category.assoc,
          pullback.condition]) }
  have hpo : IsPushout (CommRingCat.ofHom rS.toRingHom) (CommRingCat.ofHom rA.toRingHom)
      (CommRingCat.ofHom sC.toRingHom) (CommRingCat.ofHom aC.toRingHom) :=
    isPushout_appTop_of_isPullback (IsPullback.of_hasPullback xφ z₂)
  have hκ := etale_laurent_pushout rS rA sC aC hpo ρ hρ hρC cc y hy
  let pl := pullback.lift a v hav
  have hpl : pl.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) pl ‹_›
  let plA : Γ(P, ⊤) →ₐ[k] Γ(W, ⊤) :=
    { toRingHom := pl.appTop.hom,
      commutes' := commutes_appTop sW sP pl (by
        simp only [sP, pl]; rw [pullback.lift_fst_assoc, haW]) }
  refine ⟨plA.comp (Algebra.TensorProduct.lift sC (aC.comp (lamOf k y))
    (fun _ _ => Commute.all _ _)), ?_, ?_, ?_⟩
  · exact RingHom.Etale.stableUnderComposition _ _ hκ hpl
  · intro s
    show pl.appTop.hom (Algebra.TensorProduct.lift sC (aC.comp (lamOf k y))
      (fun _ _ => Commute.all _ _) (s ⊗ₜ 1)) = _
    simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    show pl.appTop.hom ((pullback.fst xφ z₂).appTop.hom s) = a.appTop.hom s
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_fst]
  · intro ℓ
    show pl.appTop.hom (Algebra.TensorProduct.lift sC (aC.comp (lamOf k y))
      (fun _ _ => Commute.all _ _) (1 ⊗ₜ ℓ)) = _
    simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    show pl.appTop.hom ((pullback.snd xφ z₂).appTop.hom (lamOf k y ℓ)) =
      v.appTop.hom (lamOf k y ℓ)
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_snd]

end Bridge

/-! ### Étale coordinates -/

section Chart

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Ring-level étale coordinates of a smooth morphism to an affine scheme, near a given point. -/
private theorem exists_etale_ring {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [Smooth f] (x : X)
    (O : X.Opens) (hxO : x ∈ O) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (_ : U ≤ O) (d : ℕ)
      (g : MvPolynomial (Fin d) Γ(S, ⊤) →+* Γ(X, U)),
      g.Etale ∧ g.comp MvPolynomial.C = (f.appLE ⊤ U le_top).hom := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUO⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxO O.isOpen
  have hUV : U ≤ f ⁻¹ᵁ ⊤ := le_top
  have := f.finitePresentation_appLE (isAffineOpen_top S) hU hUV
  algebraize [(f.appLE ⊤ U hUV).hom]
  have H : (f.stalkMap x).hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, f.smoothLocus_eq_top]; trivial
  have : Algebra.IsSmoothAt _ _ :=
    (formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top S) U hU hUV hxU).mp H
  obtain ⟨r, hrx, hr⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth Γ(S, ⊤)
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hxr : x ∈ X.basicOpen r := by
    rwa [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
      ← hU.fromSpec_preimage_basicOpen, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
      IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec] at hrx
  have := hU.isLocalization_basicOpen r
  have hle : X.basicOpen r ≤ f ⁻¹ᵁ ⊤ := le_top
  have hstd : (f.appLE ⊤ (X.basicOpen r) hle).hom.IsStandardSmooth := by
    rw [← RingHom.isStandardSmooth_algebraMap] at hr
    convert
      RingHom.isStandardSmooth_respectsIso.1 _
        (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv hr
    ext
    dsimp
    simp only [IsScalarTower.algebraMap_apply Γ(S, ⊤) Γ(X, U) (Localization _),
      IsLocalization.map_eq]
    simp only [RingHom.algebraMap_toAlgebra, RingHomCompTriple.comp_apply,
      ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
  obtain ⟨d, g, hgC, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hstd
  refine ⟨_, hU.basicOpen r, hxr, (X.basicOpen_le r).trans hUO, d, g, hg, hgC⟩

private theorem exists_basicOpen_units {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hxU : x ∈ U) {R : Type u} [CommRing R] {d : ℕ}
    (g : MvPolynomial (Fin d) R →+* Γ(X, U)) :
    ∃ (c : Fin d → R) (V₂ : X.Opens) (_ : IsAffineOpen V₂) (_ : x ∈ V₂) (hle : V₂ ≤ U),
      ((X.presheaf.map (homOfLE hle).op).hom).Etale ∧
      ∀ l, IsUnit ((X.presheaf.map (homOfLE hle).op).hom
        (g (MvPolynomial.X l + MvPolynomial.C (c l)))) := by
  classical
  have hc : ∀ l : Fin d, ∃ c : R, x ∈ X.basicOpen (g (MvPolynomial.X l + MvPolynomial.C c)) := by
    intro l
    by_cases hl : x ∈ X.basicOpen (g (MvPolynomial.X l))
    · exact ⟨0, by simpa using hl⟩
    · refine ⟨1, ?_⟩
      rw [Scheme.mem_basicOpen X _ x hxU] at hl ⊢
      have hnu : ¬ IsUnit ((X.presheaf.germ U x hxU).hom (g (MvPolynomial.X l))) := hl
      have : (X.presheaf.germ U x hxU).hom (g (MvPolynomial.X l + MvPolynomial.C 1)) =
          (X.presheaf.germ U x hxU).hom (g (MvPolynomial.X l)) + 1 := by simp
      rw [this]
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self
        (-((X.presheaf.germ U x hxU).hom (g (MvPolynomial.X l)))) with h | h
      · exact absurd (by simpa using h) hnu
      · simpa [add_comm] using h
  choose c hc using hc
  set r : Γ(X, U) := ∏ l, g (MvPolynomial.X l + MvPolynomial.C (c l)) with hr
  have hxr : x ∈ X.basicOpen r := by
    refine Finset.prod_induction _ (fun f => x ∈ X.basicOpen f) ?_ ?_ ?_
    · intro f f' hf hf'
      rw [Scheme.basicOpen_mul]; exact ⟨hf, hf'⟩
    · rw [Scheme.basicOpen_one]; trivial
    · intro l _; exact hc l
  have hle : X.basicOpen r ≤ U := X.basicOpen_le r
  haveI := hU.isLocalization_basicOpen r
  refine ⟨c, X.basicOpen r, hU.basicOpen r, hxr, hle, ?_, fun l => ?_⟩
  · have := Algebra.Etale.of_isLocalizationAway (R := Γ(X, U)) (A := Γ(X, X.basicOpen r)) r
    exact this
  · have hu : IsUnit ((X.presheaf.map (homOfLE hle).op).hom r) :=
      RingedSpace.isUnit_res_basicOpen X.toRingedSpace r
    have hu2 : IsUnit (∏ l, (X.presheaf.map (homOfLE hle).op).hom
        (g (MvPolynomial.X l + MvPolynomial.C (c l)))) := by
      rw [← map_prod]; exact hu
    exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun l => (X.presheaf.map (homOfLE hle).op).hom
        (g (MvPolynomial.X l + MvPolynomial.C (c l)))) (Finset.mem_univ l)) hu2

/-- The restriction isomorphism `Γ(V, V₂) ≅ Γ(V₂, ⊤)`. -/
private noncomputable abbrev resIso {V : Scheme.{u}} (V₂ : V.Opens) :
    Γ(V, V₂) ⟶ Γ(V₂.toScheme, ⊤) :=
  V₂.ι.appLE V₂ ⊤ (by rw [Scheme.Opens.ι_preimage_self])

private instance {V : Scheme.{u}} (V₂ : V.Opens) : IsIso (resIso V₂) := by
  unfold resIso; infer_instance

private theorem appTop_ι_comp {V A₀ : Scheme.{u}} (V₂ : V.Opens) (Z : V ⟶ A₀) :
    (V₂.ι ≫ Z).appTop = Z.appLE ⊤ V₂ le_top ≫ resIso V₂ := by
  rw [resIso]
  have h := Scheme.Hom.appLE_comp_appLE V₂.ι Z ⊤ V₂ ⊤ le_top
    (by rw [Scheme.Opens.ι_preimage_self])
  have h2 : (V₂.ι ≫ Z).appLE ⊤ ⊤ le_top = (V₂.ι ≫ Z).appTop := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact (congrArg (fun m => Scheme.Hom.app (V₂.ι ≫ Z) ⊤ ≫ m)
      (CategoryTheory.Functor.map_id (↑V₂ : Scheme).presheaf (Opposite.op ⊤))).trans
        (Category.comp_id (Scheme.Hom.app (V₂.ι ≫ Z) ⊤))
  exact h2.symm.trans h.symm

private theorem exists_etale_chart {V A₀ : Scheme.{u}} [IsAffine V] [IsAffine A₀] (Z : V ⟶ A₀)
    [Smooth Z] (b' : V) (O : V.Opens) (hbO : b' ∈ O) :
    ∃ (V₂ : V.Opens) (_ : IsAffineOpen V₂) (_ : b' ∈ V₂) (_ : V₂ ≤ O) (d : ℕ)
      (ρ : MvPolynomial (Fin d) Γ(A₀, ⊤) →+* Γ(V₂.toScheme, ⊤)) (_ : ρ.Etale)
      (cc : Fin d → Γ(A₀, ⊤)) (y : Fin d → Γ(V₂.toScheme, ⊤)ˣ),
      (∀ r, ρ (MvPolynomial.C r) = (V₂.ι ≫ Z).appTop r) ∧
        ∀ l, (y l : Γ(V₂.toScheme, ⊤)) =
          ρ (MvPolynomial.X l) + (V₂.ι ≫ Z).appTop (cc l) := by
  obtain ⟨U, hU, hbU, hUO, d, g, hgE, hgC⟩ := exists_etale_ring Z b' O hbO
  obtain ⟨c, V₂, hV₂, hbV, hle, hEt, hunit⟩ := exists_basicOpen_units hU hbU g
  let res : Γ(V, U) →+* Γ(V, V₂) := (V.presheaf.map (homOfLE hle).op).hom
  let eE : Γ(V, V₂) ≃+* Γ(V₂.toScheme, ⊤) := (asIso (resIso V₂)).commRingCatIsoToRingEquiv
  have hρ : (eE.toRingHom.comp (res.comp g)).Etale :=
    RingHom.Etale.respectsIso.1 _ eE (RingHom.Etale.stableUnderComposition _ _ hgE hEt)
  have hC : ∀ r, eE (res (g (MvPolynomial.C r))) = (V₂.ι ≫ Z).appTop r := by
    intro r
    have h1 : g (MvPolynomial.C r) = Z.appLE ⊤ U le_top r := congrArg (fun f => f r) hgC
    rw [h1, appTop_ι_comp]
    have h2 : res (Z.appLE ⊤ U le_top r) = Z.appLE ⊤ V₂ le_top r :=
      congrArg (fun f => f r) (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map Z le_top
        (homOfLE hle).op))
    rw [h2]
    rfl
  refine ⟨V₂, hV₂, hbV, hle.trans hUO, d, eE.toRingHom.comp (res.comp g), hρ, c,
    fun l => Units.map eE.toMonoidHom (hunit l).unit, hC, fun l => ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, RingHom.coe_comp,
    Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_add]
  show eE (res (g (MvPolynomial.X l)) + res (g (MvPolynomial.C (c l)))) =
    eE (res (g (MvPolynomial.X l))) + _
  rw [map_add, hC]

end Chart

/-! ### The toric model of a chart -/

section ToricModel

private theorem appTop_specMap_inv {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv a) =
      (Scheme.ΓSpecIso (.of S)).inv (f a) :=
  (congrArg (fun g => g a) (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)))).symm

variable (k : Type u) [Field k] {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  {n : ℕ}

/-- The morphism `X_σ → 𝔸^n` of a toroidal chart. -/
private noncomputable def chartXφ (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ ⟶
      𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hmaps ≫
      AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) =>
          (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            rw [AddMonoidAlgebra.coeff_single]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j.down⟩)

private theorem chartXφ_over (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    chartXφ k σ φ hmaps ≫ 𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k) =
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)))) := by
  unfold chartXφ
  rw [Category.assoc, AffineSpace.homOfVector_over]
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp

end ToricModel

/-! ### Morphisms from an affine scheme to an affine spectrum -/

section MkHom

/-- The morphism `P ⟶ Spec R` attached to a ring homomorphism `R → Γ(P, ⊤)`. -/
private noncomputable def mkHom {P : Scheme.{u}} {R : Type u} [CommRing R]
    (r : R →+* Γ(P, ⊤)) : P ⟶ Spec (.of R) :=
  P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom r)

private theorem ringOf_mkHom {P : Scheme.{u}} {R : Type u} [CommRing R]
    (r : R →+* Γ(P, ⊤)) : ringOf (mkHom r) = r := by
  ext x
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom r)
  simp only [ringOf, mkHom, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
  have h2 := congrArg (fun f => f ((Scheme.ΓSpecIso (.of R)).inv x))
    (congrArg CommRingCat.Hom.hom this)
  simpa using h2

private theorem hom_ext_spec {P : Scheme.{u}} {R : Type u} [CommRing R] {f g : P ⟶ Spec (.of R)}
    (h : ringOf f = ringOf g) : f = g := by
  apply ext_to_Spec
  ext x
  exact RingHom.congr_fun h x

private theorem ringOf_comp_specMap {P : Scheme.{u}} {R R' : Type u} [CommRing R] [CommRing R']
    (h : P ⟶ Spec (.of R')) (f : R →+* R') :
    ringOf (h ≫ Spec.map (CommRingCat.ofHom f)) = (ringOf h).comp f := by
  refine RingHom.ext fun x => ?_
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  have h2 : (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      (Scheme.ΓSpecIso (.of R')).inv (f x) :=
    (congrArg (fun g => g x) (congrArg CommRingCat.Hom.hom this)).symm
  show h.appTop ((Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv x)) = _
  rw [h2]
  rfl

private theorem etale_mkHom {P : Scheme.{u}} [IsAffine P] {R : Type u} [CommRing R]
    (r : R →+* Γ(P, ⊤)) (hr : r.Etale) : Etale (mkHom r) := by
  have : Etale (Spec.map (CommRingCat.ofHom r)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]; exact hr
  unfold mkHom
  infer_instance

end MkHom

end AbsChartC

set_option maxHeartbeats 4000000 in
/-- **Toric charts of weakly semistable morphisms** (the toric part of the absolute chart): at a
closed point `x` of `X` there are a lattice `Ñ` with a weakly semistable cone `(σ̃, φ̃)`, a normal
variety `W` and étale morphisms `g : W ⟶ X`, `c : W ⟶ X_σ̃` (over `k`) with `x ∈ g(W)`. -/
private theorem exists_toric_chart {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hf : IsWeaklySemistable sB DB f) {x : X} (hx : x ∈ closedPoints X) :
    ∃ (Ñ : Type) (_ : AddCommGroup Ñ) (_ : Module.Free ℤ Ñ) (_ : Module.Finite ℤ Ñ) (n : ℕ)
      (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (φ : Ñ →ₗ[ℤ] (Fin n → ℤ)),
      PointedCone.IsRationalPolyhedral σ ∧ (σ : ConvexCone ℝ (ℝ ⊗[ℤ] Ñ)).Salient ∧
      PointedCone.IsWeaklySemistable
        (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) σ φ ∧
      ∃ (W : Scheme.{u}) (g : W ⟶ X)
        (c : W ⟶ affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ))),
        Mori.IsNormalVariety k (g ≫ f ≫ sB) ∧ Etale g ∧ Etale c ∧
        c ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)
            (σ : Set (ℝ ⊗[ℤ] Ñ)))))) = g ≫ f ≫ sB ∧
        x ∈ Set.range g.base := by
  classical
  obtain ⟨c, hc⟩ := hf x hx
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  have ch := c.isSNCChart
  haveI : IsAffine c.V := ch.isAffine
  haveI : Etale c.q := ch.etale
  haveI : IsIntegral c.V := ch.isVariety.toIsIntegral
  have hZ : Smooth (AffineSpace.homOfVector (c.q ≫ sB)
      fun j : ULift.{u} (Fin c.n) => c.z j.down) := ch.smooth
  have hb'O : c.b' ∈ (⊤ : c.V.Opens) := trivial
  -- étale coordinates of `z` near `b'`
  obtain ⟨V₂, hV₂, hb'V₂, -, d, ρ, hρ, cc, yy, hρC, hyy⟩ :=
    AbsChartC.exists_etale_chart (AffineSpace.homOfVector (c.q ≫ sB)
      fun j : ULift.{u} (Fin c.n) => c.z j.down) c.b' ⊤ hb'O
  haveI : IsAffine V₂.toScheme := hV₂
  haveI : Nonempty V₂.toScheme := ⟨⟨c.b', hb'V₂⟩⟩
  haveI : IsIntegral V₂.toScheme := isIntegral_of_isOpenImmersion V₂.ι
  haveI : IsDomain Γ(V₂.toScheme, ⊤) := inferInstance
  -- an affine open neighbourhood `W` of `w`
  have hwO : c.w ∈ (c.p ≫ pullback.snd f c.q) ⁻¹ᵁ V₂ := by
    show (c.p ≫ pullback.snd f c.q).base c.w ∈ V₂
    rw [c.snd_apply]; exact hb'V₂
  obtain ⟨W, hW, hwW, hWO⟩ := exists_isAffineOpen_mem_and_subset hwO
  have hWO' : W ≤ (c.p ≫ pullback.snd f c.q) ⁻¹ᵁ V₂ := hWO
  haveI : IsAffine W.toScheme := hW
  haveI : Nonempty W.toScheme := ⟨⟨c.w, hwW⟩⟩
  -- the morphisms
  let Xφ := AbsChartC.chartXφ k c.σ c.φ c.mapsTo
  let Zc : c.V ⟶ 𝔸(ULift.{u} (Fin c.n); Spec (.of k)) :=
    AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) => c.z j.down
  let cc' : c.W ⟶ pullback Xφ Zc := c.c
  have hcc_et : Etale cc' := c.etale_c
  have hcc_snd : cc' ≫ pullback.snd Xφ Zc = c.p ≫ pullback.snd f c.q := c.c_snd
  let a : W.toScheme ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)) :=
    W.ι ≫ cc' ≫ pullback.fst Xφ Zc
  let v₀ : W.toScheme ⟶ c.V := W.ι ≫ c.p ≫ pullback.snd f c.q
  have hrange : Set.range v₀.base ⊆ Set.range V₂.ι.base := by
    rintro _ ⟨w', rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hWO' w'.2
  let v : W.toScheme ⟶ V₂.toScheme := IsOpenImmersion.lift V₂.ι v₀ hrange
  have hv : v ≫ V₂.ι = v₀ := IsOpenImmersion.lift_fac _ _ _
  have hav : a ≫ Xφ = v ≫ (V₂.ι ≫ Zc) := by
    rw [← Category.assoc v, hv]
    simp only [a, v₀, Category.assoc]
    rw [pullback.condition, ← Category.assoc cc', hcc_snd]
    simp only [Category.assoc]
  -- étaleness of the induced morphism to `X_σ ×_{𝔸^n} V₂`
  let m : pullback Xφ (V₂.ι ≫ Zc) ⟶ pullback Xφ Zc :=
    pullback.lift (pullback.fst Xφ (V₂.ι ≫ Zc)) (pullback.snd Xφ (V₂.ι ≫ Zc) ≫ V₂.ι)
      (by rw [pullback.condition, Category.assoc])
  have hm1 : m ≫ pullback.fst Xφ Zc = pullback.fst Xφ (V₂.ι ≫ Zc) := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd Xφ Zc = pullback.snd Xφ (V₂.ι ≫ Zc) ≫ V₂.ι := pullback.lift_snd _ _ _
  have hright : IsPullback (pullback.snd Xφ (V₂.ι ≫ Zc)) m V₂.ι (pullback.snd Xφ Zc) := by
    have hbig : IsPullback (m ≫ pullback.fst Xφ Zc) (pullback.snd Xφ (V₂.ι ≫ Zc)) Xφ
        (V₂.ι ≫ Zc) := by
      rw [hm1]; exact IsPullback.of_hasPullback Xφ (V₂.ι ≫ Zc)
    exact (IsPullback.of_right hbig hm2 (IsPullback.of_hasPullback Xφ Zc)).flip
  haveI : IsOpenImmersion m :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hright inferInstance
  have hlm : pullback.lift a v hav ≫ m = W.ι ≫ cc' := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm1, pullback.lift_fst]; simp [a]
    · rw [Category.assoc, hm2, ← Category.assoc, pullback.lift_snd, hv]
      simp only [v₀, Category.assoc, hcc_snd]
  haveI : Etale (pullback.lift a v hav ≫ m) := by rw [hlm]; infer_instance
  haveI : Etale (pullback.lift a v hav) := Etale.of_comp (pullback.lift a v hav) m
  -- the structure morphisms
  let sT : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))))))
  let g : W.toScheme ⟶ X := W.ι ≫ c.p ≫ pullback.fst f c.q
  have hxφ : Xφ ≫ 𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k) = sT :=
    AbsChartC.chartXφ_over k _ _ _
  have hZA : Zc ≫ 𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k) = c.q ≫ sB :=
    AffineSpace.homOfVector_over _ _
  have hgf : g ≫ f = v₀ ≫ c.q := by
    simp only [g, v₀, Category.assoc]
    rw [pullback.condition]
  have haW : a ≫ sT = g ≫ f ≫ sB := by
    rw [← Category.assoc g, hgf, ← hxφ]
    simp only [a, v₀, Category.assoc]
    rw [pullback.condition_assoc, ← Category.assoc cc', hcc_snd, Category.assoc, hZA]
  have hvW : v ≫ (V₂.ι ≫ c.q ≫ sB) = g ≫ f ≫ sB := by
    rw [← Category.assoc g, hgf, ← hv]
    simp only [Category.assoc]
  haveI : IsAffine (affineToricVariety k ℝ
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
    inferInstance
  letI : Algebra k Γ(affineToricVariety k ℝ
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)), ⊤) :=
    (AbsChartC.ringOf sT).toAlgebra
  letI : Algebra k Γ(W.toScheme, ⊤) := (AbsChartC.ringOf (g ≫ f ≫ sB)).toAlgebra
  letI : Algebra k Γ(V₂.toScheme, ⊤) := (AbsChartC.ringOf (V₂.ι ≫ c.q ≫ sB)).toAlgebra
  obtain ⟨Φ₀, hΦ₀et, hΦ₀a, hΦ₀v⟩ := AbsChartC.bridge (k := k) sT
    (𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k)) (V₂.ι ≫ c.q ≫ sB) (g ≫ f ≫ sB)
    Xφ (V₂.ι ≫ Zc) hxφ (by rw [Category.assoc, hZA]) a v hav haW hvW ρ hρ hρC cc yy hyy
  -- the cone and the toric ring
  obtain ⟨hrp, hsal, hws⟩ := AbsChartC.coneProd_ws d c.isRationalPolyhedral c.salient hc
  obtain ⟨Θ, -⟩ := AbsChartC.exists_algEquiv_toric k d c.σ
  let eΓ : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) ≃ₐ[k]
      Γ(affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)), ⊤) :=
    AlgEquiv.ofRingEquiv
      (f := (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).symm.commRingCatIsoToRingEquiv)
      (fun x => (AbsChartC.appTop_specMap_inv (algebraMap k _) x).symm)
  let ΦK := (Φ₀.comp (Algebra.TensorProduct.congr eΓ AlgEquiv.refl).toAlgHom).comp
    Θ.symm.toAlgHom
  have hΦKet : ΦK.toRingHom.Etale :=
    RingHom.Etale.respectsIso.2 _ Θ.symm.toRingEquiv
      (RingHom.Etale.respectsIso.2 _ (Algebra.TensorProduct.congr eΓ AlgEquiv.refl).toRingEquiv
        hΦ₀et)
  let c' := AbsChartC.mkHom ΦK.toRingHom
  refine ⟨c.N × (Fin d → ℤ), inferInstance, inferInstance, inferInstance, c.n,
    AbsChartC.coneProd d c.σ, c.φ ∘ₗ LinearMap.fst ℤ c.N (Fin d → ℤ), hrp, hsal, hws,
    W.toScheme, g, c', ?_, ?_, ?_, ?_, ?_⟩
  · have hgs : g ≫ f ≫ sB = W.ι ≫ (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) := by
      rw [← Category.assoc g, hgf]
      simp only [v₀, Category.assoc]
    rw [hgs]
    haveI hnT : IsNormal (affineToricVariety k ℝ
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
      PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id
        c.isRationalPolyhedral c.salient
    haveI : Smooth (pullback.fst Xφ Zc) :=
      MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback Xφ Zc).flip hZ
    haveI : IsNormal (pullback Xφ Zc) := isNormal_of_smooth (pullback.fst Xφ Zc)
    haveI : IsNormal c.W := isNormal_of_etale cc'
    have hvar := c.isVariety
    haveI := hvar.toIsIntegral
    haveI := hvar.toIsSeparated
    haveI := hvar.toLocallyOfFiniteType
    haveI : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    unfold Mori.IsNormalVariety
    exact ⟨(Mori.isVariety_iff k _).2 ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      isNormal_open W⟩
  · show Etale (W.ι ≫ c.p ≫ pullback.fst f c.q)
    haveI := c.etale_p
    infer_instance
  · exact AbsChartC.etale_mkHom _ hΦKet
  · apply AbsChartC.hom_ext_spec
    rw [AbsChartC.ringOf_comp_specMap, AbsChartC.ringOf_mkHom]
    exact RingHom.ext fun x => ΦK.commutes x
  · exact ⟨⟨c.w, hwW⟩, c.fst_apply⟩

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

section ToricForm

variable {k : Type u} [Field k] {M : Type u} {N : Type} [AddCommGroup M] [AddCommGroup N]
  [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
  {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}

include p in
private theorem free_of_isPerfPair_aux : Module.Free ℤ M ∧ Module.Finite ℤ M := by
  exact ⟨Module.Free.of_equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm,
    Module.Finite.equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm⟩

include p in
private theorem isAddTorsionFree_aux : IsAddTorsionFree M := by
  haveI : Module.Free ℤ M := (free_of_isPerfPair_aux p).1
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

/-- The function field of `X_σ` is a `k[M]`-algebra extending `k[P_σ] → k(X_σ)`. -/
private theorem exists_ringHom_functionField_aux (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))] :
    ∃ ε : AddMonoidAlgebra k M →+*
        (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField,
      ∀ f : supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))),
        ε (f : AddMonoidAlgebra k M) =
          ((affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).presheaf.germ ⊤
              (genericPoint (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
              (TopologicalSpace.Opens.mem_top _)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))).inv.hom f) := by
  classical
  obtain ⟨hfree, hfinite⟩ := free_of_isPerfPair_aux p
  haveI := hfree
  haveI := hfinite
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  set R := supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))) with hR
  let toFF : R →+* (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    ((affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).presheaf.germ ⊤
      (genericPoint (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
      (TopologicalSpace.Opens.mem_top _)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  letI : Algebra R (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    toFF.toAlgebra
  haveI : IsFractionRing R (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField := by
    haveI : IsDomain (CommRingCat.of R) := ‹IsDomain R›
    exact AlgebraicGeometry.functionField_isFractionRing_of_affine (CommRingCat.of R)
  haveI := PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ
    hσs k (FractionRing (AddMonoidAlgebra k M))
  let e : FractionRing (AddMonoidAlgebra k M) ≃ₐ[R]
      (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    IsLocalization.algEquiv (nonZeroDivisors R) _ _
  refine ⟨(RingHomClass.toRingHom e).comp (algebraMap (AddMonoidAlgebra k M)
    (FractionRing (AddMonoidAlgebra k M))), fun f => ?_⟩
  exact e.commutes f

/-- **A nonzero rational form of order zero on an affine toric variety.** For a weakly
semistable cone `(σ, φ)`, the rational `1`-canonical form `χ^ψ θ` is nonzero and has order `0`
along every prime divisor of `X_σ`. -/
private theorem exists_form_ordForm_zero (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) {n : ℕ} {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ)
    [IsIntegral (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))] :
    ∃ θ : RationalPluriForms (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))) :
          affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)) ⟶ Spec (.of k)) (Module.finrank ℤ N) 1,
      θ ≠ 0 ∧ ∀ Γ : Mori.PrimeDivisor (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))),
        Γ.ordForm θ = 0 := by
  classical
  obtain ⟨hfree, hfinite⟩ := free_of_isPerfPair_aux p
  haveI := hfree
  haveI := hfinite
  haveI : IsAddTorsionFree M := isAddTorsionFree_aux p
  haveI hnormal : IsNormal (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k p hσ hσs
  obtain ⟨ε, hε⟩ := exists_ringHom_functionField_aux p hσ hσs (k := k)
  obtain ⟨D, hD, -⟩ := PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor
    (k := k) p hσ hσs
  let bN := Module.Free.chooseBasis ℤ N
  let b0 : Module.Basis (Module.Free.ChooseBasisIndex ℤ N) ℤ M :=
    bN.dualBasis.map p.toPerfPair.symm
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ N) = Module.finrank ℤ N :=
    (Module.finrank_eq_card_chooseBasisIndex ℤ N).symm
  let b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ M :=
    b0.reindex (Fintype.equivFinOfCardEq hcard)
  letI sX : affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
      (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))))))
  letI := Mori.functionFieldAlgebra sX
  letI := ε.toAlgebra
  have hθ := PointedCone.IsRationalPolyhedral.hasDivisor_logForm p hσ hσs
    (fun f => hε f) b D hD
  obtain ⟨ψ, hψ⟩ := (LinearMap.IsPerfPair.bijective_left p).2 (boundaryMonomialExponent φ)
  have hunit : IsUnit (AddMonoidAlgebra.of' k M ψ) := by
    rw [AddMonoidAlgebra.of'_apply]
    exact isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-ψ) 1, by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
        ← AddMonoidAlgebra.one_def]⟩
  have hχ0 : ε (AddMonoidAlgebra.of' k M ψ) ≠ 0 := (hunit.map ε).ne_zero
  refine ⟨Mori.RationalTopForms.toPluriForms sX
    (ε (AddMonoidAlgebra.of' k M ψ) •
      logForm k (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField ⇑b), ?_, fun Γ => ?_⟩
  · refine toPluriForms_ne_zero' ?_
    exact smul_ne_zero hχ0 hθ.1
  · exact PointedCone.IsWeaklySemistable.ordForm_toPluriForms_smul_logForm hws hσ hσs hψ ε
      hε b Γ

end ToricForm

/-- **Ratio of two rational forms.** On a normal variety `W` of dimension `n` over a perfect field,
for nonzero rational forms `τ` (of degree `m`) and `ω` (of degree `1`), there is a nonzero rational
function `ρ` with `ord_Γ(τ) = ord_Γ(ρ) + m · ord_Γ(ω)` for every prime divisor `Γ`. The two
structure morphisms are allowed to differ by an equality, so that forms obtained by pulling back
along different étale morphisms can be compared. -/
private theorem exists_ord_ratio {k : Type u} [Field k] [PerfectField k] {W : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] {s₁ s₂ : W ⟶ Spec (.of k)} (h : s₁ = s₂)
    [LocallyOfFiniteType s₁] {n : ℕ} (hn : topologicalKrullDim W = n) {m : ℤ}
    (τ : RationalPluriForms s₁ n m) (hτ : τ ≠ 0) (ω : RationalPluriForms s₂ n 1) (hω : ω ≠ 0) :
    ∃ ρ : W.functionField, ρ ≠ 0 ∧ ∀ Γ : Mori.PrimeDivisor W,
      Γ.ordForm τ = W.ord ρ Γ.genericPoint + m * Γ.ordForm ω := by
  subst h
  letI := functionFieldAlgebra s₁
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := s₁) hn
  obtain ⟨b⟩ := MMP.Fourfold.exists_basis_topForms (sX := s₁) hn
  have he : (ZTensorPower.basis b m).repr τ () ≠ 0 := repr_ne_zero_of_ne_zero b hτ
  have hc : (ZTensorPower.basis b 1).repr ω () ≠ 0 := repr_ne_zero_of_ne_zero b hω
  refine ⟨(ZTensorPower.basis b m).repr τ () * (((ZTensorPower.basis b 1).repr ω ()) ^ m)⁻¹,
    mul_ne_zero he (inv_ne_zero (zpow_ne_zero m hc)), fun Γ => ?_⟩
  obtain ⟨N, hN⟩ := Γ.exists_ordForm_eq_ord_add_mul hd b
  rw [hN m τ hτ, hN 1 ω hω, Scheme.ord_mul he (inv_ne_zero (zpow_ne_zero m hc)), ← zpow_neg_one,
    Mori.ord_zpow _ (zpow_ne_zero m hc), Mori.ord_zpow _ hc]
  ring

/-- **Local equation of `div τ` from an étale chart.** Let `g : W ⟶ X` and `c : W ⟶ Y` be étale
morphisms of normal varieties of dimension `n` over a perfect field, compatible with the structure
morphisms, and let `θ` be a nonzero rational `1`-canonical form on `Y` of order `0` along every
prime divisor. Then for every nonzero rational `m`-canonical form `τ` on `X` and every `z ∈ W`,
the divisor `div τ` has a local equation on a neighbourhood of `g z`. -/
private theorem exists_isLocalEquation_of_chart {k : Type u} [Field k] [PerfectField k]
    {X Y W : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    (g : W ⟶ X) [Etale g] (c : W ⟶ Y) [Etale c] (hc : c ≫ sY = g ≫ sX)
    {n : ℕ} (hnX : topologicalKrullDim X = n) (hnY : topologicalKrullDim Y = n)
    (θ : RationalPluriForms sY n 1) (hθ : θ ≠ 0) (hθ0 : ∀ Γ : Mori.PrimeDivisor Y, Γ.ordForm θ = 0)
    {m : ℤ} (τ : RationalPluriForms sX n m) (hτ : τ ≠ 0) (z : W) :
    ∃ U : X.Opens, g z ∈ U ∧ ∃ φ : (RationalFunctions X)ˣ,
      (divisorOfForm τ).IsLocalEquation U φ := by
  haveI hdg := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
  haveI hdc := (isDominant_and_topologicalKrullDim_eq_of_etale sY c).1
  have hnW : topologicalKrullDim W = n :=
    ((isDominant_and_topologicalKrullDim_eq_of_etale sX g).2).trans hnX
  haveI : LocallyOfFiniteType (g ≫ sX) := inferInstance
  have h1 : pullbackRationalPluriForms sX g τ ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_etale sX g hnX hτ
  have h2 : pullbackRationalPluriForms sY c θ ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_etale sY c hnY hθ
  obtain ⟨ρ, hρ0, hρ⟩ := exists_ord_ratio hc.symm hnW (pullbackRationalPluriForms sX g τ) h1
    (pullbackRationalPluriForms sY c θ) h2
  obtain ⟨φ, hφ⟩ := MMP.Positivity.exists_units_of_ne_zero hρ0
  refine Divisor.exists_isLocalEquation_of_etale g z (divisorOfForm τ) ⊤ trivial φ ?_
  intro Γ' Γ _ hΓ
  obtain ⟨Γ'', hΓ''⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq c Γ'
  have e1 := Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale sX g hnX τ hΓ
  have e2 := Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale sY c hnY θ hΓ''.symm
  rw [hφ, coeff_divisorOfForm, ← e1, hρ Γ', e2, hθ0, mul_zero, add_zero]

section ULiftTransport

/-- The evaluation pairing on `ULift (Module.Dual ℤ N)`, a lattice in the universe `u`. -/
private noncomputable def pU (N : Type) [AddCommGroup N] :
    ULift.{u} (Module.Dual ℤ N) →ₗ[ℤ] N →ₗ[ℤ] ℤ :=
  (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ∘ₗ ULift.moduleEquiv.toLinearMap

private lemma pU_apply (N : Type) [AddCommGroup N] (m : ULift.{u} (Module.Dual ℤ N)) (x : N) :
    pU N m x = m.down x := rfl

private instance pU_isPerfPair (N : Type) [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] :
    (pU.{u} N).IsPerfPair :=
  LinearMap.IsPerfPair.of_bijective _ (by
    have : Function.Bijective (ULift.moduleEquiv (R := ℤ) (M := Module.Dual ℤ N)) :=
      ULift.moduleEquiv.bijective
    exact this)

private lemma pairing_pU (N : Type) [AddCommGroup N] (u : ℝ ⊗[ℤ] N)
    (m : ULift.{u} (Module.Dual ℤ N)) :
    pairingBaseChange ℝ (pU.{u} N).flip u (1 ⊗ₜ m) =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
        (1 ⊗ₜ m.down) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [pU_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem mapDomain_mem_supported'' {k : Type*} [CommSemiring k] {M M' : Type*} [AddMonoid M]
    [AddMonoid M'] (f : M →+ M') (S : Set M) (T : Set M') (hf : ∀ m ∈ S, f m ∈ T)
    {x : AddMonoidAlgebra k M} (hx : x ∈ AddMonoidAlgebra.supported k k S) :
    AddMonoidAlgebra.mapDomain f x ∈ AddMonoidAlgebra.supported k k T := by
  classical
  rw [AddMonoidAlgebra.mem_supported] at hx ⊢
  intro t ht
  rw [AddMonoidAlgebra.coeff_mapDomain] at ht
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 ht))
  exact hf m (hx hm)

/-- An isomorphism `e : M ≃+ M'` carrying the submonoid `S` onto `S'` induces
`k[S] ≃ₐ[k] k[S']`. -/
private noncomputable def transportSupported' (k : Type*) [CommRing k] {M M' : Type*}
    [AddCommMonoid M] [AddCommMonoid M'] (e : M ≃+ M') (S : AddSubmonoid M) (S' : AddSubmonoid M')
    (hS : ∀ m, m ∈ S ↔ e m ∈ S') :
    supportedSubalgebra k S ≃ₐ[k] supportedSubalgebra k S' :=
  AlgEquiv.ofBijective
    (((AddMonoidAlgebra.mapDomainAlgHom k k e.toAddMonoidHom).comp
      (supportedSubalgebra k S).val).codRestrict (supportedSubalgebra k S') (fun x =>
        mapDomain_mem_supported'' e.toAddMonoidHom (S : Set M) (S' : Set M')
          (fun m hm => (hS m).1 hm) x.2))
    ⟨fun x y hxy => Subtype.ext (AddMonoidAlgebra.mapDomain_injective e.injective
        (congrArg Subtype.val hxy)), fun y => by
      refine ⟨⟨AddMonoidAlgebra.mapDomain e.symm.toAddMonoidHom (y : AddMonoidAlgebra k M'),
        mapDomain_mem_supported'' e.symm.toAddMonoidHom (S' : Set M') (S : Set M)
          (fun m' hm' => (hS _).2 (by simpa using hm')) y.2⟩, Subtype.ext ?_⟩
      show AddMonoidAlgebra.mapDomain e.toAddMonoidHom
        (AddMonoidAlgebra.mapDomain e.symm.toAddMonoidHom _) = _
      apply AddMonoidAlgebra.ext
      rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain,
        ← Finsupp.mapDomain_comp]
      have : (⇑e.toAddMonoidHom ∘ ⇑e.symm.toAddMonoidHom) = id := by ext; simp
      rw [this, Finsupp.mapDomain_id]⟩

/-- `k[P_σ] ⊆ k[ULift M]` and `k[P_σ] ⊆ k[M]` are isomorphic. -/
private noncomputable def xiRingEquiv (k : Type*) [CommRing k] {N : Type} [AddCommGroup N]
    (σ : Set (ℝ ⊗[ℤ] N)) :
    supportedSubalgebra k (toricMonoid ℝ (pU.{u} N) σ) ≃ₐ[k]
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ) :=
  transportSupported' k (ULift.moduleEquiv (R := ℤ) (M := Module.Dual ℤ N)).toAddEquiv _ _
    (fun m => by
      rw [AbsChartC.mem_toricMonoid_iff, AbsChartC.mem_toricMonoid_iff]
      refine forall₂_congr fun u _ => ?_
      rw [pairing_pU]
      rfl)

private lemma isIso_xi {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    (σ : Set (ℝ ⊗[ℤ] N)) :
    IsIso (Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k σ).toRingEquiv.toRingHom)) :=
  inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
    (xiRingEquiv.{u} k σ).toRingEquiv).hom))

private lemma xi_comp_structure {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    (σ : Set (ℝ ⊗[ℤ] N)) :
    Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k σ).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (pU.{u} N) σ)))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)))) := by
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact (xiRingEquiv.{u} k σ).commutes a

end ULiftTransport

/-- **Divisors of rational forms are Cartier on weakly semistable varieties.** Let
`f : X ⟶ B` be weakly semistable over `(B, D_B)`, with `X` a normal integral scheme of
dimension `n`, locally of finite type over a perfect field `k`. Then the divisor `div(τ)` of
every rational `m`-canonical form `τ` on `X` is Cartier. -/
@[mmp "lem_tsr_ws_form_divisor_cartier"]
public theorem IsWeaklySemistable.isCartier_divisorOfForm {k : Type u} [Field k]
    [PerfectField k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType (f ≫ sB)] (hf : IsWeaklySemistable sB DB f) {n : ℕ}
    (hn : topologicalKrullDim X = n) {m : ℤ} (τ : RationalPluriForms (f ≫ sB) n m) :
    (divisorOfForm τ).IsCartier := by
  classical
  by_cases hτ : τ = 0
  · subst hτ
    have h0 : divisorOfForm (0 : RationalPluriForms (f ≫ sB) n m) = 0 := by
      ext Γ
      exact PrimeDivisor.ordForm_zero Γ
    rw [h0]
    exact Divisor.isCartier_zero
  intro x₀
  -- a closed point in the closure of `x₀`
  obtain ⟨p, hpcl, hpclosed⟩ := (MMP.closedPoints_of_locallyOfFiniteType_field k).2.1 (f ≫ sB)
    (closure {x₀}) isClosed_closure ⟨x₀, subset_closure rfl⟩
  have hxp : x₀ ⤳ p := specializes_iff_mem_closure.2 hpcl
  obtain ⟨Ñ, _, _, _, n', σ, φ, hrp, hsal, hws, W, g, c, hWnv, hg, hc, hcomm, z, hz⟩ :=
    exists_toric_chart hf hpclosed
  haveI := hg
  haveI := hc
  obtain ⟨hvar, hWnorm⟩ := hWnv
  haveI := hvar.toIsIntegral
  haveI := hvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (g ≫ f ≫ sB)
  haveI := hWnorm
  -- the toric variety with a lattice in the universe of `k`
  obtain ⟨hMfree, hMfin⟩ := free_of_isPerfPair_aux (pU.{u} Ñ)
  haveI := hMfree
  haveI := hMfin
  haveI : IsAddTorsionFree (ULift.{u} (Module.Dual ℤ Ñ)) := isAddTorsionFree_aux (pU.{u} Ñ)
  have hws' : PointedCone.IsWeaklySemistable (pU.{u} Ñ) σ φ :=
    (AbsChartC.isWS_comp_equiv (ULift.moduleEquiv (R := ℤ) (M := Module.Dual ℤ Ñ))
      (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) σ φ).2 hws
  let Y := affineToricVariety k ℝ (pU.{u} Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ))
  let sY : Y ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
    (toricMonoid ℝ (pU.{u} Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ))))))
  have hYvar : Mori.IsVariety k sY := isVariety_affineToricVariety (k := k) (pU.{u} Ñ) hrp
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : IsNormal Y :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k (pU.{u} Ñ) hrp hsal
  obtain ⟨θ, hθ0, hθord⟩ := exists_form_ordForm_zero (k := k) (pU.{u} Ñ) hrp hsal hws'
  have hdY : topologicalKrullDim Y = (Module.finrank ℤ Ñ : WithBot ℕ∞) :=
    PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety k (pU.{u} Ñ) hrp hsal
  -- the comparison with the chart's toric variety
  let ι : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)
      (σ : Set (ℝ ⊗[ℤ] Ñ)) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] Ñ))).toRingEquiv.toRingHom)
  haveI : IsIso ι := isIso_xi.{u} (k := k) (σ : Set (ℝ ⊗[ℤ] Ñ))
  haveI : Etale (c ≫ ι) := inferInstance
  have hcomm' : (c ≫ ι) ≫ sY = g ≫ f ≫ sB := by
    rw [Category.assoc]
    show c ≫ (Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] Ñ))).toRingEquiv.toRingHom)
      ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (pU.{u} Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ))))))) = _
    rw [xi_comp_structure]
    exact hcomm
  -- dimensions
  have hdW : topologicalKrullDim W = n := by
    rw [(isDominant_and_topologicalKrullDim_eq_of_etale (f ≫ sB) g).2, hn]
  have hnY : topologicalKrullDim Y = n := by
    rw [← hdW, (isDominant_and_topologicalKrullDim_eq_of_etale sY (c ≫ ι)).2]
  obtain rfl : Module.finrank ℤ Ñ = n := by
    have := hdY.symm.trans hnY
    exact_mod_cast this
  obtain ⟨U, hU, φ', hφ'⟩ := exists_isLocalEquation_of_chart (sX := f ≫ sB) (sY := sY) g (c ≫ ι)
    hcomm' hn hnY θ hθ0 hθord τ hτ z
  refine ⟨U, ?_, φ', hφ'⟩
  have hgz : g.base z = p := hz
  have hgU : p ∈ U := by rw [← hgz]; exact hU
  exact U.isOpen.stableUnderGeneralization hxp hgU

end MMP
