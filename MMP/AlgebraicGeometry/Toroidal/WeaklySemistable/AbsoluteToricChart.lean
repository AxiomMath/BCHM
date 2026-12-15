module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponent
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Prod
public import MMP.AlgebraicGeometry.Toric.Product
public import MMP.AlgebraicGeometry.Singularities.Snc.ComponentLocalEquation
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartLabelling
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toric.Normal

/-!
# Absolute toric charts of weakly semistable morphisms

Let `(B, D_B)` be an snc pair and `f : X → B` weakly semistable over `(B, D_B)`
(`IsWeaklySemistable`). At every closed point `x ∈ X` the relative toroidal chart of `f` can be
made *absolute*: there are a lattice `Ñ` with a weakly semistable cone `(σ̃, φ̃ : Ñ → ℤ^n)`, a
normal affine variety `W` with étale morphisms `g : W → X` and `c : W → X_σ̃` with `x ∈ g(W)`, an
open `U ⊆ X` containing `g(W)`, a function `h ∈ 𝒪_X(U)` whose zero locus is `f⁻¹(Supp D_B) ∩ U`,
and a unit `u ∈ 𝒪(W)^×` with `g^* h = u · c^* χ^{ψ_φ̃}`, where `ψ_φ̃` is the boundary monomial
exponent (`boundaryMonomialExponent`).

The lattice is `Ñ = N ⊕ ℤ^r` and `σ̃ = σ × {0}`, where `(σ, φ)` is the cone of a toroidal chart
at `x` and `r` is the relative dimension of the snc chart of `B`; the function `h` is the
pullback of a product of local equations of the components of `D_B` through `f(x)`.

## Main results

* `IsWeaklySemistable.exists_etale_affineToricVariety`: the absolute toric chart at a closed
  point.

## Implementation notes

* The lattice `Ñ` lies in `Type` and carries its structure as existentially quantified instances,
  as for `ToroidalChart`. The cone `σ̃` is a salient rational polyhedral pointed cone
  (`PointedCone.IsRationalPolyhedral`), and its faces are taken with respect to the evaluation
  pairing `LinearMap.id` of `Module.Dual ℤ Ñ`.
* `W` is a variety over `k` through `g ≫ f ≫ sB`, and `c` is a morphism of `k`-schemes: its
  composite with the structure morphism of `X_σ̃ = Spec k[P_σ̃]` is `g ≫ f ≫ sB`.
* The condition `g(W) ⊆ U` is `⊤ ≤ g ⁻¹ᵁ U`, and `g^* h` is `g.appLE U ⊤ _ h ∈ Γ(W, ⊤)`.
* The zero locus `V(h)` is the complement in `U` of the basic open set `X.basicOpen h`.
* The character `χ^ψ ∈ Γ(X_σ̃, ⊤)` is the image under `Scheme.ΓSpecIso` of the unique element
  of `k[P_σ̃]` whose underlying element of `k[M]` is `AddMonoidAlgebra.single ψ 1`.
* No normality hypothesis on `X` is needed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace AbsChart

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
  have : Etale (Spec.map (CommRingCat.ofHom g)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 hg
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
          MvPolynomial.aeval (R := k) (fun l => (y l : A)) b :=
        congrArg (fun f => f b) (lamOf_aeval k y)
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

/-! ### Units: two generators of the same principal ideal -/

section Units

private theorem map_ideal_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (K : X.IdealSheafData) :
    Scheme.IdealSheafData.equivOfIsAffine (K.map f) =
      (Scheme.IdealSheafData.equivOfIsAffine K).comap f.appTop.hom := by
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply, Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.ideal_map_of_isAffineHom]
  rfl

private theorem comap_ofIdealTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).comap f =
      Scheme.IdealSheafData.ofIdealTop (I.map f.appTop.hom) := by
  apply le_antisymm
  · rw [(Scheme.IdealSheafData.map_gc f).le_iff_le]
    rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := Y)), map_ideal_top]
    simp only [OrderRingIso.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact Ideal.le_comap_map
  · rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := X))]
    simp only [OrderRingIso.apply_symm_apply, RingEquiv.apply_symm_apply]
    rw [Ideal.map_le_iff_le_comap]
    have h := Scheme.IdealSheafData.le_map_comap (J := Scheme.IdealSheafData.ofIdealTop I) (f := f)
    have h2 := (map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := Y))).2 h
    rw [map_ideal_top, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h2
    simpa using h2

private theorem comap_ofIdealTop_span {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (a : Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).comap f =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop a}) := by
  rw [comap_ofIdealTop, Ideal.map_span, Set.image_singleton]

/-- Two sections with the same scheme-theoretic preimage ideal differ by a unit. -/
private theorem exists_unit_of_comap_eq {X Y₁ Y₂ : Scheme.{u}} [IsAffine X] [IsAffine Y₁]
    [IsAffine Y₂] [IsDomain Γ(X, ⊤)] (r : X ⟶ Y₁) (r₁ : X ⟶ Y₂) (a : Γ(Y₁, ⊤)) (a₁ : Γ(Y₂, ⊤))
    (h : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).comap r =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a₁})).comap r₁) :
    ∃ u : Γ(X, ⊤)ˣ, r.appTop a = u * r₁.appTop a₁ := by
  rw [comap_ofIdealTop_span, comap_ofIdealTop_span,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h
  have h2 := EquivLike.injective (Scheme.IdealSheafData.equivOfIsAffine (X := X)).symm h
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 h2
  exact ⟨u⁻¹, by rw [← hu]; simp [mul_comm, mul_assoc]⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- The ideal sheaf of `E`, restricted to an open set on which it is principal. -/
private theorem comap_ι_eq_ofIdealTop {B : Scheme.{u}} (I : B.IdealSheafData) (U : B.Opens)
    (y : Γ(B, U))
    (hy : ∀ (W : B.affineOpens) (hWU : W.1 ≤ U),
      I.ideal W = Ideal.span {B.presheaf.map (homOfLE hWU).op y}) :
    I.comap U.ι = Scheme.IdealSheafData.ofIdealTop (Ideal.span {resIso U y}) := by
  refine Scheme.IdealSheafData.ext (funext fun W => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ofIdealTop_ideal,
    Ideal.map_span, Set.image_singleton]
  have hWU : U.ι ''ᵁ (W : (↑U : Scheme).Opens) ≤ U := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  rw [hy ⟨U.ι ''ᵁ W, W.2.image_of_isOpenImmersion U.ι⟩ hWU]
  let eR : Γ(B, U.ι ''ᵁ (W : (↑U : Scheme).Opens)) ≃+*
      Γ((↑U : Scheme), (W : (↑U : Scheme).Opens)) :=
    (U.ι.appIso W).commRingCatIsoToRingEquiv
  have h1 : ∀ J, Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appIso U.ι ↑W).inv) J =
      Ideal.map eR J := fun J => Ideal.comap_symm (f := eR) (I := J)
  rw [h1, Ideal.map_span, Set.image_singleton]
  congr 2
  have hle1 : (W : (↑U : Scheme).Opens) ≤ U.ι ⁻¹ᵁ U := by
    rw [Scheme.Opens.ι_preimage_self]; exact le_top
  have e1 : eR (B.presheaf.map (homOfLE hWU).op y) = U.ι.appLE U W hle1 y := by
    show (CommRingCat.Hom.hom (U.ι.appIso W).hom) (B.presheaf.map (homOfLE hWU).op y) = _
    rw [Scheme.Hom.appIso_hom']
    exact congrArg (fun f => f y) (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.map_appLE U.ι (U := U.ι ''ᵁ ↑W) (U' := U) (V := ↑W)
        (by rintro z hz; exact ⟨z, hz, rfl⟩) (homOfLE hWU).op))
  have e2 : (CommRingCat.Hom.hom ((↑U : Scheme).presheaf.map
      (homOfLE (le_top : (W : (↑U : Scheme).Opens) ≤ ⊤)).op))
      ((ConcreteCategory.hom (resIso U)) y) = U.ι.appLE U W hle1 y := by
    have h := congrArg (fun f => f y) (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.appLE_map U.ι (U := U) (V := ⊤) (V' := ↑W)
        (by rw [Scheme.Opens.ι_preimage_self])
        (homOfLE (le_top : (W : (↑U : Scheme).Opens) ≤ ⊤)).op))
    exact h
  rw [e1]
  exact e2.symm

private theorem appLE_congr_hom {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = f'.appLE U V (h ▸ e) := by
  subst h; rfl

private theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_top = f.appTop := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
  exact (congrArg (fun m => Scheme.Hom.app f ⊤ ≫ m)
    (CategoryTheory.Functor.map_id X.presheaf (Opposite.op ⊤))).trans
      (Category.comp_id (Scheme.Hom.app f ⊤))

private theorem exists_unit_of_local_equation {B V : Scheme.{u}} [IsAffine V] (q : V ⟶ B)
    (I : B.IdealSheafData) (UB : B.Opens) (hUB : IsAffineOpen UB) (y : Γ(B, UB))
    (hy : ∀ (W : B.affineOpens) (hWU : W.1 ≤ UB),
      I.ideal W = Ideal.span {B.presheaf.map (homOfLE hWU).op y})
    (z : Γ(V, ⊤)) (hz : I.comap q = Scheme.IdealSheafData.ofIdealTop (Ideal.span {z}))
    (V₂ : V.Opens) (hV₂ : IsAffineOpen V₂) (hle : V₂ ≤ q ⁻¹ᵁ UB)
    [IsDomain Γ(V₂.toScheme, ⊤)] :
    ∃ u : Γ(V₂.toScheme, ⊤)ˣ, resIso V₂ (q.appLE UB V₂ hle y) = u * V₂.ι.appTop z := by
  haveI : IsAffine UB.toScheme := hUB
  haveI : IsAffine V₂.toScheme := hV₂
  have hr' : q.resLE UB V₂ hle ≫ UB.ι = V₂.ι ≫ q := Scheme.Hom.resLE_comp_ι q hle
  have hcomap : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {resIso UB y})).comap
      (q.resLE UB V₂ hle) =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {z})).comap V₂.ι := by
    rw [← comap_ι_eq_ofIdealTop I UB y hy, ← hz, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hr']
  obtain ⟨u, hu⟩ := exists_unit_of_comap_eq (q.resLE UB V₂ hle) V₂.ι (resIso UB y) z hcomap
  refine ⟨u, ?_⟩
  rw [← hu]
  have hUle : ⊤ ≤ (q.resLE UB V₂ hle ≫ UB.ι) ⁻¹ᵁ UB := by
    rw [hr']; intro x _; exact hle x.2
  have A := Scheme.Hom.appLE_comp_appLE (q.resLE UB V₂ hle) UB.ι UB ⊤ ⊤
    (by rw [Scheme.Opens.ι_preimage_self]) le_top
  have Bq := Scheme.Hom.appLE_comp_appLE V₂.ι q UB V₂ ⊤ hle
    (by rw [Scheme.Opens.ι_preimage_self])
  have C := appLE_congr_hom hr' UB ⊤ hUle
  have hA := congrArg (fun m => CommRingCat.Hom.hom m y) A
  have hB := congrArg (fun m => CommRingCat.Hom.hom m y) Bq
  have hC := congrArg (fun m => CommRingCat.Hom.hom m y) C
  rw [← appLE_top_top]
  exact hB.trans (hC.symm.trans hA.symm)

end Units

/-! ### Local equations of the boundary -/

section LocalEq

private theorem mem_support_iff_not_mem_basicOpen {B : Scheme.{u}} (I : B.IdealSheafData)
    (U : B.Opens) (y : Γ(B, U))
    (hy : ∀ (W : B.affineOpens) (hWU : W.1 ≤ U),
      I.ideal W = Ideal.span {B.presheaf.map (homOfLE hWU).op y}) {x : B} (hxU : x ∈ U) :
    x ∈ I.support ↔ x ∉ B.basicOpen y := by
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hxU
  have hWU' : W ≤ U := hWU
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨W, hW⟩) hxW, hy ⟨W, hW⟩ hWU',
    Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [Scheme.basicOpen_res]
  simp [hxW]

private theorem exists_local_equations {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB) {b : B}
    {V : Scheme.{u}} {q : V ⟶ B} {b' : V} {n : ℕ}
    {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧ b ∈ E.support}}
    (hch : IsSNCChart sB DB b q b' z i) :
    ∃ (UB : B.Opens) (_ : IsAffineOpen UB) (_ : b ∈ UB) (y : Fin n → Γ(B, UB)),
      (∀ j (W : B.affineOpens) (hWU : W.1 ≤ UB),
        (i j).1.idealSheaf.ideal W = Ideal.span {B.presheaf.map (homOfLE hWU).op (y j)}) ∧
      (∀ x ∈ UB, x ∈ DB.supp ↔ ∃ j, x ∉ B.basicOpen (y j)) := by
  classical
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  have hbij : Function.Bijective i := IsSNCChart.bijective hB hch
  -- a closed point `p` in the closure of `b`; every open neighbourhood of `p` contains `b`
  obtain ⟨p, hpcl, hpclosed⟩ := (MMP.closedPoints_of_locallyOfFiniteType_field k).2.1 sB
    (closure {b}) isClosed_closure ⟨b, subset_closure rfl⟩
  have hbp : b ⤳ p := specializes_iff_mem_closure.2 hpcl
  have hpE : ∀ E : Mori.PrimeDivisor B, b ∈ E.support → p ∈ E.support := fun E hbE =>
    closure_minimal (Set.singleton_subset_iff.2 hbE) E.idealSheaf.support.isClosed hpcl
  obtain ⟨n', z', jj, -, -, hst⟩ := hB.isSNCDivisor.2.2 p hpclosed
  have hloc : ∀ j, ∃ (U : B.Opens) (_ : IsAffineOpen U) (_ : b ∈ U) (f : Γ(B, U)),
      ∀ (W : B.affineOpens) (hWU : W.1 ≤ U),
        (i j).1.idealSheaf.ideal W = Ideal.span {B.presheaf.map (homOfLE hWU).op f} := by
    intro j
    obtain ⟨U, hU, hxU, f, -, -, h3⟩ :=
      MMP.IdealSheafData.exists_isAffineOpen_germ_eq_and_ideal_eq_span_singleton
        (i j).1.idealSheaf (hst ⟨(i j).1, (i j).2.1, hpE _ (i j).2.2⟩)
    exact ⟨U, hU, U.isOpen.stableUnderGeneralization hbp hxU, f, h3⟩
  choose U hU hbU f hf using hloc
  let O₁ : B.Opens := Finset.univ.inf U
  let T : Finset (Mori.PrimeDivisor B) := DB.support.filter (fun E => b ∉ E.support)
  let g₂ : Mori.PrimeDivisor B → B.Opens := fun E =>
    ⟨((E.idealSheaf.support : Set B))ᶜ, E.idealSheaf.support.isClosed.isOpen_compl⟩
  let O₂ : B.Opens := T.inf g₂
  have hb₁ : b ∈ O₁ :=
    Finset.inf_induction (p := fun O : B.Opens => b ∈ O) (by trivial)
      (fun _ h₁ _ h₂ => ⟨h₁, h₂⟩) (fun j _ => hbU j)
  have hb₂ : b ∈ O₂ :=
    Finset.inf_induction (p := fun O : B.Opens => b ∈ O) (by trivial)
      (fun _ h₁ _ h₂ => ⟨h₁, h₂⟩) (fun E hE => (Finset.mem_filter.1 hE).2)
  obtain ⟨UB, hUB, hbUB, hUBO⟩ := exists_isAffineOpen_mem_and_subset (show b ∈ O₁ ⊓ O₂ from ⟨hb₁, hb₂⟩)
  have hUBO' : UB ≤ O₁ ⊓ O₂ := hUBO
  have hUB₁ : ∀ j, UB ≤ U j := fun j =>
    (hUBO'.trans inf_le_left).trans (Finset.inf_le (Finset.mem_univ j))
  have hUB₂ : ∀ E ∈ DB.support, b ∉ E.support → ∀ x ∈ UB, x ∉ E.support := by
    intro E hE hbE x hx hxE
    have h1 : x ∈ O₂ := (hUBO'.trans inf_le_right) hx
    exact (Finset.inf_le (f := g₂) (Finset.mem_filter.2 ⟨hE, hbE⟩) : O₂ ≤ g₂ E) h1 hxE
  have hres : ∀ j (W : B.affineOpens) (hWU : W.1 ≤ UB),
      (i j).1.idealSheaf.ideal W = Ideal.span
        {B.presheaf.map (homOfLE hWU).op (B.presheaf.map (homOfLE (hUB₁ j)).op (f j))} := by
    intro j W hWU
    rw [hf j W (hWU.trans (hUB₁ j))]
    congr 2
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  refine ⟨UB, hUB, hbUB, fun j => B.presheaf.map (homOfLE (hUB₁ j)).op (f j), hres, ?_⟩
  intro x hx
  constructor
  · intro hxs
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.1 hxs
    have hEs : E ∈ DB.support := Finsupp.mem_support_iff.2 hE
    by_cases hbE : b ∈ E.support
    · obtain ⟨j, hj⟩ := hbij.2 ⟨E, hEs, hbE⟩
      refine ⟨j, ?_⟩
      rw [← mem_support_iff_not_mem_basicOpen (i j).1.idealSheaf UB _ (hres j) hx]
      have : (i j).1 = E := congrArg Subtype.val hj
      rw [this]
      exact hxE
    · exact absurd hxE (hUB₂ E hEs hbE x hx)
  · rintro ⟨j, hj⟩
    rw [← mem_support_iff_not_mem_basicOpen (i j).1.idealSheaf UB _ (hres j) hx] at hj
    exact DivisorWithCoeffs.support_subset_supp (Finsupp.mem_support_iff.1 (i j).2.1) hj

end LocalEq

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

private theorem chartXφ_coord (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) (j : Fin n) :
    (((Scheme.ΓSpecIso (.of (supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)))).hom
      ((chartXφ k σ φ hmaps).appTop (AffineSpace.coord (Spec (.of k)) ⟨j⟩)) :
        supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)) :
      AddMonoidAlgebra k (Module.Dual ℤ N)) =
      AddMonoidAlgebra.single (LinearMap.proj j ∘ₗ φ : Module.Dual ℤ N) 1 := by
  unfold chartXφ
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
  unfold toricMorphism
  rw [appTop_specMap_inv]
  simp only [Iso.inv_hom_id_apply]
  refine AddMonoidAlgebra.mapDomain_single.trans ?_
  rfl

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
  have : Etale (Spec.map (CommRingCat.ofHom r)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 hr
  unfold mkHom
  infer_instance

end MkHom

/-! ### Computations of pullbacks of sections -/

section Computations

private theorem mem_basicOpen_prod {B : Scheme.{u}} {U : B.Opens} {ι : Type*} (s : Finset ι)
    (y : ι → Γ(B, U)) (x : B) (hx : x ∈ U) :
    x ∈ B.basicOpen (∏ j ∈ s, y j) ↔ ∀ j ∈ s, x ∈ B.basicOpen (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.basicOpen_one, hx]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.basicOpen_mul, Finset.forall_mem_insert, ← ih]
    exact Iff.rfl

private theorem preimage_basicOpen_appLE {X B : Scheme.{u}} (f : X ⟶ B) (UB : B.Opens)
    (r : Γ(B, UB)) :
    X.basicOpen (f.appLE UB (f ⁻¹ᵁ UB) le_rfl r) = f ⁻¹ᵁ B.basicOpen r := by
  have : f.appLE UB (f ⁻¹ᵁ UB) le_rfl = f.app UB := by
    simp [Scheme.Hom.appLE]
  rw [this]
  exact (Scheme.preimage_basicOpen f r).symm

private theorem zero_locus_eq {X B : Scheme.{u}} (f : X ⟶ B) (UB : B.Opens) {n : ℕ}
    (y : Fin n → Γ(B, UB)) (S : Set B)
    (hy2 : ∀ x ∈ UB, x ∈ S ↔ ∃ j, x ∉ B.basicOpen (y j)) :
    ((f ⁻¹ᵁ UB : X.Opens) : Set X) \
        (X.basicOpen (f.appLE UB (f ⁻¹ᵁ UB) le_rfl (∏ j, y j)) : Set X) =
      f.base ⁻¹' S ∩ ((f ⁻¹ᵁ UB : X.Opens) : Set X) := by
  ext x
  rw [preimage_basicOpen_appLE]
  simp only [Set.mem_diff, SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hxU, hxn⟩
    have hxU' : f.base x ∈ UB := hxU
    refine ⟨(hy2 _ hxU').2 ?_, hxU⟩
    by_contra hcon
    push Not at hcon
    exact hxn ((mem_basicOpen_prod Finset.univ y _ hxU').2 fun j _ => hcon j)
  · rintro ⟨hxS, hxU⟩
    have hxU' : f.base x ∈ UB := hxU
    refine ⟨hxU, fun hxn => ?_⟩
    obtain ⟨j, hj⟩ := (hy2 _ hxU').1 hxS
    exact hj (((mem_basicOpen_prod Finset.univ y _ hxU').1 hxn) j (Finset.mem_univ j))

private theorem appLE_comp_eq {X B V W' : Scheme.{u}} (f : X ⟶ B) (g : W' ⟶ X) (q : V ⟶ B)
    (V₂ : V.Opens) (v : W' ⟶ V₂.toScheme) (UB : B.Opens) (hle : V₂ ≤ q ⁻¹ᵁ UB)
    (hgf : g ≫ f = v ≫ (V₂.ι ≫ q)) (hgU : ⊤ ≤ g ⁻¹ᵁ (f ⁻¹ᵁ UB)) (s : Γ(B, UB)) :
    g.appLE (f ⁻¹ᵁ UB) ⊤ hgU (f.appLE UB (f ⁻¹ᵁ UB) le_rfl s) =
      v.appTop (resIso V₂ (q.appLE UB V₂ hle s)) := by
  have h1 := Scheme.Hom.appLE_comp_appLE g f UB (f ⁻¹ᵁ UB) ⊤ le_rfl hgU
  have h2 := appLE_congr_hom hgf UB ⊤ (by
    intro w' _
    have : w' ∈ (g ≫ f) ⁻¹ᵁ UB := hgU trivial
    exact this)
  have hle2 : ⊤ ≤ (V₂.ι ≫ q) ⁻¹ᵁ UB := by
    intro z _
    exact hle z.2
  have h3 := Scheme.Hom.appLE_comp_appLE v (V₂.ι ≫ q) UB ⊤ ⊤ hle2 le_top
  have h4 := Scheme.Hom.appLE_comp_appLE V₂.ι q UB V₂ ⊤ hle
    (by rw [Scheme.Opens.ι_preimage_self])
  have e1 := congrArg (fun m => CommRingCat.Hom.hom m s) h1
  have e2 := congrArg (fun m => CommRingCat.Hom.hom m s) h2
  have e3 := congrArg (fun m => CommRingCat.Hom.hom m s) h3
  have e4 := congrArg (fun m => CommRingCat.Hom.hom m s) h4
  have e5 := congrArg (fun m => CommRingCat.Hom.hom m (resIso V₂ (q.appLE UB V₂ hle s)))
    (appLE_top_top v)
  exact e1.trans (e2.trans (e3.symm.trans
    ((congrArg (fun t => CommRingCat.Hom.hom (v.appLE ⊤ ⊤ le_top) t) e4.symm).trans e5)))

private theorem prod_single_one {k M ι : Type*} [CommRing k] [AddCommMonoid M] (s : Finset ι)
    (m : ι → M) :
    ∏ j ∈ s, AddMonoidAlgebra.single (m j) (1 : k) =
      AddMonoidAlgebra.single (∑ j ∈ s, m j) (1 : k) := by
  simpa using AddMonoidAlgebra.prod_single s m (fun _ => (1 : k))

private theorem mem_of_single_eq {k M : Type*} [CommRing k] [Nontrivial k] [AddCommMonoid M]
    (Q : AddSubmonoid M) (m : M) (x : MMP.supportedSubalgebra k Q)
    (hx : (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m 1) : m ∈ Q := by
  classical
  have h := x.2
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, hx,
    AddMonoidAlgebra.coeff_single] at h
  have : m ∈ (Finsupp.single m (1 : k)).support := by simp
  exact h this

private theorem appTop_prod_eq {T A₀ V W' : Scheme.{u}} {V₂ : V.Opens} {ι : Type*}
    (s : Finset ι) (a : W' ⟶ T) (Xφ : T ⟶ A₀) (v : W' ⟶ V₂.toScheme) (Zc : V ⟶ A₀)
    (hav : a ≫ Xφ = v ≫ (V₂.ι ≫ Zc)) (cX : ι → Γ(A₀, ⊤)) (cz : ι → Γ(V, ⊤))
    (hcz : ∀ j, Zc.appTop (cX j) = cz j) :
    a.appTop (∏ j ∈ s, Xφ.appTop (cX j)) = v.appTop (V₂.ι.appTop (∏ j ∈ s, cz j)) := by
  rw [map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := congrArg (fun m => CommRingCat.Hom.hom (Scheme.Hom.appTop m) (cX j)) hav
  simp only [Scheme.Hom.comp_appTop] at h
  rw [← hcz j]
  exact h

end Computations

end AbsChart

set_option maxHeartbeats 4000000 in
/-- **Absolute toric charts.** Let `f : X ⟶ B` be weakly semistable over an snc pair
`(B, D_B)` and `x` a closed point of `X`. Then there are a lattice `Ñ` with a weakly semistable
cone `(σ̃, φ̃ : Ñ → ℤ^n)`, a normal affine variety `W`, étale morphisms `g : W ⟶ X` and
`c : W ⟶ X_σ̃` with `c` a morphism over `k` and `x ∈ g(W)`, an open `U ⊆ X` containing
`g(W)`, a function `h ∈ Γ(X, U)` with `V(h) = f⁻¹(Supp D_B) ∩ U`, and a unit `u ∈ Γ(W, ⊤)` with
`g^* h = u · c^* χ^ψ`, where `ψ = boundaryMonomialExponent φ̃`. -/
@[mmp "lem_tsr_ws_absolute_chart"]
public theorem IsWeaklySemistable.exists_etale_affineToricVariety {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hB : IsSNCPair sB DB) (hf : IsWeaklySemistable sB DB f) {x : X}
    (hx : x ∈ closedPoints X) :
    ∃ (Ñ : Type) (_ : AddCommGroup Ñ) (_ : Module.Free ℤ Ñ) (_ : Module.Finite ℤ Ñ) (n : ℕ)
      (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (φ : Ñ →ₗ[ℤ] (Fin n → ℤ)),
      PointedCone.IsRationalPolyhedral σ ∧ (σ : ConvexCone ℝ (ℝ ⊗[ℤ] Ñ)).Salient ∧
      PointedCone.IsWeaklySemistable
        (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) σ φ ∧
      ∃ (W : Scheme.{u}) (g : W ⟶ X)
        (c : W ⟶ affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ))),
        IsAffine W ∧ Mori.IsNormalVariety k (g ≫ f ≫ sB) ∧ Etale g ∧ Etale c ∧
        c ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)
            (σ : Set (ℝ ⊗[ℤ] Ñ)))))) = g ≫ f ≫ sB ∧
        x ∈ Set.range g.base ∧
        ∃ (U : X.Opens) (hgU : ⊤ ≤ g ⁻¹ᵁ U) (h : Γ(X, U)),
          (U : Set X) \ (X.basicOpen h : Set X) = f.base ⁻¹' (DB.supp : Set B) ∩ U ∧
          ∃ χ : supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ))),
            (χ : AddMonoidAlgebra k (Module.Dual ℤ Ñ)) =
              AddMonoidAlgebra.single (boundaryMonomialExponent φ) 1 ∧
            ∃ u : Γ(W, ⊤), IsUnit u ∧
              g.appLE U ⊤ hgU h = u * c.appTop ((Scheme.ΓSpecIso _).inv χ) := by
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
  -- local equations of `D_B` near `f x`
  obtain ⟨UB, hUB, hbUB, y, hy1, hy2⟩ := AbsChart.exists_local_equations hB ch
  have hb'O : c.b' ∈ c.q ⁻¹ᵁ UB := by
    show c.q.base c.b' ∈ UB
    rw [ch.base_apply]; exact hbUB
  -- étale coordinates of `z` near `b'`
  obtain ⟨V₂, hV₂, hb'V₂, hV₂O, d, ρ, hρ, cc, yy, hρC, hyy⟩ :=
    AbsChart.exists_etale_chart (AffineSpace.homOfVector (c.q ≫ sB)
      fun j : ULift.{u} (Fin c.n) => c.z j.down) c.b' (c.q ⁻¹ᵁ UB) hb'O
  haveI : IsAffine V₂.toScheme := hV₂
  haveI : Nonempty V₂.toScheme := ⟨⟨c.b', hb'V₂⟩⟩
  haveI : IsIntegral V₂.toScheme := isIntegral_of_isOpenImmersion V₂.ι
  haveI : IsDomain Γ(V₂.toScheme, ⊤) := inferInstance
  -- the units comparing the local equations
  have hu : ∀ j, ∃ u : Γ(V₂.toScheme, ⊤)ˣ,
      AbsChart.resIso V₂ (c.q.appLE UB V₂ hV₂O (y j)) = u * V₂.ι.appTop (c.z j) :=
    fun j => AbsChart.exists_unit_of_local_equation c.q (c.i j).1.idealSheaf UB hUB (y j)
      (hy1 j) (c.z j) (ch.comap_idealSheaf j) V₂ hV₂ hV₂O
  choose u hu using hu
  -- an affine open neighbourhood `W` of `w`
  have hwO : c.w ∈ (c.p ≫ pullback.snd f c.q) ⁻¹ᵁ V₂ := by
    show (c.p ≫ pullback.snd f c.q).base c.w ∈ V₂
    rw [c.snd_apply]; exact hb'V₂
  obtain ⟨W, hW, hwW, hWO⟩ := exists_isAffineOpen_mem_and_subset hwO
  have hWO' : W ≤ (c.p ≫ pullback.snd f c.q) ⁻¹ᵁ V₂ := hWO
  haveI : IsAffine W.toScheme := hW
  haveI : Nonempty W.toScheme := ⟨⟨c.w, hwW⟩⟩
  -- the morphisms
  let Xφ := AbsChart.chartXφ k c.σ c.φ c.mapsTo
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
    AbsChart.chartXφ_over k _ _ _
  have hZA : Zc ≫ 𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k) = c.q ≫ sB :=
    AffineSpace.homOfVector_over _ _
  have hgf : g ≫ f = v₀ ≫ c.q := by
    simp only [g, v₀, Category.assoc]
    rw [pullback.condition]
  have hgf' : g ≫ f = v ≫ (V₂.ι ≫ c.q) := by rw [hgf, ← hv, Category.assoc]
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
    (AbsChart.ringOf sT).toAlgebra
  letI : Algebra k Γ(W.toScheme, ⊤) := (AbsChart.ringOf (g ≫ f ≫ sB)).toAlgebra
  letI : Algebra k Γ(V₂.toScheme, ⊤) := (AbsChart.ringOf (V₂.ι ≫ c.q ≫ sB)).toAlgebra
  obtain ⟨Φ₀, hΦ₀et, hΦ₀a, hΦ₀v⟩ := AbsChart.bridge (k := k) sT
    (𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k)) (V₂.ι ≫ c.q ≫ sB) (g ≫ f ≫ sB)
    Xφ (V₂.ι ≫ Zc) hxφ (by rw [Category.assoc, hZA]) a v hav haW hvW ρ hρ hρC cc yy hyy
  -- the cone and the toric ring
  obtain ⟨hrp, hsal, hws⟩ := AbsChart.coneProd_ws d c.isRationalPolyhedral c.salient hc
  obtain ⟨Θ, hΘ⟩ := AbsChart.exists_algEquiv_toric k d c.σ
  let eΓ : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) ≃ₐ[k]
      Γ(affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)), ⊤) :=
    AlgEquiv.ofRingEquiv
      (f := (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).symm.commRingCatIsoToRingEquiv)
      (fun x => (AbsChart.appTop_specMap_inv (algebraMap k _) x).symm)
  let ΦK := (Φ₀.comp (Algebra.TensorProduct.congr eΓ AlgEquiv.refl).toAlgHom).comp
    Θ.symm.toAlgHom
  have hΦKet : ΦK.toRingHom.Etale :=
    RingHom.Etale.respectsIso.2 _ Θ.symm.toRingEquiv
      (RingHom.Etale.respectsIso.2 _ (Algebra.TensorProduct.congr eΓ AlgEquiv.refl).toRingEquiv
        hΦ₀et)
  let c' := AbsChart.mkHom ΦK.toRingHom
  let ψ₀ : Module.Dual ℤ c.N := ∑ j : Fin c.n, (LinearMap.proj j ∘ₗ c.φ : Module.Dual ℤ c.N)
  let χS : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
    ∏ j : Fin c.n, (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).hom
        (Xφ.appTop (AffineSpace.coord (Spec (.of k)) ⟨j⟩))
  have hχS : (χS : AddMonoidAlgebra k (Module.Dual ℤ c.N)) = AddMonoidAlgebra.single ψ₀ 1 := by
    have h1 : (χS : AddMonoidAlgebra k (Module.Dual ℤ c.N)) =
        ∏ j : Fin c.n, ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).hom
          (Xφ.appTop (AffineSpace.coord (Spec (.of k)) ⟨j⟩)) :
            AddMonoidAlgebra k (Module.Dual ℤ c.N)) :=
      map_prod (Subalgebra.val _) _ _
    have h2 : (∏ j : Fin c.n, ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).hom
          (Xφ.appTop (AffineSpace.coord (Spec (.of k)) ⟨j⟩)) :
            AddMonoidAlgebra k (Module.Dual ℤ c.N))) =
        ∏ j : Fin c.n, AddMonoidAlgebra.single (LinearMap.proj j ∘ₗ c.φ : Module.Dual ℤ c.N)
          (1 : k) :=
      Finset.prod_congr rfl (fun j _ => AbsChart.chartXφ_coord k (c.σ : Set (ℝ ⊗[ℤ] c.N)) c.φ
        c.mapsTo j)
    rw [h1, h2]
    exact AbsChart.prod_single_one _ _
  have hψ₀ : ψ₀ ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)) :=
    AbsChart.mem_of_single_eq _ ψ₀ χS hχS
  have hχSeq : χS = AbsChart.chiOf _ ψ₀ hψ₀ := Subtype.ext hχS
  have hE : Module.dualProdDualEquivDual ℤ c.N (Fin d → ℤ) (ψ₀, 0) =
      boundaryMonomialExponent (c.φ ∘ₗ LinearMap.fst ℤ c.N (Fin d → ℤ)) := by
    refine LinearMap.ext fun ab => ?_
    obtain ⟨a, b⟩ := ab
    simp [ψ₀, boundaryMonomialExponent]
  let χ := Θ (χS ⊗ₜ[k] (1 : AddMonoidAlgebra k (AbsChart.Mon d)))
  have hχ : (χ : AddMonoidAlgebra k (Module.Dual ℤ (c.N × (Fin d → ℤ)))) =
      AddMonoidAlgebra.single (boundaryMonomialExponent
        (c.φ ∘ₗ LinearMap.fst ℤ c.N (Fin d → ℤ))) 1 := by
    have h1 : (χS ⊗ₜ[k] (1 : AddMonoidAlgebra k (AbsChart.Mon d))) =
        AbsChart.chiOf _ ψ₀ hψ₀ ⊗ₜ[k] AddMonoidAlgebra.single (0 : AbsChart.Mon d) (1 : k) := by
      rw [hχSeq, AddMonoidAlgebra.one_def]
    have h2 := hΘ ψ₀ hψ₀ 0
    rw [← h1, hE] at h2
    exact h2
  -- the support of the divisor
  have hgU : ⊤ ≤ g ⁻¹ᵁ (f ⁻¹ᵁ UB) := by
    intro w' _
    show f.base (g.base w') ∈ UB
    have h1 : f.base (g.base w') = c.q.base (v₀.base w') := congrArg (fun m => m.base w') hgf
    have h2 : v₀.base w' = V₂.ι.base (v.base w') := by rw [← hv]; rfl
    rw [h1, h2]
    exact hV₂O (v.base w').2
  -- the value of the monomial
  have hR : c'.appTop ((Scheme.ΓSpecIso _).inv χ) =
      a.appTop (∏ j : Fin c.n, Xφ.appTop (AffineSpace.coord (Spec (.of k)) ⟨j⟩)) := by
    have h1 : c'.appTop ((Scheme.ΓSpecIso _).inv χ) = ΦK χ :=
      congrArg (fun r => r χ) (AbsChart.ringOf_mkHom ΦK.toRingHom)
    rw [h1]
    show Φ₀ (Algebra.TensorProduct.congr eΓ AlgEquiv.refl
      (Θ.symm (Θ (χS ⊗ₜ[k] (1 : AddMonoidAlgebra k (AbsChart.Mon d)))))) = _
    rw [AlgEquiv.symm_apply_apply]
    have h3 : Algebra.TensorProduct.congr eΓ AlgEquiv.refl
        (χS ⊗ₜ[k] (1 : AddMonoidAlgebra k (AbsChart.Mon d))) = eΓ χS ⊗ₜ[k] 1 := by
      simp [Algebra.TensorProduct.congr_apply]
    rw [h3, hΦ₀a]
    congr 1
    show (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).inv χS = _
    simp only [χS]
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact congrArg (fun h => h (Xφ.appTop (AffineSpace.coord (Spec (.of k)) ⟨j⟩)))
      (congrArg CommRingCat.Hom.hom (Iso.hom_inv_id (Scheme.ΓSpecIso _)))
  have hprod : AbsChart.resIso V₂ (c.q.appLE UB V₂ hV₂O (∏ j, y j)) =
      (↑(∏ j, u j) : Γ(V₂.toScheme, ⊤)) * V₂.ι.appTop (∏ j, c.z j) := by
    rw [map_prod, map_prod, Units.coe_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hu j
  refine ⟨c.N × (Fin d → ℤ), inferInstance, inferInstance, inferInstance, c.n,
    AbsChart.coneProd d c.σ, c.φ ∘ₗ LinearMap.fst ℤ c.N (Fin d → ℤ), hrp, hsal, hws,
    W.toScheme, g, c', inferInstance, ?_, ?_, ?_, ?_, ?_, f ⁻¹ᵁ UB, hgU,
    f.appLE UB (f ⁻¹ᵁ UB) le_rfl (∏ j, y j), AbsChart.zero_locus_eq f UB y _ hy2, χ, hχ,
    v.appTop (↑(∏ j, u j)), ?_, ?_⟩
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
  · exact AbsChart.etale_mkHom _ hΦKet
  · apply AbsChart.hom_ext_spec
    rw [AbsChart.ringOf_comp_specMap, AbsChart.ringOf_mkHom]
    exact RingHom.ext ΦK.commutes
  · exact ⟨⟨c.w, hwW⟩, c.fst_apply⟩
  · exact (Units.isUnit _).map (CommRingCat.Hom.hom v.appTop)
  · rw [AbsChart.appLE_comp_eq f g c.q V₂ v UB hV₂O hgf' hgU (∏ j, y j), hR,
      AbsChart.appTop_prod_eq Finset.univ a Xφ v Zc hav
        (fun j : Fin c.n => AffineSpace.coord (Spec (.of k)) ⟨j⟩) c.z
        (fun j => AffineSpace.homOfVector_appTop_coord (c.q ≫ sB)
          (fun j : ULift.{u} (Fin c.n) => c.z j.down) ⟨j⟩), hprod, map_mul]

end MMP
