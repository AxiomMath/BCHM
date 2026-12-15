module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.AbsoluteToricChart
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.BoundaryCartier
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.BoundaryLocalEquation
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FormDivisorCartier
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancyCartierBoundary
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLift
public import MMP.AlgebraicGeometry.Toric.Canonical.Klt
public import MMP.AlgebraicGeometry.Toric.CharacterDivisor
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponentRay
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Flat.IsOpenMap
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Morphisms.Etale.DominantSameDimension
public import MMP.AlgebraicGeometry.Singularities.EtaleDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.KltDiscrepancyBasics
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator

/-!
# Weakly semistable morphisms have klt total spaces

Let `(B, D_B)` be an snc pair (`IsSNCPair`) over `ℂ`, `X` a normal variety over `ℂ` and `f : X → B`
weakly semistable over `(B, D_B)` (`IsWeaklySemistable`). Write `D_X = f⁻¹(Supp D_B)_red`
(`preimageDivisor`). Then for every rational `ε` with `0 < ε ≤ 1` the pair `(X, (1 - ε) D_X)` is
klt (`IsKltPair`).

Étale locally `X` is an affine toric variety `X_σ` of a weakly semistable cone, and `D_X`
corresponds to the toric boundary `∑_ρ D_ρ`, which is the divisor of the boundary monomial `χ^ψ`
with `⟨ψ, v_ρ⟩ = 1` on every ray. The log discrepancies of `(X, (1 - ε) D_X)` agree with those of
the toric pair `(X_σ, (1 - ε) ∑_ρ D_ρ)`, which is klt since `εψ` takes the value `ε ∈ (0, 1]` on
every primitive ray generator.

## Main results

* `IsWeaklySemistable.isKltPair_smul_preimageDivisor`: for every canonical divisor `K` of `X` of
  dimension `n`, the pair `(X, (1 - ε) f⁻¹(Supp D_B)_red)` is klt.

## Implementation notes

* As in [AK00], the statement is made over `ℂ`, with schemes in the lowest universe, the setting
  of `PointedCone.IsRationalPolyhedral.isKltPair_sum_toricDivisor` for the toric charts.
* The klt condition `IsKltPair` is formulated relative to a canonical divisor `K` and the
  dimension `n`; the statement asserts the klt property for every canonical divisor `K` of `X` of
  dimension `n`. Over a perfect field the discrepancies do not depend on this choice.
* The standing assumption that `X` is a normal variety is the hypothesis
  `IsNormalVariety ℂ (f ≫ sB)`; integrality, normality and local noetherianity of `X`, which follow
  from it, are instance arguments because the singularity conditions are formulated for locally
  noetherian normal integral schemes.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP

open MMP.Mori

section DivisorAlgebra

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]

private theorem toRDivisor_qsmul_toQDivisor (q : ℚ) (D : Divisor X) :
    QDivisor.toRDivisor (q • Divisor.toQDivisor D) = (q : ℝ) • Divisor.toRDivisor D := by
  ext E
  simp [QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor]

private theorem isQCartier_qsmul_toQDivisor {D : Divisor X} (hD : D.IsCartier) (q : ℚ) :
    (q • Divisor.toQDivisor D).IsQCartier := by
  refine ⟨q.den, by exact_mod_cast q.den_nz, q.num • D, ?_, hD.zsmul _⟩
  ext E
  simp only [map_zsmul, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, smul_eq_mul]
  push_cast
  rw [← Rat.mul_den_eq_num q]
  ring

private theorem isQCartier_add' {A B : QDivisor X} (hA : A.IsQCartier) (hB : B.IsQCartier) :
    (A + B).IsQCartier := by
  obtain ⟨a, ha, A', hA', hAc⟩ := hA.exists_pos
  obtain ⟨b, hb, B', hB', hBc⟩ := hB.exists_pos
  refine ⟨((a * b : ℕ) : ℤ), by positivity, (b : ℤ) • A' + (a : ℤ) • B', ?_,
    (hAc.zsmul _).add (hBc.zsmul _)⟩
  rw [map_add, map_zsmul, map_zsmul, hA', hB', smul_add, smul_smul, smul_smul]
  push_cast
  congr 2 <;> ring

private theorem isQCartier_neg' {A : QDivisor X} (hA : A.IsQCartier) : (-A).IsQCartier := by
  obtain ⟨a, ha, A', hA', hAc⟩ := hA.exists_pos
  refine ⟨a, by positivity, -A', ?_, hAc.neg⟩
  rw [map_neg, hA', smul_neg]

private theorem coeff_preimageDivisor_nonneg {X B : Scheme.{0}} (f : X ⟶ B)
    (Z : TopologicalSpace.Closeds B) (Γ : Mori.PrimeDivisor X) :
    0 ≤ (preimageDivisor f Z).coeff Γ := by
  have h : (0 : Divisor X) ≤ preimageDivisor f Z :=
    finsum_nonneg fun E => finsum_nonneg fun _ => Finsupp.single_nonneg.2 zero_le_one
  exact h Γ

end DivisorAlgebra

section Valuations

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}

/-- The valuation of a divisor over `X` at a nonzero function is `exp (-ord)`. -/
private theorem valuation_eq_exp_untop (D : DivisorOver k sX) {φ : X.functionField} (hφ : φ ≠ 0) :
    D.valuation φ = WithZero.exp (-((D.orderFunction φ).untop₀)) := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  have h0 : functionFieldMap D.f φ ≠ 0 := (map_ne_zero_iff _ (functionFieldMap D.f).injective).2 hφ
  rw [DivisorOver.valuation, PrimeDivisor.valuationOver_apply,
    PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ h0]
  simp [DivisorOver.orderFunction, hφ]

/-- Two divisors over (possibly different) varieties with the same valuation of nonzero functions
have the same order of vanishing. -/
private theorem untop_eq_of_valuation_eq {X₂ : Scheme.{0}} [IsIntegral X₂]
    {s₂ : X₂ ⟶ Spec (.of k)} (D₁ : DivisorOver k sX) (D₂ : DivisorOver k s₂)
    {φ₁ : X.functionField} {φ₂ : X₂.functionField} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (h : D₁.valuation φ₁ = D₂.valuation φ₂) :
    (D₁.orderFunction φ₁).untop₀ = (D₂.orderFunction φ₂).untop₀ := by
  rw [valuation_eq_exp_untop D₁ h₁, valuation_eq_exp_untop D₂ h₂] at h
  have := WithZero.exp_injective h
  omega

/-- The extension of function fields along a dominant morphism sends the germ of a global section
to the germ of its pullback. -/
private theorem functionFieldMap_germToFunctionField_top {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] (g : Y ⟶ X) [IsDominant g] (a : Γ(X, ⊤)) :
    functionFieldMap g (X.germToFunctionField ⊤ a) =
      Y.germToFunctionField ⊤ (g.appTop.hom a) := by
  have hY : genericPoint Y ∈ g ⁻¹ᵁ (⊤ : X.Opens) := trivial
  have hx : g (genericPoint Y) ∈ (⊤ : X.Opens) := trivial
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨g (genericPoint Y), trivial⟩⟩
  haveI : Nonempty (g ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint Y, trivial⟩⟩
  have h1 := MMP.Mori.functionFieldMap_algebraMap_stalk g (genericPoint Y)
    (X.presheaf.germ (⊤ : X.Opens) (g (genericPoint Y)) hx a)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := (⊤ : X.Opens)) hx a] at h1
  erw [Scheme.Hom.germ_stalkMap_apply g (⊤ : X.Opens) (genericPoint Y) hx a] at h1
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := g ⁻¹ᵁ (⊤ : X.Opens)) hY _]
    at h1
  exact h1

/-- A global regular function has valuation at most `1` along a divisor over its variety. -/
private theorem valuation_germ_le_one (D : DivisorOver k sX) (s : Γ(X, ⊤)) :
    D.valuation (X.germToFunctionField ⊤ s) ≤ 1 := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  rw [DivisorOver.valuation, PrimeDivisor.valuationOver_apply,
    functionFieldMap_germToFunctionField_top, PrimeDivisor.divisorialValuation_le_one_iff]
  refine ⟨D.Y.presheaf.germ ⊤ D.E.genericPoint trivial (D.f.appTop.hom s), ?_⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField D.Y (U := ⊤) (x := D.E.genericPoint)
    trivial _

/-- A unit of global sections has valuation `1`. -/
private theorem valuation_germ_of_isUnit (D : DivisorOver k sX) {u : Γ(X, ⊤)} (hu : IsUnit u) :
    D.valuation (X.germToFunctionField ⊤ u) = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have h1 := valuation_germ_le_one D (v : Γ(X, ⊤))
  have h2 := valuation_germ_le_one D ((v⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))
  have h3 : D.valuation (X.germToFunctionField ⊤ (v : Γ(X, ⊤))) *
      D.valuation (X.germToFunctionField ⊤ ((v⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  exact le_antisymm h1 (by
    calc (1 : WithZero (Multiplicative ℤ)) = _ := h3.symm
      _ ≤ _ * 1 := mul_le_mul' le_rfl h2
      _ = _ := mul_one _)

end Valuations

section Finsum

private theorem finsum_const_ray_eq {α β : Type*} (P : α → β → Prop) (x : ℚ) :
    ∑ᶠ (a : α) (b : β) (_ : P a b), x =
      (((∑ᶠ (a : α) (b : β) (_ : P a b), (1 : ℤ) : ℤ) : ℚ)) * x := by
  have h : ((∑ᶠ (a : α) (b : β) (_ : P a b), (1 : ℤ) : ℤ) : ℚ) =
      ∑ᶠ (a : α) (b : β) (_ : P a b), (1 : ℚ) := by
    have := AddMonoidHom.map_finsum_of_injective (Int.castAddHom ℚ) Int.cast_injective
      (fun a : α => ∑ᶠ (b : β) (_ : P a b), (1 : ℤ))
    simp only [Int.coe_castAddHom] at this
    rw [this]
    refine finsum_congr fun a => ?_
    have := AddMonoidHom.map_finsum_of_injective (Int.castAddHom ℚ) Int.cast_injective
      (fun b : β => ∑ᶠ (_ : P a b), (1 : ℤ))
    simp only [Int.coe_castAddHom] at this
    rw [this]
    refine finsum_congr fun b => ?_
    have := AddMonoidHom.map_finsum_of_injective (Int.castAddHom ℚ) Int.cast_injective
      (fun _ : P a b => (1 : ℤ))
    simp only [Int.coe_castAddHom] at this
    rw [this]
    simp
  rw [h, ← smul_eq_mul, finsum_smul]
  refine finsum_congr fun a => ?_
  rw [finsum_smul]
  refine finsum_congr fun b => ?_
  rw [finsum_smul]
  refine finsum_congr fun _ => ?_
  simp

private theorem finsum_count_nonneg {α β : Type*} (P : α → β → Prop) :
    0 ≤ (∑ᶠ (a : α) (b : β) (_ : P a b), (1 : ℤ)) :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => finsum_nonneg fun _ => zero_le_one

end Finsum

section ToricSide

open TensorProduct

variable {Ñ : Type} [AddCommGroup Ñ] [Module.Free ℤ Ñ] [Module.Finite ℤ Ñ]
  {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)}

local notation "pT" => (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)
local notation "TV" => affineToricVariety ℂ ℝ
  (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ))
local notation "RT" => supportedSubalgebra ℂ (toricMonoid ℝ
  (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ)))
local notation "sTV" => (Spec.map (CommRingCat.ofHom (algebraMap ℂ (supportedSubalgebra ℂ
  (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)
    (σ : Set (ℝ ⊗[ℤ] Ñ)))))) : TV ⟶ Spec (CommRingCat.of ℂ))

private theorem isAddTorsionFree_dual : IsAddTorsionFree (Module.Dual ℤ Ñ) := by
  haveI : Module.Free ℤ (Module.Dual ℤ Ñ) :=
    Module.Free.of_equiv (LinearEquiv.ofBijective pT
      (LinearMap.IsPerfPair.bijective_left pT)).symm
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

private theorem toric_instances (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] Ñ)).Salient) :
    IsIntegral TV ∧ IsLocallyNoetherian TV ∧ IsNormal TV ∧ Mori.IsVariety ℂ sTV := by
  haveI : IsAddTorsionFree (Module.Dual ℤ Ñ) := isAddTorsionFree_dual
  haveI : Module.Finite ℤ (Module.Dual ℤ Ñ) :=
    Module.Finite.equiv (LinearEquiv.ofBijective pT
      (LinearMap.IsPerfPair.bijective_left pT)).symm
  have hvar : Mori.IsVariety ℂ sTV := isVariety_affineToricVariety pT hσ
  haveI := hvar.toLocallyOfFiniteType
  exact ⟨hvar.toIsIntegral, LocallyOfFiniteType.isLocallyNoetherian sTV,
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety ℂ pT hσ hσs, hvar⟩

/-- The image in `K(X)` of a global section, through `𝒪_X ⟶ 𝒦_X`, is its germ at the generic
point. -/
private theorem rationalFunctionsEquiv_toRationalFunctionsPresheaf {X : Scheme.{0}}
    [IsIntegral X] (s : Γ(X, ⊤)) :
    Mori.rationalFunctionsEquivFunctionField X
      (Mori.rationalFunctionsPresheafTopEquiv X
        (((Mori.toRationalFunctionsPresheaf X).app (Opposite.op ⊤)).hom s)) =
      X.germToFunctionField ⊤ s := by
  refine ((Mori.rationalFunctionsEquivFunctionField X).symm_apply_eq.1 ?_).symm
  funext Z
  exact Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) (⊤ : X.Opens) s trivial Z trivial

/-- The unit of `𝒦_Y(Y)` attached to a nonzero element of the function field. -/
private noncomputable def unitOfNeZero {Y : Scheme.{0}} [IsIntegral Y] (g : Y.functionField)
    (hg : g ≠ 0) : (Mori.RationalFunctions Y)ˣ :=
  Units.map (Mori.rationalFunctionsEquivFunctionField Y).symm.toMonoidHom (Units.mk0 g hg)

private theorem rationalFunctionsEquivFunctionField_unitOfNeZero {Y : Scheme.{0}}
    [IsIntegral Y] (g : Y.functionField) (hg : g ≠ 0) :
    Mori.rationalFunctionsEquivFunctionField Y (unitOfNeZero g hg : Mori.RationalFunctions Y) =
      g := by
  simp [unitOfNeZero]

/-- A relation `g * germ s = germ t` in the function field is the relation of rational
functions. -/
private theorem unitOfNeZero_rel {Y : Scheme.{0}} [IsIntegral Y] (g : Y.functionField)
    (hg : g ≠ 0) (s t : Γ(Y, ⊤)) (h : g * Y.germToFunctionField ⊤ s = Y.germToFunctionField ⊤ t) :
    (unitOfNeZero g hg : Mori.RationalFunctions Y) *
        Mori.rationalFunctionsPresheafTopEquiv Y
          (((Mori.toRationalFunctionsPresheaf Y).app (Opposite.op ⊤)).hom s) =
      Mori.rationalFunctionsPresheafTopEquiv Y
        (((Mori.toRationalFunctionsPresheaf Y).app (Opposite.op ⊤)).hom t) := by
  apply (Mori.rationalFunctionsEquivFunctionField Y).injective
  rw [map_mul, rationalFunctionsEquivFunctionField_unitOfNeZero,
    rationalFunctionsEquiv_toRationalFunctionsPresheaf,
    rationalFunctionsEquiv_toRationalFunctionsPresheaf]
  exact h

/-- The rational function `χ^ψ` of the affine toric variety, in its function field. -/
private noncomputable def charFF [IsIntegral TV] (χ : RT) :
    (TV).functionField :=
  (TV).germToFunctionField ⊤ ((Scheme.ΓSpecIso (CommRingCat.of RT)).inv χ)

/-- The data `(ρ, v)` of a ray `ρ` of `σ` with primitive generator `v` whose toric divisor is the
ideal sheaf of `E`. -/
private abbrev RayDat (E : Mori.PrimeDivisor TV)
    (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ) : Prop :=
  PointedCone.IsRayOf pT ρ σ ∧
    TensorProduct.mk ℤ ℝ Ñ 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] Ñ)) = Set.range (fun n : ℕ => n • v) ∧
    ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} ∧
    E.idealSheaf = toricDivisor ℂ ℝ pT (σ : Set (ℝ ⊗[ℤ] Ñ)) (ρ : Set (ℝ ⊗[ℤ] Ñ))

private theorem charFF_ne_zero [IsIntegral TV] {χ : RT} (hχ0 : χ ≠ 0) : charFF χ ≠ 0 := by
  unfold charFF
  haveI : Nonempty (⊤ : (TV).Opens) := ⟨⟨genericPoint TV, trivial⟩⟩
  have hinj := Scheme.germToFunctionField_injective (TV) ⊤
  have hinj2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of RT)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of RT)).inv).1
  refine (map_ne_zero_iff (Scheme.germToFunctionField (TV) ⊤).hom hinj).2 ?_
  exact (map_ne_zero_iff _ hinj2).2 hχ0

private theorem char_ne_zero {ψ : Module.Dual ℤ Ñ} {χ : RT}
    (hχ : (χ : AddMonoidAlgebra ℂ (Module.Dual ℤ Ñ)) = AddMonoidAlgebra.single ψ 1) : χ ≠ 0 := by
  intro h0
  rw [h0] at hχ
  have h2 : (AddMonoidAlgebra.single ψ (1 : ℂ) : AddMonoidAlgebra ℂ (Module.Dual ℤ Ñ)) = 0 := by
    rw [← hχ]
    simp
  simp at h2

set_option synthInstance.maxHeartbeats 200000 in
/-- The coefficient of the divisor of the boundary monomial at a prime divisor is the number of
rays whose toric divisor it is. -/
private theorem coeff_principalDivisor_charFF [IsIntegral TV] [IsLocallyNoetherian TV]
    [IsNormal TV] (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] Ñ)).Salient) {n : ℕ} {φ : Ñ →ₗ[ℤ] (Fin n → ℤ)}
    (hws : PointedCone.IsWeaklySemistable pT σ φ) (χ : RT)
    (hχ : (χ : AddMonoidAlgebra ℂ (Module.Dual ℤ Ñ)) =
      AddMonoidAlgebra.single (boundaryMonomialExponent φ) 1)
    (E : Mori.PrimeDivisor TV) :
    (Mori.principalDivisor (unitOfNeZero (charFF χ) (charFF_ne_zero (char_ne_zero hχ)))).coeff E =
      ∑ᶠ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ) (_ : RayDat E ρ v), (1 : ℤ) := by
  classical
  have hrel := unitOfNeZero_rel (charFF χ) (charFF_ne_zero (char_ne_zero hχ))
    ((Scheme.ΓSpecIso (CommRingCat.of RT)).inv.hom 1)
    ((Scheme.ΓSpecIso (CommRingCat.of RT)).inv.hom χ) (by
      simp [charFF])
  have h := PointedCone.IsRationalPolyhedral.coeff_principalDivisor_character (k := ℂ) pT hσ hσs
    (boundaryMonomialExponent φ) χ 1 one_ne_zero (by rw [hχ]; simp [AddMonoidAlgebra.of'_apply])
    (unitOfNeZero (charFF χ) (charFF_ne_zero (char_ne_zero hχ))) hrel E
  rw [h]
  refine finsum_congr fun ρ => finsum_congr fun v => ?_
  rw [finsum_eq_if, finsum_eq_if]
  split_ifs with hc
  · exact PointedCone.IsWeaklySemistable.boundaryMonomialExponent_apply_eq_one hws hc.1 hc.2.1
      hc.2.2.1
  · rfl

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
/-- **The toric side.** For a weakly semistable cone `(σ, φ)` and `0 < ε ≤ 1`, the toric variety
`X_σ` is a pair with `K_{X_σ}` `ℚ`-Cartier, and every log discrepancy `b` of a divisor `D` over
`X_σ` with respect to the zero boundary satisfies `b - (1 - ε) ord_D(χ^ψ) > 0`. -/
private theorem toric_side [IsIntegral TV] [IsLocallyNoetherian TV] [IsNormal TV]
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] Ñ)).Salient) {n : ℕ} {φ : Ñ →ₗ[ℤ] (Fin n → ℤ)}
    (hws : PointedCone.IsWeaklySemistable pT σ φ) {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (χ : RT) (hχ : (χ : AddMonoidAlgebra ℂ (Module.Dual ℤ Ñ)) =
      AddMonoidAlgebra.single (boundaryMonomialExponent φ) 1) :
    Mori.IsPair sTV (0 : Mori.QDivisor TV) ∧
      ∀ (n' : ℕ) (D : DivisorOver ℂ sTV) (b : ℝ),
        MMP.Intersection.IsLogDiscrepancy sTV n' 0 D b →
          0 < b - ((1 - ε : ℚ) : ℝ) * (((D.orderFunction (charFF χ)).untop₀ : ℤ) : ℝ) := by
  classical
  obtain ⟨-, -, -, hvar⟩ := toric_instances hσ hσs
  haveI := hvar.toLocallyOfFiniteType
  haveI := hvar.toQuasiCompact
  haveI : CompactSpace TV := QuasiCompact.compactSpace_of_compactSpace sTV
  have hne : charFF χ ≠ 0 := charFF_ne_zero (char_ne_zero hχ)
  set DT : Divisor TV := Mori.principalDivisor (unitOfNeZero (charFF χ) hne) with hDT
  have hDTc : DT.IsCartier := Divisor.isCartier_principalDivisor _
  have hDTcoeff : ∀ E : Mori.PrimeDivisor TV, DT.coeff E =
      ∑ᶠ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ) (_ : RayDat E ρ v), (1 : ℤ) :=
    fun E => coeff_principalDivisor_charFF hσ hσs hws χ hχ E
  obtain ⟨K, -, hK⟩ :=
    PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor (k := ℂ) pT hσ hσs
  let m : Ñ →ₗ[ℤ] ℚ := ε • ((Algebra.linearMap ℤ ℚ) ∘ₗ boundaryMonomialExponent φ)
  have hmv : ∀ v, m v = ε * ((boundaryMonomialExponent φ v : ℤ) : ℚ) := fun v => by
    simp [m]
  let Δ : Mori.QDivisor TV := ((1 - ε : ℚ)) • Divisor.toQDivisor DT
  have hΔcoeff : ∀ E : Mori.PrimeDivisor TV, Δ.coeff E = (1 - ε) * (DT.coeff E : ℚ) := fun E => by
    simp [Δ]
  have hpsi : ∀ (E : Mori.PrimeDivisor TV) (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ),
      RayDat E ρ v → boundaryMonomialExponent φ v = 1 := fun E ρ v hc =>
    PointedCone.IsWeaklySemistable.boundaryMonomialExponent_apply_eq_one hws hc.1 hc.2.1 hc.2.2.1
  have hm : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ), PointedCone.IsRayOf pT ρ σ →
      TensorProduct.mk ℤ ℝ Ñ 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] Ñ)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} → 0 < m v := by
    intro ρ v h1 h2 h3
    rw [hmv, PointedCone.IsWeaklySemistable.boundaryMonomialExponent_apply_eq_one hws h1 h2 h3]
    simpa using hε₀
  have hΔ : ∀ E : Mori.PrimeDivisor TV, Δ.coeff E =
      ∑ᶠ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ) (_ : PointedCone.IsRayOf pT ρ σ ∧
          TensorProduct.mk ℤ ℝ Ñ 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] Ñ)) =
            Set.range (fun n : ℕ => n • v) ∧
          ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} ∧
          E.idealSheaf = toricDivisor ℂ ℝ pT (σ : Set (ℝ ⊗[ℤ] Ñ)) (ρ : Set (ℝ ⊗[ℤ] Ñ))),
        (1 - m v) := by
    intro E
    have h1 : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ), RayDat E ρ v → (1 - m v) = 1 - ε := by
      intro ρ v hc
      rw [hmv, hpsi E ρ v hc]
      simp
    calc Δ.coeff E = (1 - ε) * (DT.coeff E : ℚ) := hΔcoeff E
      _ = ∑ᶠ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ) (_ : RayDat E ρ v), (1 - ε) := by
        rw [finsum_const_ray_eq, hDTcoeff E, mul_comm]
      _ = _ := by
        refine finsum_congr fun ρ => finsum_congr fun v => finsum_congr fun hc => ?_
        rw [h1 ρ v hc]
  have hkl : Mori.IsKltPair sTV (Module.finrank ℤ Ñ) K Δ :=
    PointedCone.IsRationalPolyhedral.isKltPair_sum_toricDivisor pT hσ hσs m hm Δ hΔ hK
  have hΔnn : ∀ P, 0 ≤ Δ.coeff P := fun E => by
    rw [hΔcoeff, hDTcoeff]
    have h0 : (0 : ℚ) ≤ ((∑ᶠ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)) (v : Ñ) (_ : RayDat E ρ v),
      (1 : ℤ) : ℤ) : ℚ) := by exact_mod_cast finsum_count_nonneg _
    exact mul_nonneg (by linarith) h0
  have hFP : Fourfold.IsPair sTV Δ := ⟨Complex.isAlgClosed, inferInstance, hkl.isPair, hΔnn⟩
  have hkF : Fourfold.IsKltPair sTV Δ :=
    (Fourfold.isKltPair_iff_mori_isKltPair sTV hK hFP).mpr hkl
  refine ⟨?_, fun n' D b hb => ?_⟩
  · obtain ⟨hXv, n0, K0, hK0, hQ0⟩ := hkl.isPair
    refine ⟨hXv, n0, K0, hK0, ?_⟩
    have := isQCartier_add' hQ0 (isQCartier_neg' (isQCartier_qsmul_toQDivisor hDTc (1 - ε)))
    simpa [Δ] using this
  · have hh : ∀ Γ : Mori.PrimeDivisor TV, (Γ.support ∩ (⊤ : (TV).Opens)).Nonempty →
        DT.coeff Γ = (TV).ord (charFF χ) Γ.genericPoint := fun Γ _ => by
      rw [hDT, Mori.coeff_principalDivisor,
        Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
        rationalFunctionsEquivFunctionField_unitOfNeZero]
    set t : ℝ := ((1 - ε : ℚ) : ℝ) with ht
    have hiff := MMP.Intersection.isLogDiscrepancy_smul_iff (n := n') hDTc hh D trivial t
      (b - t * (((D.orderFunction (charFF χ)).untop₀ : ℤ) : ℝ))
    rw [sub_add_cancel] at hiff
    have hlog := hiff.mpr hb
    have hΔR : QDivisor.toRDivisor Δ = t • Divisor.toRDivisor DT :=
      toRDivisor_qsmul_toQDivisor (1 - ε) DT
    rw [← hΔR] at hlog
    exact hkF.2 n' D _ hlog

end ToricSide

section EtaleTransfer

variable {Y₀ Yₑ : Scheme.{0}} [IsIntegral Y₀] [IsLocallyNoetherian Y₀] [IsNormal Y₀]
  [IsIntegral Yₑ] [IsLocallyNoetherian Yₑ] [IsNormal Yₑ]
  {s₀ : Y₀ ⟶ Spec (.of ℂ)} {sₑ : Yₑ ⟶ Spec (.of ℂ)} (q : Yₑ ⟶ Y₀) [Etale q] [IsDominant q]

/-- Log discrepancies for the zero boundary agree along a dominant étale morphism, for divisors
over the source and the target related by `q^*`. -/
private theorem etale_isLogDiscrepancy_iff (hq : q ≫ s₀ = sₑ)
    (h₀ : Mori.IsPair s₀ (0 : Mori.QDivisor Y₀)) (hₑ : Mori.IsNormalVariety ℂ sₑ)
    (Dₑ : DivisorOver ℂ sₑ) (D₀ : DivisorOver ℂ s₀) (hDₑ : IsProper Dₑ.f) (hD₀ : IsProper D₀.f)
    (hv : ∀ φ, D₀.valuation φ = Dₑ.valuation (functionFieldMap q φ)) (n : ℕ) (a : ℝ) :
    MMP.Intersection.IsLogDiscrepancy sₑ n 0 Dₑ a ↔ MMP.Intersection.IsLogDiscrepancy s₀ n 0 D₀ a := by
  subst hq
  exact (MMP.Intersection.isLogDiscrepancy_iff_of_etale s₀ q h₀ hₑ Dₑ.valuation
    ⟨Dₑ, hDₑ, rfl⟩).2.2 Dₑ D₀ hDₑ hD₀ rfl (Valuation.ext fun φ => hv φ) n a

/-- A divisor over the source of a dominant étale morphism descends to a divisor over the
target with proper morphism and the restricted valuation. -/
private theorem etale_exists_descent (hq : q ≫ s₀ = sₑ)
    (h₀ : Mori.IsPair s₀ (0 : Mori.QDivisor Y₀)) (hₑ : Mori.IsNormalVariety ℂ sₑ)
    (Dₑ : DivisorOver ℂ sₑ) (hDₑ : IsProper Dₑ.f) :
    ∃ D₀ : DivisorOver ℂ s₀, IsProper D₀.f ∧ ∀ φ, D₀.valuation φ = Dₑ.valuation (functionFieldMap q φ) := by
  subst hq
  obtain ⟨-, ⟨D₀, hD₀p, hD₀v⟩, -⟩ := MMP.Intersection.isLogDiscrepancy_iff_of_etale s₀ q h₀ hₑ
    Dₑ.valuation ⟨Dₑ, hDₑ, rfl⟩
  exact ⟨D₀, hD₀p, fun φ => by rw [← hD₀v]; rfl⟩

end EtaleTransfer

section ChartFunctionField

/-- The pull-back of function fields sends the function `s ∈ Γ(X, V)` to `φ^♯ s`. -/
private theorem functionFieldMap_germToFunctionField {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] (φ : Y ⟶ X) [IsDominant φ] {V : X.Opens} {η : Y} (hη : φ η ∈ V)
    [Nonempty V] [Nonempty (φ ⁻¹ᵁ V)] (s : Γ(X, V)) :
    functionFieldMap φ (X.germToFunctionField V s) =
      Y.germToFunctionField (φ ⁻¹ᵁ V) (φ.app V s) := by
  have hη' : η ∈ φ ⁻¹ᵁ V := hη
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := V) (x := φ η) hη s,
    MMP.Mori.functionFieldMap_algebraMap_stalk φ η, Scheme.Hom.germ_stalkMap_apply φ V η hη,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := φ ⁻¹ᵁ V) (x := η) hη']

/-- Restriction of sections does not change the associated rational function. -/
private theorem germToFunctionField_res {X : Scheme.{0}} [IsIntegral X] {V T : X.Opens}
    [Nonempty V] [Nonempty T] (hVT : V ≤ T) (s : Γ(X, T)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE hVT).op s) = X.germToFunctionField T s := by
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty V›
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hx,
    ← Scheme.algebraMap_germ_eq_germToFunctionField X (hVT hx)]
  congr 1
  exact X.presheaf.germ_res_apply (homOfLE hVT) x hx s

/-- The relation `g^* h = u · c^* χ` of the absolute chart, read in function fields. -/
private theorem functionFieldMap_chart {X W T : Scheme.{0}} [IsIntegral X] [IsIntegral W]
    [IsIntegral T] (g : W ⟶ X) [IsDominant g] (c : W ⟶ T) [IsDominant c] (U : X.Opens)
    [Nonempty U] (hgU : Set.range g.base ⊆ U) (h : Γ(X, U)) (u : Γ(W, ⊤)) (t : Γ(T, ⊤))
    (hgh : g.app U h = W.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op
      (u * c.appTop.hom t)) :
    functionFieldMap g (X.germToFunctionField U h) =
      W.germToFunctionField ⊤ u * functionFieldMap c (T.germToFunctionField ⊤ t) := by
  have hη : g (genericPoint W) ∈ U := hgU ⟨genericPoint W, rfl⟩
  haveI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint W, hη⟩⟩
  haveI : Nonempty (⊤ : W.Opens) := ⟨⟨genericPoint W, trivial⟩⟩
  rw [functionFieldMap_germToFunctionField g hη, hgh,
    germToFunctionField_res (le_top : g ⁻¹ᵁ U ≤ ⊤), map_mul,
    functionFieldMap_germToFunctionField_top]

end ChartFunctionField

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
open TensorProduct in
/-- **Positivity of log discrepancies.** For a weakly semistable morphism `f` over an snc pair,
a divisor `D` over `X` and a log discrepancy `a` of `D` with respect to `(X, (1 - ε) D_X)`,
`a > 0`. -/
private theorem pos_of_isLogDiscrepancy {X B : Scheme.{0}} {sB : B ⟶ Spec (.of ℂ)}
    {DB : Divisor B} {f : X ⟶ B} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (hB : IsSNCPair sB DB) (hX : IsNormalVariety ℂ (f ≫ sB)) (hf : IsWeaklySemistable sB DB f)
    (hpair0 : Mori.IsPair (f ≫ sB) (0 : Mori.QDivisor X))
    (hDc : (preimageDivisor f DB.supp).IsCartier) {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {n : ℕ}
    (D : DivisorOver ℂ (f ≫ sB)) (a : ℝ)
    (ha : MMP.Intersection.IsLogDiscrepancy (f ≫ sB) n
      (((1 - ε : ℚ) : ℝ) • Divisor.toRDivisor (preimageDivisor f DB.supp)) D a) :
    0 < a := by
  classical
  haveI hXv : Mori.IsVariety ℂ (f ≫ sB) := hX.1
  haveI : LocallyOfFiniteType (f ≫ sB) := hXv.toLocallyOfFiniteType
  haveI : QuasiCompact (f ≫ sB) := hXv.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : IsNoetherian X := {}
  haveI hDp : IsProper D.f := ha.2.1
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  -- a closed point of the centre of `D`
  have hηc : D.f D.E.genericPoint ∈ (D.center : Set X) := by
    rw [D.center_eq_closure_genericPoint]; exact subset_closure rfl
  obtain ⟨x, hxcen, hxc⟩ := (closedPoints_of_locallyOfFiniteType_field ℂ).2.1 (f ≫ sB)
    (D.center : Set X) D.center.isClosed ⟨_, hηc⟩
  -- the absolute chart at `x`
  obtain ⟨Ñ, _, _, _, nn, σ, φ, hσ, hσs, hws, W, g, c, hWaff, hWnv, hg, hc, hcomm, hxg, U,
    hgU, h, hh, χ, hχ, u, hu, hgh⟩ :=
    IsWeaklySemistable.exists_etale_affineToricVariety hB hf hxc
  obtain ⟨hV, hNW⟩ := hWnv
  haveI : IsAffine W := hWaff
  haveI : IsIntegral W := hV.toIsIntegral
  haveI : IsNormal W := hNW
  haveI : Etale g := hg
  haveI : Etale c := hc
  haveI : LocallyOfFiniteType (g ≫ f ≫ sB) := hV.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (g ≫ f ≫ sB)
  haveI : IsDominant g := (isDominant_and_topologicalKrullDim_eq_of_etale (f ≫ sB) g).1
  obtain ⟨hI, hL, hNo, hvarT⟩ := toric_instances hσ hσs
  haveI := hI
  haveI := hL
  haveI := hNo
  set sT : affineToricVariety ℂ ℝ (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)
      (σ : Set (ℝ ⊗[ℤ] Ñ)) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ)))))) with hsT
  haveI : LocallyOfFiniteType sT := hvarT.toLocallyOfFiniteType
  haveI : IsDominant c := (isDominant_and_topologicalKrullDim_eq_of_etale sT c).1
  have hgU' : Set.range g.base ⊆ U := by
    rintro _ ⟨w, rfl⟩
    exact hgU (show w ∈ (⊤ : W.Opens) from trivial)
  obtain ⟨w₀, hw₀⟩ := hxg
  haveI : Nonempty U := ⟨⟨x, hw₀ ▸ hgU' ⟨w₀, rfl⟩⟩⟩
  have hh' : (X.basicOpen h : Set X) = (U : Set X) \ f.base ⁻¹' (DB.supp : Set B) := by
    have hle : (X.basicOpen h : Set X) ⊆ U := X.basicOpen_le h
    ext y
    constructor
    · intro hy
      refine ⟨hle hy, fun hyZ => ?_⟩
      have : y ∈ (U : Set X) \ (X.basicOpen h : Set X) := by
        rw [hh]; exact ⟨hyZ, hle hy⟩
      exact this.2 hy
    · rintro ⟨hyU, hyZ⟩
      by_contra hy
      have : y ∈ (U : Set X) \ (X.basicOpen h : Set X) := ⟨hyU, hy⟩
      rw [hh] at this
      exact hyZ this.1
  have hgh' : g.app U h = W.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op
      ((hu.unit : Γ(W, ⊤)) * c.appTop ((Scheme.ΓSpecIso _).inv χ)) := by
    rw [IsUnit.unit_spec, ← hgh, Scheme.Hom.appLE]
    rw [← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp, ← op_comp]
    have hid : homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤) ≫ homOfLE hgU = 𝟙 (g ⁻¹ᵁ U) :=
      Subsingleton.elim _ _
    rw [hid]
    simp
  have hcoeff : ∀ Γ : Mori.PrimeDivisor X, ((Γ.support : Set X) ∩ Set.range g.base).Nonempty →
      (preimageDivisor f DB.supp).coeff Γ =
        X.ord (algebraMap Γ(X, U) X.functionField h) Γ.genericPoint :=
    fun Γ hΓ => PointedCone.IsWeaklySemistable.coeff_preimageDivisor_eq_ord (k := ℂ)
      (p := (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)) hws hσ hσs
      (ψ := boundaryMonomialExponent φ) rfl f DB.supp g c U hgU' h hh' hu.unit χ hχ hgh' Γ hΓ
  haveI : UniversallyOpen g := UniversallyOpen.of_flat g
  let Vg : X.Opens := ⟨Set.range g.base, (Scheme.Hom.isOpenMap g).isOpen_range⟩
  have hE : D.f D.E.genericPoint ∈ Vg := by
    have hx : x ∈ closure {D.f D.E.genericPoint} := D.center_eq_closure_genericPoint ▸ hxcen
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx Vg Vg.isOpen ⟨w₀, hw₀⟩
    rw [Set.mem_singleton_iff.1 hy] at hyV
    exact hyV
  have hlog1 := (MMP.Intersection.isLogDiscrepancy_smul_iff hDc (U := Vg)
    (h := algebraMap Γ(X, U) X.functionField h) (fun Γ hΓ => hcoeff Γ hΓ) D hE
    ((1 - ε : ℚ) : ℝ) a).mp ha
  haveI hVar' : Mori.IsVariety ℂ (g ≫ f ≫ sB) := hV
  obtain ⟨D', hD'p, hD'v⟩ :=
    DivisorOver.exists_lift_of_etale (sX := f ≫ sB) g D ⟨x, hxcen, w₀, hw₀⟩
  have hlog2 := ((etale_isLogDiscrepancy_iff g rfl hpair0 ⟨hV, hNW⟩ D' D hD'p hDp
    (fun φ => (hD'v φ).symm) n _).mpr hlog1)
  obtain ⟨hP0T, hTpos⟩ := toric_side hσ hσs hws hε₀ hε₁ χ hχ
  obtain ⟨D'', hD''p, hD''v⟩ := etale_exists_descent c hcomm hP0T ⟨hV, hNW⟩ D' hD'p
  have hlog3 := (etale_isLogDiscrepancy_iff c hcomm hP0T ⟨hV, hNW⟩ D' D'' hD'p hD''p hD''v
    n _).mp hlog2
  have hpos := hTpos n D'' _ hlog3
  -- comparison of the orders of `h` and `χ^ψ`
  have hne : charFF χ ≠ 0 := charFF_ne_zero (char_ne_zero hχ)
  have hchart : functionFieldMap g (algebraMap Γ(X, U) X.functionField h) =
      W.germToFunctionField ⊤ (hu.unit : Γ(W, ⊤)) * functionFieldMap c (charFF χ) :=
    functionFieldMap_chart g c U hgU' h (hu.unit : Γ(W, ⊤)) _ hgh'
  have hu1 : D'.valuation (W.germToFunctionField ⊤ (hu.unit : Γ(W, ⊤))) = 1 :=
    valuation_germ_of_isUnit D' hu.unit.isUnit
  have hcne : functionFieldMap c (charFF χ) ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap c).injective).2 hne
  have hguz : W.germToFunctionField ⊤ (hu.unit : Γ(W, ⊤)) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hu1
    exact zero_ne_one hu1
  have hhne : algebraMap Γ(X, U) X.functionField h ≠ 0 := fun h0 => by
    have := hchart
    rw [h0, map_zero] at this
    exact mul_ne_zero hguz hcne this.symm
  have hval : D''.valuation (charFF χ) = D.valuation (algebraMap Γ(X, U) X.functionField h) := by
    rw [hD''v, ← hD'v, hchart, map_mul, hu1, one_mul]
  have hord := untop_eq_of_valuation_eq D'' D hne hhne hval
  rw [hord] at hpos
  linarith

/-- **Weakly semistable morphisms have klt total spaces.** Let `(B, D_B)` be an snc pair over
`ℂ`, `X` a normal variety over `ℂ`, and
`f : X ⟶ B` weakly semistable over `(B, D_B)`. Then for every rational `ε` with `0 < ε ≤ 1` and
every canonical divisor `K` of `X` of dimension `n`, the pair `(X, (1 - ε) f⁻¹(Supp D_B)_red)` is
klt. -/
@[mmp "thm_tsr_ws_klt"]
public theorem IsWeaklySemistable.isKltPair_smul_preimageDivisor
    {X B : Scheme.{0}} {sB : B ⟶ Spec (.of ℂ)} {DB : Divisor B}
    {f : X ⟶ B} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (hB : IsSNCPair sB DB) (hX : IsNormalVariety ℂ (f ≫ sB)) (hf : IsWeaklySemistable sB DB f)
    {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor (f ≫ sB) n) :
    IsKltPair (f ≫ sB) n K ((1 - ε) • Divisor.toQDivisor (preimageDivisor f DB.supp)) := by
  classical
  haveI hXv : Mori.IsVariety ℂ (f ≫ sB) := hX.1
  haveI : LocallyOfFiniteType (f ≫ sB) := hXv.toLocallyOfFiniteType
  haveI : QuasiCompact (f ≫ sB) := hXv.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  obtain ⟨ω, -, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKeq : K = divisorOfForm ω := by
    ext Γ
    exact (hω Γ).symm
  have hKc : K.IsCartier := by
    rw [hKeq]
    exact hf.isCartier_divisorOfForm hK.topologicalKrullDim_eq ω
  have hDc : (preimageDivisor f DB.supp).IsCartier :=
    IsWeaklySemistable.isCartier_preimageDivisor hB hf
  have hpair0 : Mori.IsPair (f ≫ sB) (0 : Mori.QDivisor X) :=
    Mori.isPair_of_isCanonicalDivisor hX hK (by
      rw [add_zero]
      exact QDivisor.isQCartier_toQDivisor hKc)
  have hMP : Mori.IsPair (f ≫ sB)
      ((1 - ε) • Divisor.toQDivisor (preimageDivisor f DB.supp)) :=
    Mori.isPair_of_isCanonicalDivisor hX hK
      (isQCartier_add' (QDivisor.isQCartier_toQDivisor hKc)
        (isQCartier_qsmul_toQDivisor hDc (1 - ε)))
  have hnn : ∀ P, 0 ≤ ((1 - ε) • Divisor.toQDivisor (preimageDivisor f DB.supp)).coeff P := by
    intro P
    have h1 : (0 : ℚ) ≤ 1 - ε := by linarith
    have h2 : (0 : ℚ) ≤ ((preimageDivisor f DB.supp).coeff P : ℚ) := by
      exact_mod_cast coeff_preimageDivisor_nonneg f DB.supp P
    simpa using mul_nonneg h1 h2
  have hFP : Fourfold.IsPair (f ≫ sB)
      ((1 - ε) • Divisor.toQDivisor (preimageDivisor f DB.supp)) :=
    ⟨Complex.isAlgClosed, inferInstance, hMP, hnn⟩
  refine (Fourfold.isKltPair_iff_mori_isKltPair (f ≫ sB) hK hFP).1 ⟨hFP, fun n' D a ha => ?_⟩
  rw [toRDivisor_qsmul_toQDivisor] at ha
  exact pos_of_isLogDiscrepancy hB hX hf hpair0 hDc hε₀ hε₁ D a ha

end MMP
