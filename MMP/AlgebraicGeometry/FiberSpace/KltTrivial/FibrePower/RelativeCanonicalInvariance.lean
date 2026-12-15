module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafTransport
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.DivisorOverValuationIso
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms

/-!
# Invariance of the relative canonical divisor under automorphisms

Let `p : V → X` and `h : V → T` be dominant morphisms, `Ω` a rational top form on `X` and `ω_T` a
rational top form on `T` whose divisor is Cartier, and let
`K_{V/T} = div_V(p^* Ω) - h^* div_T(ω_T)` be the relative canonical divisor
`relativeCanonicalDivisor`. If `φ` is an automorphism of `V` over `T` and over `X` (`h ∘ φ = h`,
`p ∘ φ = p`), then `φ^* K_{V/T} = K_{V/T}`: since `φ^* p^* Ω = (p ∘ φ)^* Ω = p^* Ω` and orders of
vanishing are transported by `φ`, the divisor `div_V(p^* Ω)` is invariant, and so is
`h^* div_T(ω_T)` as `h ∘ φ = h`.

## Main results

* `coeff_relativeCanonicalDivisor_eq_of_isIso`: the relative canonical divisor is invariant
  under an automorphism of `V` over `T` and over `X`.

## Implementation notes

* The invariance `φ^* D = D` of a divisor `D = ∑ d_P P` is stated through generic points:
  `d_{P'} = d_P` whenever `φ(η_{P'}) = η_P`, that is, `P' = φ⁻¹(P)`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori MMP.Threefold.Mori.Helpers

section Helpers

/-- The coefficient of the pull-back of a Cartier divisor `D` along a morphism `g` inducing an
isomorphism of stalks at the generic point `η_H` of a prime divisor `H`, with `g(η_H) = η_G`, is
the coefficient of `D` along `G`. -/
private theorem coeff_eq_of_isPullback_of_isIso {Y Y' : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] (g : Y' ⟶ Y) {D : Divisor Y} (hDc : D.IsCartier)
    {hD : ∀ Z : irreducibleComponents Y', g (componentGenericPoint Y' Z) ∉ D.supp}
    {D' : Divisor Y'} (hpb : D.IsPullback g hD D')
    (H : MMP.Mori.PrimeDivisor Y') (G : MMP.Mori.PrimeDivisor Y)
    (heq : g H.genericPoint = G.genericPoint) [IsIso (g.stalkMap H.genericPoint)] :
    D'.coeff H = D.coeff G := by
  obtain ⟨U, hU, φ, hφ⟩ := hDc G.genericPoint
  have hE : (H.support ∩ g ⁻¹ᵁ U).Nonempty :=
    ⟨H.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support H,
      show g H.genericPoint ∈ U from heq ▸ hU⟩
  rw [hpb U φ hφ H hE,
    hφ G ⟨G.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support G, hU⟩]
  have hZ := H.map_componentGenericPoint_mem g hE
  have hW : g (componentGenericPoint Y' H.component) ∈ G.component.1 := by
    have h2 : (G.component : Set Y) = Set.univ := by
      have h1 : (G.component : Set Y) ∈ irreducibleComponents Y := G.component.2
      exact Set.eq_univ_of_univ_subset
        (h1.2 (IrreducibleSpace.isIrreducible_univ Y) (Set.subset_univ _))
    show _ ∈ (G.component : Set Y)
    rw [h2]; trivial
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZ (hD H.component) hW
  rw [pullbackComponent_eq hD hφ hZ hW a ha]
  exact MMP.Positivity.ordUnit_stalkMap_eq_ord H G heq φ hW a ha

/-- The order along a prime divisor of the pull-back `p^* τ` is unchanged when the morphism `p`
is replaced by an equal one. -/
private theorem ordForm_pullback_congr {k : Type u} [Field k] {X V : Scheme.{u}} [IsIntegral X]
    [IsIntegral V] [IsLocallyNoetherian V] {sX : X ⟶ Spec (.of k)} {d : ℕ} {m : ℤ}
    (τ : RationalPluriForms sX d m) (q p : V ⟶ X) [IsDominant q] [IsDominant p] (hq : q = p)
    (P : MMP.Mori.PrimeDivisor V) :
    P.ordForm (pullbackRationalPluriForms sX q τ) = P.ordForm (pullbackRationalPluriForms sX p τ) := by
  subst hq
  rfl

/-- **Invariance of the order of a pulled-back form.** If `φ` is an automorphism of `V` with
`φ ≫ p = p`, then the order of `p^* τ` along `P'` and along `P` agree whenever
`φ(η_{P'}) = η_P`. -/
private theorem ordForm_pullback_eq_of_isIso {k : Type u} [Field k] {X V : Scheme.{u}}
    [IsIntegral X] [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    {sX : X ⟶ Spec (.of k)} (p : V ⟶ X) [IsDominant p] (φ : V ⟶ V) [IsIso φ]
    (hφp : φ ≫ p = p) {d : ℕ} (τ : RationalPluriForms sX d 1)
    (P P' : MMP.Mori.PrimeDivisor V) (hP : φ P'.genericPoint = P.genericPoint) :
    P'.ordForm (pullbackRationalPluriForms sX p τ) =
      P.ordForm (pullbackRationalPluriForms sX p τ) := by
  classical
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  haveI := isScalarTower_functionFieldMap sX p
  by_cases hgen : ∃ ω : ⋀[X.functionField]^d Ω[X.functionField⁄k],
      IsPullbackGenerator V.functionField ω
  swap
  · have h0 : pullbackRationalPluriForms sX p τ = 0 := by
      unfold pullbackRationalPluriForms pullbackForms
      rw [dif_neg hgen]
      rfl
    rw [h0, PrimeDivisor.ordForm_zero, PrimeDivisor.ordForm_zero]
  obtain ⟨ω, hω⟩ := hgen
  have hbij : Function.Bijective (functionFieldMap φ) :=
    functionFieldMap_bijective_of_isOpenImmersion φ ⊤ ⟨genericPoint V, trivial⟩
  have h1 := PrimeDivisor.ordForm_pullbackRationalPluriForms_of_isIso (sX := p ≫ sX) φ hbij P' P hP (pullbackRationalPluriForms sX p τ)
  have hcomp : pullbackRationalPluriForms (p ≫ sX) φ (pullbackRationalPluriForms sX p τ) =
      pullbackRationalPluriForms sX (φ ≫ p) τ := by
    have hT : @IsScalarTower X.functionField V.functionField V.functionField
        (functionFieldMapAlgebra p).toSMul (functionFieldMapAlgebra φ).toSMul
        (functionFieldMapAlgebra (φ ≫ p)).toSMul :=
      @IsScalarTower.of_algebraMap_eq X.functionField V.functionField V.functionField _ _ _
        (functionFieldMapAlgebra p) (functionFieldMapAlgebra φ)
        (functionFieldMapAlgebra (φ ≫ p)) fun x =>
        (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply φ p x).symm
    have hω' := @IsPullbackGenerator.of_bijective k _ V.functionField V.functionField _ _
      (functionFieldAlgebra (p ≫ sX)) (functionFieldAlgebra (φ ≫ p ≫ sX))
      (functionFieldMapAlgebra φ) (isScalarTower_functionFieldMap (p ≫ sX) φ) hbij d _
      hω.2.1 hω.2.2
    exact @pullbackForms_comp k _ d 1 X.functionField V.functionField V.functionField _ _ _
      (functionFieldAlgebra sX) (functionFieldAlgebra (p ≫ sX)) (functionFieldAlgebra (φ ≫ p ≫ sX))
      (functionFieldMapAlgebra p) (functionFieldMapAlgebra φ) (functionFieldMapAlgebra (φ ≫ p))
      (isScalarTower_functionFieldMap sX p) (isScalarTower_functionFieldMap (p ≫ sX) φ)
      (isScalarTower_functionFieldMap sX (φ ≫ p)) hT _ hω hω' τ
  rw [hcomp] at h1
  rw [← h1]
  exact (ordForm_pullback_congr τ (φ ≫ p) p hφp P').symm

end Helpers

/-- **The relative canonical divisor is invariant.** Let `φ` be an automorphism of `V` over `T`
and over `X` (`φ ≫ h = h`, `φ ≫ p = p`). Then `φ^* K_{V/T} = K_{V/T}` for the relative canonical
divisor `K_{V/T} = div_V(p^* Ω) - h^* div_T(ω_T)`: for prime divisors `P`, `P'` of `V` with
`φ(η_{P'}) = η_P`, the coefficients of `K_{V/T}` at `P'` and at `P` agree. -/
@[mmp "lem_msp_power_generation_eigenprojector_relative_canonical"]
public theorem coeff_relativeCanonicalDivisor_eq_of_isIso {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] {n nT : ℕ}
    (Ω : RationalPluriForms sX n 1)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (ωT : RationalPluriForms sT nT 1)
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] (h : V ⟶ T) [IsDominant h]
    (φ : V ⟶ V) [IsIso φ] (hφh : φ ≫ h = h) (hφp : φ ≫ p = p)
    (P P' : Mori.PrimeDivisor V) (hP : φ P'.genericPoint = P.genericPoint) :
    (relativeCanonicalDivisor sX Ω ωT hωT p h).coeff P' =
      (relativeCanonicalDivisor sX Ω ωT hωT p h).coeff P := by
  classical
  have hB := map_componentGenericPoint_notMem_supp_of_isDominant h (divisorOfForm ωT)
  have hpb : (divisorOfForm ωT).IsPullback h hB ((divisorOfForm ωT).pullback hωT hB) :=
    Divisor.isPullback_pullback hωT hB
  have hB'c : ((divisorOfForm ωT).pullback hωT hB).IsCartier :=
    hωT.isCartier_pullback h hB
  have hBφ := map_componentGenericPoint_notMem_supp_of_isDominant φ
    ((divisorOfForm ωT).pullback hωT hB)
  obtain ⟨B'', hpb2⟩ := hB'c.exists_isPullback hBφ
  have hpb3 : (divisorOfForm ωT).IsPullback h hB B'' :=
    MMP.ProgramBaseChange.divisor_isPullback_comp hφh hpb hpb2 hB
  have hB'' : B'' = (divisorOfForm ωT).pullback hωT hB := Divisor.IsPullback.eq hωT hpb3 hpb
  have hcoeff := coeff_eq_of_isPullback_of_isIso φ hB'c hpb2 P' P hP
  rw [hB''] at hcoeff
  unfold relativeCanonicalDivisor
  rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_sub, coeff_divisorOfForm,
    coeff_divisorOfForm, hcoeff, ordForm_pullback_eq_of_isIso p φ hφp Ω P P' hP]

end MMP.Flips

end
