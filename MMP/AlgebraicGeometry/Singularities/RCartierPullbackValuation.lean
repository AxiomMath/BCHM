module

public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics

/-!
# Pull-back coefficients along divisors over a variety depend only on the valuation

Let `X` be a normal variety over a field `k`. A prime divisor `G` on a normal proper birational
model `p : W ⟶ X` induces the valuation `ord_G ∘ p^*` of the function field `k(X)`. This file
shows that the data attached to `G` through `p` depend only on this valuation:

* the coefficient along `G` of a pull-back `p^* D` of an `ℝ`-Cartier divisor `D` on `X` is the
  multiplicity of `D` along the valuation, so two prime divisors on two models inducing the same
  valuation of `k(X)` carry the same coefficient;
* if `(W, p, q)` and `(W', p', q')` are two models of a rational map `φ : X ⤏ Y` with `p`, `p'`
  birational and `q = φ ∘ p`, `q' = φ ∘ p'`, then valuations of `k(W)` and `k(W')` agreeing on
  `k(X)` also agree on `k(Y)`, since the function field maps of `q`, `q'` both factor through
  the identification `k(Y) → k(X)` given by `φ`.

Along the way: a divisor over `X` with proper structure map has nonempty centre on `X`, and a
prime divisor `E` on `Y` lying over a prime divisor `P` on `X` through a morphism inducing an
isomorphism of local rings has `ord_E ∘ f^* = ord_P`.

## Main results

* `MMP.Flips.HasNonemptyCenter.of_properDivisorOver`: the valuation of a divisor over `X` with
  proper structure map has nonempty centre on `X`.
* `MMP.Mori.PrimeDivisor.divisorialValuation_comap_functionFieldMap_of_isIso`:
  `ord_E ∘ f^* = ord_P` when `f(η_E) = η_P` and `𝒪_{X,P} ⟶ 𝒪_{Y,E}` is an isomorphism.
* `MMP.Flips.IsRCartierPullback.coeff_eq_of_comap_eq`: coefficients of pull-backs of the same
  `ℝ`-Cartier divisor along prime divisors inducing the same valuation of `k(X)` agree.
* `MMP.Mori.RationalMap.comap_functionFieldMap_snd_eq`: two models of a rational map
  `φ : X ⤏ Y` carrying valuations that agree on `k(X)` carry valuations that agree on `k(Y)`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

open Mori Flips

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` with `f` proper has nonempty centre on
`X`. -/
theorem Flips.HasNonemptyCenter.of_properDivisorOver {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (E : ProperDivisorOver k sX) :
    HasNonemptyCenter k sX E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  exact ⟨⟨E.Y, E.f ≫ sX, E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX E.f E.isBirationalMorphism.functionFieldMap_bijective, rfl⟩, E, rfl⟩

/-- Along a prime divisor `E` of `Y` with `f(η_E) = η_P` at which `f` induces an isomorphism of
local rings `𝒪_{X,P} ≅ 𝒪_{Y,E}`, `ord_E ∘ f^* = ord_P`. -/
theorem Mori.PrimeDivisor.divisorialValuation_comap_functionFieldMap_of_isIso
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (f : Y ⟶ X) [IsDominant f] (E : PrimeDivisor Y)
    (P : PrimeDivisor X) (heq : f E.genericPoint = P.genericPoint)
    [IsIso (f.stalkMap E.genericPoint)] :
    E.divisorialValuation.comap (functionFieldMap f) = P.divisorialValuation := by
  refine Valuation.ext fun t => ?_
  rw [Valuation.comap_apply]
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero, map_zero]
  rw [PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).mpr ht),
    PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ht,
    Positivity.ord_functionFieldMap_of_isIso f E P heq t]

/-- **The coefficient of an `ℝ`-Cartier pull-back depends only on the valuation.** If prime
divisors `G ⊆ W` and `G' ⊆ W'` on normal proper birational models `p : W ⟶ X`, `p' : W' ⟶ X`
induce the same valuation of `k(X)`, then pull-backs `p^* D`, `p'^* D` of the same `ℝ`-Cartier
divisor `D` have the same coefficient along `G` and `G'`: both are the multiplicity of `D` along
that valuation. -/
theorem Flips.IsRCartierPullback.coeff_eq_of_comap_eq {k : Type u} [Field k]
    {X W W' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {p : W ⟶ X} {p' : W' ⟶ X} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W'] (hW : IsNormalVariety k (p ≫ sX))
    (hW' : IsNormalVariety k (p' ≫ sX)) [IsProper p] [IsProper p'] (hp : IsBirationalMorphism p)
    (hp' : IsBirationalMorphism p') (G : Mori.PrimeDivisor W) (G' : Mori.PrimeDivisor W')
    (hval : haveI := hp.isDominant
      haveI := hp'.isDominant
      G.divisorialValuation.comap (functionFieldMap p) =
        G'.divisorialValuation.comap (functionFieldMap p'))
    {D : RDivisor X} {pD : RDivisor W} {pD' : RDivisor W'}
    (h : IsRCartierPullback p D pD) (h' : IsRCartierPullback p' D pD') :
    pD.coeff G = pD'.coeff G' := by
  obtain ⟨m₁, r₁, L₁, L₁', hL₁, hD₁, hpb₁, hG₁⟩ := h
  obtain ⟨m₂, r₂, L₂, L₂', hL₂, hD₂, hpb₂, hG₂⟩ := h'
  let E : ProperDivisorOver k sX := ⟨⟨W, p, hW, hp, G⟩, inferInstance⟩
  let E' : ProperDivisorOver k sX := ⟨⟨W', p', hW', hp', G'⟩, inferInstance⟩
  have hc := HasNonemptyCenter.of_properDivisorOver E
  refine (IsMultiplicityAlong.eq_and_eq_neg_log sX E.valuation).1 D r₁ L₁ r₂ L₂ E E' _ _
    ⟨hX, hc, rfl, hL₁, hD₁, L₁', hpb₁, ?_⟩ ⟨hX, hc, hval.symm, hL₂, hD₂, L₂', hpb₂, ?_⟩
  · rw [hG₁]
    exact coeff_sum_smul_toRDivisor r₁ L₁' G
  · rw [hG₂]
    exact coeff_sum_smul_toRDivisor r₂ L₂' G'

/-- A ring map `θ : k(Y) → k(X)` inducing `m : Spec k(X) ⟶ Y`, read off a pair `p : A ⟶ X`,
`q : A ⟶ Y` with `p` inducing an isomorphism of function fields, along which `m` is `q`:
`θ = (p^*)⁻¹ ∘ q^*`. -/
private theorem exists_ringHom_of_specMap {X Y A : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral A] (m : Spec X.functionField ⟶ Y) (p : A ⟶ X) (q : A ⟶ Y) [IsDominant p]
    [IsDominant q] (hp : Function.Bijective (functionFieldMap p))
    (hA : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ m =
      A.fromSpecStalk (genericPoint A) ≫ q) :
    ∃ θ : Y.functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) = m := by
  let ep := RingEquiv.ofBijective (functionFieldMap p) hp
  have hθ : (functionFieldMap p).comp (ep.symm.toRingHom.comp (functionFieldMap q)) =
      functionFieldMap q :=
    RingHom.ext fun s => ep.apply_symm_apply _
  have : IsIso (CommRingCat.ofHom (functionFieldMap p)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hp
  refine ⟨ep.symm.toRingHom.comp (functionFieldMap q), ?_⟩
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap p))), hA, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ]
  exact functionFieldMap_fromSpecStalk q

/-- Let `(W, p, q)` and `(W', p', q')` be models of a rational map `φ : X ⤏ Y`, with `p`, `p'`
inverse to rational maps `h`, `h'` and `q = φ ∘ p`, `q' = φ ∘ p'`. If valuations `v` of `k(W)`
and `v'` of `k(W')` agree on `k(X)`, `v ∘ p^* = v' ∘ p'^*`, then they agree on `k(Y)`,
`v ∘ q^* = v' ∘ q'^*`. -/
theorem Mori.RationalMap.comap_functionFieldMap_snd_eq {X Y W W' : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsIntegral W] [IsIntegral W'] {φ : X.RationalMap Y} {p : W ⟶ X}
    {q : W ⟶ Y} {p' : W' ⟶ X} {q' : W' ⟶ Y} [IsDominant p] [IsDominant q] [IsDominant p']
    [IsDominant q'] (hp : Function.Bijective (functionFieldMap p))
    {h : X.RationalMap W} (hinv : IsInverse p.toRationalMap h) (hcomp : h.compHom q = φ)
    {h' : X.RationalMap W'} (hinv' : IsInverse p'.toRationalMap h') (hcomp' : h'.compHom q' = φ)
    {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation W.functionField Γ₀}
    {v' : Valuation W'.functionField Γ₀}
    (hval : v.comap (functionFieldMap p) = v'.comap (functionFieldMap p')) :
    v.comap (functionFieldMap q) = v'.comap (functionFieldMap q') := by
  obtain ⟨θ, hθ⟩ := exists_ringHom_of_specMap φ.fromFunctionField p q hp
    (Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      φ p q h hinv hcomp)
  refine Valuation.ext fun y => ?_
  have := congrArg (fun w => w (θ y)) hval
  simp only [Valuation.comap_apply] at this ⊢
  rwa [Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p q h hinv hcomp θ
    hθ y, Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p' q' h' hinv'
    hcomp' θ hθ y] at this

end MMP
