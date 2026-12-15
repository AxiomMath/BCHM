module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RootFunction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.VerticalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.HorizontalBoundary
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Adjunction
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.HorizontalBoundary
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Adjunction

/-!
# Eigenfunctions of a semistable root model effective along horizontal divisors

Let `f : (X, B) → Y` be a klt-trivial fibration (`Flips.IsKltTrivialFibration`) of normal
projective varieties over a field `k`, with normalized data `(b, φ, D)`: an integer `b ≥ 1`, a
nonzero rational function `φ` on `X` and a `ℚ`-divisor `D` on `Y` with
`K_X + B + (1/b) div_X(φ) = f^*D`, normalized in the sense of `Flips.IsNormalizedData`. Let
`π : X̃ → X` be its root cover, the normalization of `X` in `L = k(X)[t]/(t^b - φ)`, with
automorphisms `ĝ` for `g` in the group `μ_b ⊆ k` of `b`-th roots of unity and a function `ψ`
lifting the class of `t`, so that `ψ ∘ ĝ = g ψ`. Let `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` be a
semistable root model of `f` (`Flips.IsSemistableRootModel`): `T` is a smooth projective variety
with a non-zero rational top form `ω_T`, a surjective generically finite morphism `α : T → Y` and
an snc divisor `Σ_T`, `V` is a normal projective variety with automorphisms `ĝ_V` lifting `ĝ`,
`h : V → T` is weakly semistable with respect to `Σ_T`, `ρ : V → X̃` satisfies `ρ ∘ ĝ_V = ĝ ∘ ρ`,
and `ν : V → X_T` maps to the fibration `f_T : X_T → T` induced by `α`. Let `ψ_V = ρ^* ψ` be the
root function, `K_{V/T}` the relative canonical divisor and `B_V` the boundary on `V`, and let
`B_T` and `M_T` be the discriminant and the moduli part of `f_T`. For `a ∈ k(T)^×` the rational
function `u = (h^* a) ψ_V` on `V` satisfies `u ∘ ĝ_V = g u` for every `g ∈ μ_b`, and
`ord_Q(u) + coeff_Q(K_{V/T}) ≥ 0` for every prime divisor `Q` of `V` horizontal over `T`.

The first assertion holds because `h ∘ ĝ_V = h`, `ρ ∘ ĝ_V = ĝ ∘ ρ` and `ψ ∘ ĝ = g ψ`. For the
second, a horizontal `Q` maps onto `T`, so `ord_Q(h^* a) = 0` and `Q` does not occur in the
pull-back of `B_T + M_T`; the adjunction formula on `V` then gives
`ord_Q(ψ_V) + coeff_Q(K_{V/T}) = -coeff_Q(B_V)`, which is non-negative since `B_V` has non-positive
coefficients along horizontal prime divisors.

## Main results

* `Flips.IsSemistableRootModel.map_gV_eq_mul_and_ord_add_coeff_nonneg`: for a unit `u` of `k(V)`
  equal to `(h^* a) ψ_V`, `u ∘ ĝ_V = g u` for all `g ∈ μ_b`, and `ord_Q(u) + coeff_Q(K_{V/T}) ≥ 0`
  for every prime divisor `Q` horizontal over `T`.

## Implementation notes

* The function `u` is a unit of the rational functions `Mori.RationalFunctions V`, the convention
  of `Mori.PrimeDivisor.ord`, and the hypothesis `u = (h^* a) ψ_V` is read in `k(V)` through
  `Mori.rationalFunctionsEquivFunctionField`, with `h^* = functionFieldMap h` and
  `ψ_V = Flips.rootFunction b φ ρ`. As `u` is a unit, the hypothesis forces `a ≠ 0`.
* The condition `u ∘ ĝ_V = g u` is written with the map of function fields
  `AlgebraicGeometry.functionFieldMap` of `ĝ_V`, and `g ∈ k` acts on `k(V)` through the
  `k`-structure `h ≫ s_T` of `V`, for the structure morphism `s_T : T → Spec k`.
* A prime divisor `Q` of `V` is horizontal over `T` when `h(Q)` is dense in `T`
  (`Mori.PrimeDivisor.IsHorizontal`); vertical prime divisors are those that are not horizontal.
* [Ambro2004] works over `ℂ`. Here `k` is any field of characteristic zero over whose function
  field `k(X)` the polynomial `t^b - 1` splits, as for the bound on the horizontal boundary
  `Flips.IsSemistableRootModel.exists_int_coeff_crepantBoundary_eq_of_isHorizontal`. The instance
  arguments (irreducibility of `t^b - φ`, integrality of the root cover, dominance of `h`, `ρ` and
  `ρ ≫ π`, the conditions on `T` and `V`) and the Cartier property of `div_T(ω_T)` are those needed
  to state `K_{V/T}` and `ψ_V`; all hold for a semistable root model of a klt-trivial fibration
  with normalized data.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- The algebra structure of the function field of the spectrum of a domain. -/
private noncomputable abbrev ecSpecAlg (L : Type u) [CommRing L] [hL : IsDomain (CommRingCat.of L)] :
    Algebra (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField :=
  @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL

/-- The extension of function fields of `Spec σ`, for a ring endomorphism `σ` of a field `L`, is
`σ` on the image of `L`. -/
private theorem ec_functionFieldMap_specMap_algebraMap {L : Type u} [Field L]
    [hL : IsDomain (CommRingCat.of L)] (σ : L →+* L)
    [IsDominant (Spec.map (CommRingCat.ofHom σ))] (x : L) :
    letI : Algebra (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
    functionFieldMap (Spec.map (CommRingCat.ofHom σ))
      (algebraMap (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField x) =
    algebraMap (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField (σ x) := by
  letI : Algebra (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
  have h1 := functionFieldMap_fromSpecStalk (Spec.map (CommRingCat.ofHom σ))
  have hfs : (Spec (CommRingCat.of L)).fromSpecStalk (genericPoint (Spec (CommRingCat.of L))) =
      Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of L)
        (Spec (CommRingCat.of L)).functionField)) := Spec.fromSpecStalk_eq' _ _
  rw [hfs, ← Spec.map_comp, ← Spec.map_comp] at h1
  have h2 := Spec.map_injective h1
  exact congrArg (fun g => g.hom x) h2

/-- The automorphism `ĝ` of the root cover multiplies a lift `ψ` of the class of `t` by `g`. -/
private theorem ec_rootCoverAut_apply {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX] (b : ℕ) (a : X.functionField)
    [Fact (Irreducible (Polynomial.X ^ b - C a))]
    [IsIntegral (rcMap X (Polynomial.X ^ b - C a)).normalization]
    [IsDominant (rcMap X (Polynomial.X ^ b - C a)).fromNormalization]
    [hL : IsDomain (CommRingCat.of (AdjoinRoot (Polynomial.X ^ b - C a)))]
    (g : rootsOfUnity b k)
    (ψX : (rcMap X (Polynomial.X ^ b - C a)).normalization.functionField)
    (hψ : functionFieldMap (rcMap X (Polynomial.X ^ b - C a)).toNormalization ψX =
        @algebraMap (CommRingCat.of (AdjoinRoot (Polynomial.X ^ b - C a)))
          (Spec (CommRingCat.of (AdjoinRoot (Polynomial.X ^ b - C a)))).functionField _ _
          (ecSpecAlg (AdjoinRoot (Polynomial.X ^ b - C a)))
          (AdjoinRoot.root (Polynomial.X ^ b - C a))) :
    letI := functionFieldAlgebra sX
    functionFieldMap (rootCoverAut k X b a g).hom ψX =
      functionFieldMap (rcMap X (Polynomial.X ^ b - C a)).fromNormalization
        (algebraMap k X.functionField ((g : kˣ) : k)) * ψX := by
  letI := functionFieldAlgebra sX
  set p := Polynomial.X ^ b - C a with hp
  letI : Algebra (CommRingCat.of (AdjoinRoot p)) (Spec (CommRingCat.of (AdjoinRoot p))).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
  apply (functionFieldMap (rcMap X p).toNormalization).injective
  refine Eq.trans ?_ (map_mul (functionFieldMap (rcMap X p).toNormalization) _ _).symm
  obtain ⟨τ0, hτ0⟩ : ∃ τ0 : AdjoinRoot p →+* AdjoinRoot p,
      τ0 = (rootFieldAction k b a g : AdjoinRoot p →+* _) := ⟨_, rfl⟩
  have hτ' : (rcMap X p).toNormalization ≫ (rootCoverAut k X b a g).hom =
      Spec.map (CommRingCat.ofHom τ0) ≫ (rcMap X p).toNormalization := by
    rw [hτ0]
    dsimp only [rootCoverAut]
    rw [Scheme.Hom.toNormalization_normalizationDesc]
  haveI : IsDominant (Spec.map (CommRingCat.ofHom τ0)) := by
    haveI : Function.Surjective τ0 := by
      rw [hτ0]; exact (rootFieldAction k b a g).surjective
    exact inferInstance
  have e1 : functionFieldMap (rcMap X p).toNormalization
      (functionFieldMap (rootCoverAut k X b a g).hom ψX) =
      functionFieldMap (Spec.map (CommRingCat.ofHom τ0))
        (functionFieldMap (rcMap X p).toNormalization ψX) := by
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hτ',
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]
  have e2 : τ0 (AdjoinRoot.root p) = algebraMap X.functionField (AdjoinRoot p)
      (algebraMap k X.functionField ((g : kˣ) : k)) * AdjoinRoot.root p := by
    rw [hτ0]
    change (rootFieldAction k b a g) (AdjoinRoot.root (Polynomial.X ^ b - C a)) = _
    rw [rootFieldAction, MonoidHom.comp_apply, autAdjoinRootXPowSubC_root, Algebra.smul_def]
    congr 2
  have e3 := functionFieldMap_toNormalization_fromNormalization p hL
    (algebraMap k X.functionField ((g : kˣ) : k))
  refine e1.trans ((congrArg _ hψ).trans ((ec_functionFieldMap_specMap_algebraMap τ0 _).trans ?_))
  refine (congrArg _ e2).trans ((map_mul _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ _ e3.symm hψ.symm)
  rfl

private theorem ec_exists_rootFunction_core {X : Scheme.{u}} [IsIntegral X]
    (p : X.functionField[X]) [Fact (Irreducible p)]
    [IsIntegral (rcMap X p).normalization]
    (hL : IsDomain (CommRingCat.of (AdjoinRoot p)))
    {V : Scheme.{u}} [IsIntegral V] (ρ : V ⟶ (rcMap X p).normalization) [IsDominant ρ]
    (ψ : (Spec (CommRingCat.of (AdjoinRoot p))).functionFieldˣ)
    (ψX : (rcMap X p).normalization.functionFieldˣ)
    (hψ : (ψ : (Spec (CommRingCat.of (AdjoinRoot p))).functionField) =
        @algebraMap (CommRingCat.of (AdjoinRoot p))
          (Spec (CommRingCat.of (AdjoinRoot p))).functionField _ _
          (@AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL) (AdjoinRoot.root p))
    (hspec : Units.map (functionFieldMap (rcMap X p).toNormalization).toMonoidHom ψX = ψ) :
    ∃ ψX' : (rcMap X p).normalization.functionField,
      functionFieldMap (rcMap X p).toNormalization ψX' =
        @algebraMap (CommRingCat.of (AdjoinRoot p))
          (Spec (CommRingCat.of (AdjoinRoot p))).functionField _ _
          (@AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL) (AdjoinRoot.root p) ∧
      rationalFunctionsEquivFunctionField V
        ((Units.map (rationalFunctionsEquivFunctionField V).symm.toMonoidHom
          (Units.map (functionFieldMap ρ).toMonoidHom ψX) : (RationalFunctions V)ˣ) :
            RationalFunctions V) = functionFieldMap ρ ψX' := by
  refine ⟨ψX.val, ?_, by simp⟩
  rw [← hψ]
  exact congrArg Units.val hspec

/-- The root function is the pull-back along `ρ` of a lift `ψ` to the root cover of the class of
`t`. -/
private theorem ec_exists_rootFunction {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX] (b : ℕ)
    (φ : (RationalFunctions X)ˣ)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (rcMap X (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))).normalization]
    [IsDominant (rcMap X (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))).fromNormalization]
    [hL : IsDomain (CommRingCat.of (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X φ))))]
    {V : Scheme.{u}} [IsIntegral V]
    (ρ : V ⟶ (rcMap X (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))).normalization)
    [IsDominant ρ] :
    ∃ ψX : (rcMap X (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))).normalization.functionField,
      functionFieldMap (rcMap X (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))).toNormalization ψX =
        @algebraMap (CommRingCat.of (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))
          (Spec (CommRingCat.of (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))).functionField _ _
          (ecSpecAlg (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))
          (AdjoinRoot.root (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))) ∧
      rationalFunctionsEquivFunctionField V
        ((rootFunction b φ ρ : (RationalFunctions V)ˣ) : RationalFunctions V) =
        functionFieldMap ρ ψX := by
  have hsurj := surjective_functionFieldMap_toNormalization sX
    (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))
  unfold rootFunction
  refine ec_exists_rootFunction_core _ hL ρ _ _ ?_ (invFun_units_spec _ _ (hsurj _))
  rfl

/-- The pull-back of a nonzero rational function of `T` has order zero along every prime divisor
`Q` over the generic point of `T`. -/
private theorem ec_ord_functionFieldMap_eq_zero {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [IsIntegral T] (h : V ⟶ T) [IsDominant h]
    {Q : Mori.PrimeDivisor V}
    (hQ : h Q.genericPoint = _root_.genericPoint T) {t : T.functionField} (ht : t ≠ 0) :
    V.ord (functionFieldMap h t) Q.genericPoint = 0 := by
  have key : ∀ y : T, y = _root_.genericPoint T → ∀ c : T.functionField, c ≠ 0 →
      ∃ a : T.presheaf.stalk y, IsUnit a ∧
        algebraMap (T.presheaf.stalk y) T.functionField a = c := by
    rintro y rfl c hc
    refine ⟨c, (isUnit_iff_ne_zero (G₀ := T.functionField)).mpr hc, ?_⟩
    change (T.presheaf.stalkSpecializes _).hom c = c
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨a, ha, hat⟩ := key _ hQ t ht
  have h1 := functionFieldMap_algebraMap_stalk h Q.genericPoint a
  rw [hat] at h1
  rw [h1]
  exact Q.ord_algebraMap_of_isUnit (ha.map _)

/-- The extension of function fields of a dominant morphism `p : V ⟶ X` of `k`-schemes sends
a constant `x ∈ k` to the constant `x` of `k(V)`, for the structure morphism `s = p ≫ s_X`. -/
private theorem ec_functionFieldMap_algebraMap {k : Type u} [Field k] {X V : Scheme.{u}}
    [IsIntegral X] [IsIntegral V] (sX : X ⟶ Spec (.of k)) (p : V ⟶ X) [IsDominant p]
    (s : V ⟶ Spec (.of k)) (hs : p ≫ sX = s) (x : k) :
    functionFieldMap p (letI := functionFieldAlgebra sX; algebraMap k X.functionField x) =
      (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
        (s.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom x)) := by
  subst hs
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  haveI := isScalarTower_functionFieldMap sX p
  exact (IsScalarTower.algebraMap_apply k X.functionField V.functionField x).symm

/-- **The functions `(h^* a) ψ_V` are eigenfunctions, effective along horizontal divisors.** Let
`f : (X, B) → Y` be a klt-trivial fibration of normal projective varieties over a field `k` of
characteristic zero, with normalized data `(b, φ, D)`, such that `t^b - 1` splits over `k(X)`,
and let `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` be a semistable root model of `f`, with relative
canonical divisor `K_{V/T}` and root function `ψ_V`. If a unit `u` of `k(V)` equals `(h^* a) ψ_V`
for some `a ∈ k(T)`, then `u ∘ ĝ_V = g u` for all `g ∈ μ_b`, and
`ord_Q(u) + coeff_Q(K_{V/T}) ≥ 0` for every prime divisor `Q` of `V` horizontal over `T`. -/
@[mmp "lem_msp_eigen_rank_one_contains"]
public theorem IsSemistableRootModel.map_gV_eq_mul_and_ord_add_coeff_nonneg
    {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T} [IsDominant h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (a : T.functionField) (u : (RationalFunctions V)ˣ)
    (hu : rationalFunctionsEquivFunctionField V (u : RationalFunctions V) =
      functionFieldMap h a *
        rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V)) :
    (∀ g : rootsOfUnity b k,
      functionFieldMap (gV g).hom (rationalFunctionsEquivFunctionField V (u : RationalFunctions V)) =
        (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
            ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((g : kˣ) : k))) *
          rationalFunctionsEquivFunctionField V (u : RationalFunctions V)) ∧
      ∀ Q : Mori.PrimeDivisor V, Q.IsHorizontal h →
        0 ≤ Q.ord u + (relativeCanonicalDivisor sX Ω ωT hωT
          (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
            (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization) h).coeff Q := by
  classical
  obtain ⟨hcontr, hXv, -, -, -, hKB, -, hDq, -, -, -⟩ := id hf
  haveI : AlgebraicGeometry.IsVariety k sX := hXv.1
  haveI hL : IsDomain (CommRingCat.of (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X φ)))) := inferInstanceAs (IsDomain (AdjoinRoot _))
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  haveI : IsDominant π := hb_isDominant_of_comp_right ρ π
  have hstr : (ρ ≫ π) ≫ sX = h ≫ sT := by
    have h1 : (ρ ≫ π ≫ f) ≫ sY = (h ≫ α) ≫ sY := by rw [hM.ρ_comp]
    rw [Category.assoc, Category.assoc, hcontr.comp_eq, Category.assoc, hM.α_comp_sY] at h1
    rw [Category.assoc]; exact h1
  obtain ⟨ψX, hψX1, hψX2⟩ := ec_exists_rootFunction sX b φ ρ
  have hA : ∀ g : rootsOfUnity b k, functionFieldMap (gV g).hom (functionFieldMap h a) =
      functionFieldMap h a := by
    intro g
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr (hM.gV_comp_h g)]
  have hB' : ∀ g : rootsOfUnity b k, functionFieldMap (gV g).hom
      (rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V)) =
      (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
            ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((g : kˣ) : k))) *
      rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V) := by
    intro g
    have e1 : functionFieldMap (gV g).hom (functionFieldMap ρ ψX) =
        functionFieldMap ρ (functionFieldMap
          (letI := functionFieldAlgebra sX
           (rootCoverAut k X b (rationalFunctionsEquivFunctionField X φ) g).hom) ψX) :=
      (Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply _ _ ψX).symm.trans
        ((Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr (hM.gV_comp_ρ g) ψX).trans
          (Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply _ _ ψX))
    have e2 := ec_rootCoverAut_apply sX b (rationalFunctionsEquivFunctionField X φ) g ψX hψX1
    have e3 := ec_functionFieldMap_algebraMap sX (ρ ≫ π) (h ≫ sT) hstr ((g : kˣ) : k)
    rw [Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply ρ π] at e3
    have final : functionFieldMap (gV g).hom (functionFieldMap ρ ψX) =
        (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
            ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((g : kˣ) : k))) *
          functionFieldMap ρ ψX :=
      e1.trans ((congrArg (functionFieldMap ρ) e2).trans
        ((map_mul (functionFieldMap ρ) _ _).trans (congrArg (· * functionFieldMap ρ ψX) e3)))
    exact (congrArg (functionFieldMap (gV g).hom) hψX2).trans
      (final.trans (congrArg (fun z => (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
            ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((g : kˣ) : k))) * z)
        hψX2.symm))
  refine ⟨fun g => ?_, ?_⟩
  · rw [hu]
    refine (map_mul (functionFieldMap (gV g).hom) _ _).trans ?_
    rw [hA g, hB' g]
    ring
  · intro Q hQ
    have hsQ : h Q.genericPoint = genericPoint T := hb_map_genericPoint_of_isHorizontal hQ
    have hue : rationalFunctionsEquivFunctionField V (u : RationalFunctions V) ≠ 0 :=
      (u.isUnit.map (rationalFunctionsEquivFunctionField V)).ne_zero
    have hψne : rationalFunctionsEquivFunctionField V
        (rootFunction b φ ρ : RationalFunctions V) ≠ 0 :=
      ((rootFunction b φ ρ).isUnit.map (rationalFunctionsEquivFunctionField V)).ne_zero
    have ha0 : functionFieldMap h a ≠ 0 := by
      intro h0; apply hue; rw [hu, h0, zero_mul]
    have ha0' : a ≠ 0 := fun h0 => ha0 (by rw [h0, map_zero])
    have hord0 := ec_ord_functionFieldMap_eq_zero h hsQ ha0'
    have hordu : Q.ord u = Q.ord (rootFunction b φ ρ) := by
      rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q u,
        Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q
          (rootFunction b φ ρ), hu, Scheme.ord_mul ha0 hψne, hord0, zero_add]
    obtain ⟨m, hm0, hm⟩ :=
      IsSemistableRootModel.exists_int_coeff_crepantBoundary_eq_of_isHorizontal hX hY hf hφ hsplit
        hKB hM Q hQ
    obtain ⟨-, -, -, -, -, -, hDα, hDTpb⟩ := hM.isInducedFibration
    have hDTq : DT.IsQCartier := isQCartier_of_isPullback hDq hDTpb
    let E : QDivisor T := DT + Divisor.toQDivisor (-(divisorOfForm ωT))
    have hEq : E.IsQCartier :=
      hDTq.add (QDivisor.isQCartier_toQDivisor hωT.neg)
    have hEs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp :=
      fun Z => notMem_supp_qDivisor h E Z
    have hE : ∀ P : Mori.PrimeDivisor T, ((E.coeff P : ℚ) : ℝ) =
        discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P +
          moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
            (divisorOfForm ωT) P := by
      intro P
      simp only [moduliPart, Pi.sub_apply]
      have e1 : (QDivisor.toRDivisor DT) P = ((DT.coeff P : ℚ) : ℝ) := rfl
      have e2 : (Divisor.toRDivisor (divisorOfForm ωT)) P =
        (((divisorOfForm ωT).coeff P : ℤ) : ℝ) := rfl
      rw [e1, e2]
      have e3 : E.coeff P = DT.coeff P - (((divisorOfForm ωT).coeff P : ℤ) : ℚ) :=
        hb_coeff_sub_toQDivisor DT (divisorOfForm ωT) P
      rw [e3]
      push_cast
      ring
    have hadj := IsSemistableRootModel.relativeCanonicalDivisor_add_crepantBoundary_add_principalDivisor_eq_pullback
      hf hM hωT E hE hEq hEs
    have hcoeff := congrArg (fun G : QDivisor V => G.coeff Q) hadj
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at hcoeff
    have hz : (E.pullback (f := h) hEq hEs).coeff Q = 0 :=
      hb_coeff_pullback_eq_zero_of_horizontal h hEq hEs Q hsQ
    rw [hz] at hcoeff
    have hpd : (Mori.principalDivisor (rootFunction b φ ρ)).coeff Q =
        Q.ord (rootFunction b φ ρ) := coeff_principalDivisor _ _
    rw [hm, hpd] at hcoeff
    norm_cast at hcoeff
    rw [hordu]
    omega

end MMP.Flips

end
