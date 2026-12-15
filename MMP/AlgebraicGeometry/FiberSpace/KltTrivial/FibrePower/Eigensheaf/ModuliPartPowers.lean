module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.ModuliPartIntegerCoefficients
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RootFunction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.RankOne
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.Stalk
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.BoundaryLeDiscriminant
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.ExtremalComponent
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Adjunction
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Adjunction
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.BoundaryLeDiscriminant
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.ExtremalComponent
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.RankOne
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.Stalk
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.ModuliPartIntegerCoefficients

/-!
# The eigensheaves are the powers of the moduli part

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties with
normalized data `(b, φ, D)`, and `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root model of
`f`, with moduli part `M_T`, an integral divisor on `T`. Let `V^{(s)} = V ×_T ⋯ ×_T V` be its
`s`-th fibre power (`s ≥ 1`), with structure morphism `h^{(s)} : V^{(s)} → T`, root function
`ψ^{(s)} = ∏ᵢ p_i^* ψ_V` and `s`-th eigensheaf `𝓕_s ⊆ h^{(s)}_* 𝒪_{V^{(s)}}(K^{(s)})`. Then
`a ↦ ((h^{(s)})^* a) ψ^{(s)}` is an isomorphism of `𝒪_T`-modules `𝒪_T(s M_T) → 𝓕_s`.

By the adjunction formula on the fibre power,
`div(h^⋆a · ψ^{(s)}) + K^{(s)} = h^⋆(div(a) + s M_T) + (s h^⋆B_T - B^{(s)})`, where the last term
is effective; so the map lands in `𝓕_s`. Conversely a section of `𝓕_s` is of the form
`h^⋆a · ψ^{(s)}` since `𝓕_s` has rank one, and comparing coefficients along an extremal prime
divisor over each prime divisor `P` of `T` shows `ord_P(a) + s coeff_P(M_T) ≥ 0`.

## Main results

* `Flips.IsSemistableRootModel.bijOn_divisorialSubmodule_fibrePowerEigensheaf`: for every open
  `U ⊆ T`, the map `a ↦ ((h^{(s)})^* a) ψ^{(s)}` is a bijection from `𝒪_T(s M_T)(U)` onto `𝓕_s(U)`.

## Implementation notes

* `𝓕_s(U)` is `Flips.fibrePowerEigensheaf`, an additive subgroup of the rational functions on
  `(h^{(s)})⁻¹(U)`, and `𝒪_T(s M_T)(U)` is `Mori.Divisor.divisorialSubmodule`, a submodule of the
  rational functions on `U`. The map `a ↦ ((h^{(s)})^* a) ψ^{(s)}` is additive, compatible with
  restriction and `Γ(T, U)`-linear (through `h^{(s)}`) by its formula, so the isomorphism of
  `𝒪_T`-modules is the statement that it is a bijection `𝒪_T(s M_T)(U) → 𝓕_s(U)` for every open
  `U`, stated with `Set.BijOn`.
* The moduli part `Flips.moduliPart` is a real-valued function on the prime divisors of `T`; its
  coefficients are integers by `Flips.IsSemistableRootModel.exists_int_moduliPart_eq`. The
  statement takes an integral divisor `M_T` whose coefficients are those of the moduli part.
* The pull-back `(h^{(s)})^*` is `Flips.rationalFunctionsPullbackHom` from `U` to `(h^{(s)})⁻¹(U)`,
  and `ψ^{(s)}` is `Flips.fibrePowerRootFunction`, restricted from `V^{(s)}` to `(h^{(s)})⁻¹(U)`.
  Both need the structure morphism and the projections of the fibre power to map generic points to
  generic points (`Flips.MapsGenericPointsToGenericPoints`), which holds because they are flat;
  these are hypotheses.
* As in [Ambro2004], the base field is `ℂ`; the schemes live in `Scheme.{0}`. The instance
  arguments are those needed to state `𝓕_s`, `ψ^{(s)}` and `M_T`; all hold for a semistable root
  model of a klt-trivial fibration with normalized data.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite

namespace MMP.Flips

open MMP.Mori

universe u

section Emb

/-- The section over `U` of the sheaf of rational functions of an integral scheme given by an
element of the function field. -/
private noncomputable abbrev emb {X : Scheme.{u}} [IsIntegral X] (U : X.Opens)
    (g : X.functionField) : ToType ((rationalFunctionsPresheaf X).obj (op U)) :=
  (rationalFunctionsPresheaf X).map (homOfLE (le_top : U ≤ ⊤)).op
    ((rationalFunctionsPresheafTopEquiv X).symm ((rationalFunctionsEquivFunctionField X).symm g))

private theorem emb_mul {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) (a b : X.functionField) :
    emb U (a * b) = emb U a * emb U b := by
  simp only [emb, map_mul]

private theorem emb_bijective {X : Scheme.{u}} [IsIntegral X] (U : X.Opens)
    (hU : genericPoint X ∈ U) : Function.Bijective (emb U) := by
  have hZ : ∀ Z : irreducibleComponents X, componentGenericPoint X Z ∈ U := fun Z => by
    rw [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z]; exact hU
  constructor
  · intro g g' h
    exact (rationalFunctionsEquivFunctionField X).symm.injective
      (funext fun Z => congrFun h ⟨Z, hZ Z⟩)
  · intro s
    refine ⟨rationalFunctionsEquivFunctionField X (fun Z => s ⟨Z, hZ Z⟩), ?_⟩
    funext ⟨Z, hZ'⟩
    simp only [emb, RingEquiv.symm_apply_apply, rationalFunctionsPresheaf_map_apply]
    rfl

/-- Membership of a section of `𝓕_s` over `U ∋ η_T`, read in the function field of the fibre
power. -/
private theorem emb_mem_fibrePowerEigensheaf_iff
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    {n nT : ℕ} {Ω : RationalPluriForms sX n 1}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {p : V ⟶ X} [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] {h : V ⟶ T} [IsDominant h]
    [LocallyOfFinitePresentation h] {b : ℕ} (gV : rootsOfUnity b k → (V ≅ V))
    (hgV : ∀ g, (gV g).hom ≫ h = h) {s : ℕ}
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (U : T.Opens) (hU : genericPoint T ∈ U)
    (u : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}).functionField) :
    emb (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) u ∈
        fibrePowerEigensheaf sX Ω ωT hωT p h gV hgV s U ↔
      ((∀ E : MMP.Mori.PrimeDivisor
          (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
        (E.support ∩ (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U : Set _)).Nonempty →
          u = 0 ∨ -(DivisorWithCoeffs.roundDown
            (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s)).coeff E ≤
              Scheme.ord u E.genericPoint) ∧
      (∀ g : Fin s → rootsOfUnity b k,
        functionFieldMap (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h)
            (fun i => gV (g i)) (fun i => hgV (g i))).hom u =
          ((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.germ ⊤
              (genericPoint _) trivial).hom
            ((WidePullback.base (fun _ : Fin s => h) ≫ sT).appTop.hom
              ((Scheme.ΓSpecIso (.of k)).inv.hom (∏ i, ((g i : kˣ) : k)))) * u)) := by
  have hη : ∀ Z : irreducibleComponents
        (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
      componentGenericPoint _ Z ∈ WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U := by
    intro Z
    rw [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z]
    change WidePullback.base (fun _ : Fin s => h) (genericPoint _) ∈ U
    rwa [map_genericPoint_of_isDominant]
  let Z0 : irreducibleComponents
      (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) :=
    ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩
  refine and_congr (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' _
      (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) u) ?_
  constructor
  · intro H g
    have e : (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h)
        (fun i => gV (g i)) (fun i => hgV (g i))).hom (componentGenericPoint _ Z0) =
        componentGenericPoint _ Z0 := by
      rw [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z0]
      exact map_genericPoint_of_isDominant _
    exact (eigen_component_iff _ _ u Z0 Z0 e).1 (H g Z0 Z0 (hη Z0) (hη Z0) e)
  · intro H g Z' Z hZ' hZ e
    exact (eigen_component_iff _ _ u Z Z' e).2 (H g)

end Emb

section Coeffs

/-- A dominant morphism of integral schemes maps the generic point of a component outside the
support of every divisor with coefficients. -/
private theorem gen_notMem_supp {R : Type*} [Zero R] {W T : Scheme.{u}} [IsIntegral W]
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (g : W ⟶ T) [IsDominant g]
    (D : DivisorWithCoeffs R T) (Z : irreducibleComponents W) :
    g (componentGenericPoint W Z) ∉ D.supp := by
  rw [cgp_eq_genericPoint' Z, map_genericPoint_of_isDominant]
  exact isGen_genericPoint.notMem_supp _

/-- The function-field element of the pull-back of a unit of the rational functions. -/
private theorem eqv_pullbackRationalFunction {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [IsLocallyNoetherian T] [IsNormal T]
    [CompactSpace T] (g : W ⟶ T) [IsDominant g] (hg : MapsGenericPointsToGenericPoints g)
    (α : (RationalFunctions T)ˣ)
    (hα : ∀ Z : irreducibleComponents W, g (componentGenericPoint W Z) ∉ (principalDivisor α).supp) :
    rationalFunctionsEquivFunctionField W (pullbackRationalFunction g α hα : RationalFunctions W) =
      functionFieldMap g (rationalFunctionsEquivFunctionField T (α : RationalFunctions T)) := by
  rw [← rootFactor_eq_pullbackRationalFunction g hg α hα]
  have := rationalFunctionsPullbackHom_eq g hg (α : RationalFunctions T)
  exact this

/-- The order along `Q` of `g^*a · ψ` is the sum of the coefficients of the principal divisors of
the pull-back of `a` and of `ψ`. -/
private theorem ord_pullback_mul {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [IsLocallyNoetherian T] [IsNormal T]
    [CompactSpace T] (g : W ⟶ T) [IsDominant g] (hg : MapsGenericPointsToGenericPoints g)
    (α : (RationalFunctions T)ˣ) (ψ : (RationalFunctions W)ˣ)
    (hα : ∀ Z : irreducibleComponents W, g (componentGenericPoint W Z) ∉ (principalDivisor α).supp)
    (Q : MMP.Mori.PrimeDivisor W) :
    Scheme.ord (functionFieldMap g (rationalFunctionsEquivFunctionField T (α : RationalFunctions T)) *
        rationalFunctionsEquivFunctionField W (ψ : RationalFunctions W)) Q.genericPoint =
      (principalDivisor (pullbackRationalFunction g α hα)).coeff Q +
        (principalDivisor ψ).coeff Q := by
  rw [← eqv_pullbackRationalFunction g hg α hα, ← map_mul, ← Units.val_mul,
    ← Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q,
    ← DivisorWithCoeffs.coeff_add, ← MMP.Mori.principalDivisor_mul]
  rfl

set_option maxHeartbeats 4000000 in
/-- The coefficient computations behind the isomorphism: for a non-zero `a ∈ k(T)`, the
coefficient of `div(h^⋆a ψ^{(s)}) + K^{(s)}` along a prime divisor `Q` of `V^{(s)}` is the
coefficient of `h^⋆(div a + s M_T)` plus the non-negative coefficient of `s h^⋆B_T - B^{(s)}`. -/
private theorem coeffs_aux
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (MT : Divisor T)
    (hMT : ∀ P : Mori.PrimeDivisor T, (MT.coeff P : ℝ) =
      moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
        (divisorOfForm ωT) P)
    {s : ℕ} (hs : 1 ≤ s)
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0})]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (hbase : MapsGenericPointsToGenericPoints (WidePullback.base (fun _ : Fin s => h)))
    (hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i)) :
    (∀ a : T.functionField, a ≠ 0 → ∀ U : T.Opens,
      (∀ P : MMP.Mori.PrimeDivisor T, (P.support ∩ U).Nonempty →
        -(s • MT).coeff P ≤ Scheme.ord a P.genericPoint) →
      ∀ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
        (Q.support ∩ (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U : Set _)).Nonempty →
        0 ≤ ((Scheme.ord (functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a *
            rationalFunctionsEquivFunctionField
              (widePullback T (fun _ : Fin s => V) (fun _ => h))
              (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _))
            Q.genericPoint : ℤ) : ℚ) +
          (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT
            (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
              (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) h s).coeff Q) ∧
    (∀ a : T.functionField, a ≠ 0 → ∀ P : MMP.Mori.PrimeDivisor T,
      ∃ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
        WidePullback.base (fun _ : Fin s => h) Q.genericPoint = P.genericPoint ∧
        ((Scheme.ord (functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a *
            rationalFunctionsEquivFunctionField
              (widePullback T (fun _ : Fin s => V) (fun _ => h))
              (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _))
            Q.genericPoint : ℤ) : ℚ) +
          (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT
            (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
              (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) h s).coeff Q =
          ((Scheme.ord a P.genericPoint + s * MT.coeff P : ℤ) : ℚ)) := by
  classical
  have hf' : ∀ U : Y.Opens, IsIso (f.app U) := hf.1.isIso_app
  have hb : 0 < b := hf.2.2.2.2.2.2.1
  haveI hπD : ∀ i : Fin s, IsDominant (WidePullback.π (fun _ : Fin s => h) i) :=
    fun i => isDominant_wide_π h s i
  haveI : NeZero s := ⟨by omega⟩
  have hc : ∀ D : Divisor T, D.IsCartier := pbb_isCartier_of_isSmoothScheme hM.isSmoothScheme_T
  have hB := hf.2.2.2.2.2.1
  obtain ⟨E, hE⟩ : ∃ E : QDivisor T, ∀ P' : Mori.PrimeDivisor T, ((E.coeff P' : ℚ) : ℝ) =
      discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P' +
        moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
          (divisorOfForm ωT) P' := by
    refine ⟨DT - Divisor.toQDivisor (divisorOfForm ωT), fun P' => ?_⟩
    have h1 : moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT
        DT (divisorOfForm ωT) P' =
        (QDivisor.toRDivisor DT) P' - (Divisor.toRDivisor (divisorOfForm ωT)) P' -
          discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
            BXT P' := rfl
    have e1 : (QDivisor.toRDivisor DT) P' = ((DT.coeff P' : ℚ) : ℝ) := rfl
    have e2 : (Divisor.toRDivisor (divisorOfForm ωT)) P' =
      (((divisorOfForm ωT).coeff P' : ℤ) : ℝ) := rfl
    have e3 : (DT - Divisor.toQDivisor (divisorOfForm ωT)).coeff P' =
        DT.coeff P' - (((divisorOfForm ωT).coeff P' : ℤ) : ℚ) := by
      rw [DivisorWithCoeffs.coeff_sub, Divisor.coeff_toQDivisor]
    rw [h1, e1, e2, e3]
    push_cast
    ring
  have hEq : E.IsQCartier := isQCartier_of_forall_isCartier hc E
  have hEs := fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h)) E Z
  have hadj := hM.fibrePowerRelativeCanonicalDivisor_add_fibrePowerBoundary_add_principalDivisor_eq_nsmul_pullback
    hf hφ hωT E hE hEq s hp hEs
  obtain ⟨BT, hBTE⟩ : ∃ BT : QDivisor T, BT + Divisor.toQDivisor MT = E :=
    ⟨E - Divisor.toQDivisor MT, sub_add_cancel _ _⟩
  have hBT : ∀ P : Mori.PrimeDivisor T,
      discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P =
        (BT.coeff P : ℝ) := by
    intro P
    have h1 := hE P
    have h2 := hMT P
    have h3 : E.coeff P = BT.coeff P + (MT.coeff P : ℚ) := by
      rw [← hBTE, DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor]
    rw [h3] at h1
    push_cast at h1
    linarith
  have hBTq : BT.IsQCartier := isQCartier_of_forall_isCartier hc BT
  have hsBT := fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h)) BT Z
  have hB' := QDivisor.isPullback_pullback (f := WidePullback.base (fun _ : Fin s => h)) hBTq hsBT
  have hbb := hM.fibrePowerBoundary_le_nsmul_of_isPullback hX hY hf hφ hB s BT hBT hsBT _ hB'
  have hsM := fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h)) MT Z
  have hMpb := Divisor.isPullback_pullback (f := WidePullback.base (fun _ : Fin s => h))
    (hc MT) hsM
  have hsMQ := fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h))
    (Divisor.toQDivisor MT) Z
  have hMQ := QDivisor.isPullback_toQDivisor (hc MT) hsMQ hMpb
  have hsum := QDivisor.IsPullback.add hBTq (isQCartier_of_forall_isCartier hc _) hB' hMQ
    (fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h)) _ Z)
  have hEP : E.pullback hEq hEs = BT.pullback hBTq hsBT +
      Divisor.toQDivisor (MT.pullback (hc MT) hsM) := by
    have := qIsPullback_of_eq hBTE (hB₂ := hEs) hsum
    exact this.pullback_eq hEq
  set Kd := fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT
    (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) h s with hKd
  set Bs := fibrePowerBoundary sX Ω B hB
    (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) h s with hBs
  set ψ := fibrePowerRootFunction b φ ρ h s hp with hψ
  have key : ∀ α : (RationalFunctions T)ˣ,
      ∃ D' : Divisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      (principalDivisor α + (s : ℤ) • MT).IsPullback (WidePullback.base (fun _ : Fin s => h))
        (fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h)) _ Z) D' ∧
      ∀ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
        ((Scheme.ord (functionFieldMap (WidePullback.base (fun _ : Fin s => h))
            (rationalFunctionsEquivFunctionField T (α : RationalFunctions T)) *
          rationalFunctionsEquivFunctionField (widePullback T (fun _ : Fin s => V) (fun _ => h))
            (ψ : RationalFunctions _)) Q.genericPoint : ℤ) : ℚ) + Kd.coeff Q =
        (D'.coeff Q : ℚ) + ((s : ℚ) * (BT.pullback hBTq hsBT).coeff Q - Bs.coeff Q) := by
    intro α
    have hψα : ∀ Z : irreducibleComponents
        (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}),
        WidePullback.base (fun _ : Fin s => h) (componentGenericPoint _ Z) ∉
          (principalDivisor α).supp :=
      fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h)) _ Z
    refine ⟨principalDivisor (pullbackRationalFunction (WidePullback.base (fun _ : Fin s => h))
      α hψα) + (s : ℤ) • MT.pullback (hc MT) hsM, ?_, fun Q => ?_⟩
    · exact Divisor.IsPullback.add (Divisor.isCartier_principalDivisor α) ((hc MT).zsmul _)
        _ (Divisor.isPullback_principalDivisor α hψα)
        (hMpb.zsmul (hc MT) (s : ℤ)
          (fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h)) _ Z))
    · have hk := congrArg (fun D : QDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)) =>
        D.coeff Q) hadj
      simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor, coeff_principalDivisor,
        DivisorWithCoeffs.coeff_smul, hEP] at hk
      rw [ord_pullback_mul (WidePullback.base (fun _ : Fin s => h)) hbase α ψ hψα Q]
      simp only [Int.cast_add, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
        smul_eq_mul, Int.cast_mul, Int.cast_natCast, nsmul_eq_mul, coeff_principalDivisor] at hk ⊢
      linarith
  have hbnn : ∀ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      Bs.coeff Q ≤ (s : ℚ) * (BT.pullback hBTq hsBT).coeff Q := fun Q => by
    have := hbb Q
    simpa [DivisorWithCoeffs.coeff_apply] using this
  have hord : ∀ (α : (RationalFunctions T)ˣ) (P : MMP.Mori.PrimeDivisor T),
      (principalDivisor α + (s : ℤ) • MT).coeff P =
        Scheme.ord (rationalFunctionsEquivFunctionField T (α : RationalFunctions T))
          P.genericPoint + s * MT.coeff P := fun α P => by
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor,
      Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
      smul_eq_mul]
  refine ⟨fun a ha U hU Q hQ => ?_, fun a ha P => ?_⟩
  · obtain ⟨α, rfl⟩ := exists_unit_eq a ha
    obtain ⟨D', hD', hQ'⟩ := key α
    have hnn : 0 ≤ D'.coeff Q := MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn
      (hc _) (V := U) (fun P hP => by
        rw [hord]
        have := hU P hP
        rw [DivisorWithCoeffs.coeff_smul, nsmul_eq_mul] at this
        push_cast at this
        linarith) hD' Q hQ
    rw [hQ' Q]
    have h1 : (0 : ℚ) ≤ D'.coeff Q := by exact_mod_cast hnn
    have h2 := hbnn Q
    linarith
  · obtain ⟨α, rfl⟩ := exists_unit_eq a ha
    obtain ⟨D', hD', hQ'⟩ := key α
    obtain ⟨Q, hQP, h1, h2⟩ := hM.exists_mem_primesOver_widePullback_base hX hY hf hφ hB s P
    have hQt := MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hQP
    refine ⟨Q, hQt, ?_⟩
    rw [hQ' Q]
    have hh := hM.isWeaklySemistableWithReducedFibres_widePullback_base hf' hφ hb s
    have hcoefD : (D'.coeff Q : ℚ) = ((principalDivisor α + (s : ℤ) • MT).coeff P : ℚ) := by
      have hsQ := fun Z => gen_notMem_supp (WidePullback.base (fun _ : Fin s => h))
        (Divisor.toQDivisor (principalDivisor α + (s : ℤ) • MT)) Z
      have hpb := QDivisor.isPullback_toQDivisor (hc (principalDivisor α + (s : ℤ) • MT)) hsQ hD'
      have hq := isQCartier_of_forall_isCartier hc (Divisor.toQDivisor
        (principalDivisor α + (s : ℤ) • MT))
      have := coeff_qPullback_eq_of_mem_primesOver hh hc _ hq hsQ P hQP
      rw [hpb.pullback_eq hq] at this
      simpa [Divisor.coeff_toQDivisor] using this
    have hcoefB : (BT.pullback hBTq hsBT).coeff Q = BT.coeff P :=
      coeff_qPullback_eq_of_mem_primesOver hh hc BT hBTq hsBT P hQP
    rw [ExtremalAux.formalSumPullback_apply_of_map_eq _ _ P Q hQt] at h1 h2
    have hε : Scheme.ord (functionFieldMap (WidePullback.base (fun _ : Fin s => h))
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Q.genericPoint = 1 := by
      simpa using h1
    rw [hε, one_smul] at h2
    have h3 : (s : ℚ) * BT.coeff P = Bs.coeff Q := by
      have h4 := hBT P
      have : ((s : ℚ) * BT.coeff P : ℚ) = ((Bs.coeff Q : ℚ) : ℝ) := by
        push_cast
        rw [← h4]
        linarith
      exact_mod_cast this
    rw [hcoefB, h3, hcoefD, hord]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
/-- For every open `U ⊆ T`, the map `a ↦ ((h^{(s)})^* a) ψ^{(s)}` is a bijection from
`𝒪_T(s M_T)(U)` onto `𝓕_s(U)`. -/
private theorem bijOn_aux
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (MT : Divisor T)
    (hMT : ∀ P : Mori.PrimeDivisor T, (MT.coeff P : ℝ) =
      moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
        (divisorOfForm ωT) P)
    {s : ℕ} (hs : 1 ≤ s)
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    (hbase : MapsGenericPointsToGenericPoints (WidePullback.base (fun _ : Fin s => h)))
    (hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i))
    (U : T.Opens) :
    Set.BijOn
      (fun a : ToType ((rationalFunctionsPresheaf T).obj (op U)) =>
        (show ToType ((rationalFunctionsPresheaf _).obj
            (op (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U))) from
          rationalFunctionsPullbackHom hbase (V := U)
            (U' := WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) (fun _ hx => hx) a) *
          (rationalFunctionsPresheaf _).map
            (homOfLE (le_top : WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U ≤ ⊤)).op
            ((rationalFunctionsPresheafTopEquiv _).symm
              (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _)))
      ((s • MT).divisorialSubmodule U)
      (fibrePowerEigensheaf sX Ω ωT hωT
        (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization) h gV hM.gV_comp_h s U) := by
  classical
  have hf' : ∀ U : Y.Opens, IsIso (f.app U) := hf.1.isIso_app
  have hb : 0 < b := hf.2.2.2.2.2.2.1
  obtain ⟨hWn, hWp⟩ := hM.isNormalVariety_and_isProjectiveVariety_widePullback hf' hφ hb s
  haveI hWint : IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h)) :=
    hWn.1.toIsIntegral
  haveI hWcpt : CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}) := by
    haveI : AlgebraicGeometry.IsVariety ℂ (WidePullback.base (fun _ : Fin s => h) ≫ sT) := hWn.1
    exact QuasiCompact.compactSpace_of_compactSpace (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  haveI hbaseD : IsDominant (WidePullback.base (fun _ : Fin s => h)) := isDominant_wide_base h s
  haveI hπD : ∀ i : Fin s, IsDominant (WidePullback.π (fun _ : Fin s => h) i) :=
    fun i => isDominant_wide_π h s i
  obtain ⟨hC1, hC2⟩ := coeffs_aux hf hφ hX hY hωT hM MT hMT hs hbase hp
  by_cases hU : genericPoint T ∈ U
  · have hUW : genericPoint (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}) ∈
        WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U := by
      change WidePullback.base (fun _ : Fin s => h) (genericPoint _) ∈ U
      rwa [map_genericPoint_of_isDominant]
    have hembT := emb_bijective U hU
    have hembW := emb_bijective (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) hUW
    have hψff : rationalFunctionsEquivFunctionField
        (widePullback T (fun _ : Fin s => V) (fun _ => h))
        (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _) ≠ 0 :=
      ((fibrePowerRootFunction b φ ρ h s hp).isUnit.map _).ne_zero
    have hw' : ∀ x : RationalFunctions T,
        rationalFunctionsEquivFunctionField (widePullback T (fun _ : Fin s => V) (fun _ => h))
          (rationalFunctionsPresheafTopEquiv _
            (rationalFunctionsPullbackHom hbase (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
              ((rationalFunctionsPresheafTopEquiv T).symm x)) *
            (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _)) =
        functionFieldMap (WidePullback.base (fun _ : Fin s => h))
            (rationalFunctionsEquivFunctionField T x) *
          rationalFunctionsEquivFunctionField
            (widePullback T (fun _ : Fin s => V) (fun _ => h))
            (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _) := by
      intro x
      rw [map_mul, rationalFunctionsPullbackHom_eq _ hbase]
    have hstalk : ∀ a : T.functionField, ∃ U' : T.Opens, genericPoint T ∈ U' ∧
        emb (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U')
          (functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a *
            rationalFunctionsEquivFunctionField
              (widePullback T (fun _ : Fin s => V) (fun _ => h))
              (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _)) ∈
          fibrePowerEigensheaf sX Ω ωT hωT
            (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
              (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) h gV hM.gV_comp_h s U' := by
      intro a
      obtain ⟨U', hU', hm⟩ := (hM.mem_stalk_fibrePowerEigensheaf_iff hf hφ hX hY hωT hs hbase hp
        (rationalFunctionsPresheafTopEquiv _
            (rationalFunctionsPullbackHom hbase (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
              ((rationalFunctionsPresheafTopEquiv T).symm
                ((rationalFunctionsEquivFunctionField T).symm a))) *
            (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _))).2
        ⟨(rationalFunctionsEquivFunctionField T).symm a, rfl⟩
      refine ⟨U', hU', ?_⟩
      have := hw' ((rationalFunctionsEquivFunctionField T).symm a)
      rw [RingEquiv.apply_symm_apply] at this
      rw [← this]
      simpa [emb] using hm
    suffices H : ∀ F : ToType ((rationalFunctionsPresheaf T).obj (op U)) →
        ToType ((rationalFunctionsPresheaf (widePullback T (fun _ : Fin s => V) (fun _ => h))).obj
          (op (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U))),
        (∀ a : T.functionField, F (emb U a) =
          emb (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U)
            (functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a *
              rationalFunctionsEquivFunctionField
                (widePullback T (fun _ : Fin s => V) (fun _ => h))
                (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _))) →
        Set.BijOn F ((s • MT).divisorialSubmodule U)
          (fibrePowerEigensheaf sX Ω ωT hωT
            (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
              (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) h gV hM.gV_comp_h s U) from
      H _ (fun a => by
        beta_reduce
        rw [emb_mul]
        congr 1
        · have h1 := rationalFunctionsPullbackHom_eq _ hbase
            ((rationalFunctionsEquivFunctionField T).symm a)
          rw [RingEquiv.apply_symm_apply] at h1
          have h2 : rationalFunctionsPullbackHom hbase (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
              ((rationalFunctionsPresheafTopEquiv T).symm
                ((rationalFunctionsEquivFunctionField T).symm a)) =
              (rationalFunctionsPresheafTopEquiv _).symm
                ((rationalFunctionsEquivFunctionField
                  (widePullback T (fun _ : Fin s => V) (fun _ => h))).symm
                  (functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a)) := by
            rw [← h1, RingEquiv.symm_apply_apply]
            exact (RingEquiv.symm_apply_apply _ _).symm
          change (rationalFunctionsPresheaf _).map (homOfLE le_top).op
            (rationalFunctionsPullbackHom hbase (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
              ((rationalFunctionsPresheafTopEquiv T).symm
                ((rationalFunctionsEquivFunctionField T).symm a))) = _
          rw [h2]
        · simp [emb])
    intro F hF
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, rfl⟩ := hembT.2 x
      rw [hF a]
      show _ ∈ fibrePowerEigensheaf sX Ω ωT hωT _ h gV hM.gV_comp_h s U
      by_cases ha : a = 0
      · subst ha
        rw [map_zero, zero_mul]
        have : emb (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) 0 = 0 := by simp [emb]
        rw [this]
        exact AddSubgroup.zero_mem _
      · obtain ⟨U', hU', hm'⟩ := hstalk a
        have eig := ((emb_mem_fibrePowerEigensheaf_iff (s := s) hωT gV hM.gV_comp_h U' hU'
          _).1 hm').2
        refine (emb_mem_fibrePowerEigensheaf_iff (s := s) hωT gV hM.gV_comp_h U hU _).2
          ⟨?_, eig⟩
        intro Q hQ
        right
        have hx' := (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff'
          (s • MT) U a).1 hx
        exact (coeff_conv _ _ Q).1 (hC1 a ha U (fun P hP => (hx' P hP).resolve_left ha) Q hQ)
    · intro x hx y hy hxy
      obtain ⟨a, rfl⟩ := hembT.2 x
      obtain ⟨a', rfl⟩ := hembT.2 y
      rw [hF a, hF a'] at hxy
      have h1 := hembW.1 hxy
      have h2 := mul_right_cancel₀ hψff h1
      rw [(functionFieldMap (WidePullback.base (fun _ : Fin s => h))).injective h2]
    · intro y hy
      obtain ⟨u, rfl⟩ := hembW.2 y
      have hy' : emb (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) u ∈
          fibrePowerEigensheaf sX Ω ωT hωT
            (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
              (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) h gV hM.gV_comp_h s U := hy
      obtain ⟨hK, -⟩ := (emb_mem_fibrePowerEigensheaf_iff (s := s) hωT gV hM.gV_comp_h U hU
        u).1 hy'
      obtain ⟨aR, haR⟩ := (hM.mem_stalk_fibrePowerEigensheaf_iff hf hφ hX hY hωT hs hbase hp
        ((rationalFunctionsEquivFunctionField
          (widePullback T (fun _ : Fin s => V) (fun _ => h))).symm u)).1 ⟨U, hU, hy'⟩
      have hu : u = functionFieldMap (WidePullback.base (fun _ : Fin s => h))
          (rationalFunctionsEquivFunctionField T aR) *
          rationalFunctionsEquivFunctionField
            (widePullback T (fun _ : Fin s => V) (fun _ => h))
            (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _) := by
        have := congrArg (rationalFunctionsEquivFunctionField
          (widePullback T (fun _ : Fin s => V) (fun _ => h))) haR
        rw [RingEquiv.apply_symm_apply, hw'] at this
        exact this
      subst hu
      refine ⟨emb U (rationalFunctionsEquivFunctionField T aR), ?_, hF _⟩
      show emb U _ ∈ (s • MT).divisorialSubmodule U
      refine (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff'
        (s • MT) U _).2 ?_
      intro P hP
      by_cases ha : rationalFunctionsEquivFunctionField T aR = 0
      · exact Or.inl ha
      · right
        obtain ⟨Q, hQt, hQe⟩ := hC2 _ ha P
        have hPU : P.genericPoint ∈ U := (P.genericPoint_mem_iff U).2 hP
        have hQmem := (Q.genericPoint_mem_iff
          (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U)).1
          (by change WidePullback.base (fun _ : Fin s => h) Q.genericPoint ∈ U; rwa [hQt])
        have hne : functionFieldMap (WidePullback.base (fun _ : Fin s => h))
            (rationalFunctionsEquivFunctionField T aR) *
            rationalFunctionsEquivFunctionField
              (widePullback T (fun _ : Fin s => V) (fun _ => h))
              (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _) ≠ 0 :=
          mul_ne_zero ((map_ne_zero_iff _ (functionFieldMap
            (WidePullback.base (fun _ : Fin s => h))).injective).2 ha) hψff
        have h0 := (coeff_conv _ _ Q).2 ((hK Q hQmem).resolve_left hne)
        rw [hQe] at h0
        have h1 : 0 ≤ Scheme.ord (rationalFunctionsEquivFunctionField T aR) P.genericPoint +
            s * MT.coeff P := by exact_mod_cast h0
        rw [DivisorWithCoeffs.coeff_smul, nsmul_eq_mul]
        linarith
  · have hsubT : Subsingleton (ToType ((rationalFunctionsPresheaf T).obj (op U))) := by
      have : IsEmpty {Z : irreducibleComponents T // componentGenericPoint T Z ∈ U} :=
        ⟨fun ⟨Z, hZ⟩ => hU (by
          rwa [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z] at hZ)⟩
      change Subsingleton (∀ Z : {Z : irreducibleComponents T // componentGenericPoint T Z ∈ U},
        T.presheaf.stalk (componentGenericPoint T Z.1))
      infer_instance
    have hsubW : Subsingleton (ToType ((rationalFunctionsPresheaf
        (widePullback T (fun _ : Fin s => V) (fun _ => h))).obj
        (op (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U)))) := by
      have : IsEmpty {Z : irreducibleComponents
          (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}) //
          componentGenericPoint _ Z ∈ WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U} :=
        ⟨fun ⟨Z, hZ⟩ => hU (by
          rw [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z] at hZ
          change WidePullback.base (fun _ : Fin s => h) (genericPoint _) ∈ U at hZ
          rwa [map_genericPoint_of_isDominant] at hZ)⟩
      change Subsingleton (∀ Z : {Z : irreducibleComponents
          (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}) //
          componentGenericPoint _ Z ∈ WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U},
        (widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk
          (componentGenericPoint _ Z.1))
      infer_instance
    refine ⟨fun x _ => ?_, fun x _ y _ _ => Subsingleton.elim _ _,
      fun y _ => ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩⟩
    simp only [SetLike.mem_coe]
    convert AddSubgroup.zero_mem _

end Coeffs

/-- **The eigensheaves are the powers of the moduli part.** Let `f : (X, B) → Y` be a
klt-trivial fibration of normal projective complex varieties with normalized data `(b, φ, D)`,
`(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root model of `f` whose moduli part has the
coefficients of the divisor `M_T`, and `s ≥ 1`. Assume that the structure morphism `h^{(s)}` and
the projections `p_i` of the fibre power `V^{(s)}` map generic points to generic points. Then for
every open `U ⊆ T` the map `a ↦ ((h^{(s)})^* a) ψ^{(s)}` is a bijection from the sections of
`𝒪_T(s M_T)` over `U` onto the sections of the eigensheaf `𝓕_s` over `U`. -/
@[mmp "lem_msp_power_eigensheaf"]
public theorem IsSemistableRootModel.bijOn_divisorialSubmodule_fibrePowerEigensheaf
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (MT : Divisor T)
    (hMT : ∀ P : Mori.PrimeDivisor T, (MT.coeff P : ℝ) =
      moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
        (divisorOfForm ωT) P)
    {s : ℕ} (hs : 1 ≤ s)
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    (hbase : MapsGenericPointsToGenericPoints (WidePullback.base (fun _ : Fin s => h)))
    (hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i))
    (U : T.Opens) :
    Set.BijOn
      (fun a : ToType ((rationalFunctionsPresheaf T).obj (op U)) =>
        (show ToType ((rationalFunctionsPresheaf _).obj
            (op (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U))) from
          rationalFunctionsPullbackHom hbase (V := U)
            (U' := WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) (fun _ hx => hx) a) *
          (rationalFunctionsPresheaf _).map
            (homOfLE (le_top : WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U ≤ ⊤)).op
            ((rationalFunctionsPresheafTopEquiv _).symm
              (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _)))
      ((s • MT).divisorialSubmodule U)
      (fibrePowerEigensheaf sX Ω ωT hωT
        (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization) h gV hM.gV_comp_h s U) :=
  bijOn_aux hf hφ hX hY hωT hM MT hMT hs hbase hp U

end MMP.Flips

end
