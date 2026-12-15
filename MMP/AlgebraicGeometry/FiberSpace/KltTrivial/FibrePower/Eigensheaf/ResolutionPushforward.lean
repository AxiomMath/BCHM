module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.CanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.NormalProjective
public import MMP.AlgebraicGeometry.Toroidal.CanonicalPushforward
public import MMP.AlgebraicGeometry.Resolution.StrongResolutionCharZero

/-!
# A resolution of a fibre power with the canonical push-forward

Let `f : X → Y` be a fibration over `ℂ` with a semistable root model (`IsSemistableRootModel`): a
smooth projective base `T` with structure morphism `s_T : T → Spec ℂ`, a rational top form `ω_T`
and an snc divisor `Σ_T`, a normal variety `V` with a morphism `h : V → T`, and a morphism
`ρ : V → X_b` to the normalization `π : X_b → X` of `X` in `ℂ(X)(φ^{1/b})`, where `b ≥ 1` and
`φ ∈ ℂ(X)^×` form normalized data (`IsNormalizedData`). Let `V^{(s)} = V ×_T ⋯ ×_T V` (`s ≥ 1`) be
the `s`-th fibre power of `h`, with structure morphism `h^{(s)} : V^{(s)} → T`, let `K^{(s)}` be
the relative canonical `ℚ`-divisor of `h^{(s)}` formed from a rational form `Ω` on `X` along
`π ∘ ρ`, let `K_T = div_T(ω_T)` and let `K_{V^{(s)}} = K^{(s)} + (h^{(s)})^* K_T`, a canonical
divisor of `V^{(s)}`. Then there are a smooth projective variety `V'`, a projective birational
morphism `μ : V' → V^{(s)}` and a canonical divisor `K_{V'}` of `V'` with
`μ_* 𝒪_{V'}(K_{V'}) = 𝒪_{V^{(s)}}(K_{V^{(s)}})` as subsheaves of the constant sheaf
`ℂ(V^{(s)}) = ℂ(V')`.

The fibre power is a normal projective variety and `h^{(s)}` is weakly semistable with reduced
fibres over `(T, Σ_T)` (`IsWeaklySemistableWithReducedFibres`); so `h^{(s)}` is toroidal
(`IsToroidal`), and for any resolution `μ` of `V^{(s)}` the push-forward of the canonical sheaf of
`V'` is the canonical sheaf of `V^{(s)}`.

## Main results

* `IsSemistableRootModel.exists_resolution_isCanonicalDivisor_divisorialSubmodule_iff`:
  the resolution `μ : V' → V^{(s)}` and the canonical divisor `K_{V'}` with
  `μ_* 𝒪_{V'}(K_{V'}) = 𝒪_{V^{(s)}}(K^{(s)} + (h^{(s)})^* K_T)`.

## Implementation notes

* The fibre power is `CategoryTheory.Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`
  with `h^{(s)} = CategoryTheory.Limits.WidePullback.base`; it is a `ℂ`-scheme through
  `h^{(s)} ≫ s_T`, and `V'` through `μ ≫ h^{(s)} ≫ s_T`. The map `p : V → X` along which `K^{(s)}`
  is formed is `π ∘ ρ`, with `π` the normalization of `X` in `ℂ(X)(φ^{1/b})`; it is an argument
  `p` with `p = π ∘ ρ`, so that its dominance can be an instance argument.
* `K^{(s)}` is a `ℚ`-divisor (`fibrePowerRelativeCanonicalDivisor`), and `𝒪_{V^{(s)}}(K_{V^{(s)}})`
  is the divisorial sheaf of the round-down of `K^{(s)} + (h^{(s)})^* K_T`. Since
  `K^{(s)} + (h^{(s)})^* K_T` is the `ℚ`-divisor of an integral canonical divisor of `V^{(s)}`, the
  round-down changes nothing.
* `μ_* 𝒪_{V'}(K_{V'}) = 𝒪_{V^{(s)}}(K_{V^{(s)}})` inside `ℂ(V^{(s)}) = ℂ(V')` is stated section by
  section: for every open `W ⊆ V^{(s)}` and every `φ ∈ ℂ(V^{(s)})`, `φ` is a section of
  `𝒪_{V^{(s)}}(K_{V^{(s)}})` over `W` if and only if `μ^* φ` is a section of `𝒪_{V'}(K_{V'})` over
  `μ⁻¹(W)`, as in `IsToroidal.exists_isCanonicalDivisor_divisorialSubmodule_iff`.
* The instances `AlgebraicGeometry.IsIntegral`, `AlgebraicGeometry.IsLocallyNoetherian`,
  `AlgebraicGeometry.IsNormal` on `V'` and dominance of `μ`, which the divisorial sheaves and `μ^*`
  need, are part of the conclusion; they follow from `V'` being a smooth variety and `μ`
  birational. On `V^{(s)}` they, together with `CompactSpace` and dominance of `h^{(s)}`, are
  instance arguments.
* All schemes are over `ℂ` and live in `AlgebraicGeometry.Scheme.{0}`. The hypotheses on `f`, the
  normalized data `(b, φ)`, `Ω` and `dim V` are those under which `V^{(s)}` is a normal projective
  variety and `h^{(s)}` is weakly semistable with reduced fibres.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
* [E. Viehweg, *Weak positivity and the additivity of the Kodaira dimension*][Viehweg1983]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace MMP.Flips

open MMP.Mori

/-- **A resolution of the fibre power with the canonical push-forward.** Let `hM` be a semistable
root model over `ℂ` of `f : X ⟶ Y`, with base `T`, form `ω_T` and morphism `h : V ⟶ T`, with
`f.app U` an isomorphism for every open `U`, `(b, φ)` normalized, `b ≥ 1`, `Ω ≠ 0` and `dim V = n`,
let `s ≥ 1`, and let `K_{V^{(s)}} = K^{(s)} + (h^{(s)})^* div_T(ω_T)` on the fibre power `V^{(s)}`,
with `K^{(s)}` formed along `p = π ∘ ρ`. Then there are a smooth projective variety `V'`, a
projective birational morphism `μ : V' ⟶ V^{(s)}` and a canonical divisor `K'` of `V'` with
`μ_* 𝒪_{V'}(K') = 𝒪_{V^{(s)}}(K_{V^{(s)}})` inside `ℂ(V^{(s)}) = ℂ(V')`: for every open
`W ⊆ V^{(s)}` and every `φ ∈ ℂ(V^{(s)})`, `φ` is a section of `𝒪_{V^{(s)}}(K_{V^{(s)}})` over `W`
if and only if `μ^* φ` is a section of `𝒪_{V'}(K')` over `μ⁻¹(W)`. -/
@[mmp "lem_msp_power_generation_resolution"]
public theorem IsSemistableRootModel.exists_resolution_isCanonicalDivisor_divisorialSubmodule_iff
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν)
    (hfs : f ≫ sY = sX) (hf : ∀ U : Y.Opens, IsIso (f.app U)) (hφ : IsNormalizedData f b φ)
    (hb : 0 < b) (hΩ : Ω ≠ 0) (hVdim : topologicalKrullDim V = n)
    {p : V ⟶ X} [IsDominant p] [LocallyOfFiniteType (p ≫ sX)]
    (hp : p = ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)
    (hωT : (divisorOfForm ωT).IsCartier) (s : ℕ) [NeZero s]
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0})]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] :
    ∃ (V' : Scheme.{0}) (μ : V' ⟶ widePullback T (fun _ : Fin s => V) (fun _ => h))
      (_ : IsIntegral V') (_ : IsLocallyNoetherian V') (_ : IsNormal V') (_ : IsDominant μ),
      AlgebraicGeometry.IsProjectiveVariety ℂ (μ ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT) ∧
      IsSmoothScheme (μ ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT) ∧
      AlgebraicGeometry.IsProjective μ ∧ IsBirationalMorphism μ ∧
      ∃ K' : Divisor V',
        K'.IsCanonicalDivisor (μ ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT)
          (s * (n - nT) + nT) ∧
        ∀ (W : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}).Opens)
          (ψ : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}).functionField),
          (rationalFunctionsPresheaf (widePullback T (fun _ : Fin s => V) (fun _ => h))).map
              (homOfLE le_top : W ⟶ ⊤).op
              ((rationalFunctionsPresheafTopEquiv
                  (widePullback T (fun _ : Fin s => V) (fun _ => h))).symm
                ((rationalFunctionsEquivFunctionField
                  (widePullback T (fun _ : Fin s => V) (fun _ => h))).symm ψ)) ∈
              (DivisorWithCoeffs.roundDown
                (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s +
                  Divisor.toQDivisor ((divisorOfForm ωT).pullback hωT
                    (map_componentGenericPoint_notMem_supp_of_isDominant
                      (WidePullback.base (fun _ : Fin s => h)) _)))).divisorialSubmodule W ↔
            (rationalFunctionsPresheaf V').map (homOfLE le_top : μ ⁻¹ᵁ W ⟶ ⊤).op
                ((rationalFunctionsPresheafTopEquiv V').symm
                  ((rationalFunctionsEquivFunctionField V').symm (functionFieldMap μ ψ))) ∈
              K'.divisorialSubmodule (μ ⁻¹ᵁ W) := by
  classical
  have hws := hM.isWeaklySemistableWithReducedFibres_widePullback_base hf hφ hb s
  obtain ⟨hNV, hPV⟩ := hM.isNormalVariety_and_isProjectiveVariety_widePullback hf hφ hb s
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : ℂ[X])).map
      (algebraMap ℂ X.functionField)
    simpa [Polynomial.map_sub, Polynomial.map_pow] using this
  have hη := hM.geometricallyIntegral_fiberToSpecResidueField hf hφ hb hsplit
  have hp' : p ≫ sX = h ≫ sT := by
    rw [hp, Category.assoc, ← hfs, ← Category.assoc _ f sY, ← Category.assoc, hM.ρ_comp,
      Category.assoc, hM.α_comp_sY]
  obtain ⟨K, hK, hKeq⟩ :=
    IsWeaklySemistableWithReducedFibres.exists_isCanonicalDivisor_fibrePowerRelativeCanonicalDivisor_add_pullback
      hΩ hωT hM.ωT_ne_zero hM.topologicalKrullDim_T hp' hVdim hM.isWeaklySemistableWithReducedFibres hη s
  obtain ⟨V', μ, hV'var, hproj, hbir, hsm, -, -⟩ :=
    MMP.Resolution.exists_isStrongResolution (WidePullback.base (fun _ : Fin s => h) ≫ sT) hNV.1
  haveI : IsIntegral V' := hV'var.toIsIntegral
  haveI : LocallyOfFiniteType (μ ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
    hV'var.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian V' :=
    LocallyOfFiniteType.isLocallyNoetherian (μ ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT)
  haveI : Smooth (μ ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
    (isSmoothScheme_iff _).1 hsm
  haveI : IsNormal V' :=
    isNormal_of_smooth_over_field (μ ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT)
  haveI : IsDominant μ := hbir.isDominant
  haveI : IsProper μ := IsProjective.isProper hproj
  have hPproj := ((isProjectiveVariety_iff_isProjective' ℂ _).mp hPV).2
  have hV'N : IsNormalVariety ℂ (μ ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
    ⟨hV'var, inferInstance⟩
  have hTor : IsToroidal sT SigmaT (WidePullback.base (fun _ : Fin s => h))
      (preimageDivisor (WidePullback.base (fun _ : Fin s => h)) SigmaT.supp) :=
    fun x hx => (hws.isWeaklySemistable x hx).elim fun c _ => ⟨c⟩
  obtain ⟨K', hK', hiff⟩ := IsToroidal.exists_isCanonicalDivisor_divisorialSubmodule_iff
    hws.isSNCPair hws.isNormalVariety hTor
    (fun t ht C hC => hws.dim_irreducibleComponent_fiber t ht C hC)
    (fun t _ => hws.isReduced_fiber t) hbir hV'N hK
  refine ⟨V', μ, inferInstance, inferInstance, inferInstance, inferInstance,
    (isProjectiveVariety_iff_isProjective' ℂ _).mpr ⟨hV'var, MMP.isProjective_comp hproj hPproj⟩,
    hsm, hproj, hbir, K', hK', fun W ψ => ?_⟩
  have hrd : DivisorWithCoeffs.roundDown
      (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s +
        Divisor.toQDivisor ((divisorOfForm ωT).pullback hωT
          (map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.base (fun _ : Fin s => h)) _))) = K := by
    rw [← hKeq]
    exact DivisorWithCoeffs.ext' fun _ => by simp
  rw [hrd]
  exact hiff W ψ

end MMP.Flips

end
