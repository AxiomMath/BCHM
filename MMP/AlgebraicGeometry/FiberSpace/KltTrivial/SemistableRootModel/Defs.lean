module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres

/-!
# Semistable root models of a klt-trivial fibration

Let `f : (X, B) → Y` be a klt-trivial fibration over a field `k` with normalized data `(b, φ, D)`,
`X` and `Y` normal projective varieties, and let `(X̃, π, f̃, ĝ)` be the root cover of `f`:
`π : X̃ → X` is the normalization of `X` in `L = k(X)[t]/(t^b - φ)`, `f̃ = f ∘ π`, and
`ĝ` (`g ∈ μ_b(k)`) are the automorphisms of `X̃` over `X` (`rootCoverAut`). A *semistable root
model* of `f` is a tuple `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` where

1. `T` is a smooth projective variety, `ω_T` a non-zero rational top form on `T`,
   `α : T → Y` a surjective generically finite morphism and `Σ_T` an snc divisor on `T`;
2. `V` is a normal projective variety with automorphisms `ĝ_V` (`g ∈ μ_b(k)`) satisfying
   `ĝ_V ∘ ĝ'_V = (gg')^_V`, and `h : V → T` is a morphism with `h ∘ ĝ_V = h` which is weakly
   semistable with respect to `Σ_T`;
3. `ρ : V → X̃` is a morphism with `ρ ∘ ĝ_V = ĝ ∘ ρ` and `f̃ ∘ ρ = α ∘ h`, and the morphism
   `V → X̃ ×_Y T` given by `ρ` and `h` is birational onto an irreducible component dominating `T`;
4. `ν : V → X_T` is a morphism to the total space of the fibration `f_T : (X_T, B_{X_T}) → T`
   induced by `α`, with `f_T ∘ ν = h` and `ν_X ∘ ν = π ∘ ρ`, where `ν_X : X_T → X` is the structure
   morphism of `X_T`.

For a semistable root model, `B_T` denotes the discriminant of `f_T` and `M_T` the moduli part of
`f_T` with respect to `K_T = div_T(ω_T)`.

## Main definitions

* `IsSemistableRootModel`: the tuple `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)`, together with the
  fibration `f_T : (X_T, B_{X_T}) → T` induced by `α`, `ν_X : X_T → X` and data `(φ_T, D_T)`, is a
  semistable root model of `f`.

## Implementation notes

The fibration `f_T` induced by `α` is determined only up to isomorphism (`IsInducedFibration`), so
`X_T`, `ν_X`, `f_T`, `B_{X_T}` and the data `(φ_T, D_T) = (ν_X^* φ, α^* D)` are arguments of
`IsSemistableRootModel`, and the field `IsSemistableRootModel.isInducedFibration` asserts
`(X_T, ν_X, f_T, B_{X_T})` with `(φ_T, D_T)` to be the fibration induced by `α`. A semistable root
model has discriminant `B_T = discriminant (ν_X ≫ s_X) f_T n K_{X_T} B_{X_T}` and moduli part
`M_T = moduliPart (ν_X ≫ s_X) f_T n K_{X_T} B_{X_T} D_T (div_T ω_T)`, where
`K_{X_T} = div_{X_T}(ν_X^* Ω)` (`divisorOfForm` of `pullbackRationalPluriForms s_X ν_X Ω`); `B_T`
and `M_T` are notation, not fields.

The hypotheses on `f` (klt-trivial with normalized data `(b, φ, D)`, `X` and `Y` normal projective)
are not imposed by `IsSemistableRootModel`, which only uses `f`, the form `Ω` with
`K_X = div_X(Ω)`, the boundary `B` (an `ℝ`-divisor; for a `ℚ`-divisor `B₀` one takes
`QDivisor.toRDivisor B₀`), `b`, `φ` and `D`.

The variety `T` is a `k`-scheme through `s_T`, and `α` is a morphism of `k`-varieties:
`α ≫ s_Y = s_T`; `V` is a `k`-variety through `h ≫ s_T`. The top form `ω_T` is a rational
`n_T`-form with `n_T = dim T`. The root cover `X̃` is the relative normalization of
`j : Spec L ⟶ Spec k(X) ⟶ X`, with `π = j.fromNormalization`, `f̃ = π ≫ f` and
`ĝ = rootCoverAut k X b φ g`, where `k(X)` is a `k`-algebra through `s_X` and `φ` is regarded as
an element of `k(X)`. The automorphisms `ĝ_V` are a family `V ≅ V` indexed by
`μ_b(k) = rootsOfUnity b k`, and `ĝ_V ∘ ĝ'_V = (gg')^_V` reads
`ĝ'_V.hom ≫ ĝ_V.hom = (gg')^_V.hom`. Generic finiteness of `α` is the finiteness of `k(T)` over
`k(Y)` through `α^*`. The irreducible component `Z` of `X̃ ×_Y T` dominating `T` carries the
reduced structure, "dominating `T`" means the image of `Z` in `T` is dense, and birationality onto
`Z` means `V → X̃ ×_Y T` factors through a birational morphism `V → Z` (`IsBirationalMorphism`).
Ambro [Ambro2004] works over `ℂ`; `IsSemistableRootModel` is stated over an arbitrary field `k`,
with `μ_b(k)` the `b`-th roots of unity of `k`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- For `f : X ⟶ Y` with the form `Ω` (`K_X = div_X(Ω)`), the boundary `B` and the data
`(b, φ, D)`, let `X̃` be the root cover, the normalization `π : X̃ → X` of `X` in
`k(X)[t]/(t^b - φ)`, with the automorphisms `ĝ = rootCoverAut k X b φ g`. The tuple
`(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)`, with the fibration `f_T : (X_T, B_{X_T}) → T`,
`ν_X : X_T → X` and data `(φ_T, D_T)`, is a *semistable root model* of `f` if
1. `T` is a smooth projective variety, `ω_T` a non-zero rational top form on `T`, `α` a
   surjective generically finite morphism of `k`-varieties and `Σ_T` an snc divisor;
2. `V` is a normal projective variety, `ĝ'_V ≫ ĝ_V = (gg')^_V`, `ĝ_V ≫ h = h`, and `h` is
   weakly semistable with respect to `Σ_T`;
3. `ĝ_V ≫ ρ = ρ ≫ ĝ`, `ρ ≫ π ≫ f = h ≫ α`, and `V → X̃ ×_Y T` factors through a birational
   morphism onto an irreducible component of `X̃ ×_Y T` (with its reduced structure) dominating
   `T`;
4. `f_T : (X_T, B_{X_T}) → T`, with `ν_X` and `(φ_T, D_T)`, is the fibration induced by `α`, and
   `ν ≫ f_T = h`, `ν ≫ ν_X = ρ ≫ π`. -/
@[mmp "def_msp_semistable_root_model"]
public structure IsSemistableRootModel {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) (n : ℕ) (Ω : RationalPluriForms sX n 1)
    (B : RDivisor X) (b : ℕ) (φ : (RationalFunctions X)ˣ) (D : QDivisor Y)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    (sT : T ⟶ Spec (.of k)) (nT : ℕ) (ωT : RationalPluriForms sT nT 1) (α : T ⟶ Y)
    (SigmaT : Divisor T) {V : Scheme.{u}} (gV : rootsOfUnity b k → (V ≅ V)) (h : V ⟶ T)
    (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization)
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    (νX : XT ⟶ X) [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] (fT : XT ⟶ T)
    (BXT : RDivisor XT) (φT : (RationalFunctions XT)ˣ) (DT : QDivisor T) (ν : V ⟶ XT) :
    Prop where
  /-- `T` is a projective variety over `k`. -/
  isProjectiveVariety_T : AlgebraicGeometry.IsProjectiveVariety k sT
  /-- `T` is smooth over `k`. -/
  isSmoothScheme_T : IsSmoothScheme sT
  /-- `ω_T` is a top form: its degree is `dim T`. -/
  topologicalKrullDim_T : topologicalKrullDim T = nT
  /-- `ω_T` is non-zero. -/
  ωT_ne_zero : ωT ≠ 0
  /-- `α` is a morphism of `k`-varieties. -/
  α_comp_sY : α ≫ sY = sT
  /-- `α` is surjective. -/
  surjective_α : Surjective α
  /-- `α` is generically finite: `k(T)` is a finite extension of `k(Y)`. -/
  finite_functionField : letI := functionFieldMapAlgebra α
    Module.Finite Y.functionField T.functionField
  /-- `Σ_T` is an snc divisor. -/
  isSNCDivisor : IsSNCDivisor sT SigmaT
  /-- `V` is a normal variety over `k`. -/
  isNormalVariety_V : IsNormalVariety k (h ≫ sT)
  /-- `V` is a projective variety over `k`. -/
  isProjectiveVariety_V : AlgebraicGeometry.IsProjectiveVariety k (h ≫ sT)
  /-- `ĝ_V ∘ ĝ'_V = (gg')^_V`. -/
  gV_mul : ∀ g g' : rootsOfUnity b k, (gV g').hom ≫ (gV g).hom = (gV (g * g')).hom
  /-- `h ∘ ĝ_V = h`. -/
  gV_comp_h : ∀ g : rootsOfUnity b k, (gV g).hom ≫ h = h
  /-- `h` is weakly semistable with respect to `Σ_T`. -/
  isWeaklySemistableWithReducedFibres : IsWeaklySemistableWithReducedFibres sT SigmaT h
  /-- `ρ ∘ ĝ_V = ĝ ∘ ρ`. -/
  gV_comp_ρ : ∀ g : rootsOfUnity b k, (gV g).hom ≫ ρ =
    ρ ≫ (letI := functionFieldAlgebra sX
      rootCoverAut k X b (rationalFunctionsEquivFunctionField X φ) g).hom
  /-- `f̃ ∘ ρ = α ∘ h`. -/
  ρ_comp : ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
    X.fromSpecStalk (genericPoint X)).fromNormalization ≫ f = h ≫ α
  /-- The induced morphism `V → X̃ ×_Y T` is birational onto an irreducible component of
  `X̃ ×_Y T` (with its reduced structure) dominating `T`. -/
  exists_isBirationalMorphism : ∃ (Z : Set ↥(pullback ((Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization ≫ f) α))
    (hZ : Z ∈ irreducibleComponents _),
    Dense (pullback.snd ((Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization ≫ f) α '' Z) ∧
      ∃ ℓ : V ⟶ (Scheme.IdealSheafData.vanishingIdeal
          ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme,
        ℓ ≫ Scheme.IdealSheafData.subschemeι _ = pullback.lift ρ h ρ_comp ∧
        IsBirationalMorphism ℓ
  /-- `f_T : (X_T, B_{X_T}) → T`, with `ν_X` and the data `(φ_T, D_T)`, is the fibration induced
  by `α`. -/
  isInducedFibration : IsInducedFibration sX f α n Ω B φ D νX fT BXT φT DT
  /-- `f_T ∘ ν = h`. -/
  ν_comp_fT : ν ≫ fT = h
  /-- `ν_X ∘ ν = π ∘ ρ`. -/
  ν_comp_νX : ν ≫ νX = ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
    X.fromSpecStalk (genericPoint X)).fromNormalization

end MMP.Flips

end
