module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.DivisorPullback
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.RelativeCanonicalLocalForm
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerLocalTopForm
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerCanonicalCoefficients
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerSmoothInCodimOne
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.RelativeCanonicalLocalForm
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.SurfaceContractionNullFace
public import MMP.AlgebraicGeometry.Vanishing.CoveringTrick
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# The canonical divisor of a fibre power is the divisor of a form

Let `T` be a smooth variety of dimension `m` over an algebraically closed field `k` of
characteristic zero, let `h : V → T` be weakly semistable with respect to an snc divisor `Σ_T`,
with geometrically integral generic fibre, and put `d = dim V - m`. Let `Ω_V ≠ 0` be a rational top
form on `V`, `ω_T ≠ 0` a rational top form on `T`, `K_{V/T} = div_V(Ω_V) - h^* div_T(ω_T)`, and
`θ̃ ∈ Ω^d_{k(V)/k}` with `Ω_V = θ̃ ∧ h^* ω_T`. For `s ≥ 1` let `V^{(s)} = V ×_T ⋯ ×_T V` be the
`s`-fold fibre power, with projections `p_i` and structure morphism `h^{(s)}`, and let
`K^{(s)} = ∑ᵢ (K_{V/T})^{[i]}`. Then

`Θ = p_1^* θ̃ ∧ ⋯ ∧ p_s^* θ̃ ∧ (h^{(s)})^* ω_T`

is a non-zero rational top form on `V^{(s)}`, and
`div_{V^{(s)}}(Θ) = K^{(s)} + (h^{(s)})^* div_T(ω_T)`.

The generic point of every prime divisor `Γ` of `V^{(s)}` has codimension one, so lies in
`V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)`. Near it `Θ = (∏ᵢ p_i^* a_i) (h^{(s)})^* g · τ` for a local generator
`τ` of `Ω^{s d + m}_{V^{(s)}}`, where `θ = a_i σ_i` and `ω_T = g β` for local generators `σ_i` of
`Ω^d_{V^sm/T}` and `β` of `Ω^m_T`; so `ord_Γ(Θ) = ord_Γ((∏ᵢ p_i^* a_i) (h^{(s)})^* g)`, which is
the coefficient of `Γ` in `K^{(s)} + (h^{(s)})^* div_T(ω_T)`.

## Main results

* `IsWeaklySemistableWithReducedFibres.divisorOfForm_widePullback_wedge_eq`: `Θ` is a non-zero
  rational top form on `V^{(s)}` with `div_{V^{(s)}}(Θ) = K^{(s)} + (h^{(s)})^* div_T(ω_T)`.

## Implementation notes

* [Ambro2004] works over `ℂ`; here `k` is any algebraically closed field of characteristic zero.
  `V` is a `k`-scheme through `h ≫ s_T`, and the fibre power
  `widePullback T (fun _ : Fin s => V) (fun _ => h)` through `h^{(s)} ≫ s_T`, with
  `h^{(s)} = WidePullback.base` and `p_i = WidePullback.π _ i`. The dimensions are `dim T = m` and
  `dim V = d + m`; `s ≥ 1` is `[NeZero s]`.
* Rational forms are elements of `⋀^r Ω_{K/k}` for the function field `K`
  (`Mori.RationalTopForms`); the pull-backs are `Mori.topFormsMap` along the extensions of function
  fields of the dominant morphisms `h`, `p_i` and `h^{(s)}`, and the wedge is the product in the
  exterior algebra. The conclusion exhibits `Θ` as an element of `⋀^{s d + m}`, which is the
  statement that it is a rational top form.
* `K_{V/T}` is written out as `div_V(Ω_V) - h^* div_T(ω_T)`, an integral divisor, and
  `(K_{V/T})^{[i]}` is `Flips.fibrePowerPullback h i` of its `ℚ`-divisor; the equality of divisors
  is stated between `ℚ`-divisors. The pull-backs of `div_T(ω_T)` are `Mori.Divisor.pullback`, which
  needs `div_T(ω_T)` Cartier; this holds as `T` is smooth, and is the hypothesis `hωT`.
* The fibre power is a normal variety whose projections and structure morphism are dominant; the
  instances `IsIntegral`, `IsLocallyNoetherian`, `IsNormal`, `CompactSpace` on it, finite type of
  `h^{(s)} ≫ s_T`, and the dominance of `p_i` and `h^{(s)}`, which the divisors and pull-backs
  need, are assumed. Likewise the instances on `V` and `T` (they follow from `V` being a normal
  variety and `T` a smooth variety).

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

open MMP.Mori MMP.Flips

/-- **The canonical divisor of a fibre power is the divisor of a form.** Let `h : V ⟶ T` be
weakly semistable with respect to `Σ_T`, over an algebraically closed field `k` of characteristic
zero, with geometrically integral generic fibre, `dim T = m` and `dim V = d + m`; let `Ω_V ≠ 0` and
`ω_T ≠ 0` be rational top forms on `V` and `T`, `K_{V/T} = div_V(Ω_V) - h^* div_T(ω_T)`, and
`θ̃ ∈ Ω^d_{k(V)/k}` with `Ω_V = θ̃ ∧ h^* ω_T`. For `s ≥ 1`, the form
`Θ = p_1^* θ̃ ∧ ⋯ ∧ p_s^* θ̃ ∧ (h^{(s)})^* ω_T` is a non-zero rational `(s d + m)`-form on the
fibre power `V^{(s)}` with `div_{V^{(s)}}(Θ) = ∑ᵢ (K_{V/T})^{[i]} + (h^{(s)})^* div_T(ω_T)`. -/
@[mmp "lem_msp_power_canonical_form_divisor"]
public theorem IsWeaklySemistableWithReducedFibres.divisorOfForm_widePullback_wedge_eq
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h] [LocallyOfFiniteType (h ≫ sT)]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T)))
    {ΩV : RationalTopForms (h ≫ sT) (d + m)} (hΩV : ΩV ≠ 0)
    {ωT : RationalTopForms sT m} (hωT0 : ωT ≠ 0)
    (hωT : (divisorOfForm (ωT.toPluriForms sT)).IsCartier)
    {θ : RationalTopForms (h ≫ sT) d}
    (hθ : letI := functionFieldAlgebra sT
      letI := functionFieldAlgebra (h ≫ sT)
      letI := functionFieldMapAlgebra h
      haveI := isScalarTower_functionFieldMap sT h
      ((show ⋀[V.functionField]^d Ω[V.functionField⁄k] from θ) :
          ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) *
          (topFormsMap k T.functionField V.functionField m ωT :
            ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) =
        ((show ⋀[V.functionField]^(d + m) Ω[V.functionField⁄k] from ΩV) :
          ExteriorAlgebra V.functionField Ω[V.functionField⁄k]))
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
    [LocallyOfFiniteType (WidePullback.base (fun _ : Fin s => h) ≫ sT)]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] :
    letI := functionFieldAlgebra sT
    letI := functionFieldAlgebra (h ≫ sT)
    letI := functionFieldAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT)
    letI := functionFieldMapAlgebra (WidePullback.base (fun _ : Fin s => h))
    haveI := isScalarTower_functionFieldMap sT (WidePullback.base (fun _ : Fin s => h))
    ∃ Θ : RationalTopForms (WidePullback.base (fun _ : Fin s => h) ≫ sT) (s * d + m),
      ((show ⋀[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField]^(s * d + m)
            Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k] from Θ) :
          ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
            Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k]) =
        (List.ofFn fun i =>
            letI := functionFieldMapAlgebra (WidePullback.π (fun _ : Fin s => h) i)
            haveI : IsScalarTower k V.functionField
                (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField := by
              have e : WidePullback.π (fun _ : Fin s => h) i ≫ h ≫ sT =
                  WidePullback.base (fun _ : Fin s => h) ≫ sT := by
                rw [← Category.assoc, WidePullback.π_arrow]
              have := isScalarTower_functionFieldMap (h ≫ sT)
                (WidePullback.π (fun _ : Fin s => h) i)
              rw [e] at this
              exact this
            (topFormsMap k V.functionField
                (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField d θ :
              ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
                Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k])).prod *
          (topFormsMap k T.functionField
              (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField m ωT :
            ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
              Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k]) ∧
        Θ ≠ 0 ∧
        Divisor.toQDivisor
            (divisorOfForm (Θ.toPluriForms (WidePullback.base (fun _ : Fin s => h) ≫ sT))) =
          ∑ i : Fin s, fibrePowerPullback h i
              (Divisor.toQDivisor
                (divisorOfForm (ΩV.toPluriForms (h ≫ sT)) -
                  (divisorOfForm (ωT.toPluriForms sT)).pullback hωT
                    (map_componentGenericPoint_notMem_supp_of_isDominant h _))) +
            Divisor.toQDivisor ((divisorOfForm (ωT.toPluriForms sT)).pullback hωT
              (map_componentGenericPoint_notMem_supp_of_isDominant
                (WidePullback.base (fun _ : Fin s => h)) _)) := by
  classical
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  letI := functionFieldMapAlgebra h
  letI := functionFieldMapAlgebra (WidePullback.base (fun _ : Fin s => h))
  haveI := isScalarTower_functionFieldMap sT h
  haveI := isScalarTower_functionFieldMap sT (WidePullback.base (fun _ : Fin s => h))
  have hrel := IsWeaklySemistableWithReducedFibres.exists_mul_pullback_eq_and_coeff_eq_ord
    hTdim hVdim hh hΩV hωT0 hωT
  have hθne := (hrel.2 (θ : ⋀[V.functionField]^d Ω[V.functionField⁄k]) hθ).1
  have hloc := IsWeaklySemistableWithReducedFibres.widePullback_wedge_ne_zero_and_eq_smul_generator
    hTdim hVdim hh hωT0 hθne s
  obtain ⟨hmem, hne, hstalk⟩ := hloc
  have hne' : (⟨_, hmem⟩ : RationalTopForms (WidePullback.base (fun _ : Fin s => h) ≫ sT)
      (s * d + m)) ≠ 0 := fun h0 => hne (congrArg Subtype.val h0)
  refine ⟨⟨_, hmem⟩, rfl, hne', ?_⟩
  refine Finsupp.ext fun Γ => ?_
  have hΓ := IsWeaklySemistableWithReducedFibres.mem_iInf_preimage_smoothLocus_of_coheight_le_one
    hh hη s (le_of_eq Γ.coheight_genericPoint)
  obtain ⟨⟨g, a, hg, ha⟩, hrest⟩ := hstalk Γ.genericPoint hΓ
  obtain ⟨τ, hτ, hΘ⟩ := hrest g a hg ha
  have hcoef :=
    IsWeaklySemistableWithReducedFibres.coeff_fibrePowerPullback_sum_add_pullback_eq_ord
      hTdim hVdim hh hΩV hωT0 hωT hθ s Γ hΓ g a hg ha
  have hord := RelFormAux.ordForm_eq_ord_of_stalk_generator Γ specializes_rfl
    (⟨_, hmem⟩ : RationalTopForms (WidePullback.base (fun _ : Fin s => h) ≫ sT) (s * d + m))
    hne' τ hτ _ (Subtype.ext hΘ)
  change (Divisor.toQDivisor _).coeff Γ = (_ : DivisorWithCoeffs ℚ _).coeff Γ
  rw [hcoef, Divisor.coeff_toQDivisor, coeff_divisorOfForm, hord]

end MMP

end
