module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.DivisorPullback
public import MMP.AlgebraicGeometry.Morphisms.Smooth.TopDifferentialsFibreProduct
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.RelativeCanonicalLocalForm
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Adjunction
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.RelativeCanonicalLocalForm
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Adjunction

/-!
# Local coefficients of the canonical divisor of a fibre power

Let `T` be a smooth variety of dimension `m` over a field `k` of characteristic zero, let
`h : V → T` be weakly semistable with respect to an snc divisor `Σ_T`, put `d = dim V - m`, and
let `V^sm ⊆ V` be the open set on which `h` is smooth. Let `Ω_V ≠ 0` and `ω_T ≠ 0` be rational
top forms on `V` and `T`, `K_{V/T} = div_V(Ω_V) - h^* div_T(ω_T)`, and `θ̃ ∈ Ω^d_{k(V)/k}` with
`Ω_V = θ̃ ∧ h^* ω_T` and image `θ` in `Ω^d_{k(V)/k(T)}`. For `s ≥ 1` let
`V^{(s)} = V ×_T ⋯ ×_T V`, with projections `p_i` and structure morphism `h^{(s)}`, let
`V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)` and `K^{(s)} = ∑ᵢ (K_{V/T})^{[i]}`. If near a prime divisor `Γ` of
`V^{(s)}` meeting `V^{(s)}_∘` we write `ω_T = g β` and `θ = a_i σ_i` for generators `β` of
`Ω^m_T` and `σ_i` of `Ω^d_{V^sm/T}`, then
`coeff_Γ(K^{(s)} + (h^{(s)})^* div_T(ω_T)) = ord_Γ((∏ᵢ p_i^* a_i) · (h^{(s)})^* g)`.

Each `a_i` is a local equation of `K_{V/T}` near `p_i(Γ)`
(`IsWeaklySemistableWithReducedFibres.exists_mul_pullback_eq_and_coeff_eq_ord`), so the
coefficient of `Γ` in `(K_{V/T})^{[i]}` is `ord_Γ(p_i^* a_i)`; and `g` is a local equation of
`div_T(ω_T)` near `h^{(s)}(Γ)`, so the coefficient of `Γ` in `(h^{(s)})^* div_T(ω_T)` is
`ord_Γ((h^{(s)})^* g)`. Summing these coefficients and using that `ord_Γ` is additive on
products gives the formula for `coeff_Γ(K^{(s)} + (h^{(s)})^* div_T(ω_T))`.

## Main results

* `IsWeaklySemistableWithReducedFibres.coeff_fibrePowerPullback_sum_add_pullback_eq_ord`: the
  coefficient of `Γ` in `K^{(s)} + (h^{(s)})^* div_T(ω_T)` is
  `ord_Γ((∏ᵢ p_i^* a_i) · (h^{(s)})^* g)`.

## Implementation notes

* [Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero. With
  `s_T : T ⟶ Spec k` the structure morphism, `V` is a `k`-scheme through `h ≫ s_T`, and the fibre
  power `widePullback T (fun _ : Fin s => V) (fun _ => h)` through `h^{(s)} ≫ s_T`, with
  `h^{(s)} = WidePullback.base` and `p_i = WidePullback.π _ i`. The dimensions are `dim T = m`
  and `dim V = d + m`; `s ≥ 1` is `[NeZero s]`.
* Rational forms are elements of `⋀^r Ω_{K/k}` for the function field `K`
  (`Mori.RationalTopForms`); the pull-back `h^* ω_T` is `Mori.topFormsMap`, the wedge is the
  product in the exterior algebra, and `θ` is
  `exteriorPower.map d (KaehlerDifferential.map k k(T) k(V) k(V)) θ̃`.
* `K^{(s)}` is the `ℚ`-divisor `∑ᵢ Flips.fibrePowerPullback h i K_{V/T}`; the pull-back of the
  Cartier divisor `div_T(ω_T)` (Cartier as `T` is smooth) along `h^{(s)}` is
  `Mori.Divisor.pullback`, regarded as a `ℚ`-divisor.
* [Ambro2004] takes open sets `W_T`, `W_i ⊆ V^sm ∩ h⁻¹(W_T)` carrying generators `β`, `σ_i`, and
  concludes for every prime divisor `Γ` meeting `W = ⋂ᵢ pᵢ⁻¹(W_i)`. The coefficient formula at
  `Γ` only involves the stalks at the generic point `η_Γ ∈ W` and at its images, and generators
  on the open sets restrict to generators of these stalks, so the theorem is stated at the
  stalks: `η_Γ ∈ V^{(s)}_∘`, `β` generates `Ω^m_{𝒪_{T,h^{(s)}(η_Γ)}/k}` and `σ_i` generates
  `Ω^d_{𝒪_{V,p_i(η_Γ)}/𝒪_{T,h(p_i(η_Γ))}}`. As `β` and `σ_i` do not occur in the coefficient
  formula, the theorem only assumes that such generators exist.
* The geometric integrality of the generic fibre of `h` is used only to make `V^{(s)}` a normal
  variety with `p_i` and `h^{(s)}` dominant; these are assumed as instances.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

open MMP.Mori MMP.Flips

namespace LocCoeffAux

/-- A generic point of an integral scheme is the generic point. -/
private theorem isGen_eq_genericPoint {X : Scheme.{u}} [IrreducibleSpace X] {x : X}
    (hx : MMP.Flips.IsGen x) : x = genericPoint X :=
  (Specializes.antisymm (hx _ (genericPoint_specializes x)) (genericPoint_specializes x)).eq

private theorem functionFieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {f g : X ⟶ Y} (e : f = g) [IsDominant f] [IsDominant g] (a : Y.functionField) :
    functionFieldMap f a = functionFieldMap g a := by
  subst e; rfl

/-- The coefficient along a prime divisor `Γ` of the fibre power, meeting `V^{(s)}_∘`, of the
`i`-th pull-back of a divisor `K` on `V` whose coefficients near `p_i(η_Γ)` are those of `a`, is
the order of `p_i^* a` along `Γ`. -/
private theorem coeff_fibrePowerPullback_toQDivisor_eq_ord
    {T V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (h : V ⟶ T) [LocallyOfFinitePresentation h] {s : ℕ}
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
    (i : Fin s) [IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    (hSc : ∀ D : Divisor h.smoothLocus.toScheme, D.IsCartier)
    (K : Divisor V) (a : V.functionField) (ha : a ≠ 0)
    (Γ : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)))
    (hΓ : Γ.genericPoint ∈ MMP.Flips.fpOpen h s)
    (hK : ∀ E : Mori.PrimeDivisor V,
      E.genericPoint ⤳ WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint →
        K.coeff E = V.ord a E.genericPoint) :
    (fibrePowerPullback h i (Divisor.toQDivisor K)).coeff Γ =
      (((widePullback T (fun _ : Fin s => V) (fun _ => h)).ord
        (functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) a) Γ.genericPoint : ℤ) : ℚ) := by
  classical
  set π := WidePullback.π (fun _ : Fin s => h) i with hπ
  haveI : CompactSpace (MMP.Flips.fpOpen h s) := MMP.Flips.compactSpace_of_opens _
  haveI : CompactSpace (MMP.Flips.fpOpen h s).toScheme :=
    MMP.Flips.compactSpace_of_opens (MMP.Flips.fpOpen h s)
  haveI : CompactSpace h.smoothLocus := MMP.Flips.compactSpace_of_opens _
  haveI : CompactSpace h.smoothLocus.toScheme := MMP.Flips.compactSpace_of_opens h.smoothLocus
  haveI : Nonempty (MMP.Flips.fpOpen h s) := ⟨⟨Γ.genericPoint, hΓ⟩⟩
  set V₀ := MMP.Flips.fpOpen h s with hV₀
  set S := h.smoothLocus with hS
  set q := MMP.Flips.fpMap h i with hq
  obtain ⟨Q₀, rfl⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff
    V₀.ι Γ).2 (by rw [Scheme.Opens.range_ι]; exact hΓ)
  have hπι : q ≫ S.ι = V₀.ι ≫ π := MMP.Flips.fpMap_comp_ι h i
  have hη : (OpenWeilRestriction.primeDivisorMap V₀.ι Q₀).genericPoint = V₀.ι Q₀.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hgen : ∀ Z : irreducibleComponents V₀.toScheme,
      MMP.Flips.IsGen (q (componentGenericPoint _ Z)) := fun Z => by
    refine MMP.Flips.IsGen.of_ι S ?_
    have e : S.ι (q (componentGenericPoint _ Z)) = π (V₀.ι (componentGenericPoint _ Z)) :=
      congrArg (fun f => f (componentGenericPoint _ Z)) hπι
    rw [e]
    have h1 : MMP.Flips.IsGen (V₀.ι (componentGenericPoint _ Z)) :=
      MMP.Flips.IsGen.ι V₀ (MMP.Flips.isGen_componentGenericPoint Z)
    rw [isGen_eq_genericPoint h1, map_genericPoint_of_isDominant π]
    exact MMP.Flips.isGen_genericPoint
  have hx : π (V₀.ι Q₀.genericPoint) ∈ h.smoothLocus := by
    have hmem : V₀.ι Q₀.genericPoint ∈ V₀ := Q₀.genericPoint.2
    exact (iInf_le (fun j => WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus) i) hmem
  haveI : Nonempty S := ⟨⟨π (V₀.ι Q₀.genericPoint), hx⟩⟩
  have hF : QDivisor.IsQCartier ((Divisor.toQDivisor K).restrictOpen S) :=
    MMP.Flips.isQCartier_of_forall_isCartier hSc _
  have hsupp : ∀ Z : irreducibleComponents V₀.toScheme,
      q (componentGenericPoint _ Z) ∉ ((Divisor.toQDivisor K).restrictOpen S).supp :=
    fun Z => (hgen Z).notMem_supp _
  rw [DivisorWithCoeffs.coeff_apply, MMP.Flips.fibrePowerPullback_apply h i _ hF hsupp Q₀]
  haveI : IsDominant V₀.ι := Positivity.DivisorOver.isDominant_of_isOpenImmersion V₀.ι
  haveI : IsDominant S.ι := Positivity.DivisorOver.isDominant_of_isOpenImmersion S.ι
  haveI : IsDominant q := by
    haveI : IsDominant (q ≫ S.ι) := by rw [hπι]; infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion q S.ι
  have hDc := hSc (K.restrictOpen S)
  have hB : ∀ Z : irreducibleComponents V₀.toScheme,
      q (componentGenericPoint _ Z) ∉ (K.restrictOpen S).supp := fun Z => (hgen Z).notMem_supp _
  have hBQ : ∀ Z : irreducibleComponents V₀.toScheme,
      q (componentGenericPoint _ Z) ∉ (Divisor.toQDivisor (K.restrictOpen S)).supp :=
    fun Z => (hgen Z).notMem_supp _
  have hP := QDivisor.isPullback_toQDivisor hDc hBQ (Divisor.isPullback_pullback (f := q) hDc hB)
  have hP' := MMP.Flips.qIsPullback_of_eq (MMP.Flips.restrictOpen_toQDivisor S K).symm
    (hB₂ := hsupp) hP
  rw [hP'.pullback_eq hF, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toQDivisor]
  congr 1
  obtain ⟨U, hU, ψ, hψ⟩ := hDc (q Q₀.genericPoint)
  rw [Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' q
    (Divisor.isPullback_pullback (f := q) hDc hB) hψ Q₀ hU]
  have hη' : Mori.PrimeDivisor.genericPoint (OpenWeilRestriction.primeDivisorMap V₀.ι Q₀) =
      V₀.ι Q₀.genericPoint := hη
  rw [hη'] at hK
  have hSy : S.ι (q Q₀.genericPoint) = π (V₀.ι Q₀.genericPoint) :=
    congrArg (fun f => f Q₀.genericPoint) hπι
  have ha_S : functionFieldMap S.ι a ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap S.ι).injective).mpr ha
  have hψK0 : rationalFunctionsEquivFunctionField S ψ ≠ 0 :=
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField S)).ne_zero
  obtain ⟨u, hu⟩ := RelFormAux.exists_unit_algebraMap_eq (q Q₀.genericPoint)
    (rationalFunctionsEquivFunctionField S ψ / functionFieldMap S.ι a) (div_ne_zero hψK0 ha_S)
    (fun E hE => by
      have hspec : E.genericPoint ⤳ q Q₀.genericPoint := by
        rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact hE
      have h1 := hψ E ⟨_, hE, hU⟩
      rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
        DivisorWithCoeffs.coeff_restrictOpen] at h1
      have hgp : Mori.PrimeDivisor.genericPoint (OpenWeilRestriction.primeDivisorMap S.ι E) =
          S.ι E.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap S.ι E
      have h2 := hK (OpenWeilRestriction.primeDivisorMap S.ι E) (by
        rw [hgp, ← hSy]
        exact hspec.map S.ι.continuous)
      have h3 := Positivity.ord_functionFieldMap_of_isIso S.ι E
        (OpenWeilRestriction.primeDivisorMap S.ι E)
        (OpenWeilRestriction.genericPoint_primeDivisorMap S.ι E).symm a
      have hmul := Scheme.ord_mul (x := E.genericPoint) (div_ne_zero hψK0 ha_S) ha_S
      rw [div_mul_cancel₀ _ ha_S] at hmul
      omega)
  have hψK : rationalFunctionsEquivFunctionField S ψ = functionFieldMap S.ι a *
      algebraMap (S.toScheme.presheaf.stalk (q Q₀.genericPoint)) S.toScheme.functionField u := by
    rw [hu]; field_simp
  have hu0 : functionFieldMap q (algebraMap (S.toScheme.presheaf.stalk (q Q₀.genericPoint))
      S.toScheme.functionField u) ≠ 0 := by
    refine (map_ne_zero_iff _ (functionFieldMap q).injective).mpr ?_
    exact (u.isUnit.map _).ne_zero
  have ha0 : functionFieldMap q (functionFieldMap S.ι a) ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap q).injective).mpr ha_S
  have e1 : functionFieldMap q (functionFieldMap S.ι a) =
      functionFieldMap V₀.ι (functionFieldMap π a) := by
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply q S.ι a,
      functionFieldMap_congr hπι,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply V₀.ι π a]
  have e2 : Scheme.ord (functionFieldMap q (algebraMap
      (S.toScheme.presheaf.stalk (q Q₀.genericPoint))
      S.toScheme.functionField u)) Q₀.genericPoint = 0 := by
    rw [functionFieldMap_algebraMap_stalk]
    exact Mori.PrimeDivisor.ord_algebraMap_of_isUnit Q₀ (u.isUnit.map _)
  have e3 := Positivity.ord_functionFieldMap_of_isIso V₀.ι Q₀
    (OpenWeilRestriction.primeDivisorMap V₀.ι Q₀) hη.symm (functionFieldMap π a)
  rw [hψK, map_mul, Scheme.ord_mul ha0 hu0, e2, add_zero, e1, e3]

/-- The coefficient along `Q` of the pull-back of `div(ω_T)` is the order of the pull-back of `g`,
for `ω_T = g β` with `β` a generator of the top forms of the local ring at a specialization
`t` of `h(η_Q)`. -/
private theorem coeff_pullback_eq_ord_of_specializes {k : Type u} [Field k] {T V : Scheme.{u}}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (h : V ⟶ T) [IsDominant h] {m : ℕ} (ωT : RationalTopForms sT m) (hωT0 : ωT ≠ 0)
    (hωT : (divisorOfForm (ωT.toPluriForms sT)).IsCartier) (Q : MMP.Mori.PrimeDivisor V) (t : T)
    (hQt : h Q.genericPoint ⤳ t) :
    letI := stalkAlgebra sT t
    letI := functionFieldAlgebra sT
    haveI := isScalarTower_stalk_functionField sT t
    ∀ (β : ⋀[T.presheaf.stalk t]^m Ω[T.presheaf.stalk t⁄k]),
      Submodule.span (T.presheaf.stalk t) {β} = ⊤ → ∀ g : T.functionField,
      ωT = g • topFormsMap k (T.presheaf.stalk t) T.functionField m β →
      ((divisorOfForm (ωT.toPluriForms sT)).pullback hωT
        (map_componentGenericPoint_notMem_supp_of_isDominant h _)).coeff Q =
        V.ord (functionFieldMap h g) Q.genericPoint := by
  letI := stalkAlgebra sT t
  letI := functionFieldAlgebra sT
  haveI := isScalarTower_stalk_functionField sT t
  intro β hβ g hg
  have hpb := Divisor.isPullback_pullback hωT
    (map_componentGenericPoint_notMem_supp_of_isDominant h (divisorOfForm (ωT.toPluriForms sT)))
  obtain ⟨U, hU, ψ, hψ⟩ := hωT t
  rw [Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' h hpb hψ Q
    (hQt.mem_open U.isOpen hU)]
  have hψK0 : rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) ≠ 0 :=
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField T)).ne_zero
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hωT0
    rw [hg, zero_smul]
    try rfl
  have hw0 : rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) / g ≠ 0 :=
    div_ne_zero hψK0 hg0
  obtain ⟨a, ha⟩ := RelFormAux.exists_unit_algebraMap_eq t
    (rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) / g) hw0 (fun E hE => by
      have hspec : E.genericPoint ⤳ t := by
        rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact hE
      have h1 := hψ E ⟨_, hE, hU⟩
      rw [coeff_divisorOfForm,
        RelFormAux.ordForm_eq_ord_of_stalk_generator E hspec ωT hωT0 β hβ g hg,
        Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
        at h1
      have h2 := Scheme.ord_mul (x := E.genericPoint) hw0 hg0
      rw [div_mul_cancel₀ _ hg0] at h2
      omega)
  have hψ_eq : rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) =
      g * algebraMap (T.presheaf.stalk t) T.functionField (a : _) := by
    rw [ha]
    field_simp
  have hfa' : functionFieldMap h (algebraMap (T.presheaf.stalk t) T.functionField (a : _)) =
      algebraMap (V.presheaf.stalk Q.genericPoint) V.functionField
        ((h.stalkMap Q.genericPoint).hom ((T.presheaf.stalkSpecializes hQt).hom (a : _))) := by
    rw [← MMP.Mori.algebraMap_stalkSpecializes hQt (a : _), functionFieldMap_algebraMap_stalk]
  have hunit : IsUnit ((h.stalkMap Q.genericPoint).hom
      ((T.presheaf.stalkSpecializes hQt).hom (a : _))) := (a.isUnit.map _).map _
  have hfa : functionFieldMap h (algebraMap (T.presheaf.stalk t) T.functionField (a : _)) ≠ 0 := by
    rw [hfa']
    exact (hunit.map _).ne_zero
  have hfg : functionFieldMap h g ≠ 0 := (map_ne_zero_iff _ (functionFieldMap h).injective).mpr hg0
  have hord : V.ord (functionFieldMap h (algebraMap (T.presheaf.stalk t) T.functionField
      (a : _))) Q.genericPoint = 0 := by
    rw [hfa']
    exact Mori.PrimeDivisor.ord_algebraMap_of_isUnit Q hunit
  rw [hψ_eq, map_mul, Scheme.ord_mul hfg hfa, hord, add_zero]

set_option maxHeartbeats 4000000 in
/-- **The relative canonical divisor near a smooth point.** Under the hypotheses of
`exists_mul_pullback_eq_and_coeff_eq_ord`, if `ω_T = g β` for a generator `β` of the top forms of
the local ring of `T` at `h(x)` and `θ = a σ` for a generator `σ` of the relative top forms of the
local ring of `V` at a smooth point `x`, then `a ≠ 0` and `coeff_E(K_{V/T}) = ord_E(a)` for every
prime divisor `E` whose generic point specializes to `x`. -/
private theorem coeff_relativeCanonical_eq_ord_of_specializes {k : Type u} [Field k] [CharZero k]
    {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h] [LocallyOfFiniteType (h ≫ sT)]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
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
    (x : V) (hx : x ∈ h.smoothLocus) (t : T) (ht : h x = t) :
    letI := functionFieldAlgebra sT
    letI := functionFieldAlgebra (h ≫ sT)
    letI := functionFieldMapAlgebra h
    haveI := isScalarTower_functionFieldMap sT h
    letI := stalkAlgebra sT t
    haveI := isScalarTower_stalk_functionField sT t
    ∀ (β : ⋀[T.presheaf.stalk t]^m Ω[T.presheaf.stalk t⁄k]),
      Submodule.span (T.presheaf.stalk t) {β} = ⊤ → ∀ g : T.functionField,
      ωT = g • topFormsMap k (T.presheaf.stalk t) T.functionField m β →
      letI := stalkAlgebra sT (h x)
      haveI := isScalarTower_stalk_functionField sT (h x)
      letI : Algebra (T.presheaf.stalk (h x)) (V.presheaf.stalk x) :=
        (h.stalkMap x).hom.toAlgebra
      letI : Algebra (T.presheaf.stalk (h x)) V.functionField :=
        ((algebraMap (V.presheaf.stalk x) V.functionField).comp
          (algebraMap (T.presheaf.stalk (h x)) (V.presheaf.stalk x))).toAlgebra
      haveI : IsScalarTower (T.presheaf.stalk (h x)) (V.presheaf.stalk x) V.functionField :=
        IsScalarTower.of_algebraMap_eq' rfl
      haveI : IsScalarTower (T.presheaf.stalk (h x)) T.functionField V.functionField :=
        IsScalarTower.of_algebraMap_eq fun c => (functionFieldMap_algebraMap_stalk h x c).symm
      ∀ σ : ⋀[V.presheaf.stalk x]^d Ω[V.presheaf.stalk x⁄T.presheaf.stalk (h x)],
        Submodule.span (V.presheaf.stalk x) {σ} = ⊤ → ∀ a : V.functionField,
        exteriorPower.map d
            (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ =
          a • exteriorPower.map d
            (KaehlerDifferential.map (T.presheaf.stalk (h x))
              T.functionField V.functionField V.functionField)
            (topFormsMap (T.presheaf.stalk (h x)) (V.presheaf.stalk x) V.functionField d σ) →
        a ≠ 0 ∧ ∀ E : MMP.Mori.PrimeDivisor V, E.genericPoint ⤳ x →
          (divisorOfForm (ΩV.toPluriForms (h ≫ sT)) -
              (divisorOfForm (ωT.toPluriForms sT)).pullback hωT
                (map_componentGenericPoint_notMem_supp_of_isDominant h _)).coeff E =
            V.ord a E.genericPoint := by
  subst ht
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldMapAlgebra h
  haveI := isScalarTower_functionFieldMap sT h
  have hK : (Algebra.trdeg k T.functionField).toNat = m :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sT) hTdim
  have hL : (Algebra.trdeg k V.functionField).toNat = d + m :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := h ≫ sT) hVdim
  haveI := essFiniteType_functionField (sX := sT)
  haveI := essFiniteType_functionField (sX := h ≫ sT)
  obtain ⟨-, hU⟩ :=
    RelFormAux.generic_key (k := k) (K := T.functionField) (L := V.functionField) hK hL
  letI := stalkAlgebra sT (h x)
  haveI := isScalarTower_stalk_functionField sT (h x)
  intro β hβ g hωg
  letI : Algebra (T.presheaf.stalk (h x)) (V.presheaf.stalk x) :=
    (h.stalkMap x).hom.toAlgebra
  letI : Algebra (T.presheaf.stalk (h x)) V.functionField :=
    ((algebraMap (V.presheaf.stalk x) V.functionField).comp
      (algebraMap (T.presheaf.stalk (h x)) (V.presheaf.stalk x))).toAlgebra
  haveI : IsScalarTower (T.presheaf.stalk (h x)) (V.presheaf.stalk x) V.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower (T.presheaf.stalk (h x)) T.functionField V.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => (functionFieldMap_algebraMap_stalk h x c).symm
  intro σ hσ a hθa
  letI : Algebra k (V.presheaf.stalk x) := stalkAlgebra (h ≫ sT) x
  haveI : IsScalarTower k (V.presheaf.stalk x) V.functionField :=
    isScalarTower_stalk_functionField (h ≫ sT) x
  haveI : IsScalarTower k (T.presheaf.stalk (h x)) V.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k T.functionField V.functionField c,
        IsScalarTower.algebraMap_apply k (T.presheaf.stalk (h x)) T.functionField c,
        IsScalarTower.algebraMap_apply (T.presheaf.stalk (h x)) T.functionField
          V.functionField]
  haveI : IsScalarTower k (T.presheaf.stalk (h x)) (V.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun c =>
      IsFractionRing.injective (V.presheaf.stalk x) V.functionField (by
        rw [← IsScalarTower.algebraMap_apply k (V.presheaf.stalk x) V.functionField c,
          ← IsScalarTower.algebraMap_apply (T.presheaf.stalk (h x)) (V.presheaf.stalk x)
            V.functionField,
          ← IsScalarTower.algebraMap_apply k (T.presheaf.stalk (h x)) V.functionField c])
  obtain ⟨hAfree, hAfin, hAfr⟩ := RelFormAux.stalk_kaehler_T hTdim
    hh.isSNCPair.isSmoothScheme hh.isSNCPair.isVariety (h x)
  haveI := hAfree
  haveI := hAfin
  haveI : Algebra.FormallySmooth (T.presheaf.stalk (h x)) (V.presheaf.stalk x) :=
    Scheme.Hom.mem_smoothLocus.mp hx
  haveI : Algebra.EssFiniteType (T.presheaf.stalk (h x)) (V.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap h x
  haveI : Module.Finite (V.presheaf.stalk x) Ω[V.presheaf.stalk x⁄T.presheaf.stalk (h x)] :=
    KaehlerDifferential.finite _ _
  obtain ⟨hBfree, hBfr⟩ := RelFormAux.finrank_local_relative
    (A := T.presheaf.stalk (h x)) (B := V.presheaf.stalk x) (K := T.functionField)
    (L := V.functionField) (RelFormAux.finrank_relative hK hL)
  obtain ⟨τ, hτ, hΩτ⟩ := RelFormAux.local_forms (k := k)
    (A := T.presheaf.stalk (h x)) (B := V.presheaf.stalk x) (K := T.functionField)
    (L := V.functionField) (RelFormAux.rankAtStalk_eq_of_finrank hAfr)
    (RelFormAux.rankAtStalk_eq_of_finrank hBfr) hU θ ωT ΩV hθ β hβ σ hσ a g hθa hωg
  have hΩeq : ΩV = (a * algebraMap T.functionField V.functionField g) •
      topFormsMap k (V.presheaf.stalk x) V.functionField (d + m) τ :=
    Subtype.ext (by rw [Submodule.coe_smul]; exact hΩτ)
  have hmul0 : a * algebraMap T.functionField V.functionField g ≠ 0 := by
    intro h0
    apply hΩV
    rw [hΩeq, h0, zero_smul]
    try rfl
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hmul0
  have hg0 : algebraMap T.functionField V.functionField g ≠ 0 := right_ne_zero_of_mul hmul0
  have hfm : algebraMap T.functionField V.functionField g = functionFieldMap h g := rfl
  refine ⟨ha0, fun E hE => ?_⟩
  have hord := RelFormAux.ordForm_eq_ord_of_stalk_generator E hE ΩV hΩV τ hτ _ hΩeq
  have hpbc := coeff_pullback_eq_ord_of_specializes h ωT hωT0 hωT E (h x)
    (hE.map h.continuous) β hβ g hωg
  rw [DivisorWithCoeffs.coeff_sub, coeff_divisorOfForm, hord, hpbc, ← hfm,
    Scheme.ord_mul ha0 hg0]
  ring

/-- `ord_x` is additive on finite products of nonzero rational functions. -/
private theorem ord_prod_eq_sum {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {x : X}
    {ι : Type*} (s : Finset ι) (f : ι → X.functionField) (hf : ∀ i ∈ s, f i ≠ 0) :
    X.ord (∏ i ∈ s, f i) x = ∑ i ∈ s, X.ord (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Scheme.ord_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end LocCoeffAux

/-- **Local coefficients of the canonical divisor of a fibre power.** Let `h : V ⟶ T` be weakly
semistable with respect to `Σ_T`, over a field `k` of characteristic zero, with `dim T = m` and
`dim V = d + m`; let `Ω_V ≠ 0` and `ω_T ≠ 0` be rational top forms on `V` and `T`,
`K_{V/T} = div_V(Ω_V) - h^* div_T(ω_T)`, and `θ̃` a rational `d`-form on `V` with
`Ω_V = θ̃ ∧ h^* ω_T` and image `θ` in `Ω^d_{k(V)/k(T)}`. For `s ≥ 1` and every prime divisor `Γ` of
the fibre power `V^{(s)}` whose generic point `η_Γ` lies in `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)`: if
`ω_T = g β` for a generator `β` of `Ω^m_{𝒪_{T,h^{(s)}(η_Γ)}/k}` and `θ = a_i σ_i` for generators
`σ_i` of `Ω^d_{𝒪_{V,p_i(η_Γ)}/𝒪_{T,h(p_i(η_Γ))}}`, then
`coeff_Γ(∑ᵢ (K_{V/T})^{[i]} + (h^{(s)})^* div_T(ω_T)) = ord_Γ((∏ᵢ p_i^* a_i) · (h^{(s)})^* g)`. -/
@[mmp "lem_msp_power_canonical_local_coefficients"]
public theorem IsWeaklySemistableWithReducedFibres.coeff_fibrePowerPullback_sum_add_pullback_eq_ord
    {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h] [LocallyOfFiniteType (h ≫ sT)]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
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
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (Γ : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)))
    (hΓ : Γ.genericPoint ∈ ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus) :
    letI := functionFieldAlgebra sT
    letI := functionFieldAlgebra (h ≫ sT)
    letI := functionFieldMapAlgebra h
    haveI := isScalarTower_functionFieldMap sT h
    letI := stalkAlgebra sT (WidePullback.base (fun _ : Fin s => h) Γ.genericPoint)
    haveI := isScalarTower_stalk_functionField sT
      (WidePullback.base (fun _ : Fin s => h) Γ.genericPoint)
    /- `ω_T = g β` for a generator `β` of `Ω^m_{𝒪_{T,h^{(s)}(η_Γ)}/k}`. -/
    let Rβ : T.functionField → Prop := fun g =>
      ∃ β : ⋀[T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) Γ.genericPoint)]^m
          Ω[T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) Γ.genericPoint)⁄k],
        Submodule.span (T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) Γ.genericPoint))
            {β} = ⊤ ∧
          ωT = g • topFormsMap k
            (T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) Γ.genericPoint))
            T.functionField m β
    /- `θ = a σ_i` for a generator `σ_i` of `Ω^d_{𝒪_{V,p_i(η_Γ)}/𝒪_{T,h(p_i(η_Γ))}}`. -/
    let Rσ : Fin s → V.functionField → Prop := fun i a =>
      letI := stalkAlgebra sT (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint))
      haveI := isScalarTower_stalk_functionField sT
        (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint))
      letI : Algebra (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)))
          (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)) :=
        (h.stalkMap (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)).hom.toAlgebra
      letI : Algebra (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)))
          V.functionField :=
        ((algebraMap (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint))
          V.functionField).comp (algebraMap
            (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)))
            (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)))).toAlgebra
      haveI : IsScalarTower
          (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)))
          (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint))
          V.functionField :=
        IsScalarTower.of_algebraMap_eq' rfl
      haveI : IsScalarTower
          (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)))
          T.functionField V.functionField := IsScalarTower.of_algebraMap_eq fun c =>
        (functionFieldMap_algebraMap_stalk h
          (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint) c).symm
      ∃ σ : ⋀[V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)]^d
          Ω[V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)⁄
            T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint))],
        Submodule.span (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint))
            {σ} = ⊤ ∧
          exteriorPower.map d
              (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ =
            a • exteriorPower.map d
              (KaehlerDifferential.map
                (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)))
                T.functionField V.functionField V.functionField)
              (topFormsMap
                (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint)))
                (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint))
                V.functionField d σ)
    ∀ (g : T.functionField) (a : Fin s → V.functionField), Rβ g → (∀ i, Rσ i (a i)) →
      (∑ i : Fin s, fibrePowerPullback h i
          (Divisor.toQDivisor (divisorOfForm (ΩV.toPluriForms (h ≫ sT)) -
            (divisorOfForm (ωT.toPluriForms sT)).pullback hωT
              (map_componentGenericPoint_notMem_supp_of_isDominant h _))) +
        Divisor.toQDivisor ((divisorOfForm (ωT.toPluriForms sT)).pullback hωT
          (map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.base (fun _ : Fin s => h)) _))).coeff Γ =
        ((widePullback T (fun _ : Fin s => V) (fun _ => h)).ord
          ((∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) (a i)) *
            functionFieldMap (WidePullback.base (fun _ : Fin s => h)) g) Γ.genericPoint : ℚ) := by
  classical
  intro Rβ Rσ g a hg hσ
  obtain ⟨β, hβ, hωg⟩ := hg
  have hSc := MMP.Flips.isCartier_smoothLocus hh.isSNCPair.isSmoothScheme h
  have hmem : ∀ i, WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint ∈ h.smoothLocus :=
    fun i => (iInf_le (fun j => WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus) i) hΓ
  have hht : ∀ i, h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint) =
      WidePullback.base (fun _ : Fin s => h) Γ.genericPoint := fun i => by
    rw [← Scheme.Hom.comp_apply, WidePullback.π_arrow]
  have hi : ∀ i, a i ≠ 0 ∧ ∀ E : Mori.PrimeDivisor V,
      E.genericPoint ⤳ WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint →
        (divisorOfForm (ΩV.toPluriForms (h ≫ sT)) -
          (divisorOfForm (ωT.toPluriForms sT)).pullback hωT
            (map_componentGenericPoint_notMem_supp_of_isDominant h _)).coeff E =
          V.ord (a i) E.genericPoint := fun i => by
    obtain ⟨σ, hσ', hθa⟩ := hσ i
    exact LocCoeffAux.coeff_relativeCanonical_eq_ord_of_specializes hTdim hVdim hh hΩV hωT0 hωT hθ
      _ (hmem i) _ (hht i) β hβ g hωg σ hσ' (a i) hθa
  have hfp := fun i => LocCoeffAux.coeff_fibrePowerPullback_toQDivisor_eq_ord h i hSc _ (a i)
    (hi i).1 Γ hΓ (hi i).2
  have hpb := LocCoeffAux.coeff_pullback_eq_ord_of_specializes
    (WidePullback.base (fun _ : Fin s => h)) ωT hωT0 hωT Γ _ specializes_rfl β hβ g hωg
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hωT0
    rw [hωg, zero_smul]
    try rfl
  have hne : ∀ i, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) (a i) ≠ 0 :=
    fun i => (map_ne_zero_iff _
      (functionFieldMap (WidePullback.π (fun _ : Fin s => h) i)).injective).mpr (hi i).1
  have hprod : (∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hne i
  have hbase : functionFieldMap (WidePullback.base (fun _ : Fin s => h)) g ≠ 0 :=
    (map_ne_zero_iff _
      (functionFieldMap (WidePullback.base (fun _ : Fin s => h))).injective).mpr hg0
  have hsum : (∑ i : Fin s, fibrePowerPullback h i
      (Divisor.toQDivisor (divisorOfForm (ΩV.toPluriForms (h ≫ sT)) -
        (divisorOfForm (ωT.toPluriForms sT)).pullback hωT
          (map_componentGenericPoint_notMem_supp_of_isDominant h _)))).coeff Γ =
      ∑ i : Fin s, (((widePullback T (fun _ : Fin s => V) (fun _ => h)).ord
        (functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) (a i)) Γ.genericPoint : ℤ) :
          ℚ) := by
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      have := hfp i
      simpa only [DivisorWithCoeffs.coeff_apply] using this
  rw [DivisorWithCoeffs.coeff_add, hsum, Divisor.coeff_toQDivisor, hpb,
    Scheme.ord_mul hprod hbase, LocCoeffAux.ord_prod_eq_sum _ _ fun i _ => hne i]
  push_cast
  rfl

end MMP

end
