module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Divisor.Canonical.Basic
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibreCriterion
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FormDivisorCartier
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Klt
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafProperPushforward
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
public import MMP.AlgebraicGeometry.Singularities.KltDiscrepancyBasics
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback

/-!
# Canonical sheaves under resolutions of toroidal total spaces

Let `(T, Σ_T)` be an snc pair over `ℂ`, `V` a normal variety and `h : V → T` a morphism which
is toroidal with respect to `(h⁻¹(Supp Σ_T)_red, Σ_T)`, such that for every closed point `t ∈ T`
every irreducible component of the fibre `h⁻¹(t)` has dimension `dim V - dim T` and the
scheme-theoretic fibre `h⁻¹(t) = V ×_T Spec κ(t)` is reduced. Let `μ : V' → V` be a proper
birational morphism from a normal variety `V'`. Then for every canonical divisor `K_V` of `V`
there is a canonical divisor `K_{V'}` of `V'` with `μ_* 𝒪_{V'}(K_{V'}) = 𝒪_V(K_V)` as
subsheaves of the constant sheaf `ℂ(V) = ℂ(V')`.

By `isWeaklySemistable_of_isToroidal` the morphism `h` is weakly semistable, so by
`IsWeaklySemistable.isCartier_divisorOfForm` the divisor `K_V = div(ω)` of a rational top-degree
form `ω` on `V` is Cartier, and by `IsWeaklySemistable.isKltPair_smul_preimageDivisor` the pair
`(V, 0)` is klt; one takes `K_{V'} = div(μ^* ω)`. The discrepancies of `(V, 0)` along
`μ`-exceptional divisors are then integers `> -1`, hence `≥ 0`, and
`Mori.Divisor.mem_divisorialSubmodule_iff_of_roundDown_le` gives the equality of sheaves.

## Main results

* `IsToroidal.exists_isCanonicalDivisor_divisorialSubmodule_iff`: for every canonical divisor
  `K_V` of `V` there is a canonical divisor `K_{V'}` of `V'` with `μ_* 𝒪_{V'}(K_{V'}) = 𝒪_V(K_V)`.

## Implementation notes

* The base field is `ℂ`, rather than an arbitrary algebraically closed field of characteristic
  zero, and the schemes live in `Scheme.{0}`.
* With `s_T : T → Spec ℂ` the structure morphism of `T`, `V` is a `ℂ`-variety through
  `h ≫ s_T` and `V'` through `μ ≫ h ≫ s_T`. Integrality, normality and local noetherianity of
  `V` and `V'`, which follow from their being normal varieties, are instance arguments because
  divisorial sheaves are defined under them; so is dominance of `μ`, which follows from
  birationality and is needed to form `μ^* : ℂ(V) → ℂ(V')`.
* The identity `dim C = dim V - dim T` for an irreducible component `C` of a fibre `h⁻¹(t)` is
  written `dim C + dim T = dim V`, which avoids truncated subtraction.
* `μ_* 𝒪_{V'}(K_{V'}) = 𝒪_V(K_V)` inside `ℂ(V) = ℂ(V')` is stated section by section: for every
  open `U ⊆ V` and every `φ ∈ ℂ(V)`, `φ` is a section of `𝒪_V(K_V)` over `U` if and only if
  `μ^* φ` is a section of `𝒪_{V'}(K_{V'})` over `μ⁻¹(U)`. Since `μ^*` is a field isomorphism,
  this is the equality of the two subsheaves.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP

open MMP.Mori

/-- **Canonical sheaves under resolutions.** Let `(T, Σ_T)` be an snc pair over `ℂ`, `V` a normal
variety and `h : V ⟶ T` toroidal with respect to `(h⁻¹(Supp Σ_T)_red, Σ_T)`, such that for every
closed point `t ∈ T` every irreducible component `C` of `h⁻¹(t)` satisfies
`dim C + dim T = dim V` and the fibre `V ×_T Spec κ(t)` is reduced. Let `μ : V' ⟶ V` be a proper
birational morphism from a normal variety `V'`. Then for every canonical divisor `K` of `V` there
is a canonical divisor `K'` of `V'` with `μ_* 𝒪_{V'}(K') = 𝒪_V(K)` inside `ℂ(V) = ℂ(V')`: for
every open `U ⊆ V` and every `φ ∈ ℂ(V)`, `φ` is a section of `𝒪_V(K)` over `U` if and only if
`μ^* φ` is a section of `𝒪_{V'}(K')` over `μ⁻¹(U)`. -/
@[mmp "lem_tsr_toroidal_canonical_pushforward"]
public theorem IsToroidal.exists_isCanonicalDivisor_divisorialSubmodule_iff
    {T V V' : Scheme.{0}} {sT : T ⟶ Spec (.of ℂ)}
    {DT : Divisor T} {h : V ⟶ T}
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [IsIntegral V'] [IsLocallyNoetherian V'] [IsNormal V']
    (hT : IsSNCPair sT DT) (hV : IsNormalVariety ℂ (h ≫ sT))
    (hh : IsToroidal sT DT h (preimageDivisor h DT.supp))
    (hdim : ∀ t ∈ closedPoints T, ∀ C ∈ irreducibleComponents (h.fiber t),
      topologicalKrullDim C + topologicalKrullDim T = topologicalKrullDim V)
    (hred : ∀ t ∈ closedPoints T, AlgebraicGeometry.IsReduced (h.fiber t))
    {μ : V' ⟶ V} [IsProper μ] [IsDominant μ] (hμ : IsBirationalMorphism μ)
    (hV' : IsNormalVariety ℂ (μ ≫ h ≫ sT))
    {n : ℕ} {K : Divisor V} (hK : K.IsCanonicalDivisor (h ≫ sT) n) :
    ∃ K' : Divisor V', K'.IsCanonicalDivisor (μ ≫ h ≫ sT) n ∧
      ∀ (U : V.Opens) (φ : V.functionField),
        (rationalFunctionsPresheaf V).map (homOfLE le_top : U ⟶ ⊤).op
            ((rationalFunctionsPresheafTopEquiv V).symm
              ((rationalFunctionsEquivFunctionField V).symm φ)) ∈ K.divisorialSubmodule U ↔
          (rationalFunctionsPresheaf V').map (homOfLE le_top : μ ⁻¹ᵁ U ⟶ ⊤).op
              ((rationalFunctionsPresheafTopEquiv V').symm
                ((rationalFunctionsEquivFunctionField V').symm (functionFieldMap μ φ))) ∈
            K'.divisorialSubmodule (μ ⁻¹ᵁ U) := by
  classical
  haveI hVv : Mori.IsVariety ℂ (h ≫ sT) := hV.1
  haveI : LocallyOfFiniteType (h ≫ sT) := hVv.toLocallyOfFiniteType
  haveI : QuasiCompact (h ≫ sT) := hVv.toQuasiCompact
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (h ≫ sT)
  haveI hV'v : Mori.IsVariety ℂ (μ ≫ h ≫ sT) := hV'.1
  haveI : LocallyOfFiniteType (μ ≫ h ≫ sT) := hV'v.toLocallyOfFiniteType
  haveI : QuasiCompact (μ ≫ h ≫ sT) := hV'v.toQuasiCompact
  haveI : CompactSpace V' := QuasiCompact.compactSpace_of_compactSpace (μ ≫ h ≫ sT)
  have hws : IsWeaklySemistable sT DT h := isWeaklySemistable_of_isToroidal hT hV.1 hh hdim hred
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hV hK
  have hKeq : K = divisorOfForm ω := by
    ext Γ
    exact (hω Γ).symm
  have hKc : K.IsCartier := by
    rw [hKeq]
    exact hws.isCartier_divisorOfForm hK.topologicalKrullDim_eq ω
  obtain ⟨hK', htr⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hV hω0 (hKeq ▸ hK) μ hV' hμ
  refine ⟨_, hK', fun U φ => ?_⟩
  obtain ⟨L', hL'⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant μ hKc
  have hklt := hws.isKltPair_smul_preimageDivisor hT hV (ε := 1) one_pos le_rfl hK
  rw [sub_self, zero_smul] at hklt
  have hpair0 : Mori.IsPair (h ≫ sT) (0 : Mori.QDivisor V) :=
    Mori.isPair_of_isCanonicalDivisor hV hK (by
      rw [add_zero]
      exact QDivisor.isQCartier_toQDivisor hKc)
  have hFP : Fourfold.IsPair (h ≫ sT) (0 : Mori.QDivisor V) :=
    ⟨Complex.isAlgClosed, inferInstance, hpair0, fun P => by simp⟩
  have hpos := ((Fourfold.isKltPair_iff_mori_isKltPair (h ≫ sT) hK hFP).2 hklt).2
  have key : ∀ F : Mori.PrimeDivisor V', L'.coeff F ≤
      (divisorOfForm (pullbackRationalPluriForms (h ≫ sT) μ ω)).coeff F := by
    intro F
    have h1 := hpos n ⟨V', μ, hV', hμ, F⟩
      (1 + ((divisorOfForm (pullbackRationalPluriForms (h ≫ sT) μ ω)).coeff F : ℝ) -
        (L'.coeff F : ℝ))
      ⟨hV, inferInstance, ω, hω0, ⟨K, hK, fun Γ => (hω Γ).symm⟩, 1, fun _ => 1, fun _ => K,
        fun _ => L', fun _ => hKc, fun Γ => by simp [hω Γ], fun _ => ⟨_, hL'⟩, by
          simp [coeff_divisorOfForm]; rfl⟩
    have h2 : (-1 : ℝ) <
        ((divisorOfForm (pullbackRationalPluriForms (h ≫ sT) μ ω)).coeff F : ℝ) -
          (L'.coeff F : ℝ) := by linarith
    have h3 : (-1 : ℤ) <
        (divisorOfForm (pullbackRationalPluriForms (h ≫ sT) μ ω)).coeff F - L'.coeff F := by
      exact_mod_cast h2
    omega
  have hM : DivisorWithCoeffs.roundDown (Divisor.toRDivisor L') ≤
      divisorOfForm (pullbackRationalPluriForms (h ≫ sT) μ ω) := by
    rw [Finsupp.le_def]
    intro F
    change (DivisorWithCoeffs.roundDown (Divisor.toRDivisor L')).coeff F ≤ _
    rw [DivisorWithCoeffs.coeff_roundDown, Divisor.coeff_toRDivisor, Int.floor_intCast]
    exact key F
  have hP : MMP.Flips.IsRCartierPullback μ (Divisor.toRDivisor K) (Divisor.toRDivisor L') :=
    ⟨1, fun _ => 1, fun _ => K, fun _ => L', fun _ => hKc, by simp, fun _ => ⟨_, hL'⟩, by simp⟩
  exact MMP.Mori.Divisor.mem_divisorialSubmodule_iff_of_roundDown_le hV hV' hμ hP hM (htr.trans hKeq.symm) U φ

end MMP
