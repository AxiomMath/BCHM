module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PseudoEffectiveBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.KltPolytopeDatum
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogTerminalModelCover
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.CoveringProperty
public import MMP.Analysis.Convex.Polyhedron.AffineDimension
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.CoverStep
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver

/-!
# Finitely many log terminal models cover a klt polytope

Let `n : ℕ` be such that `BCHM.ExistenceOfLogTerminalModels n` and `BCHM.Nonvanishing n` hold. Let
`π : X ⟶ U` be a morphism of normal projective complex varieties with `dim X = n`, `K` a canonical
divisor of `X`, `V` a rational affine subspace of the `ℝ`-divisors on `X`, `A` an effective
`π`-ample `ℚ`-Cartier `ℚ`-divisor on `X` and `𝒞` a rational polytope contained in the set `𝓛_A(V)`
of log canonical boundaries in `A + V` (`BCHM.logCanonicalBoundaries`), such that `(X, Δ)` is klt
for every `Δ ∈ 𝒞`. Then there are finitely many birational maps `φᵢ : X ⤏ Yᵢ` over `U`, onto
normal varieties `Yᵢ` projective over `U`, such that for every `Δ ∈ 𝒞` with `K + Δ`
pseudo-effective over `U` (that is, `Δ ∈ 𝓔_{A,π}(V)`, `BCHM.pseudoEffectiveBoundaries`) some `φᵢ`
is a log terminal model of `K + Δ` over `U`.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_isLogTerminalModel_family`: under
  `BCHM.ExistenceOfLogTerminalModels n` and `BCHM.Nonvanishing n`, a klt rational polytope
  `𝒞 ⊆ 𝓛_A(V)` is covered by finitely many log terminal models over `U`.

## Implementation notes

Varieties are schemes in `Scheme.{0}` over `ℂ`: `X` and `U` carry structure morphisms
`sX : X ⟶ Spec ℂ` and `sU : U ⟶ Spec ℂ`, the scheme-theoretic properties of `X` are instances, and
`π` is a morphism over `ℂ`, that is `π ≫ sU = sX`.

Normality of `X`, `dim X = n` and the fact that `K` is a canonical divisor of `X` are not separate
hypotheses: all three are part of `Flips.IsKawamataLogTerminal sX n K Δ` for any `Δ ∈ 𝒞`, and for
empty `𝒞` the empty family of maps `φᵢ` covers `𝒞` vacuously.

The `ℚ`-divisor `A` enters `𝓛_A(V)`, `𝓔_{A,π}(V)` and ampleness through `Mori.QDivisor.toRDivisor`.
The finite family is indexed by `Fin k` for some `k : ℕ`; each `φ i : X ⤏ Y i` is birational and
over `U`, and its target carries a projective morphism `πY i : Y i ⟶ U` with `πY i ≫ sU = sY i`,
where `sY i : Y i ⟶ Spec ℂ` is the structure morphism of `Y i`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 7.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- If `φ : X ⤏ Y` is `D`-negative over `U` with respect to `π : X ⟶ U` and `πY : Y ⟶ U`, and the
structure morphisms `sX`, `sY`, `sU` over `Spec ℂ` satisfy `π ≫ sU = sX`, then `πY ≫ sU = sY`. -/
private theorem comp_eq_of_isNegative {U X Y : Scheme.{0}} [IsNormal Y] [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y]
    {sU : U ⟶ Spec (.of ℂ)} [U.IsSeparated] {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) {φ : X.RationalMap Y} {D : RDivisor X}
    (h : RationalMap.IsNegative sX sY π πY φ D) : πY ≫ sU = sY := by
  obtain ⟨W, p, q, hW, -⟩ := h.exists_commonResolution
  have hover := h.isBirationalContractionOver.isOver
  have h1 : p ≫ π = q ≫ πY := hW.comp_eq_comp_of_isOver hover
  haveI : IsDominant q := hW.isBirationalMorphism_snd.isDominant
  refine (ext_of_isDominant (f := sY) (g := πY ≫ sU) q ?_).symm
  rw [hW.comp_eq_comp, ← hπ, ← Category.assoc, h1, Category.assoc]

/-- **Finitely many log terminal models cover a klt polytope** (BCHM Lemma 7.1). Assume
`ExistenceOfLogTerminalModels n` and `Nonvanishing n`. Let `π : X ⟶ U` be a morphism over `ℂ` of
normal projective varieties, `K` a canonical divisor of `X`, `V` a rational affine subspace of the
`ℝ`-divisors on `X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor and `𝒞 ⊆ 𝓛_A(V)` a
rational polytope such that `(X, Δ)` is klt (of dimension `n`) for every `Δ ∈ 𝒞`. Then there are
finitely many birational maps `φᵢ : X ⤏ Yᵢ` over `U`, onto normal varieties `Yᵢ` projective over
`U`, such that for every `Δ ∈ 𝒞 ∩ 𝓔_{A,π}(V)` some `φᵢ` is a log terminal model of `K + Δ` over
`U`. -/
@[mmp "lem_bfm_cover"]
public theorem ExistenceOfLogTerminalModels.exists_isLogTerminalModel_family
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hUn : IsNormalVariety ℂ sU)
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) {K : Divisor X}
    {A : QDivisor X} (hA : A.IsEffective) (hAample : IsRelativelyAmple π A.toRDivisor)
    (hAQ : A.IsQCartier)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {𝒞 : Set (RDivisor X)} (h𝒞 : RDivisor.IsRationalPolytope 𝒞)
    (h𝒞V : 𝒞 ⊆ logCanonicalBoundaries sX n K A.toRDivisor V)
    (hklt : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX n K Δ) :
    ∃ (k : ℕ) (Y : Fin k → Scheme.{0}) (_ : ∀ i, IsLocallyNoetherian (Y i))
      (_ : ∀ i, IsNormal (Y i)) (sY : ∀ i, Y i ⟶ Spec (.of ℂ)) (πY : ∀ i, Y i ⟶ U)
      (φ : ∀ i, X.RationalMap (Y i)),
      (∀ i, πY i ≫ sU = sY i ∧ IsGrothendieckProjective (πY i) ∧
        Mori.RationalMap.IsBirational (φ i) ∧ Flips.RationalMap.IsOver π (πY i) (φ i)) ∧
      ∀ Δ ∈ 𝒞 ∩ pseudoEffectiveBoundaries sX n K π A.toRDivisor V,
        ∃ i, RationalMap.IsLogTerminalModel sX (sY i) π (πY i) n K Δ (φ i) := by
  classical
  by_cases hne : 𝒞.Nonempty
  swap
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, ?_⟩⟩
    intro Δ hΔ
    exact absurd ⟨Δ, hΔ.1⟩ hne
  obtain ⟨Δ₀, hΔ₀⟩ := hne
  have hdat : IsKltPolytopeDatum sX sU π n K A (V) 𝒞 :=
    { comp_eq := hπ
      isNormalVariety := (hklt Δ₀ hΔ₀).1.isNormalVariety
      isProjectiveVariety := hX
      isNormalVariety_base := hUn
      isProjectiveVariety_base := hU
      isCanonicalDivisor := (hklt Δ₀ hΔ₀).2.1
      isEffective := hA
      isRelativelyAmple := hAample
      isQCartier := hAQ
      isRationalAffineSubspace := hV
      isRationalPolytope := h𝒞
      nonempty := ⟨Δ₀, hΔ₀⟩
      subset := h𝒞V
      isKawamataLogTerminal := hklt }
  have hP : ∀ d, CoveringProperty ℂ n d := fun d => by
    induction d using Nat.strong_induction_on with
    | _ d ih => exact hC.coveringProperty_of_forall_lt hD ih
  obtain ⟨ι, Y, h1, h2, sY, πY, φ, hcov⟩ := hP (affineDim ℝ 𝒞) sX sU π K A V 𝒞 hdat le_rfl
  haveI := fun i => h1 i
  haveI := fun i => h2 i
  haveI hUsep : U.IsSeparated := by
    haveI := hU.toIsVariety.toIsSeparated
    constructor
    rw [← CategoryTheory.Limits.terminal.comp_from sU]
    infer_instance
  let I : Type := {i : ι // ∃ Δ ∈ 𝒞 ∩ pseudoEffectiveBoundaries sX n K π A.toRDivisor V,
    RationalMap.IsLogTerminalModel sX (sY i) π (πY i) n K Δ (φ i)}
  haveI : Finite I := haveI := hcov.finite; inferInstance
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  refine ⟨k, fun j => Y (e.symm j).1, fun j => h1 _, fun j => h2 _, fun j => sY (e.symm j).1,
    fun j => πY (e.symm j).1, fun j => φ (e.symm j).1, fun j => ?_, ?_⟩
  · obtain ⟨Δ, -, hΔ⟩ := (e.symm j).2
    exact ⟨comp_eq_of_isNegative hπ hΔ.isNegative,
      hΔ.isNegative.isBirationalContractionOver.isGrothendieckProjective_target,
      hΔ.isNegative.isBirationalContractionOver.isBirational,
      hΔ.isNegative.isBirationalContractionOver.isOver⟩
  · intro Δ hΔ
    obtain ⟨i, hi⟩ := hcov.exists_isLogTerminalModel Δ hΔ.1 hΔ.2.2
    let x : I := ⟨i, Δ, hΔ, hi⟩
    refine ⟨e x, ?_⟩
    suffices ∀ y : I, y = x →
        RationalMap.IsLogTerminalModel sX (sY y.1) π (πY y.1) n K Δ (φ y.1) from
      this _ (Equiv.symm_apply_apply e x)
    rintro y rfl
    exact hi

end MMP.BCHM
