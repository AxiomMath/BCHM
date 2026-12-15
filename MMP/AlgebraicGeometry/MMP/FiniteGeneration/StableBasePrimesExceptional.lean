module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution

/-!
# Stable base primes of a log terminal model with free adjoint

Let `π : X ⟶ U` be projective, `(X, Θ)` a log canonical pair with canonical divisor `K_X`, and
`μ : X ⤏ Y` a log terminal model of `K_X + Θ` over `U`, with `π_Y : Y ⟶ U`. Put `K_Y = μ_* K_X`
and suppose `K_Y + μ_* Θ` is `ℝ`-linearly equivalent over `U` to a nonnegative real combination
`∑ cᵢ Hᵢ` of integral Cartier divisors `Hᵢ` that are relatively free over `U`. Then a prime
divisor `G` of `X` lies in the relative divisorial stable base locus of `K_X + Θ` (for `π`) if and
only if `μ` contracts it, `μ_* G = 0`.

On a common resolution `(W, p, q)` witnessing that `μ` is `(K_X + Θ)`-negative,
`p^*(K_X + Θ) = q^*(K_Y + μ_* Θ) + E` with `E ≥ 0` and `q_* E = 0`, so the stable base primes of
`K_X + Θ` are the primes with positive coefficient in `p_* E`; by negativity these are exactly the
`μ`-exceptional primes.

## Main results

* `IsLogTerminalModel.isInRelativeDivisorialStableBase_iff_transformPrimeDivisor_eq_none`:
  for a log terminal model `μ` whose adjoint is a nonnegative combination of relatively free
  Cartier divisors, the stable base primes of `K_X + Θ` are the prime divisors contracted by `μ`.

## Implementation notes

[BCHM] assumes `(X, Θ)` klt; only the log canonicity contained in
`BCHM.RationalMap.IsLogTerminalModel` is used, so klt is not a hypothesis. [BCHM] asks
`K_Y + μ_* Θ = ∑ cᵢ Hᵢ`; here equality is relaxed to `ℝ`-linear equivalence in the sense of the
relative divisorial stable base locus, `K_Y + μ_* Θ = ∑ cᵢ Hᵢ + ∑ bⱼ div hⱼ` with `hⱼ ∈ K(Y)^×`
(take no `hⱼ` for the form of [BCHM]). The divisor `K_Y + μ_* Θ` is written `μ_*(K_X + Θ)`.

A relatively free Cartier divisor is a Cartier Weil divisor `H` with
`Fourfold.IsRelativelyFreeDivisor π_Y H`. The base `U` is only assumed separated, which makes
`p ≫ π = q ≫ π_Y` on a common resolution; the normality of `U` assumed in [BCHM] is not used.
The condition `μ_* G = 0` is `Mori.RationalMap.transformPrimeDivisor μ G = none`. The
instance `CompactSpace Y`, needed to push divisors forward to `Y`, follows from the
quasi-projectivity of `Y` in `BCHM.RationalMap.IsLogTerminalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

open Classical in
/-- The coefficients of a push-forward: the coefficient at `E` collects the coefficients of the
prime divisors whose transform is `E`. -/
private theorem coeff_transformDivisor_aux {X' Y' : Scheme.{u}} {R : Type*} [AddCommMonoid R]
    (φ : X'.RationalMap Y') (D : DivisorWithCoeffs R X') (E : Mori.PrimeDivisor Y') :
    Mori.RationalMap.transformDivisor φ D E =
      D.sum fun P r => if Mori.RationalMap.transformPrimeDivisor φ P = some E then r else 0 := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' =>
    rw [map_add, Finsupp.add_apply, h, h', Finsupp.sum_add_index'] <;> intros <;> split_ifs <;>
      simp
  | single P r =>
    rw [Finsupp.sum_single_index (by split_ifs <;> rfl), Mori.RationalMap.transformDivisor_single]
    rcases hP : Mori.RationalMap.transformPrimeDivisor φ P with _ | E'
    · simp
    · by_cases hE : E' = E
      · subst hE; simp
      · simp [Finsupp.single_apply, hE]

/-- A prime divisor exceptional over `Y` for `q` has no strict transform under `q`. -/
private theorem transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor {k : Type u} [Field k]
    {W Y : Scheme.{u}} [IsReduced W] (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [IsSeparated (Y ↘ ⊤_ Scheme)] (q : W ⟶ Y) {Q : Mori.PrimeDivisor W}
    (h : IsExceptionalPrimeDivisor sY q Q) :
    Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap Q = none := by
  rcases hq : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap Q with _ | F
  · rfl
  · exact (Helpers_lem_voc_sections_non_positive.false_of_isExceptionalPrimeDivisor sY
      ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q Q F).1 hq) h).elim

section ExceptionalAux

variable {X Y W : Scheme.{u}}

/-- If a representative `g'` of `φ` sends the generic point of `P` to that of `E`, the strict
transform of `P` is `E`. -/
private theorem transformPrimeDivisor_eq_some_of_genericPoint_eq' [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y}
    {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain)
    (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse [IsIntegral W] [IsIntegral X]
    [IsSeparated (X ↘ ⊤_ Scheme)] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- **A prime divisor without strict transform is exceptional.** Let `p : W ⟶ X` be a proper
birational morphism with inverse `h`, `q : W ⟶ Y` a birational morphism and `φ = q ∘ h`. A prime
divisor `G` of `X` that `φ` does not send to a prime divisor of `Y` is `φ`-exceptional. -/
private theorem isExceptional_of_transformPrimeDivisor_eq_none [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p] {q : W ⟶ Y} [IsSeparated q] [IsDominant q]
    (hq : Function.Bijective (functionFieldMap q)) {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) {φ : X.RationalMap Y}
    (hcomp : h.compHom q = φ) {G : Mori.PrimeDivisor X}
    (hG : Mori.RationalMap.transformPrimeDivisor φ G = none) :
    Mori.RationalMap.IsExceptional φ G := by
  subst hcomp
  rw [Mori.RationalMap.isExceptional_iff]
  intro _
  have hdom : G.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id G.coheight_genericPoint.le
  obtain ⟨g, hgG, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse hinv g hg
  have hrep : (g.compHom q).toRationalMap = h.compHom q := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
  rw [MMP.Flips.le_closedsCodimension_iff_le_coheight,
    MMP.Flips.coe_transform_eq_closure_singleton (g.compHom q) hrep G hgG]
  set w := g.hom ⟨G.genericPoint, hgG⟩ with hw
  have hpw : p w = G.genericPoint := by
    change (g.hom ≫ p) ⟨G.genericPoint, hgG⟩ = _
    rw [hgp]; rfl
  set y := q w with hy
  have hy' : (g.compHom q).hom ⟨G.genericPoint, hgG⟩ = y := rfl
  suffices h2 : 2 ≤ Order.coheight y by
    intro x hx
    have hxy : x ≤ y := specializes_iff_mem_closure.mpr hx
    exact h2.trans (Order.coheight_anti hxy)
  by_contra hlt
  push Not at hlt
  have hy1 : Order.coheight y ≤ 1 := by
    by_contra h
    push Not at h
    exact absurd (Order.add_one_le_of_lt h) (by rw [one_add_one_eq_two]; exact not_le.mpr hlt)
  rcases eq_or_ne (Order.coheight y) 0 with h0 | h0
  · have hmax : IsMax y := Order.coheight_eq_zero.mp h0
    have hgen : y = genericPoint Y := by
      have h1 : y ≤ genericPoint Y :=
        specializes_iff_mem_closure.mpr ((genericPoint_spec Y).specializes trivial).mem_closure
      exact (Specializes.antisymm (hmax h1) h1).eq
    have hqW : q (genericPoint W) = genericPoint Y :=
      map_genericPoint_of_isDominant q
    haveI : ValuationRing (Y.presheaf.stalk (q (genericPoint W))) := by
      rw [hqW]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI : ValuationRing (Y.presheaf.stalk (q w)) := by
      rw [← hy, hgen]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq (genericPoint W)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq w
    have heq : w = genericPoint W :=
      MMP.Positivity.eq_of_isIso_stalkMap q hq (by rw [hqW, ← hy, hgen])
    have h1 := G.coheight_genericPoint
    rw [← hpw, heq, map_genericPoint_of_isDominant p] at h1
    have h0X : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr fun z _ =>
        specializes_iff_mem_closure.mpr ((genericPoint_spec X).specializes trivial).mem_closure
    rw [h0X] at h1
    exact zero_ne_one h1
  · have h1 : Order.coheight y = 1 := le_antisymm hy1 (Order.one_le_iff_ne_zero.mpr h0)
    have hF := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h1
    rw [transformPrimeDivisor_eq_some_of_genericPoint_eq' (g.compHom q) hrep hgG
      (E := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1) (hF.trans hy'.symm)] at hG
    exact Option.some_ne_none _ hG

end ExceptionalAux

/-- **Stable base primes of a model with free adjoint are its exceptional divisors.** Let
`μ : X ⤏ Y` be a log terminal model of `K + Θ` over a separated scheme `U`, and suppose that
`μ_*(K + Θ) = ∑ cᵢ Hᵢ + ∑ bⱼ div hⱼ` with `cᵢ ≥ 0` and `Hᵢ` Cartier divisors relatively free over
`U`. Then a prime divisor `G` of `X` lies in the relative divisorial stable base locus of `K + Θ`
for `π` if and only if `μ_* G = 0`. -/
@[mmp "lem_bqp_stable_base_primes_exceptional"]
public theorem IsLogTerminalModel.isInRelativeDivisorialStableBase_iff_transformPrimeDivisor_eq_none
    {k : Type u} [Field k] {X Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [U.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Θ : RDivisor X} {μ : X.RationalMap Y}
    (hμ : IsLogTerminalModel sX sY π πY n K Θ μ)
    {m : ℕ} (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) (H : Fin m → Divisor Y)
    (hHc : ∀ i, (H i).IsCartier) (hHfree : ∀ i, Fourfold.IsRelativelyFreeDivisor πY (H i))
    {s : ℕ} (b : Fin s → ℝ) (h : Fin s → (RationalFunctions Y)ˣ)
    (hlin : Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Θ) =
      ∑ i, c i • Divisor.toRDivisor (H i) +
        ∑ j, b j • Divisor.toRDivisor (Mori.principalDivisor (h j)))
    (G : Mori.PrimeDivisor X) :
    Fourfold.IsInRelativeDivisorialStableBase π (Divisor.toRDivisor K + Θ) G ↔
      Mori.RationalMap.transformPrimeDivisor μ G = none := by
  classical
  obtain ⟨W, p, q, hres, hLN, hNW, pD, qD', hpD, hqD, hE, hexc, hstr⟩ :=
    hμ.isNegative.exists_commonResolution
  haveI := hLN
  haveI := hNW
  have hX : IsNormalVariety k sX := hμ.isLogCanonical.1.isNormalVariety
  have hY : IsNormalVariety k sY :=
    ⟨hμ.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  have hWp : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hWp.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hsep : ∀ {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)}, IsNormalVariety k s →
      IsSeparated (Z ↘ ⊤_ Scheme) := fun {Z s} hZ => by
    have := hZ.1
    rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := hsep hX
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := hsep hY
  haveI : IsSeparated q := IsSeparated.of_comp q (Y ↘ ⊤_ Scheme)
  obtain ⟨hh, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  have hbc := hμ.isNegative.isBirationalContractionOver
  have hpq : p ≫ π = q ≫ πY :=
    Helpers_lem_voc_sections_non_positive.comp_eq_comp_of_isOver μ p q hh hinv hcomp hbc.isOver
  have hqE : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (pD - qD') = 0 := by
    conv_lhs => rw [← Finsupp.sum_single (pD - qD')]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    exact Mori.RationalMap.transformDivisor_single_of_eq_none
      (transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor sY q
        (hexc Q (Finsupp.mem_support_iff.mp hQ))) _
  have hgood := MMP.Fourfold.isInRelativeDivisorialStableBase_iff_pos_transformDivisor hX hY hWp
    p q π πY hres.isBirationalMorphism_fst hres.isBirationalMorphism_snd rfl hres.comp_eq_comp
    hpq hpD hqD (add_sub_cancel _ _).symm hE hqE c hc H hHc hHfree b h hlin G
  rw [hgood]
  have hcoef : (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD')).coeff G =
      (pD - qD').sum fun P r =>
        if Mori.RationalMap.transformPrimeDivisor p.toRationalMap P = some G then r else 0 :=
    coeff_transformDivisor_aux _ _ _
  rw [hcoef, Finsupp.sum]
  constructor
  · intro hpos
    have hex : ∃ Q ∈ (pD - qD').support,
        0 < (if Mori.RationalMap.transformPrimeDivisor p.toRationalMap Q = some G
          then (pD - qD') Q else 0) := by
      by_contra hno
      push Not at hno
      exact absurd hpos (not_lt.mpr (Finset.sum_nonpos hno))
    obtain ⟨Q, hQs, hQ⟩ := hex
    have hQG : Mori.RationalMap.transformPrimeDivisor p.toRationalMap Q = some G := by
      by_contra hne
      rw [if_neg hne] at hQ
      exact lt_irrefl _ hQ
    have hQne : (pD - qD').coeff Q ≠ 0 := Finsupp.mem_support_iff.mp hQs
    have hqQ := transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor sY q (hexc Q hQne)
    by_contra hnone
    obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp hnone
    have h1 := Mori.IsCommonResolution.transformDivisor_snd_eq hX hY hbc hres
      (Finsupp.single Q (1 : ℝ))
    rw [Mori.RationalMap.transformDivisor_single_of_eq_none hqQ,
      Mori.RationalMap.transformDivisor_single_of_eq_some hQG,
      Mori.RationalMap.transformDivisor_single_of_eq_some hF] at h1
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) h1.symm
  · intro hnone
    have hexcG := isExceptional_of_transformPrimeDivisor_eq_none (p := p) (q := q)
      hres.isBirationalMorphism_snd.functionFieldMap_bijective hinv hcomp hnone
    obtain ⟨Q, hQgen, -, -⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0}
      hX hWp hres.isBirationalMorphism_fst G
    have hQG := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p Q G).2 hQgen
    have hQne := hstr Q G hQG hexcG
    have hQpos : 0 < (pD - qD') Q := lt_of_le_of_ne (hE Q) (Ne.symm hQne)
    calc (0 : ℝ) < (pD - qD') Q := hQpos
      _ = if Mori.RationalMap.transformPrimeDivisor p.toRationalMap Q = some G
          then (pD - qD') Q else 0 := by rw [if_pos hQG]
      _ ≤ _ := Finset.single_le_sum
        (f := fun P => if Mori.RationalMap.transformPrimeDivisor p.toRationalMap P = some G
          then (pD - qD') P else 0)
        (fun P _ => by split_ifs; exacts [hE P, le_rfl]) (Finsupp.mem_support_iff.mpr hQne)

end MMP.BCHM.RationalMap
