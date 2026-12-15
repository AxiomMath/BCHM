module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Exactification.ExactAtPoint
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheaf
public import MMP.Analysis.Convex.Polyhedron.FourierMotzkin
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Chart
public import MMP.AlgebraicGeometry.Toroidal.Exactification.ExactConeCriterion
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.BaseModificationPrincipalization
public import MMP.AlgebraicGeometry.Toroidal.Exactification.BoundaryComponentLabelling
public import MMP.AlgebraicGeometry.Toroidal.Exactification.FiniteChartCones
public import MMP.Analysis.Convex.Polyhedron.ZonotopeNormalCones
public import MMP.AlgebraicGeometry.Toroidal.Exactification.InvertibleMonomialDivisibility
public import MMP.AlgebraicGeometry.Toroidal.Exactification.DominatingValuation

/-!
# Exactification of all charts by a base modification

Let `(B, D_B)` be an SNC base over a field `k` and `(W, D_W, f)` a log smooth `B`-scheme with
`W` quasi-compact. There is a base modification `β : (B'', D'') ⟶ (B, D_B)` such that the base
change `(W'', D_{W''}, f'')` of `(W, D_W, f)` along `β` is exact at every point
(`IsExactAt`): every point of `W''` has a sharp chart whose monoid homomorphism `θ` is exact.

The base modification is obtained by making invertible the ideal `∑_{a ∈ A} 𝒪_B(-∑_i a_i D_i)`
attached to the vertices `A` of a lattice zonotope whose normal fan refines the images of the
finitely many cones of the charts of `W`; exactness at a point of `W''` then follows from a cone
criterion, verified with a discrete valuation dominating the local ring of a chart of `W''`.

## Main results

* `IsLogSmoothOver.exists_isBaseModification_forall_isExactAt`: there is a base modification
  such that every base change of `(W, D_W, f)` along it is exact at every point.

## Implementation notes

* The base change is given by the characteristic predicate `IsNormalizedBaseChange`, so the
  conclusion is stated for every `(W'', g, f'', D_{W''})` satisfying it.
* Abramovich–Karu work with schemes of finite type over `ℂ`. Here `k` is an algebraically
  closed field of characteristic `0`, and of the finiteness conventions only quasi-compactness of
  `W` is assumed, which is what the argument uses to reduce to finitely many charts; that `W` is
  locally of finite type over `k` follows from the existence of toroidal charts.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace FlattenAux

open Finset

private theorem not_mem_bot_closeds' {B : Scheme.{u}} {x : B}
    (hx : x ∈ (⊥ : TopologicalSpace.Closeds B)) : False := by
  have : x ∈ ((⊥ : TopologicalSpace.Closeds B) : Set B) := hx
  rw [TopologicalSpace.Closeds.coe_bot] at this
  exact this

private theorem mem_support_pow' {B : Scheme.{u}} (J : B.IdealSheafData) (n : ℕ) {x : B}
    (hx : x ∈ (J ^ n).support) : x ∈ J.support := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (not_mem_bot_closeds' hx).elim
  | succ n ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ih hx
    · exact hx

private theorem exists_mem_support_of_mem_support_prod' {B : Scheme.{u}} {ι : Type*}
    (s : Finset ι) (J : ι → B.IdealSheafData) {x : B} (hx : x ∈ (∏ i ∈ s, J i).support) :
    ∃ i ∈ s, x ∈ (J i).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (not_mem_bot_closeds' hx).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ⟨a, Finset.mem_insert_self a s, hx⟩
    · obtain ⟨i, hi, hxi⟩ := ih hx
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

/-- The monomial ideal of a nonempty set of exponents is nonzero on an integral scheme. -/
private theorem monomialIdealSheaf_ne_bot' {B : Scheme.{u}} [IsIntegral B] {ι : Type*} [Fintype ι]
    (C : ι → Mori.PrimeDivisor B) (A : Finset (ι → ℕ)) (hA : A.Nonempty) :
    monomialIdealSheaf C A ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have hle : (∏ i, (C i).idealSheaf ^ a i) ≤ monomialIdealSheaf C A :=
    Finset.single_le_sum (f := fun a => ∏ i, (C i).idealSheaf ^ a i) (fun _ _ => bot_le) ha
  have h0 : (∏ i, (C i).idealSheaf ^ a i) = ⊥ := le_bot_iff.mp (h ▸ hle)
  have hξ : genericPoint B ∈ ((∏ i, (C i).idealSheaf ^ a i).support : Set B) := by
    rw [h0]
    simp [Scheme.IdealSheafData.support_bot]
  obtain ⟨i, -, hi⟩ := exists_mem_support_of_mem_support_prod' Finset.univ
    (fun i => (C i).idealSheaf ^ a i) hξ
  have hi' := mem_support_pow' _ _ hi
  have h1 : (genericPoint B) ∈ (C i).support := hi'
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  have h2 : (C i).genericPoint ⤳ genericPoint B := specializes_iff_mem_closure.2 h1
  have h3 : (C i).genericPoint = genericPoint B :=
    (Specializes.antisymm h2 (genericPoint_specializes _)).eq
  have h4 : Order.coheight (genericPoint B) = 0 :=
    Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
  have h5 := (C i).coheight_genericPoint
  rw [h3, h4] at h5
  exact zero_ne_one h5

/-- A nonnegative vector `y` vanishing where `y₀` does can be moved a small step past `y₀`. -/
private theorem exists_delta {n : Type*} [Fintype n] (y₀ y : n → ℝ) (hy₀ : ∀ j, 0 ≤ y₀ j)
    (hy : ∀ j, 0 ≤ y j) (hz : ∀ j, y₀ j = 0 → y j = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, 0 ≤ y₀ j - δ * (y j - y₀ j) := by
  classical
  set T : ℝ := ∑ j, y j / y₀ j with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => div_nonneg (hy j) (hy₀ j)
  refine ⟨1 / (1 + T), by positivity, fun j => ?_⟩
  by_cases h0 : y₀ j = 0
  · rw [h0, hz j h0]; simp
  · have hpos : 0 < y₀ j := lt_of_le_of_ne (hy₀ j) (Ne.symm h0)
    have h1 : y j / y₀ j ≤ T :=
      Finset.single_le_sum (f := fun j => y j / y₀ j) (fun j _ => div_nonneg (hy j) (hy₀ j))
        (Finset.mem_univ j)
    have h2 : y j ≤ T * y₀ j := by
      rw [div_le_iff₀ hpos] at h1; exact h1
    have h3 : 1 / (1 + T) * y j ≤ y₀ j := by
      have : 1 / (1 + T) * y j ≤ 1 / (1 + T) * (T * y₀ j) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      refine this.trans ?_
      have : 1 / (1 + T) * (T * y₀ j) = T / (1 + T) * y₀ j := by ring
      rw [this]
      have : T / (1 + T) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    have h4 : 0 ≤ 1 / (1 + T) * y₀ j := by positivity
    nlinarith

end FlattenAux

/-- **Exactification of all charts by a base modification.** Let `(W, D_W, f)` be a log smooth
`B`-scheme over an SNC base `(B, D_B)` over an algebraically closed field of characteristic `0`,
with `W` quasi-compact. There is a base modification `β : (B'', D'') ⟶ (B, D_B)` such that every
base change `(W'', D_{W''}, f'')` of `(W, D_W, f)` along `β` is exact at every point. -/
@[mmp "lem_tzn1_or_flatten"]
public theorem IsLogSmoothOver.exists_isBaseModification_forall_isExactAt {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} [CompactSpace W]
    (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW) :
    ∃ (B'' : Scheme.{u}) (sB'' : B'' ⟶ Spec (.of k)) (D'' : Mori.Divisor B'') (β : B'' ⟶ B),
      IsBaseModification sB sB'' DB D'' β ∧
      ∀ (W'' : Scheme.{u}) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData),
        IsNormalizedBaseChange f DW β D'' g f'' DW'' →
          ∀ w'' : W'', IsExactAt sB'' D'' f'' DW'' w'' := by
  classical
  haveI hvar : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  haveI : IsIntegral B := hvar.toIsIntegral
  obtain ⟨𝒞, h𝒞fin, h𝒞form, hch⟩ := hW.exists_finite_chartCones
  obtain ⟨A, hAne, hAprop⟩ :=
    exists_finset_nat_subset_of_relInterior_mem_of_subset_normalCone 𝒞 h𝒞fin h𝒞form
  have h𝔞 : monomialIdealSheaf (fun E : DB.support => E.1) A ≠ ⊥ :=
    FlattenAux.monomialIdealSheaf_ne_bot' _ A hAne
  obtain ⟨B'', sB'', D'', β, hβ, -, hcart⟩ :=
    hB.exists_isBaseModification_preimage_subset_isEffectiveCartierDivisor (Z := ∅)
      isClosed_empty Set.empty_ne_univ (ι := Unit)
      (fun _ => monomialIdealSheaf (fun E : DB.support => E.1) A) (fun _ => h𝔞)
  refine ⟨B'', sB'', D'', β, hβ, ?_⟩
  intro W'' g f'' DW'' hbc w''
  have hcond : g ≫ f = f'' ≫ β := by
    obtain ⟨_, e, h1, h2, _⟩ := hbc
    rw [← h1, ← h2]
    simp only [Category.assoc]
    rw [pullback.condition]
  have hpt : β.base (f''.base w'') = f.base (g.base w'') := by
    have := congrArg (fun φ => φ.base w'') hcond
    exact this.symm
  obtain ⟨c, x, hx, hvan, hcone⟩ := hch (g.base w'')
  obtain ⟨c'', hV, hm, ϑ, ε, ι'', γ, hu, hι'', hsat₁, hsat₂, hsat₃, -, hγ, hχ, -⟩ :=
    ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange hW hβ hbc w'' c
  replace hχ := fun q => (hχ q).imp fun _ h => h.1
  obtain ⟨s0, y0, hs0nn, hs0face, hy0pos, hy0zero, hs0θ⟩ :=
    ToroidalChartOverBase.exists_pos_cone_point_of_isNormalizedBaseChange hW hβ hbc c x hx c''
      hV ϑ ε ι'' γ hu hγ hχ
  obtain ⟨⟨ι, hι, hinj, -, -⟩, -⟩ :=
    IsBaseChart.existsUnique_stalkIdeal_eq_span hB c.isBaseChart
  obtain ⟨hexp, a, haA, hnormal⟩ :=
    hβ.exponent_eq_zero_and_exists_subset_normalCone A hAne (hcart ()) hpt c.isBaseChart ι hι
      c''.isBaseChart hV (fun i j => ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩) ε hu
  let M : (Fin c''.r → ℝ) →ₗ[ℝ] ({i : Fin c.r // f.base (g.base w'') ∈ B.zeroLocus {c.u i}} → ℝ) :=
    { toFun := fun y i => ∑ j, (ϑ (Finsupp.single ⟨i.1⟩ 1) ⟨j⟩ : ℝ) * y j
      map_add' := fun y y' => by
        funext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  let L : (Fin c''.r → ℝ) →ₗ[ℝ] (DB.support → ℝ) :=
    (Function.ExtendByZero.linearMap ℝ ℝ ι) ∘ₗ M
  have hL : ∀ y, L y = Function.extend ι
      (fun i => ∑ j, (ϑ (Finsupp.single ⟨i.1⟩ 1) ⟨j⟩ : ℝ) * y j) 0 := fun y => rfl
  have hy0nn : ∀ j, 0 ≤ y0 j := by
    intro j
    by_cases hj : f''.base w'' ∈ B''.basicOpen (c''.u j)
    · exact (hy0zero j hj).ge
    · exact (hy0pos j hj).le
  have hy0supp : ∀ j, f''.base w'' ∈ B''.basicOpen (c''.u j) → y0 j = 0 := hy0zero
  have key : ∀ Cs ∈ 𝒞, L y0 ∈ Cs → ∀ y : Fin c''.r → ℝ, (∀ j, 0 ≤ y j) →
      (∀ j, f''.base w'' ∈ B''.basicOpen (c''.u j) → y j = 0) → L y ∈ Cs := by
    intro Cs hCs hx0 y hy hysupp
    refine hAprop a haA Cs hCs
      {t | ∃ y' : Fin c''.r → ℝ, (∀ j, 0 ≤ y' j) ∧
        (∀ j, f''.base w'' ∈ B''.basicOpen (c''.u j) → y' j = 0) ∧ L y' = t} ?_
      (L y0) ⟨y0, hy0nn, hy0supp, rfl⟩ hx0 ?_ ⟨y, hy, hysupp, rfl⟩
    · rintro _ ⟨y', hy', hy's, rfl⟩ a' ha'
      exact hnormal y' hy' hy's a' ha'
    · rintro _ ⟨y', hy', hy's, rfl⟩
      obtain ⟨δ, hδ, hδ'⟩ := FlattenAux.exists_delta y0 y' hy0nn hy' (fun j hj => by
        by_contra hne
        by_cases hb : f''.base w'' ∈ B''.basicOpen (c''.u j)
        · exact hne (hy's j hb)
        · exact (hy0pos j hb).ne' hj)
      refine ⟨δ, hδ, y0 - δ • (y' - y0), fun j => ?_, fun j hj => ?_, ?_⟩
      · simpa using hδ' j
      · simp [hy0supp j hj, hy's j hj]
      · rw [map_sub, map_smul, map_sub]
  have hmemC := fun y hy hys => key _ (hcone ι hinj) ⟨s0, hs0nn, hs0face, by
    rw [hL]
    congr 1
    funext i
    exact hs0θ i.1⟩ y hy hys
  have hC : ∀ y : Fin c''.r → ℝ, (∀ j, 0 ≤ y j) →
      (∀ j, f''.base w'' ∈ B''.basicOpen (c''.u j) → y j = 0) →
      ∃ s : Algebra.GrothendieckAddGroup c.Q →+ ℝ,
        (∀ q : c.Q, 0 ≤ s (Algebra.GrothendieckAddGroup.of q)) ∧
        (∀ q : c.Q,
          (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).base x ∈
            (Spec (.of (AddMonoidAlgebra k c.Q))).basicOpen
              ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
                (AddMonoidAlgebra.of' k c.Q q)) →
          s (Algebra.GrothendieckAddGroup.of q) = 0) ∧
        ∀ i : Fin c.r, s (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single ⟨i⟩ 1))) =
          ∑ j : Fin c''.r, (ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩ : ℝ) * y j := by
    intro y hy hysupp
    obtain ⟨s, hsnn, hsface, hseq⟩ := hmemC y hy hysupp
    refine ⟨s, hsnn, hsface, fun i => ?_⟩
    by_cases hi : f.base (g.base w'') ∈ B.zeroLocus {c.u i}
    · have := congrFun hseq (ι ⟨i, hi⟩)
      rw [hinj.extend_apply, hL, hinj.extend_apply] at this
      exact this
    · rw [hvan s hsnn hsface i hi]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : f''.base w'' ∈ B''.basicOpen (c''.u j)
      · rw [hysupp j hj, mul_zero]
      · rw [hexp i hi j hj]
        simp
  obtain ⟨c₀, -, -, -, -, -, hex, -⟩ :=
    ToroidalChartOverBase.exists_isExact_sharpChartOverBase_of_cone_subset hβ hbc c x hx c''
      hV ϑ ε ι'' γ hu hι'' hsat₁ hsat₂ hsat₃ hγ hχ hC
  exact ⟨c₀, hex⟩

end MMP
