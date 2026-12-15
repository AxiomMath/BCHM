module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChart
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealChartModel
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheafChartAux
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TransformPullback
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealDerivation
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealChart

/-!
# The strict transform of a submanifold is the cobordant blow-up of the submanifold

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field of characteristic zero
(`IsLogSmoothOver`), `J = K^{1/d}` a centre on `W` (`IsToroidalCentre`) and `σ : W' → W` its
cobordant blow-up with exceptional coordinate `s` (`IsCobordantBlowup`). Let `H ⊆ W` be a
`B`-submanifold (`IsSubmanifoldOverBase`) with `𝓘_H ⊆ J_1` (`IsAdmissibleFor K d 𝓘_H 1`), and
`H' = V(s^{-1} 𝓘_H 𝒪_{W'})` its strict transform (`cobordantStrictTransform`), a `B`-submanifold of
`W'` by `IsSubmanifoldOverBase.cobordantStrictTransform`. Then `σ` restricts to a morphism
`σ_H : H' → H`, the action of `𝔾ₘ` on `W'` restricts to `H'`, and `σ_H` is the cobordant blow-up of
`H` along the restricted centre `(K 𝒪_H, d)` (a centre on `H` by
`IsToroidalCentre.subscheme_of_isSubmanifoldOverBase`), with exceptional coordinate the restriction
of `s`. The boundary `(σ_H⁻¹(D_H) ∪ V(s|_{H'}))_red` of this blow-up is the boundary
`D_{H'} = (D_{W'} ∩ H')_red` of `H'` as a submanifold of `W'`.

## Main results

* `IsSubmanifoldOverBase.exists_isCobordantBlowup_cobordantStrictTransform`: the strict transform
  `H'`, with the restricted projection, action and exceptional coordinate, is the cobordant blow-up
  of `H` along `(K 𝒪_H)^{1/d}`, and the boundaries agree.

## Implementation notes

* `IsCobordantBlowup` characterises the cobordant blow-up up to unique isomorphism over the base
  compatible with the exceptional coordinate and the action. So "`H'` is isomorphic over `H`,
  `𝔾ₘ`-equivariantly and compatibly with `s`, to the cobordant blow-up of `H`" is expressed by
  asserting that the restriction `σ_H` of `σ`, with the restricted action and the restriction of
  `s` to `H'`, satisfies `IsCobordantBlowup`.
* The submanifolds are given by their ideal sheaves, with underlying schemes `H.subscheme`,
  `H'.subscheme` and closed immersions `H.subschemeι`, `H'.subschemeι`. The restriction `σ_H` is
  asserted to exist, by the equation `σ_H ≫ H.subschemeι = H'.subschemeι ≫ σ`, which determines
  it. The structure morphism `f σ|_{H'}` is then `σ_H ≫ H.subschemeι ≫ f`.
* The restricted action is asserted to exist together with the equivariance of
  `H'.subschemeι`, which determines it.
* The boundaries are written by the formulas of `IsCobordantBlowup` and
  `IsToroidalCentre.subscheme_of_isSubmanifoldOverBase`: `D_H = (D_W ∩ H)_red`,
  `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` and `D_{H'} = (D_{W'} ∩ H')_red`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace StrictTransformBlowupAux

/-- If `i : X₁ ⟶ X` is a monomorphism over `S` and the action of `G` on `X` restricts along `i`
to a morphism `a'`, then `X₁` carries the induced action, with smul `a'`. -/
private theorem exists_modObj_of_mono {S : Scheme.{u}} (G X X₁ : Over S) [MonObj G] [ModObj G X]
    (i : X₁.left ⟶ X.left) [Mono i] (hi : i ≫ X.hom = X₁.hom)
    (a' : (G ⊗ X₁).left ⟶ X₁.left)
    (ha : a' ≫ i = ((G ◁ Over.homMk i hi) ≫ ModObj.smul (M := G) (X := X)).left) :
    ∃ _ : ModObj G X₁, (ModObj.smul (M := G) (X := X₁)).left = a' := by
  let γ : X₁ ⟶ X := Over.homMk i hi
  let sm : G ⊗ X₁ ⟶ X₁ := Over.homMk a' (by
    rw [← hi, ← Category.assoc, ha]
    exact Over.w ((G ◁ γ) ≫ ModObj.smul (M := G) (X := X)))
  have e1 : sm ≫ γ = (G ◁ γ) ≫ ModObj.smul (M := G) (X := X) := by
    ext
    simpa [sm, γ] using ha
  have hext : ∀ {Z : Over S} (F F' : Z ⟶ X₁), F ≫ γ = F' ≫ γ → F = F' := by
    intro Z F F' h
    ext
    rw [← cancel_mono i]
    simpa [γ] using congrArg Over.Hom.left h
  refine ⟨ModObj.mk sm ?_ ?_, rfl⟩
  · change (MonObj.one (X := G) ▷ X₁) ≫ sm = (λ_ X₁).hom
    apply hext
    have h1 : (MonObj.one (X := G) ▷ X) ≫ ModObj.smul (M := G) (X := X) = (λ_ X).hom :=
      ModObj.one_smul X
    rw [Category.assoc, e1, ← whisker_exchange_assoc, h1]
    exact leftUnitor_naturality γ
  · change (MonObj.mul (X := G) ▷ X₁) ≫ sm = (α_ G G X₁).hom ≫ (G ◁ sm) ≫ sm
    have h1 : (MonObj.mul (X := G) ▷ X) ≫ ModObj.smul (M := G) (X := X) =
        (α_ G G X).hom ≫ (G ◁ ModObj.smul (M := G) (X := X)) ≫ ModObj.smul (M := G) (X := X) :=
      ModObj.mul_smul X
    apply hext
    rw [Category.assoc, e1, ← whisker_exchange_assoc, h1]
    simp only [Category.assoc]
    rw [e1, ← Category.assoc (G ◁ sm), ← whiskerLeft_comp, e1, whiskerLeft_comp,
      associator_naturality_right_assoc]
    simp

private theorem whiskerLeft_left_comp_snd_left {S : Scheme.{u}} (G : Over S) {X₁ X : Over S}
    (γ : X₁ ⟶ X) : (G ◁ γ).left ≫ (snd G X).left = (snd G X₁).left ≫ γ.left := by
  have := congrArg Over.Hom.left (whiskerLeft_snd G γ)
  simpa using this

private theorem smul_comp_of_restrict {S : Scheme.{u}} {W V : Scheme.{u}} (G X X₁ : Over S)
    [MonObj G] [ModObj G X] [ModObj G X₁] (ι : X₁.left ⟶ X.left) (hi : ι ≫ X.hom = X₁.hom)
    (σ : X.left ⟶ W) (σH : X₁.left ⟶ V) (ιH : V ⟶ W) [Mono ιH] (hσH : σH ≫ ιH = ι ≫ σ)
    (h1 : (ModObj.smul (M := G) (X := X₁)).left ≫ ι =
      ((G ◁ Over.homMk ι hi) ≫ ModObj.smul (M := G) (X := X)).left)
    (hσ : (ModObj.smul (M := G) (X := X)).left ≫ σ = (snd G X).left ≫ σ) :
    (ModObj.smul (M := G) (X := X₁)).left ≫ σH = (snd G X₁).left ≫ σH := by
  rw [← cancel_mono ιH, Category.assoc, hσH, ← Category.assoc, h1, Over.comp_left,
    Category.assoc, hσ, ← Category.assoc, whiskerLeft_left_comp_snd_left, Category.assoc,
    Category.assoc]
  exact congrArg _ hσH.symm

/-- The strict transform is invariant under two morphisms `a, pr : Z ⟶ W'` which agree after `σ`
and for which `a^* s = c · pr^* s` with `c` a unit. -/
private theorem comap_strict_eq_of_equivariant {W W' Z : Scheme.{u}} (σ : W' ⟶ W)
    (s : Γ(W', ⊤)) (H : W.IdealSheafData)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})))
    (hle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))
    (a pr : Z ⟶ W') (hinv : a ≫ σ = pr ≫ σ) (c : Γ(Z, ⊤)) (hc : IsUnit c)
    (hs : a.appTop s = c * pr.appTop s)
    (hEpr : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap pr)) :
    (cobordantStrictTransform σ s H).comap a = (cobordantStrictTransform σ s H).comap pr := by
  have hEa : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap a =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap pr := by
    rw [MarkedIdeal.comap_ofIdealTop_span_pow, MarkedIdeal.comap_ofIdealTop_span_pow, hs,
      pow_one, pow_one, Ideal.span_singleton_mul_left_unit hc]
  have hEa' : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap a) := hEa ▸ hEpr
  have hmul : Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}) *
      cobordantStrictTransform σ s H = H.comap σ := by
    show _ * Resolution.idealColon (H.comap σ) _ = _
    rw [MarkedIdeal.idealColon_eq_colon _ _ hE]
    exact mul_colon_eq_of_isEffectiveCartierDivisor _ _ hE hle
  refine StrictTransformAux.strict_comap_eq σ s H hE hle a hEa' _ ?_
  rw [hinv, hEa, Scheme.IdealSheafData.comap_comp, ← hmul,
    Helpers_lem_tsr_snc_monomial_ideal_chart.comap_mul_aux]

private theorem exists_fin_sum_of_mem_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) {x : S} (hx : x ∈ I.map (algebraMap R S)) :
    ∃ (m : ℕ) (i : Fin m → R) (s : Fin m → S), (∀ p, i p ∈ I) ∧
      x = ∑ p, s p • (algebraMap R S) (i p) := by
  have h1 : x ∈ Ideal.span (algebraMap R S '' (I : Set R)) := hx
  obtain ⟨m, c, a, hs⟩ := Submodule.mem_span_set'.1 h1
  refine ⟨m, fun p => (a p).2.choose, c, fun p => (a p).2.choose_spec.1, ?_⟩
  rw [← hs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [(a p).2.choose_spec.2]

/-- Extension of ideals along a flat ring map commutes with finite intersections. -/
private theorem ideal_map_inf_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I J : Ideal R) :
    (I ⊓ J).map (algebraMap R S) = I.map (algebraMap R S) ⊓ J.map (algebraMap R S) := by
  refine le_antisymm (Ideal.map_inf_le _) fun x hx => ?_
  obtain ⟨hxI, hxJ⟩ := hx
  obtain ⟨m, i, s, hi, hs⟩ := exists_fin_sum_of_mem_map I hxI
  obtain ⟨n, j, t, hj, ht⟩ := exists_fin_sum_of_mem_map J hxJ
  let f : Fin m ⊕ Fin n → R := Sum.elim i (fun q => - j q)
  let y : Fin m ⊕ Fin n → S := Sum.elim s t
  have e1 : ∑ p, i p • s p = x := by
    rw [hs]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Algebra.smul_def, smul_eq_mul, mul_comm]
  have e2 : ∑ q, j q • t q = x := by
    rw [ht]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Algebra.smul_def, smul_eq_mul, mul_comm]
  have hrel : ∑ c, f c • y c = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [f, y, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
    rw [e1, e2, add_neg_cancel]
  obtain ⟨k, a, y', hy, hr⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := R) (M := S) (f := f) (x := y) hrel
  have hrI : ∀ l, ∑ p, i p * a (Sum.inl p) l ∈ I := fun l =>
    Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (hi p)
  have hrJ : ∀ l, ∑ p, i p * a (Sum.inl p) l ∈ J := by
    intro l
    have := hr l
    rw [Fintype.sum_sum_type] at this
    simp only [f, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at this
    have h2 : ∑ p, i p * a (Sum.inl p) l = ∑ q, j q * a (Sum.inr q) l := by
      linear_combination this
    rw [h2]
    exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_right _ _ (hj q)
  have hx : x = ∑ l, (algebraMap R S (∑ p, i p * a (Sum.inl p) l)) * y' l := by
    rw [← e1]
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := hy (Sum.inl p)
    simp only [y, Sum.elim_inl] at this
    rw [this, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul]
  rw [hx]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ ⟨hrI l, hrJ l⟩)

/-- Inverse images of ideal sheaves along a flat morphism commute with finite intersections. -/
private theorem comap_inf_flat {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] (I J : X.IdealSheafData) :
    (I ⊓ J).comap g = I.comap g ⊓ J.comap g := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {V : Y.affineOpens // ∃ U : X.affineOpens, V.1 ≤ g ⁻¹ᵁ U.1}) (fun V => V.1) ?_ ?_
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := g x) (U := (⊤ : X.Opens)) trivial
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := g ⁻¹ᵁ U) hxU
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, hVU⟩
    show ((I ⊓ J).comap g).ideal V = (I.comap g).ideal V ⊓ (J.comap g).ideal V
    rw [Stacks.IdealSheaf.ideal_comap_appLE _ g U V hVU,
      Stacks.IdealSheaf.ideal_comap_appLE _ g U V hVU,
      Stacks.IdealSheaf.ideal_comap_appLE _ g U V hVU]
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (g.appLE U.1 V.1 hVU).hom.toAlgebra
    haveI : Module.Flat Γ(X, U.1) Γ(Y, V.1) :=
      HasRingHomProperty.appLE @Flat g inferInstance U V hVU
    exact ideal_map_inf_of_flat (I.ideal U) (J.ideal U)

section Model

variable {R₀ : Type*} [CommRing R₀] {σ : Type*} [DecidableEq σ]

/-- Polynomials all of whose monomials have degree `≥ k`. -/
private noncomputable def degGe (k : ℕ) : Ideal (MvPolynomial σ R₀) where
  carrier := {p | ∀ m, p.coeff m ≠ 0 → k ≤ m.degree}
  add_mem' {p q} hp hq m hm := by
    by_contra hlt
    apply hm
    rw [MvPolynomial.coeff_add, show p.coeff m = 0 from by_contra fun h => hlt (hp m h),
      show q.coeff m = 0 from by_contra fun h => hlt (hq m h), add_zero]
  zero_mem' m hm := by simp at hm
  smul_mem' r p hp m hm := by
    rw [smul_eq_mul, MvPolynomial.coeff_mul] at hm
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : p.coeff x.2 ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have := hp _ h2
    rw [← hx, map_add]
    omega

private theorem span_X_pow_le (n : ℕ) :
    (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R₀))) ^ n ≤ degGe n := by
  induction n with
  | zero => intro p _ m _; exact Nat.zero_le _
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    have hb' : b ∈ degGe 1 := by
      refine (Ideal.span_le.2 ?_) hb
      rintro _ ⟨i, rfl⟩ m hm
      rw [MvPolynomial.coeff_X'] at hm
      split_ifs at hm with h
      · rw [← h]; simp
      · exact absurd rfl hm
    intro m hm
    rw [MvPolynomial.coeff_mul] at hm
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : a.coeff x.1 ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have h2 : b.coeff x.2 ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have := ih ha x.1 h1
    have := hb' x.2 h2
    rw [← hx, map_add]
    omega

private theorem monomial_one_mem_pow (m : σ →₀ ℕ) :
    (MvPolynomial.monomial m (1 : R₀)) ∈
      (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R₀))) ^ m.degree := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i a m' hi ha ih =>
    have h1 : MvPolynomial.monomial (Finsupp.single i a + m') (1 : R₀) =
        MvPolynomial.X i ^ a * MvPolynomial.monomial m' 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    have hX : (MvPolynomial.X i : MvPolynomial σ R₀) ∈
        Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R₀)) :=
      Ideal.subset_span ⟨i, rfl⟩
    rw [h1, map_add, Finsupp.degree_single, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hX a) ih

/-- Polynomials whose coefficient at `m` lies in `𝔫 (e - |m|)`. -/
private noncomputable def coeffIdeal (𝔫 : ℕ → Ideal R₀) (hanti : Antitone 𝔫) (e : ℕ) :
    Ideal (MvPolynomial σ R₀) where
  carrier := {p | ∀ m, p.coeff m ∈ 𝔫 (e - m.degree)}
  add_mem' {p q} hp hq m := by
    rw [MvPolynomial.coeff_add]; exact Ideal.add_mem _ (hp m) (hq m)
  zero_mem' m := by simp
  smul_mem' r p hp m := by
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    refine Ideal.sum_mem _ fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine Ideal.mul_mem_left _ _ (hanti ?_ (hp x.2))
    rw [← hx, map_add]
    omega

/-- The ideal `∑_{j ≤ e} 𝔫_j Z^{e-j}` of a polynomial ring, `Z = (X_i)_i`. -/
private noncomputable def sumIdeal (𝔫 : ℕ → Ideal R₀) (e : ℕ) : Ideal (MvPolynomial σ R₀) :=
  ∑ j ∈ Finset.range (e + 1), (𝔫 j).map (MvPolynomial.C : R₀ →+* MvPolynomial σ R₀) *
    (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R₀))) ^ (e - j)

private theorem sumIdeal_le (𝔫 : ℕ → Ideal R₀) (hanti : Antitone 𝔫) (e : ℕ) :
    sumIdeal (σ := σ) 𝔫 e ≤ coeffIdeal 𝔫 hanti e := by
  refine Finset.sum_induction _ (fun I : Ideal (MvPolynomial σ R₀) => I ≤ coeffIdeal 𝔫 hanti e)
    (fun a b ha hb => sup_le ha hb) bot_le fun j hj => ?_
  refine Ideal.mul_le.2 fun a ha b hb m => ?_
  rw [MvPolynomial.coeff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h0 : b.coeff x.2 = 0
  · rw [h0, mul_zero]; exact Ideal.zero_mem _
  have h1 := span_X_pow_le (σ := σ) (R₀ := R₀) _ hb x.2 h0
  have h2 : a.coeff x.1 ∈ 𝔫 j := MvPolynomial.mem_map_C_iff.1 ha x.1
  refine Ideal.mul_mem_right _ _ (hanti ?_ h2)
  rw [← hx, map_add]
  omega

private theorem le_sumIdeal (𝔫 : ℕ → Ideal R₀) (hanti : Antitone 𝔫) (e : ℕ) :
    coeffIdeal 𝔫 hanti e ≤ sumIdeal (σ := σ) 𝔫 e := by
  intro p hp
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem _ fun v hv => ?_
  have hc := hp v
  have hj : e - v.degree ∈ Finset.range (e + 1) := Finset.mem_range.2 (by omega)
  have : MvPolynomial.monomial v (p.coeff v) =
      MvPolynomial.C (p.coeff v) * MvPolynomial.monomial v (1 : R₀) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [this]
  have hmem : MvPolynomial.C (p.coeff v) * MvPolynomial.monomial v (1 : R₀) ∈
      (𝔫 (e - v.degree)).map (MvPolynomial.C : R₀ →+* MvPolynomial σ R₀) *
        (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R₀))) ^ (e - (e - v.degree)) :=
    Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hc)
      (Ideal.pow_le_pow_right (by omega) (monomial_one_mem_pow v))
  exact Finset.single_le_sum (f := fun j => (𝔫 j).map (MvPolynomial.C : R₀ →+* MvPolynomial σ R₀) *
    (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R₀))) ^ (e - j))
    (fun _ _ => bot_le) hj hmem

private theorem inf_le_mul_coeffIdeal (𝔫 : ℕ → Ideal R₀) (hanti : Antitone 𝔫) (s : Set σ)
    (e : ℕ) :
    coeffIdeal (σ := σ) 𝔫 hanti (e + 1) ⊓ Ideal.span (MvPolynomial.X '' s) ≤
      Ideal.span (MvPolynomial.X '' s) * coeffIdeal 𝔫 hanti e := by
  rintro p ⟨hp, hps⟩
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem _ fun v hv => ?_
  obtain ⟨i, his, hvi⟩ := MvPolynomial.mem_ideal_span_X_image.1 hps v hv
  have hle : Finsupp.single i 1 ≤ v := by
    rw [Finsupp.single_le_iff]; omega
  have hw : Finsupp.single i 1 + (v - Finsupp.single i 1) = v := add_tsub_cancel_of_le hle
  have hv1 : MvPolynomial.monomial v (p.coeff v) =
      MvPolynomial.X i * MvPolynomial.monomial (v - Finsupp.single i 1) (p.coeff v) := by
    rw [show (MvPolynomial.X i : MvPolynomial σ R₀) =
        MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl, MvPolynomial.monomial_mul,
      one_mul, hw]
  rw [hv1]
  refine Ideal.mul_mem_mul (Ideal.subset_span ⟨i, his, rfl⟩) ?_
  intro m
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hm
  · subst hm
    have h1 := hp v
    have hdeg : v.degree = (v - Finsupp.single i 1).degree + 1 := by
      conv_lhs => rw [← hw]
      rw [map_add, Finsupp.degree_single]; omega
    have : e + 1 - v.degree = e - (v - Finsupp.single i 1).degree := by omega
    rwa [this] at h1
  · exact Ideal.zero_mem _

/-- **The polynomial model of `J_e ∩ H = H · J_{e-1}`.** -/
private theorem sumIdeal_inf_le (𝔫 : ℕ → Ideal R₀) (hanti : Antitone 𝔫) (s : Set σ) (e : ℕ) :
    sumIdeal (σ := σ) 𝔫 (e + 1) ⊓ Ideal.span (MvPolynomial.X '' s) ≤
      Ideal.span (MvPolynomial.X '' s) * sumIdeal 𝔫 e :=
  (inf_le_inf_right _ (sumIdeal_le 𝔫 hanti (e + 1))).trans
    ((inf_le_mul_coeffIdeal 𝔫 hanti s e).trans
      (Ideal.mul_mono_right (le_sumIdeal 𝔫 hanti e)))

end Model

private theorem ideal_finset_sum {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (∑ i ∈ s, I i).ideal U = ∑ i ∈ s, (I i).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact congrFun (Scheme.IdealSheafData.ideal_bot (X := X)) U
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact congrFun (Scheme.IdealSheafData.ideal_sup (I := I a) (J := ∑ i ∈ s, I i)) U

private theorem top_le_of_ideal_top_le {X : Scheme.{u}} [IsAffine X] {I J : X.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top X⟩ ≤ J.ideal ⟨⊤, isAffineOpen_top X⟩) : I ≤ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [← Scheme.IdealSheafData.map_ideal (I := I) (U := U) (V := ⟨⊤, isAffineOpen_top X⟩)
      (le_top : (U : X.Opens) ≤ ⊤),
    ← Scheme.IdealSheafData.map_ideal (I := J) (U := U) (V := ⟨⊤, isAffineOpen_top X⟩)
      (le_top : (U : X.Opens) ≤ ⊤)]
  exact Ideal.map_mono h

private theorem map_inf_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (A B : Ideal R) : Ideal.map e (A ⊓ B) = Ideal.map e A ⊓ Ideal.map e B := by
  have hb : Function.Bijective e := e.bijective
  have := Ideal.map_inf_comap_of_surjective e hb.2 (Ideal.map e A) (Ideal.map e B)
  rwa [Ideal.comap_map_of_bijective e hb, Ideal.comap_map_of_bijective e hb] at this

private theorem ideal_top_ofIdealTop_span_range {R : Type u} [CommRing R] {ι : Type*}
    (v : ι → R) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i =>
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (v i)))).ideal ⟨⊤, isAffineOpen_top _⟩ =
    Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (Ideal.span (Set.range v)) := by
  rw [ideal_ofIdealTop_top', Ideal.map_span, ← Set.range_comp]
  rfl

private theorem ideal_top_comap_specMap {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
    (Φ : R₀ →+* R₁) (J : (Spec (CommRingCat.of R₀)).IdealSheafData) :
    (J.comap (Spec.map (CommRingCat.ofHom Φ))).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R₁)).inv.hom (Ideal.map Φ
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R₀)).hom.hom
          (J.ideal ⟨⊤, isAffineOpen_top _⟩))) := by
  rw [Stacks.IdealSheaf.ideal_comap_appLE J _ ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩
    le_top, Ideal.map_map, Ideal.map_map]
  congr 1
  refine RingHom.ext fun x => ?_
  have h := appTop_specMap_inv Φ ((Scheme.ΓSpecIso (CommRingCat.of R₀)).hom.hom x)
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of R₀)).inv.hom
      ((Scheme.ΓSpecIso (CommRingCat.of R₀)).hom.hom x) = x := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
  rw [h2] at h
  exact h

private theorem sheaf_top_mul {X : Scheme.{u}} (I : X.IdealSheafData) : ⊤ * I = I := by
  rw [show (⊤ : X.IdealSheafData) = 1 from rfl, one_mul]

private theorem sheaf_mul_top {X : Scheme.{u}} (I : X.IdealSheafData) : I * ⊤ = I := by
  rw [show (⊤ : X.IdealSheafData) = 1 from rfl, mul_one]

/-- **The model inequality on `Spec R₀[z_1, …, z_n]`.** For an antitone family `J_j` of ideal
sheaves on `Spec R₀`, `∑_{j ≤ e+1} J_j 𝒪 · Z^{e+1-j} ∩ (z_1, …, z_l) ⊆ (z_1, …, z_l) ·
∑_{j ≤ e} J_j 𝒪 · Z^{e-j}`. -/
private theorem model_sum_ineq {R₀ : Type u} [CommRing R₀]
    (Jn : ℕ → (Spec (CommRingCat.of R₀)).IdealSheafData) (hJ : Antitone Jn) (n l : ℕ)
    (hl : l ≤ n) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1 + 1),
        (Jn j).comap (Spec.map (CommRingCat.ofHom
          (algebraMap R₀ (MvPolynomial (Fin n) R₀)))) *
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin n =>
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R₀))).inv
            (MvPolynomial.X i))) ^ (e + 1 - j)) ⊓
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l =>
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R₀))).inv
          (MvPolynomial.X (Fin.castLE hl i)))) ≤
    Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l =>
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R₀))).inv
          (MvPolynomial.X (Fin.castLE hl i)))) *
      ∑ j ∈ Finset.range (e + 1),
        (Jn j).comap (Spec.map (CommRingCat.ofHom
          (algebraMap R₀ (MvPolynomial (Fin n) R₀)))) *
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin n =>
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R₀))).inv
            (MvPolynomial.X i))) ^ (e - j) := by
  apply top_le_of_ideal_top_le
  set φ₁ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R₀))).inv.hom with hφ₁
  let 𝔫 : ℕ → Ideal R₀ := fun j => Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R₀)).hom.hom
    ((Jn j).ideal ⟨⊤, isAffineOpen_top _⟩)
  have h𝔫 : Antitone 𝔫 := fun a b hab =>
    Ideal.map_mono (Scheme.IdealSheafData.le_def.1 (hJ hab) ⟨⊤, isAffineOpen_top _⟩)
  have hN : ∀ j, ((Jn j).comap (Spec.map (CommRingCat.ofHom
      (algebraMap R₀ (MvPolynomial (Fin n) R₀))))).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map φ₁ (Ideal.map (MvPolynomial.C : R₀ →+* MvPolynomial (Fin n) R₀) (𝔫 j)) :=
    fun j => ideal_top_comap_specMap (algebraMap R₀ (MvPolynomial (Fin n) R₀)) (Jn j)
  have hZ := ideal_top_ofIdealTop_span_range (R := MvPolynomial (Fin n) R₀)
    (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R₀)
  have hH := ideal_top_ofIdealTop_span_range (R := MvPolynomial (Fin n) R₀)
    (fun i : Fin l => (MvPolynomial.X (Fin.castLE hl i) : MvPolynomial (Fin n) R₀))
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1),
        (Jn j).comap (Spec.map (CommRingCat.ofHom
          (algebraMap R₀ (MvPolynomial (Fin n) R₀)))) *
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin n =>
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R₀))).inv
            (MvPolynomial.X i))) ^ (m - j)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map φ₁ (sumIdeal (σ := Fin n) 𝔫 m) := by
    intro m
    rw [ideal_finset_sum]
    unfold sumIdeal
    rw [show ∀ s : Ideal (MvPolynomial (Fin n) R₀), Ideal.map φ₁ s = Ideal.mapHom φ₁ s from
      fun _ => rfl, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_pow,
      Pi.pow_apply, hN, hZ]
    simp only [Ideal.mapHom_apply, map_mul, map_pow]
    rfl
  let e₁ : MvPolynomial (Fin n) R₀ ≃+* Γ(Spec (CommRingCat.of (MvPolynomial (Fin n) R₀)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) R₀))).symm.commRingCatIsoToRingEquiv
  have he₁ : ∀ A : Ideal (MvPolynomial (Fin n) R₀), Ideal.map φ₁ A = Ideal.map e₁ A :=
    fun _ => rfl
  have hs : Set.range (fun i : Fin l => (MvPolynomial.X (Fin.castLE hl i) :
      MvPolynomial (Fin n) R₀)) = MvPolynomial.X '' {i : Fin n | i.val < l} := by
    ext z
    simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castLE hl i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, hi⟩, rfl⟩
  have key := sumIdeal_inf_le (σ := Fin n) 𝔫 h𝔫 {i : Fin n | i.val < l} e
  rw [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, Scheme.IdealSheafData.ideal_mul,
    Pi.mul_apply, hsum (e + 1), hsum e, hH, hs]
  have key' := Ideal.map_mono (f := e₁) key
  rwa [map_inf_equiv, Ideal.map_mul] at key'

/-- The inverse image of an ideal sheaf under the inclusion of an open set missing its support is
the unit ideal. -/
private theorem comap_open_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) (Y : X.Opens)
    (hY : ∀ x ∈ Y, x ∉ I.support) : I.comap Y.ι = ⊤ := by
  refine eq_top_iff.2 (IdealSheafData.le_of_stalk_le _ _ fun y => ?_)
  have h : IdealSheafData.stalk I (Y.ι y) = ⊤ :=
    (IdealSheafData.stalk_eq_top_iff_notMem_support I _).2 (hY (Y.ι y) y.2)
  rw [IdealSheafData.stalk_comap, h, Ideal.map_top]
  exact le_top

set_option maxHeartbeats 1600000 in
/-- In an adapted chart, `J_{e+1} ∩ H ⊆ H · J_e` after inverse image. -/
private theorem exists_chart_inf_le {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) {H : W.IdealSheafData} {l : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H l) (hHK : H ≤ weightedSectionIdeal K d 1)
    (h : H.subscheme) (hhK : H.subschemeι.base h ∈ K.support) (e : ℕ) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ W) (_ : Flat φ) (y : U), φ y = H.subschemeι.base h ∧
      (weightedSectionIdeal K d (e + 1) ⊓ H).comap φ ≤
        (H * weightedSectionIdeal K d e).comap φ := by
  have hd := hK.pos
  obtain ⟨c, n, hn, r, q, hl, -, hadapt, hideal, -⟩ :=
    IsToroidalCentre.exists_adapted_subscheme_of_isSubmanifoldOverBase hW hK hH hHK h hhK
  haveI := c.isBaseChart.smooth
  haveI := c.etale_φ
  haveI := c.etale_ψ
  obtain ⟨y, hy⟩ := c.mem_range
  refine ⟨c.U, c.φ, inferInstance, y, hy, ?_⟩
  have hmodel := c.comap_weightedSectionIdeal_eq_comap_model K hd hn q
  dsimp only at hmodel
  have h2 := hmodel hadapt
  let uV : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
    c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
          Γ(c.V.toScheme, ⊤))
  let θA := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
  let prQ : 𝔸(ULift.{u} (Fin c.m); pullback uV θA) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
    (𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ pullback uV θA) ≫ pullback.snd uV θA
  let φρ : MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q) →+* Γ(c.U, ⊤) :=
    MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv ≫ (c.ψ ≫ prQ).appTop).hom
      fun i ↦ c.ψ.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)
  have hρ : Smooth (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)) := by
    have key := smooth_toSpecΓ_comp_eval₂_coord
      (R := CommRingCat.of (AddMonoidAlgebra k c.Q)) (pP := pullback.snd _ _) (g := prQ) rfl
      (n := ULift.{u} (Fin n)) (fun i => ⟨Fin.castLE hn i.down⟩)
      (fun i j h => by
        have := congrArg (fun x : ULift.{u} (Fin c.m) => x.down) h
        exact congrArg ULift.up (Fin.castLE_injective hn this)) c.ψ
    let rn : MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q) →+*
        MvPolynomial (ULift.{u} (Fin n)) (AddMonoidAlgebra k c.Q) :=
      (MvPolynomial.renameEquiv (AddMonoidAlgebra k c.Q) Equiv.ulift.symm).toRingEquiv.toRingHom
    have hφ : CommRingCat.ofHom φρ = CommRingCat.ofHom rn ≫ CommRingCat.ofHom
        (MvPolynomial.eval₂Hom
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv ≫
            (c.ψ ≫ prQ).appTop).hom
          fun i : ULift.{u} (Fin n) ↦ c.ψ.appTop
            (AffineSpace.coord _ (⟨Fin.castLE hn i.down⟩ : ULift.{u} (Fin c.m)))) := by
      apply CommRingCat.hom_ext
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [rn, φρ]
      · simp only [rn, φρ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          AlgEquiv.toRingEquiv_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Equiv.ulift_symm_apply]
    have hrn : Smooth (Spec.map (CommRingCat.ofHom rn)) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.Smooth.of_bijective (MvPolynomial.renameEquiv _ Equiv.ulift.symm).bijective
    rw [hφ, Spec.map_comp, ← Category.assoc]
    infer_instance
  haveI := hρ
  have hkey : ∀ x, (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)).appTop
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom x) =
        φρ x := by
    intro x
    have h := congrArg (fun g => g.hom x)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φρ))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    erw [← h]
    rw [Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply]
    exact congrArg (fun g => g.hom (φρ x)) (Iso.inv_hom_id (Scheme.ΓSpecIso Γ(c.U, ⊤)))
  have hX : ∀ i : Fin n, φρ (MvPolynomial.X i) =
      c.ψ.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩) :=
    fun i => MvPolynomial.eval₂Hom_X' _ _ _
  have hX' : ∀ i : Fin l, φρ (MvPolynomial.X (Fin.castLE hl i)) =
      c.ψ.appTop (AffineSpace.coord _ ⟨Fin.castLE (hl.trans hn) i⟩) := fun i => hX _
  have hH' : H.comap c.φ = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l =>
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv
        (MvPolynomial.X (Fin.castLE (hl) i))))).comap
      (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)) := by
    rw [hideal, StrictTransformAux.comap_ofIdealTop_span_set]
    refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
    ext z
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, (hkey _).trans (hX' i)⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, ((hkey _).trans (hX' i)).symm⟩
  have hanti : Antitone (fun j : ℕ => weightedSectionIdeal
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun j : Fin r =>
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.single (q j) 1))))
      d (j : ℤ)) := fun a b hab =>
    (weightedSectionIdeal_mul_le_and_antitone _ d).2 (Int.ofNat_le.2 hab)
  have hmod : weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop ((Ideal.span
        (Set.range (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n)
          (AddMonoidAlgebra k c.Q)) ^ d) ∪
          Set.range fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k c.Q (q j)))).map
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom)) d
        ((e : ℤ) + 1) ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l =>
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv
        (MvPolynomial.X (Fin.castLE (hl) i)))) ≤
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l =>
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv
        (MvPolynomial.X (Fin.castLE (hl) i)))) *
      weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop ((Ideal.span
        (Set.range (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n)
          (AddMonoidAlgebra k c.Q)) ^ d) ∪
          Set.range fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k c.Q (q j)))).map
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom)) d
        (e : ℤ) := by
    rw [show ((e : ℤ) + 1) = ((e + 1 : ℕ) : ℤ) by push_cast; rfl, model_eq q hd (e + 1),
      model_eq q hd e]
    exact model_sum_ineq _ hanti n l hl e
  have h2' : ∀ e : ℤ, (weightedSectionIdeal K d e).comap c.φ =
      (weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop ((Ideal.span
        (Set.range (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n)
          (AddMonoidAlgebra k c.Q)) ^ d) ∪
          Set.range fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k c.Q (q j)))).map
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom)) d e).comap
        (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ)) := h2
  clear h2 hmodel hkey
  generalize c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φρ) = ρ at h2' hH' hρ
  generalize weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop ((Ideal.span
        (Set.range (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n)
          (AddMonoidAlgebra k c.Q)) ^ d) ∪
          Set.range fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k c.Q (q j)))).map
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv.hom)) d =
    J₁ at h2' hmod
  generalize (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l =>
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) (AddMonoidAlgebra k c.Q)))).inv
        (MvPolynomial.X (Fin.castLE (hl) i))))) = H₁ at hH' hmod
  haveI : Smooth ρ := hρ
  rw [comap_inf_flat c.φ, Helpers_lem_tsr_snc_monomial_ideal_chart.comap_mul_aux,
    h2' ((e : ℤ) + 1), h2' (e : ℤ), hH', ← comap_inf_flat ρ,
    ← Helpers_lem_tsr_snc_monomial_ideal_chart.comap_mul_aux]
  exact Scheme.IdealSheafData.comap_mono ρ hmod

/-- **The ideal of sections of a centre meets a submanifold in `H · J_{e-1}`.** If the ideal
sheaf of the `B`-submanifold `H` lies in `J_1(K, d)`, then `J_{e+1}(K, d) ∩ H ⊆ H · J_e(K, d)`. -/
private theorem weightedSectionIdeal_inf_le_mul {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) {H : W.IdealSheafData} {l : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H l) (hHK : H ≤ weightedSectionIdeal K d 1) (e : ℕ) :
    weightedSectionIdeal K d (e + 1) ⊓ H ≤ H * weightedSectionIdeal K d e := by
  have hd := hK.pos
  refine IdealSheafData.le_of_stalk_le _ _ fun x => ?_
  by_cases hxK : x ∈ K.support
  · by_cases hxH : x ∈ H.support
    · have hx : x ∈ Set.range H.subschemeι.base := by
        rw [Scheme.IdealSheafData.range_subschemeι]; exact hxH
      obtain ⟨h, rfl⟩ := hx
      obtain ⟨U, φ, hφ, y, hy, hle⟩ := exists_chart_inf_le hW hK hH hHK h hxK e
      have := CbSecDerivAux.stalk_le_of_comap_le φ y hle
      rwa [hy] at this
    · let Y : W.Opens := H.support.compl
      have hY : ∀ z ∈ Y, z ∉ H.support := fun z hz => hz
      have h1 := comap_open_eq_top H Y hY
      have hle : (weightedSectionIdeal K d (e + 1) ⊓ H).comap Y.ι ≤
          (H * weightedSectionIdeal K d e).comap Y.ι := by
        rw [comap_inf_flat, Helpers_lem_tsr_snc_monomial_ideal_chart.comap_mul_aux, h1,
          sheaf_top_mul]
        exact inf_le_left.trans (Scheme.IdealSheafData.comap_mono _
          ((weightedSectionIdeal_mul_le_and_antitone K d).2 (by omega)))
      exact CbSecDerivAux.stalk_le_of_comap_le Y.ι (⟨x, hxH⟩ : Y) hle
  · let Y : W.Opens := K.support.compl
    have hY : ∀ z ∈ Y, z ∉ (weightedSectionIdeal K d e).support := by
      intro z hz
      rw [← IdealSheafData.stalk_eq_top_iff_notMem_support]
      exact CbSecDerivAux.stalk_weighted_eq_top K hd e hz
    have h1 := comap_open_eq_top _ Y hY
    have hle : (weightedSectionIdeal K d (e + 1) ⊓ H).comap Y.ι ≤
        (H * weightedSectionIdeal K d e).comap Y.ι := by
      rw [comap_inf_flat, Helpers_lem_tsr_snc_monomial_ideal_chart.comap_mul_aux, h1, sheaf_mul_top]
      exact inf_le_right
    exact CbSecDerivAux.stalk_le_of_comap_le Y.ι (⟨x, hxK⟩ : Y) hle

section RingLevel

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]}

/-- The map `A(J) → A(J R')` is surjective when `R → R'` is. -/
private theorem reesMap_surjective (hsurj : Function.Surjective (algebraMap R R'))
    (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') :
    Function.Surjective (reesMap hA hA') := by
  have key : ∀ n : ℤ, ∀ c : R', (C c * T n : R'[T;T⁻¹]) ∈ A' →
      ∃ a : A, ((reesMap hA hA' a : A') : R'[T;T⁻¹]) = C c * T n := by
    intro n c hc
    have hc' : c ∈ (J (-n)).map (algebraMap R R') := by
      have := (hA'.monomial_mem_iff c (-n)).1 (by simpa using hc)
      exact this
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hc'
    have hmem : (C g * T n : R[T;T⁻¹]) ∈ A := by
      have := (hA.monomial_mem_iff g (-n)).2 hg
      simpa using this
    exact ⟨⟨_, hmem⟩, by rw [reesMap_coe]; exact lmap_C_mul_T _ _ _⟩
  intro p
  have hmon : ∀ n : ℤ, ∃ a : A, ((reesMap hA hA' a : A') : R'[T;T⁻¹]) =
      C (p.1.coeff n) * T n := by
    intro n
    refine key n _ ?_
    have := (hA'.mem_iff p.1).1 p.2 (-n)
    have h2 := (hA'.monomial_mem_iff (p.1.coeff n) (-n)).2 (by simpa using this)
    simpa using h2
  choose a ha using hmon
  refine ⟨p.1.coeff.support.sum a, Subtype.ext ?_⟩
  have h := map_sum (reesMap hA hA') a p.1.coeff.support
  rw [h]
  change (p.1.coeff.support.sum fun n => reesMap hA hA' (a n) : A').1 = _
  rw [show (p.1.coeff.support.sum fun n => reesMap hA hA' (a n) : A').1 =
    p.1.coeff.support.sum fun n => (reesMap hA hA' (a n) : A').1 from map_sum A'.val _ _]
  conv_rhs => rw [eq_sum_monomials p.1]
  exact Finset.sum_congr rfl fun n _ => ha n

private theorem mem_ker_reesMap_iff (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') (p : A) :
    reesMap hA hA' p = 0 ↔ ∀ n, algebraMap R R' (p.1.coeff n) = 0 := by
  constructor
  · intro h n
    have h1 := congrArg (fun z : A' => (z : R'[T;T⁻¹]).coeff n) h
    simpa [reesMap_coe, lmap_coeff] using h1
  · intro h
    apply Subtype.ext
    apply LaurentPolynomial.ext
    intro n
    rw [reesMap_coe, lmap_coeff]
    simpa using h n

private theorem T_mul_mem_map (I : Ideal R) (hker : ∀ c, algebraMap R R' c = 0 ↔ c ∈ I)
    (hinf : ∀ e : ℤ, I ⊓ J e ≤ I * J (e - 1)) (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') (p : A)
    (hp : reesMap hA hA' p = 0) :
    (⟨T 1, hA.T_mem⟩ : A) * p ∈ I.map (algebraMap R A) := by
  have hcoeff := (mem_ker_reesMap_iff hA hA' p).1 hp
  have hz : ∀ n : ℤ, ∃ z : A, (z : R[T;T⁻¹]) = C (p.1.coeff n) * T (n + 1) ∧
      z ∈ I.map (algebraMap R A) := by
    intro n
    have hpI : p.1.coeff n ∈ I := (hker _).1 (hcoeff n)
    have hpJ : p.1.coeff n ∈ J (-n) := by
      have := (hA.mem_iff p.1).1 p.2 (-n)
      simpa using this
    have hmul := hinf (-n) ⟨hpI, hpJ⟩
    have key : ∀ c ∈ I * J (-n - 1), ∃ z : A, (z : R[T;T⁻¹]) = C c * T (n + 1) ∧
        z ∈ I.map (algebraMap R A) := by
      intro c hc
      refine Submodule.mul_induction_on hc (fun m hm g hg => ?_) (fun x y hx hy => ?_)
      · have hmem : (C g * T (n + 1) : R[T;T⁻¹]) ∈ A := by
          have := (hA.monomial_mem_iff g (-n - 1)).2 hg
          have e : -(-n - 1) = n + 1 := by ring
          rwa [e] at this
        refine ⟨algebraMap R A m * ⟨_, hmem⟩, ?_, Ideal.mul_mem_right _ _
          (Ideal.mem_map_of_mem _ hm)⟩
        rw [Subalgebra.coe_mul]
        change (C m : R[T;T⁻¹]) * _ = _
        rw [map_mul, mul_assoc]
      · obtain ⟨z₁, h₁, i₁⟩ := hx
        obtain ⟨z₂, h₂, i₂⟩ := hy
        exact ⟨z₁ + z₂, by rw [Subalgebra.coe_add, h₁, h₂, map_add, add_mul], add_mem i₁ i₂⟩
    exact key _ hmul
  choose z hz1 hz2 using hz
  have : (⟨T 1, hA.T_mem⟩ : A) * p = p.1.coeff.support.sum z := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul]
    have h1 : ((p.1.coeff.support.sum z : A) : R[T;T⁻¹]) =
        p.1.coeff.support.sum fun n => (z n : R[T;T⁻¹]) := map_sum A.val _ _
    rw [h1]
    change (T 1 : R[T;T⁻¹]) * p.1 = _
    conv_lhs => rw [eq_sum_monomials p.1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hz1, mul_left_comm, ← T_add, add_comm]
  rw [this]
  exact Ideal.sum_mem _ fun n _ => hz2 n

/-- The kernel of `A(J) → A(J R')` times `T` is the extension of the kernel ideal `I` of `R → R'`
(`I T^{-1} A` is the kernel). -/
private theorem ker_reesMap_mul_span_eq (I : Ideal R)
    (hker : ∀ c, algebraMap R R' c = 0 ↔ c ∈ I) (hI1 : I ≤ J 1)
    (hinf : ∀ e : ℤ, I ⊓ J e ≤ I * J (e - 1)) (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') :
    RingHom.ker (reesMap hA hA') * Ideal.span {(⟨T 1, hA.T_mem⟩ : A)} =
      I.map (algebraMap R A) := by
  apply le_antisymm
  · refine Ideal.mul_le.2 fun p hp x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have := T_mul_mem_map I hker hinf hA hA' p ((RingHom.mem_ker).1 hp)
    have e : p * (a * ⟨T 1, hA.T_mem⟩) = a * (⟨T 1, hA.T_mem⟩ * p) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ this
  · rw [Ideal.map_le_iff_le_comap]
    intro h hh
    have hp : (C h * T (-1) : R[T;T⁻¹]) ∈ A := by
      have := (hA.monomial_mem_iff h 1).2 (hI1 hh)
      simpa using this
    have hpk : (⟨_, hp⟩ : A) ∈ RingHom.ker (reesMap hA hA') := by
      rw [RingHom.mem_ker, mem_ker_reesMap_iff hA hA']
      intro n
      change algebraMap R R' ((C h * T (-1) : R[T;T⁻¹]).coeff n) = 0
      rw [coeff_C_mul_T₀]
      split_ifs
      · exact (hker h).2 hh
      · exact map_zero _
    have e : algebraMap R A h = ⟨_, hp⟩ * ⟨T 1, hA.T_mem⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul]
      change (C h : R[T;T⁻¹]) = _
      rw [mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one]
    rw [Ideal.mem_comap, e]
    exact Ideal.mul_mem_mul hpk (Ideal.mem_span_singleton_self _)

end RingLevel

section SpecIdeals

/-- Ideal sheaves on an affine scheme are determined by their ideals of global sections. -/
private theorem ext_of_isAffine {X : Scheme.{u}} [IsAffine X] {I J : X.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top X⟩ = J.ideal ⟨⊤, isAffineOpen_top X⟩) : I = J :=
  Scheme.IdealSheafData.equivOfIsAffine.injective
    ((Scheme.IdealSheafData.equivOfIsAffine_apply I).trans
      (h.trans (Scheme.IdealSheafData.equivOfIsAffine_apply J).symm))

/-- The ideal sheaf of `Spec A` attached to an ideal `𝔞` of `A`. -/
private noncomputable def idl {A : Type u} [CommRing A] (𝔞 : Ideal A) :
    (Spec (CommRingCat.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (𝔞.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)

private theorem idl_ideal_top {A : Type u} [CommRing A] (𝔞 : Ideal A) :
    (idl 𝔞).ideal ⟨⊤, isAffineOpen_top _⟩ = 𝔞.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
  ideal_ofIdealTop_top' _

private theorem idl_mul {A : Type u} [CommRing A] (𝔞 𝔟 : Ideal A) :
    idl (𝔞 * 𝔟) = idl 𝔞 * idl 𝔟 := by
  unfold idl
  rw [StrictTransformAux.ofIdealTop_mul, Ideal.map_mul]

private theorem idl_span {A : Type u} [CommRing A] (x : A) :
    idl (Ideal.span {x}) = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A)).inv x}) := by
  unfold idl
  rw [Ideal.map_span, Set.image_singleton]

private theorem comap_idl_specMap {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (𝔞 : Ideal A) :
    (idl 𝔞).comap (Spec.map (CommRingCat.ofHom Φ)) = idl (𝔞.map Φ) := by
  apply ext_of_isAffine
  rw [ideal_top_comap_specMap, idl_ideal_top, idl_ideal_top]
  have h : (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom 𝔞)) = 𝔞 := by
    rw [Ideal.map_map]
    have : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom = RingHom.id _ := by
      ext x
      simp
    rw [this, Ideal.map_id]
  rw [h]

private theorem isClosedImmersion_specMap {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (hΦ : Function.Surjective Φ) : IsClosedImmersion (Spec.map (CommRingCat.ofHom Φ)) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom Φ) hΦ

private theorem ker_specMap_eq_idl {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (hΦ : Function.Surjective Φ) :
    haveI := isClosedImmersion_specMap Φ hΦ
    (Spec.map (CommRingCat.ofHom Φ)).ker = idl (RingHom.ker Φ) := by
  haveI := isClosedImmersion_specMap Φ hΦ
  apply ext_of_isAffine
  rw [Scheme.Hom.ker_apply, idl_ideal_top]
  ext z
  obtain ⟨a, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv).2 z
  rw [RingHom.mem_ker]
  change (Spec.map (CommRingCat.ofHom Φ)).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = 0 ↔ _
  rw [appTop_specMap_inv]
  constructor
  · intro h
    have : Φ a = 0 := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv).1 (by rw [h]; exact (map_zero _).symm)
    exact Ideal.mem_map_of_mem _ this
  · intro h
    obtain ⟨x, hx, hxa⟩ := (Ideal.mem_map_iff_of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv).2).1 h
    have : x = a := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv).1 hxa
    subst this
    rw [(RingHom.mem_ker).1 hx, map_zero]

private theorem appLE_fromSpec' {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (h : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    Scheme.Hom.appLE hU.fromSpec U ⊤ h = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id _
  exact (congrArg (fun f => (Spec Γ(X, U)).presheaf.map f) (Subsingleton.elim _ (𝟙 _))).trans
    (CategoryTheory.Functor.map_id _ _)

private theorem comap_fromSpec_eq_idl {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (I : X.IdealSheafData) :
    I.comap hU.fromSpec = idl (I.ideal ⟨U, hU⟩) := by
  apply ext_of_isAffine
  have e1' : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  rw [idl_ideal_top, Stacks.IdealSheaf.ideal_comap_appLE I hU.fromSpec ⟨U, hU⟩
    ⟨⊤, isAffineOpen_top _⟩ e1', appLE_fromSpec' hU e1']
  rfl

end SpecIdeals

section Stage1

/-- The restriction of a closed immersion to the preimage of an open, as a pullback. -/
private theorem exists_isPullback_restrict {W W' X₁ V₁ : Scheme.{u}} (σ : W' ⟶ W)
    (ι' : X₁ ⟶ W') (σH : X₁ ⟶ V₁) (ιH : V₁ ⟶ W) (hσH : σH ≫ ιH = ι' ≫ σ) (U : W.Opens) :
    ∃ c : (σH ⁻¹ᵁ (ιH ⁻¹ᵁ U)).toScheme ⟶ (σ ⁻¹ᵁ U).toScheme,
      IsPullback c (σH ⁻¹ᵁ (ιH ⁻¹ᵁ U)).ι (σ ⁻¹ᵁ U).ι ι' := by
  have heq : ι' ⁻¹ᵁ (σ ⁻¹ᵁ U) = σH ⁻¹ᵁ (ιH ⁻¹ᵁ U) := by
    ext x
    have := congrArg (fun h : X₁ ⟶ W => h.base x) hσH
    exact (Iff.of_eq (congrArg (· ∈ U) this)).symm
  have hle : σH ⁻¹ᵁ (ιH ⁻¹ᵁ U) ≤ ι' ⁻¹ᵁ (σ ⁻¹ᵁ U) := heq.symm.le
  refine ⟨ι'.resLE (σ ⁻¹ᵁ U) _ hle, ?_⟩
  refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · exact (Scheme.Hom.resLE_comp_ι ι' hle).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact heq

private theorem isClosedImmersion_ker_of_isPullback {Z Y X₁ W' : Scheme.{u}} (c : Z ⟶ Y)
    (zι : Z ⟶ X₁) (yι : Y ⟶ W') (ι' : X₁ ⟶ W') [IsClosedImmersion ι']
    (h : IsPullback c zι yι ι') :
    IsClosedImmersion c ∧ c.ker = ι'.ker.comap yι := by
  refine ⟨MorphismProperty.of_isPullback h.flip inferInstance, ?_⟩
  have e : c = h.isoPullback.hom ≫ pullback.fst yι ι' := (h.isoPullback_hom_fst).symm
  rw [e, Scheme.Hom.ker_comp_of_isIso]
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion ι' yι

/-- A closed immersion `c : Z ⟶ Y` whose kernel is the pullback of the kernel of `Spec A' ⟶ Spec A`
along `j : Y ⟶ Spec A` is the base change of `Spec A' ⟶ Spec A`. -/
private theorem exists_isPullback_of_ker_eq {Z Y : Scheme.{u}} {A A' : Type u} [CommRing A]
    [CommRing A'] (φ : A →+* A') (hφ : Function.Surjective φ) (c : Z ⟶ Y) [IsClosedImmersion c]
    (j : Y ⟶ Spec (CommRingCat.of A))
    (h : haveI := isClosedImmersion_specMap φ hφ
      c.ker = (Spec.map (CommRingCat.ofHom φ)).ker.comap j) :
    ∃ j₁ : Z ⟶ Spec (CommRingCat.of A'),
      IsPullback c j₁ j (Spec.map (CommRingCat.ofHom φ)) := by
  haveI := isClosedImmersion_specMap φ hφ
  have hk : (pullback.fst j (Spec.map (CommRingCat.ofHom φ))).ker =
      (Spec.map (CommRingCat.ofHom φ)).ker.comap j :=
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _
  have hck : c.ker = (pullback.fst j (Spec.map (CommRingCat.ofHom φ))).ker := h.trans hk.symm
  let e := IsClosedImmersion.lift c (pullback.fst j (Spec.map (CommRingCat.ofHom φ))) hck.le
  haveI : IsIso e := IsClosedImmersion.isIso_lift _ _ hck
  have he : e ≫ c = pullback.fst j (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.lift_fac _ _ _
  refine ⟨inv e ≫ pullback.snd j (Spec.map (CommRingCat.ofHom φ)), ?_⟩
  refine isPullback_of_isClosedImmersion c (Spec.map (CommRingCat.ofHom φ)) _ j ?_ h.symm
  have hc : c = inv e ≫ pullback.fst j (Spec.map (CommRingCat.ofHom φ)) :=
    (IsIso.eq_inv_comp e).2 he
  rw [hc, Category.assoc, Category.assoc, pullback.condition]

/-- A chart pulls back, along a pullback square of the closed immersion `Spec A' ⟶ Spec A`, to a
chart. -/
private theorem isReesChart_of_isPullback {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]}
    (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A')
    {Y Z : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of R)} {q₁ : Z ⟶ Spec (CommRingCat.of R')}
    {c : Z ⟶ Y} {s : Γ(Y, ⊤)} {j : Y ⟶ Spec (CommRingCat.of A)} (hj : IsReesChart A q s j)
    {j₁ : Z ⟶ Spec (CommRingCat.of A')}
    (hpb : IsPullback c j₁ j (Spec.map (CommRingCat.ofHom (reesMap hA hA'))))
    (hq : j₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R' A')) = q₁) :
    IsReesChart A' q₁ (c.appTop s) j₁ := by
  haveI := hj.isOpenImmersion
  have hL := hpb.flip
  haveI : IsOpenImmersion j₁ := MorphismProperty.of_isPullback hpb hj.isOpenImmersion
  refine ⟨inferInstance, ?_, hq, ?_⟩
  · have hr : (j₁.opensRange : Set (Spec (CommRingCat.of A'))) =
        Spec.map (CommRingCat.ofHom (reesMap hA hA')) ⁻¹' (j.opensRange : Set (Spec (.of A))) := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        show (Spec.map (CommRingCat.ofHom (reesMap hA hA'))) (j₁ y) ∈ Set.range j
        rw [← Scheme.Hom.comp_apply, ← hpb.w, Scheme.Hom.comp_apply]
        exact ⟨_, rfl⟩
      · rintro ⟨y, hy⟩
        obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hL z y hy.symm
        exact ⟨p, hp⟩
    rw [hr, hj.range_eq, Set.preimage_compl]
    congr 1
    exact zeroLocus_inv_image_eq (reesMap hA hA') _ _
      (fun x ⟨y, hy, hxy⟩ => by
        rw [← hxy]
        show ((reesMap hA hA' y : A') : R'[T;T⁻¹]) ∈ reesVertexIdeal A'
        rw [reesMap_coe]
        exact hA.lmap_mem_reesVertexIdeal hA' _ hy)
      (fun x hx => hA.reesVertexIdeal_le_span hA' x hx)
  · obtain ⟨x₀, hx₀, hxs⟩ := hj.exists_s
    refine ⟨reesMap hA hA' x₀, ?_, ?_⟩
    · rw [reesMap_coe, hx₀]
      simpa using lmap_C_mul_T (algebraMap R R') 1 1
    · rw [← appTop_specMap_inv, ← hxs]
      have := congrArg (fun F => F.appTop) hpb.w
      simp only [Scheme.Hom.comp_appTop] at this
      have h3 := congrArg
        (fun F : Γ(Spec (.of A), ⊤) ⟶ Γ(Z, ⊤) =>
          (ConcreteCategory.hom F) ((Scheme.ΓSpecIso (.of A)).inv x₀)) this
      simp only [ConcreteCategory.comp_apply] at h3
      exact h3.symm

/-- The strict transform on the chart `σ⁻¹(U)` is the pullback of the ideal sheaf of `Spec A` of an
ideal `G ⊆ A` with `G · T = 𝓘_H A`. -/
private theorem comap_strict_eq_comap_idl {W W' : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (H : W.IdealSheafData)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})))
    (hle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))
    (U : W.Opens) (hU : IsAffineOpen U)
    {J : ℤ → Ideal Γ(W, U)} {A : Subalgebra Γ(W, U) Γ(W, U)[T;T⁻¹]}
    (hA : IsReesSubalgebra J A)
    {j : (σ ⁻¹ᵁ U).toScheme ⟶ Spec (CommRingCat.of A)}
    (hj : IsReesChart A (σ ∣_ U ≫ hU.isoSpec.hom) ((σ ⁻¹ᵁ U).ι.appTop s) j)
    (G : Ideal A) (hG : G * Ideal.span {(⟨T 1, hA.T_mem⟩ : A)} =
      (H.ideal ⟨U, hU⟩).map (algebraMap Γ(W, U) A))
    (hEY : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap (σ ⁻¹ᵁ U).ι)) :
    (cobordantStrictTransform σ s H).comap (σ ⁻¹ᵁ U).ι = (idl G).comap j := by
  refine StrictTransformAux.strict_comap_eq σ s H hE hle (σ ⁻¹ᵁ U).ι hEY _ ?_
  have hfac : (σ ⁻¹ᵁ U).ι ≫ σ = j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A)) ≫
      hU.fromSpec := by
    rw [← Category.assoc, hj.comp, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec,
      morphismRestrict_ι]
  have h1 : H.comap ((σ ⁻¹ᵁ U).ι ≫ σ) =
      (idl (G * Ideal.span {(⟨T 1, hA.T_mem⟩ : A)})).comap j := by
    rw [hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      comap_fromSpec_eq_idl hU H, comap_idl_specMap, hG]
  have hEY' : (idl (Ideal.span {(⟨T 1, hA.T_mem⟩ : A)})).comap j =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap (σ ⁻¹ᵁ U).ι := by
    rw [idl_span, StrictTransformAux.comap_ofIdealTop_span_set,
      MarkedIdeal.comap_ofIdealTop_span_pow, Set.image_singleton, pow_one]
    obtain ⟨x, hx, hxs⟩ := hj.exists_s
    obtain rfl : x = ⟨T 1, hA.T_mem⟩ := Subtype.ext hx
    exact congrArg (fun z => Scheme.IdealSheafData.ofIdealTop (Ideal.span {z})) hxs
  rw [h1, idl_mul, Helpers_lem_tsr_snc_monomial_ideal_chart.comap_mul_aux, hEY', mul_comm]

/-- **The chart of `σ_H` over `ι_H⁻¹(U)`.** -/
private theorem exists_isReesChart_closed {W W' X₁ V₁ : Scheme.{u}} (σ : W' ⟶ W)
    (s : Γ(W', ⊤)) (H : W.IdealSheafData)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})))
    (hle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))
    (ι' : X₁ ⟶ W') [IsClosedImmersion ι'] (hι' : ι'.ker = cobordantStrictTransform σ s H)
    (σH : X₁ ⟶ V₁) (ιH : V₁ ⟶ W) [IsClosedImmersion ιH] (hιH : ιH.ker = H)
    (hσH : σH ≫ ιH = ι' ≫ σ) (U : W.Opens) (hU : IsAffineOpen U)
    (hU₀ : IsAffineOpen (ιH ⁻¹ᵁ U)) [Algebra Γ(W, U) Γ(V₁, ιH ⁻¹ᵁ U)]
    (halg : algebraMap Γ(W, U) Γ(V₁, ιH ⁻¹ᵁ U) = (ιH.appLE U (ιH ⁻¹ᵁ U) le_rfl).hom)
    {J : ℤ → Ideal Γ(W, U)} {A : Subalgebra Γ(W, U) Γ(W, U)[T;T⁻¹]}
    {A' : Subalgebra Γ(V₁, ιH ⁻¹ᵁ U) Γ(V₁, ιH ⁻¹ᵁ U)[T;T⁻¹]}
    (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap Γ(W, U) Γ(V₁, ιH ⁻¹ᵁ U))) A')
    (hI1 : H.ideal ⟨U, hU⟩ ≤ J 1)
    (hinf : ∀ e : ℤ, H.ideal ⟨U, hU⟩ ⊓ J e ≤ H.ideal ⟨U, hU⟩ * J (e - 1))
    {j : (σ ⁻¹ᵁ U).toScheme ⟶ Spec (CommRingCat.of A)}
    (hj : IsReesChart A (σ ∣_ U ≫ hU.isoSpec.hom) ((σ ⁻¹ᵁ U).ι.appTop s) j)
    (hEY : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap (σ ⁻¹ᵁ U).ι)) :
    ∃ j₁ : (σH ⁻¹ᵁ (ιH ⁻¹ᵁ U)).toScheme ⟶ Spec (CommRingCat.of A'),
      IsReesChart A' (σH ∣_ (ιH ⁻¹ᵁ U) ≫ hU₀.isoSpec.hom)
        ((σH ⁻¹ᵁ (ιH ⁻¹ᵁ U)).ι.appTop (ι'.appTop s)) j₁ := by
  obtain ⟨c, hpbc⟩ := exists_isPullback_restrict σ ι' σH ιH hσH U
  obtain ⟨hc, hker⟩ := isClosedImmersion_ker_of_isPullback c _ _ ι' hpbc
  have happ : (ιH.appLE U (ιH ⁻¹ᵁ U) le_rfl).hom = (ιH.app U).hom := by
    simp [Scheme.Hom.appLE]
  have hsurj : Function.Surjective (algebraMap Γ(W, U) Γ(V₁, ιH ⁻¹ᵁ U)) := by
    rw [halg, happ]
    exact Scheme.Hom.app_surjective ιH U hU
  have hkerR : ∀ r, algebraMap Γ(W, U) Γ(V₁, ιH ⁻¹ᵁ U) r = 0 ↔ r ∈ H.ideal ⟨U, hU⟩ := by
    intro r
    rw [← hιH, Scheme.Hom.ker_apply ιH ⟨U, hU⟩, RingHom.mem_ker, halg, happ]
  have hG := ker_reesMap_mul_span_eq _ hkerR hI1 hinf hA hA'
  have hφ := reesMap_surjective hsurj hA hA'
  haveI := isClosedImmersion_specMap _ hφ
  have hK : c.ker = (Spec.map (CommRingCat.ofHom (reesMap hA hA'))).ker.comap j := by
    rw [hker, hι', ker_specMap_eq_idl _ hφ]
    exact comap_strict_eq_comap_idl σ s H hE hle U hU hA hj _ hG hEY
  obtain ⟨j₁, hpb⟩ := exists_isPullback_of_ker_eq _ hφ c j hK
  refine ⟨j₁, ?_⟩
  have hs : c.appTop ((σ ⁻¹ᵁ U).ι.appTop s) = (σH ⁻¹ᵁ (ιH ⁻¹ᵁ U)).ι.appTop (ι'.appTop s) := by
    have := congrArg (fun F : (σH ⁻¹ᵁ (ιH ⁻¹ᵁ U)).toScheme ⟶ W' =>
      ConcreteCategory.hom F.appTop s) hpbc.w
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using this
  rw [← hs]
  refine isReesChart_of_isPullback hA hA' hj hpb ?_
  haveI := hU₀.isOpenImmersion_fromSpec
  rw [← cancel_mono (hU₀.fromSpec ≫ ιH)]
  have hπ := IsAffineOpen.SpecMap_appLE_fromSpec ιH hU hU₀ (le_refl (ιH ⁻¹ᵁ U))
  have hring : (CommRingCat.ofHom (algebraMap Γ(W, U) Γ(V₁, ιH ⁻¹ᵁ U)) ≫
      CommRingCat.ofHom (algebraMap Γ(V₁, ιH ⁻¹ᵁ U) A')) =
      CommRingCat.ofHom (algebraMap Γ(W, U) A) ≫ CommRingCat.ofHom (reesMap hA hA') := by
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    apply Subtype.ext
    change ((algebraMap Γ(V₁, ιH ⁻¹ᵁ U) A' (algebraMap Γ(W, U) Γ(V₁, ιH ⁻¹ᵁ U) r) : A') :
      Γ(V₁, ιH ⁻¹ᵁ U)[T;T⁻¹]) = lmap (algebraMap Γ(W, U) Γ(V₁, ιH ⁻¹ᵁ U)) (C r)
    rw [lmap_C]
    rfl
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap Γ(V₁, ιH ⁻¹ᵁ U) A')) ≫
      Spec.map (ιH.appLE U (ιH ⁻¹ᵁ U) le_rfl) =
      Spec.map (CommRingCat.ofHom (reesMap hA hA')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    rw [← hring]
    congr 1
    exact CommRingCat.hom_ext halg.symm
  have e1 : (σH ∣_ (ιH ⁻¹ᵁ U) ≫ hU₀.isoSpec.hom) ≫ hU₀.fromSpec ≫ ιH =
      (σH ⁻¹ᵁ (ιH ⁻¹ᵁ U)).ι ≫ ι' ≫ σ := by
    rw [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec_assoc, morphismRestrict_ι_assoc, hσH]
  rw [e1, Category.assoc]
  calc j₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(V₁, ιH ⁻¹ᵁ U) A')) ≫
        hU₀.fromSpec ≫ ιH
      = j₁ ≫ (Spec.map (CommRingCat.ofHom (algebraMap Γ(V₁, ιH ⁻¹ᵁ U) A')) ≫
          Spec.map (ιH.appLE U (ιH ⁻¹ᵁ U) le_rfl)) ≫ hU.fromSpec := by
        rw [Category.assoc (Spec.map (CommRingCat.ofHom _)), hπ]
    _ = j₁ ≫ (Spec.map (CommRingCat.ofHom (reesMap hA hA')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A))) ≫ hU.fromSpec := by rw [hsq]
    _ = (j₁ ≫ Spec.map (CommRingCat.ofHom (reesMap hA hA'))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A)) ≫ hU.fromSpec := by
        simp only [Category.assoc]
    _ = (c ≫ j) ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A)) ≫ hU.fromSpec := by
        rw [hpb.w]
    _ = c ≫ (j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A))) ≫ hU.fromSpec := by
        simp only [Category.assoc]
    _ = c ≫ (σ ∣_ U ≫ hU.isoSpec.hom) ≫ hU.fromSpec := by rw [hj.comp]
    _ = c ≫ (σ ⁻¹ᵁ U).ι ≫ σ := by
        rw [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, morphismRestrict_ι]
    _ = (σH ⁻¹ᵁ (ιH ⁻¹ᵁ U)).ι ≫ ι' ≫ σ := by rw [← Category.assoc, hpbc.w, Category.assoc]

/-- **Locality of charts.** If charts exist over every affine open of `W₁` lying over an affine
open of `W`, then they exist over every affine open of `W₁`. -/
private theorem exists_isReesChart_of_local {W₁ W'₁ W : Scheme.{u}} (K₁ : W₁.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (σ₁ : W'₁ ⟶ W₁) (g : W₁ ⟶ W) (s₁ : Γ(W'₁, ⊤))
    (hloc : ∀ (V : W₁.affineOpens) (U : W.affineOpens), V.1 ≤ g ⁻¹ᵁ U.1 →
      ∃ j : (σ₁ ⁻¹ᵁ V.1).toScheme ⟶ Spec (CommRingCat.of (reesAlg K₁ d V)),
        IsReesChart (reesAlg K₁ d V) (σ₁ ∣_ V.1 ≫ V.2.isoSpec.hom)
          ((σ₁ ⁻¹ᵁ V.1).ι.appTop s₁) j)
    (U₁ : W₁.affineOpens) :
    ∃ j : (σ₁ ⁻¹ᵁ U₁.1).toScheme ⟶ Spec (CommRingCat.of (reesAlg K₁ d U₁)),
      IsReesChart (reesAlg K₁ d U₁) (σ₁ ∣_ U₁.1 ≫ U₁.2.isoSpec.hom)
        ((σ₁ ⁻¹ᵁ U₁.1).ι.appTop s₁) j := by
  let ι : Type u := {h : Γ(W₁, U₁.1) // ∃ U : W.affineOpens, W₁.basicOpen h ≤ g ⁻¹ᵁ U.1}
  let Dh : ι → W₁.affineOpens := fun h => W₁.affineBasicOpen (U := U₁) h.1
  have hDle : ∀ h : ι, (Dh h).1 ≤ U₁.1 := fun h => W₁.basicOpen_le h.1
  let X := (σ₁ ⁻¹ᵁ U₁.1).toScheme
  let P : ι → Scheme.{u} := fun h => (σ₁ ⁻¹ᵁ (Dh h).1).toScheme
  let m : ∀ h : ι, P h ⟶ X := fun h =>
    W'₁.homOfLE (show σ₁ ⁻¹ᵁ (Dh h).1 ≤ σ₁ ⁻¹ᵁ U₁.1 from fun x hx => hDle h hx)
  have hpt : ∀ x : X, ∃ h : ι, ∃ y : P h, m h y = x := by
    intro x
    have hw : σ₁ x.1 ∈ U₁.1 := x.2
    obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g (σ₁ x.1))) isOpen_univ
    obtain ⟨c, hcle, hcx⟩ := U₁.2.exists_basicOpen_le (V := g ⁻¹ᵁ U) ⟨σ₁ x.1, hwU⟩ hw
    refine ⟨⟨c, ⟨U, hU⟩, hcle⟩, ⟨x.1, hcx⟩, ?_⟩
    exact Subtype.ext (Scheme.homOfLE_apply _ ⟨x.1, hcx⟩)
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers ι P m hpt (fun h => inferInstance)
  let Rᵢ : 𝒰.I₀ → Type u := fun h => Γ(W₁, (Dh h).1)
  letI : ∀ h : 𝒰.I₀, Algebra Γ(W₁, U₁.1) (Rᵢ h) := fun h =>
    (W₁.presheaf.map (homOfLE (hDle h)).op).hom.toAlgebra
  haveI loc : ∀ h : 𝒰.I₀, IsLocalization.Away (h : ι).1 (Rᵢ h) := fun h =>
    U₁.2.isLocalization_basicOpen (h : ι).1
  haveI : ∀ h : 𝒰.I₀, Module.Flat Γ(W₁, U₁.1) (Rᵢ h) := fun h =>
    IsLocalization.flat _ (Submonoid.powers (h : ι).1)
  have hA := isReesSubalgebra_adjoin K₁ hd U₁
  have hAᵢ : ∀ h : 𝒰.I₀, IsReesSubalgebra
      (fun e => ((weightedSectionIdeal K₁ d e).ideal U₁).map
        (algebraMap Γ(W₁, U₁.1) (Rᵢ h))) (reesAlg K₁ d (Dh h)) := by
    intro h
    have := isReesSubalgebra_adjoin K₁ hd (Dh h)
    refine ⟨fun p => (this.mem_iff p).trans (forall_congr' fun e => ?_), this.T_mem⟩
    rw [← (weightedSectionIdeal K₁ d e).map_ideal_basicOpen U₁ (h : ι).1]
    rfl
  let qᵢ : ∀ h : 𝒰.I₀, 𝒰.X h ⟶ Spec (.of (Rᵢ h)) := fun h =>
    σ₁ ∣_ (Dh h).1 ≫ (Dh h).2.isoSpec.hom
  have hpbᵢ : ∀ h : 𝒰.I₀, IsPullback (𝒰.f h) (qᵢ h) (σ₁ ∣_ U₁.1 ≫ U₁.2.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(W₁, U₁.1) (Rᵢ h)))) := fun h =>
    isPullback_restrict σ₁ U₁.2 (Dh h).2 (hDle h)
  have hopenᵢ : ∀ h : 𝒰.I₀,
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(W₁, U₁.1) (Rᵢ h)))) :=
    fun h => IsOpenImmersion.of_isLocalization (h : ι).1
  have hcov : ∀ z : Spec (.of Γ(W₁, U₁.1)), ∃ h : 𝒰.I₀,
      z ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(W₁, U₁.1) (Rᵢ h)))) := by
    intro z
    have hx : U₁.2.fromSpec z ∈ U₁.1 := by
      have := U₁.2.range_fromSpec
      rw [← SetLike.mem_coe, ← this]
      exact ⟨z, rfl⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g (U₁.2.fromSpec z))) isOpen_univ
    obtain ⟨c, hcle, hcx⟩ := U₁.2.exists_basicOpen_le (V := g ⁻¹ᵁ U)
      ⟨U₁.2.fromSpec z, hwU⟩ hx
    let h' : 𝒰.I₀ := ⟨c, ⟨U, hU⟩, hcle⟩
    refine ⟨h', ?_⟩
    have h1 := @PrimeSpectrum.localization_away_comap_range _ _ (Rᵢ h') _ _ c (loc h')
    have hz : z ∈ (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum Γ(W₁, U₁.1))) := by
      rw [← U₁.2.fromSpec_preimage_basicOpen c]
      exact hcx
    rw [← h1] at hz
    exact hz
  have hjex : ∀ h : 𝒰.I₀, ∃ j : 𝒰.X h ⟶ Spec (.of (reesAlg K₁ d (Dh h))),
      IsReesChart (reesAlg K₁ d (Dh h)) (qᵢ h)
        ((𝒰.f h).appTop ((σ₁ ⁻¹ᵁ U₁.1).ι.appTop s₁)) j := by
    intro h
    obtain ⟨U, hU⟩ := (h : ι).2
    obtain ⟨j, hj⟩ := hloc (Dh h) U hU
    refine ⟨j, ?_⟩
    have hs' : (𝒰.f h).appTop ((σ₁ ⁻¹ᵁ U₁.1).ι.appTop s₁) =
        (σ₁ ⁻¹ᵁ (Dh h).1).ι.appTop s₁ := by
      have := congrArg (fun F : (σ₁ ⁻¹ᵁ (Dh h).1).toScheme ⟶ W'₁ =>
        ConcreteCategory.hom F.appTop s₁)
        (Scheme.homOfLE_ι W'₁ (show σ₁ ⁻¹ᵁ (Dh h).1 ≤ σ₁ ⁻¹ᵁ U₁.1 from
          fun x hx => hDle h hx))
      simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at this
      exact this
    rw [hs']
    exact hj
  choose jᵢ hjᵢ using hjex
  obtain ⟨j, hj, -⟩ := IsReesChart.glue hA (σ₁ ∣_ U₁.1 ≫ U₁.2.isoSpec.hom)
    ((σ₁ ⁻¹ᵁ U₁.1).ι.appTop s₁) 𝒰 hAᵢ qᵢ hpbᵢ hopenᵢ hcov jᵢ hjᵢ
  exact ⟨j, hj⟩

/-- The chart of `σ_H` over an affine open `V` of `H` lying over an affine open `U` of `W`. -/
private theorem exists_isReesChart_strict_local {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {K H : W.IdealSheafData} {d : ℕ} (hd : 0 < d)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})))
    (hle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))
    (hHK : H ≤ weightedSectionIdeal K d 1)
    (hinfS : ∀ e : ℕ, weightedSectionIdeal K d (e + 1) ⊓ H ≤ H * weightedSectionIdeal K d e)
    (hKH : ∀ e : ℤ, weightedSectionIdeal (K.comap H.subschemeι) d e =
      (weightedSectionIdeal K d e).comap H.subschemeι)
    (σH : (cobordantStrictTransform σ s H).subscheme ⟶ H.subscheme)
    (hσH : σH ≫ H.subschemeι = (cobordantStrictTransform σ s H).subschemeι ≫ σ)
    (V : H.subscheme.affineOpens) (U : W.affineOpens) (hVU : V.1 ≤ H.subschemeι ⁻¹ᵁ U.1) :
    ∃ j : (σH ⁻¹ᵁ V.1).toScheme ⟶ Spec (CommRingCat.of (reesAlg (K.comap H.subschemeι) d V)),
      IsReesChart (reesAlg (K.comap H.subschemeι) d V) (σH ∣_ V.1 ≫ V.2.isoSpec.hom)
        ((σH ⁻¹ᵁ V.1).ι.appTop ((cobordantStrictTransform σ s H).subschemeι.appTop s)) j := by
  have hU₀ : IsAffineOpen (H.subschemeι ⁻¹ᵁ U.1) := U.2.preimage _
  letI : Algebra Γ(W, U.1) Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U.1) :=
    (H.subschemeι.appLE U.1 (H.subschemeι ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  have hA := isReesSubalgebra_adjoin K hd U
  have hJeq : ∀ e : ℤ, (weightedSectionIdeal (K.comap H.subschemeι) d e).ideal
      ⟨H.subschemeι ⁻¹ᵁ U.1, hU₀⟩ = ((weightedSectionIdeal K d e).ideal U).map
        (algebraMap Γ(W, U.1) Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U.1)) := by
    intro e
    rw [hKH e]
    exact Stacks.IdealSheaf.ideal_comap_appLE _ H.subschemeι U ⟨_, hU₀⟩ le_rfl
  have hA' : IsReesSubalgebra (fun e => ((weightedSectionIdeal K d e).ideal U).map
      (algebraMap Γ(W, U.1) Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U.1)))
      (reesAlg (K.comap H.subschemeι) d ⟨_, hU₀⟩) := by
    have := isReesSubalgebra_adjoin (K.comap H.subschemeι) hd ⟨_, hU₀⟩
    refine ⟨fun p => (this.mem_iff p).trans (forall_congr' fun e => ?_), this.T_mem⟩
    rw [hJeq e]
  have hI1 : H.ideal U ≤ (weightedSectionIdeal K d 1).ideal U :=
    Scheme.IdealSheafData.le_def.1 hHK U
  have hinf : ∀ e : ℤ, H.ideal U ⊓ (weightedSectionIdeal K d e).ideal U ≤
      H.ideal U * (weightedSectionIdeal K d (e - 1)).ideal U := by
    intro e
    by_cases he : e ≤ 0
    · rw [CbSecDerivAux.weighted_eq_top_of_nonpos K hd (e - 1) (by omega)]
      rw [show ((⊤ : W.IdealSheafData).ideal U) = ⊤ from congrFun Scheme.IdealSheafData.ideal_top U,
        Ideal.mul_top]
      exact inf_le_left
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = (m : ℤ) + 1 := ⟨(e - 1).toNat, by omega⟩
      have := Scheme.IdealSheafData.le_def.1 (hinfS m) U
      rw [Scheme.IdealSheafData.ideal_inf, Scheme.IdealSheafData.ideal_mul] at this
      rw [show ((m : ℤ) + 1 - 1) = (m : ℤ) by ring]
      rw [inf_comm]
      exact this
  obtain ⟨j₀, hj₀⟩ := hσ.exists_isReesChart hd U
  haveI : IsClosedImmersion (cobordantStrictTransform σ s H).subschemeι := inferInstance
  have hEY : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap (σ ⁻¹ᵁ U.1).ι) :=
    StrictTransformAux.cartier_comap_flat hσ (σ ⁻¹ᵁ U.1).ι
  obtain ⟨j₁, hj₁⟩ := exists_isReesChart_closed σ s H hE hle
    (cobordantStrictTransform σ s H).subschemeι
    (Scheme.IdealSheafData.ker_subschemeι _) σH H.subschemeι
    (Scheme.IdealSheafData.ker_subschemeι _) hσH U.1 U.2 hU₀ rfl hA hA' hI1 hinf hj₀ hEY
  have hVU' : V.1 ≤ H.subschemeι ⁻¹ᵁ U.1 := hVU
  letI : Algebra Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U.1) Γ(H.subscheme, V.1) :=
    (H.subscheme.presheaf.map (homOfLE hVU').op).hom.toAlgebra
  haveI : Module.Flat Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U.1) Γ(H.subscheme, V.1) := by
    have h1 := Flat.flat_appLE (𝟙 H.subscheme) hU₀ V.2 (by simpa using hVU')
    have h2 : Scheme.Hom.appLE (𝟙 H.subscheme) (H.subschemeι ⁻¹ᵁ U.1) V.1 (by simpa using hVU') =
        H.subscheme.presheaf.map (homOfLE hVU').op := by
      simp [Scheme.Hom.appLE]
      exact Category.id_comp _
    rwa [h2] at h1
  have hA₀ := isReesSubalgebra_adjoin (K.comap H.subschemeι) hd ⟨_, hU₀⟩
  have hA₂ : IsReesSubalgebra (fun e => ((weightedSectionIdeal (K.comap H.subschemeι) d e).ideal
      ⟨_, hU₀⟩).map (algebraMap Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U.1) Γ(H.subscheme, V.1)))
      (reesAlg (K.comap H.subschemeι) d V) := by
    have := isReesSubalgebra_adjoin (K.comap H.subschemeι) hd V
    refine ⟨fun p => (this.mem_iff p).trans (forall_congr' fun e => ?_), this.T_mem⟩
    rw [← (weightedSectionIdeal (K.comap H.subschemeι) d e).map_ideal (U := V) (V := ⟨_, hU₀⟩)
      hVU']
    rfl
  have hpb := isPullback_restrict σH hU₀ V.2 hVU'
  obtain ⟨j₂, hj₂, -⟩ := IsReesChart.base_change hA₀ hA₂ hpb hj₁
  refine ⟨j₂, ?_⟩
  have hs' : ((cobordantStrictTransform σ s H).subscheme.homOfLE
      (show σH ⁻¹ᵁ V.1 ≤ σH ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U.1) from fun x hx => hVU' hx)).appTop
      ((σH ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U.1)).ι.appTop
        ((cobordantStrictTransform σ s H).subschemeι.appTop s)) =
      (σH ⁻¹ᵁ V.1).ι.appTop ((cobordantStrictTransform σ s H).subschemeι.appTop s) := by
    have := congrArg (fun F : (σH ⁻¹ᵁ V.1).toScheme ⟶ (cobordantStrictTransform σ s H).subscheme =>
      ConcreteCategory.hom F.appTop ((cobordantStrictTransform σ s H).subschemeι.appTop s))
      (Scheme.homOfLE_ι (cobordantStrictTransform σ s H).subscheme
        (show σH ⁻¹ᵁ V.1 ≤ σH ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U.1) from fun x hx => hVU' hx))
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using this
  rwa [hs'] at hj₂

/-- The charts of `σ_H`: over every affine open `U'` of `H`, `σ_H⁻¹(U')` is `Spec A(K 𝒪_H, d)(U')`
minus the vertex. -/
private theorem isCobordantBlowup_strict_aux {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (CommRingCat.of k)} {f : W ⟶ B} {K H : W.IdealSheafData} {d : ℕ} (hd : 0 < d)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})))
    (hle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))
    (hHK : H ≤ weightedSectionIdeal K d 1)
    (hinfS : ∀ e : ℕ, weightedSectionIdeal K d (e + 1) ⊓ H ≤ H * weightedSectionIdeal K d e)
    (hKH : ∀ e : ℤ, weightedSectionIdeal (K.comap H.subschemeι) d e =
      (weightedSectionIdeal K d e).comap H.subschemeι)
    (σH : (cobordantStrictTransform σ s H).subscheme ⟶ H.subscheme)
    (hσH : σH ≫ H.subschemeι = (cobordantStrictTransform σ s H).subschemeι ≫ σ)
    [inst₁ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))]
    (h₁ : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left ≫
            (cobordantStrictTransform σ s H).subschemeι =
        ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB))
            (cobordantStrictTransform σ s H).subschemeι
            (by simp [reassoc_of% hσH])) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ f ≫ sB))).left)
    (h₂ : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left ≫ σH =
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left ≫ σH) :
    IsCobordantBlowup ((H.subschemeι ≫ f) ≫ sB) (K.comap H.subschemeι) d σH
      ((cobordantStrictTransform σ s H).subschemeι.appTop s) where
  smul_comp := h₂
  exists_chart U₁ := by
    obtain ⟨j, hj⟩ := exists_isReesChart_of_local (K.comap H.subschemeι) hd σH H.subschemeι
      ((cobordantStrictTransform σ s H).subschemeι.appTop s)
      (fun V U hVU => exists_isReesChart_strict_local hd hσ hE hle hHK hinfS hKH σH hσH V U hVU)
      U₁
    refine ⟨j, hj.isOpenImmersion, ?_, hj.comp.symm, hj.exists_s, ?_⟩
    · rw [← reesVertexIdeal_adjoin (K.comap H.subschemeι) hd U₁]
      exact hj.range_eq
    · intro e g₁ x hx
      haveI : Flat ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := flat_G
      haveI : Flat (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left := flat_snd_asOver _ _
      have hs₀ := IsCobordantBlowup.equivariant_s hσ
      have hs₁ := equivariant_s_transfer_over ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB)) (Over.mk (σ ≫ f ≫ sB))
        (Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) (cobordantStrictTransform σ s H).subschemeι
          (by simp [reassoc_of% hσH])) h₁
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) s hs₀
      have χ0 := appTop_inv_T_zero (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left
      have χadd := appTop_inv_T_add (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left
      exact IsReesChart.equivariant
        (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left (σH ⁻¹ᵁ U₁.1)
        (fun e => (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) χ0 χadd
        ((cobordantStrictTransform σ s H).subschemeι.appTop s) hs₁
        (σH ∣_ U₁.1 ≫ U₁.2.isoSpec.hom) hj
        (resLE_comp_eq_assoc _ _ σH h₂ inf_le_left inf_le_right _) e g₁ x hx

end Stage1

end StrictTransformBlowupAux

/-- **The strict transform of a submanifold is the cobordant blow-up of the submanifold.** Let
`σ : W' ⟶ W` be the cobordant blow-up, with exceptional coordinate `s`, of a centre
`J = K^{1/d}` on a log smooth `B`-scheme `(W, D_W, f)` over a field of characteristic zero, and
let `H` be a `B`-submanifold of `W` with `𝓘_H ⊆ J_1`, with strict transform `H'`. Then `σ`
restricts to `σ_H : H' ⟶ H`, there is an action of `𝔾ₘ` on `H'` for which `H' ⟶ W'` is
equivariant, and `σ_H` is the cobordant blow-up of `H` along `(K 𝒪_H)^{1/d}` with exceptional
coordinate `s|_{H'}`. Moreover the boundary `(σ_H⁻¹(D_H) ∪ V(s|_{H'}))_red` of this blow-up,
`D_H = (D_W ∩ H)_red`, is the boundary `(D_{W'} ∩ H')_red` of `H'`, with
`D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`. -/
@[mmp "lem_tzn1_cb_strict_transform_blowup"]
public theorem IsSubmanifoldOverBase.exists_isCobordantBlowup_cobordantStrictTransform
    {k : Type u} [Field k] [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {H : W.IdealSheafData} {l : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H l) (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hHJ : IsAdmissibleFor K d H 1) :
    ∃ (σH : (MMP.cobordantStrictTransform σ s H).subscheme ⟶ H.subscheme)
      (hσH : σH ≫ H.subschemeι = (MMP.cobordantStrictTransform σ s H).subschemeι ≫ σ),
      ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB)),
        (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left ≫
            (MMP.cobordantStrictTransform σ s H).subschemeι =
          ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB))
              (MMP.cobordantStrictTransform σ s H).subschemeι
              (by simp [reassoc_of% hσH])) ≫
            ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (X := Over.mk (σ ≫ f ≫ sB))).left ∧
        IsCobordantBlowup ((H.subschemeι ≫ f) ≫ sB) (K.comap H.subschemeι) d σH
          ((MMP.cobordantStrictTransform σ s H).subschemeι.appTop s) ∧
        ((DW.comap H.subschemeι).radical.comap σH ⊓
            Scheme.IdealSheafData.ofIdealTop
              (Ideal.span {(MMP.cobordantStrictTransform σ s H).subschemeι.appTop s})).radical =
          ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
            (MMP.cobordantStrictTransform σ s H).subschemeι).radical := by
  have hle : H.comap σ ≤ MMP.cobordantStrictTransform σ s H := Resolution.le_idealColon _ _
  let σH := Scheme.IdealSheafData.subschemeMap (MMP.cobordantStrictTransform σ s H) H σ
    (Scheme.IdealSheafData.le_map_iff_comap_le.2 hle)
  have hσH : σH ≫ H.subschemeι = (MMP.cobordantStrictTransform σ s H).subschemeι ≫ σ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  refine ⟨σH, hσH, ?_⟩
  obtain ⟨inst, h1⟩ : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB)),
        (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left ≫
            (MMP.cobordantStrictTransform σ s H).subschemeι =
          ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB))
              (MMP.cobordantStrictTransform σ s H).subschemeι
              (by simp [reassoc_of% hσH])) ≫
            ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (X := Over.mk (σ ≫ f ≫ sB))).left := by
    have hle' := hσ.comap_le_ofIdealTop_span_pow hHJ
    have hE := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ 1
    haveI : Flat ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := flat_G
    let G := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))
    let X : Over (Spec (.of k)) := Over.mk (σ ≫ f ≫ sB)
    let X₁ : Over (Spec (.of k)) := Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB)
    let ι' := (MMP.cobordantStrictTransform σ s H).subschemeι
    have hi : ι' ≫ X.hom = X₁.hom := by simp [X, X₁, ι', reassoc_of% hσH]
    let γ : X₁ ⟶ X := Over.homMk ι' hi
    let g : (G ⊗ X₁).left ⟶ W' := ((G ◁ γ) ≫ ModObj.smul (M := G) (X := X)).left
    haveI : Flat (snd G X).left := flat_snd_asOver X G
    have hc : IsUnit ((fst G X).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) :=
      isUnit_iff_exists_inv.2 ⟨(fst G X).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)),
        by
          have h := appTop_inv_T_add (k := k) (fst G X).left (-1) 1
          rw [show (-1 : ℤ) + 1 = 0 by norm_num, appTop_inv_T_zero (fst G X).left] at h
          exact h.symm⟩
    have hEq := StrictTransformBlowupAux.comap_strict_eq_of_equivariant σ s H hE hle'
      (ModObj.smul (M := G) (X := X)).left (snd G X).left hσ.smul_comp _ hc
      (hσ.equivariant_s) (StrictTransformAux.cartier_comap_flat hσ (snd G X).left)
    have hker : ι'.ker ≤ g.ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot,
        Scheme.IdealSheafData.le_map_iff_comap_le]
      have h0 : (MMP.cobordantStrictTransform σ s H).comap ι' ≤ ⊥ := by
        have := (Scheme.IdealSheafData.ker_subschemeι (MMP.cobordantStrictTransform σ s H)).ge
        rwa [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le] at this
      have h3 : (G ◁ γ).left ≫ (snd G X).left = (snd G X₁).left ≫ ι' := by
        have := congrArg Over.Hom.left (whiskerLeft_snd G γ)
        simpa [γ] using this
      calc (MMP.cobordantStrictTransform σ s H).comap g
          = ((MMP.cobordantStrictTransform σ s H).comap
              (ModObj.smul (M := G) (X := X)).left).comap (G ◁ γ).left := by
            simp only [g, Over.comp_left]
            exact Scheme.IdealSheafData.comap_comp _ _ _
        _ = ((MMP.cobordantStrictTransform σ s H).comap (snd G X).left).comap (G ◁ γ).left := by
            rw [hEq]
        _ = (((MMP.cobordantStrictTransform σ s H).comap ι').comap (snd G X₁).left) := by
            rw [← Scheme.IdealSheafData.comap_comp, h3, Scheme.IdealSheafData.comap_comp]
        _ ≤ (⊥ : Scheme.IdealSheafData _).comap (snd G X₁).left :=
            Scheme.IdealSheafData.comap_mono _ h0
        _ = ⊥ := Scheme.IdealSheafData.comap_bot _
    obtain ⟨inst, hsm⟩ := StrictTransformBlowupAux.exists_modObj_of_mono G X X₁ ι' hi
      (IsClosedImmersion.lift ι' g hker) (IsClosedImmersion.lift_fac ι' g hker)
    exact ⟨inst, by rw [hsm]; exact IsClosedImmersion.lift_fac ι' g hker⟩
  refine ⟨inst, h1, ?_, boundary_eq DW hσH.symm s⟩
  have hsc : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left ≫ σH =
      (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))).left ≫ σH := by
    have hi : (MMP.cobordantStrictTransform σ s H).subschemeι ≫ (Over.mk (σ ≫ f ≫ sB)).hom =
        (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB)).hom := by
      simp [reassoc_of% hσH]
    exact StrictTransformBlowupAux.smul_comp_of_restrict
      ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))
      (Over.mk (σH ≫ (H.subschemeι ≫ f) ≫ sB))
      (MMP.cobordantStrictTransform σ s H).subschemeι hi σ σH
      H.subschemeι hσH h1 hσ.smul_comp
  exact StrictTransformBlowupAux.isCobordantBlowup_strict_aux hK.pos hσ
    (MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ 1) (hσ.comap_le_ofIdealTop_span_pow hHJ)
    hHJ (fun e => StrictTransformBlowupAux.weightedSectionIdeal_inf_le_mul hW hK hH hHJ e)
    (fun e => hK.weightedSectionIdeal_comap_subschemeι hW hH hHJ e) σH hσH h1 hsc

end MMP

end
