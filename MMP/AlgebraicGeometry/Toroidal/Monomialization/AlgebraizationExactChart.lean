module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Exactification.ExactSharpChart
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.Defs
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Chart
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.UnitRootAbsorption
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.ToroidalCharts
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.BaseChangeAux
import all MMP.AlgebraicGeometry.Toroidal.Exactification.ExactConeCriterion
import all MMP.AlgebraicGeometry.Toroidal.Exactification.ExactHomCone

/-!
# An exact sharp chart after a base modification and an étale base change

Let `k` be an algebraically closed field of characteristic zero, `(B, D_B)` a base, `(W, D_W, f)` a
log smooth `B`-scheme (`IsLogSmoothOver`), `β₀ : (B₀, D₀) ⟶ (B, D_B)` a base modification
(`IsBaseModification`) and `(W₀, D_{W₀}, f₀)` with `g₀ : W₀ ⟶ W` the base change of `W` along `β₀`
(`IsNormalizedBaseChange`). Let `w ∈ W`, and let `c = (V, u, Q, θ, m, φ, ψ)` be an exact sharp
chart of `W` at `w` (`SharpChartOverBase.IsExact`): an open `V ⊆ B`, functions `u_1, …, u_r` on
`V`, a sharp monoid `Q` with `θ : ℕ^r → Q`, an integer `m ≥ 0`, a morphism `φ : U ⟶ W` from the
domain `U` of the chart, an étale `ψ` from `U` to `V ×_{𝔸^r} 𝔸_Q × 𝔸^m`, where `𝔸_Q = Spec k[Q]`,
`𝔸^n` is affine `n`-space over `k`, and the fibre product is taken over `(u_1, …, u_r) : V → 𝔸^r`
and the morphism `𝔸_Q → 𝔸^r` induced by `θ`, and a point `x̃ ∈ U` with `φ(x̃) = w`. Write `χ^q` for
the monomial on `U` of `q ∈ Q`, `Qᵍᵖ` for the group completion of `Q` and `θᵍᵖ : ℤ^r → Qᵍᵖ` for the
map induced by `θ`, `L = {l ∈ Qᵍᵖ : n l ∈ θᵍᵖ(ℤ^r) for some n ≥ 1}` for the saturated base lattice,
`Γ_f = Qᵍᵖ / L`, `[q] ∈ Γ_f` for the class of `q ∈ Q`, and `𝒪(X)ˣ` for the units of `Γ(X, 𝒪_X)`.
Let `w₀ ∈ W₀` lie over `w`. Then there are

* an étale `π₀ : B₀' ⟶ B₀` with `B₀'` affine and connected, and a point `b₀'` over `f₀(w₀)`;
* the étale base change `(W₀', D_{W₀'}, f₀')` of `W₀` along `π₀` (`IsEtaleBaseChange`) with
  projection `p₀ : W₀' ⟶ W₀`, and a point `w₀'` over `w₀` and `b₀'`;
* an exact sharp chart `c₀ = (V₀, v, Q₀, θ₀, m₀, φ₀, ψ₀)` of `W₀'` at `w₀'`, with parts as for `c`,
  domain `U₀`, point `x̃₀`, monomials `χ^{q₀}` for `q₀ ∈ Q₀`, `V₀ = B₀'`, saturated base lattice
  `L₀` and `Γ_{f,0} = Q₀ᵍᵖ / L₀`;
* a morphism `h : U₀ ⟶ U` with `φ ∘ h = g₀ ∘ p₀ ∘ φ₀` and `h(x̃₀) = x̃`;
* a monoid homomorphism `ι : Q → Q₀` and homomorphisms `μ : Qᵍᵖ → 𝒪(U₀)ˣ`, `ρ : L → 𝒪(B₀')ˣ`,

such that `h^* χ^q = μ(q) χ^{ι(q)}` for `q ∈ Q`, `ι` maps each class `Q_c = {q ∈ Q : [q] = c}`,
`c ∈ Γ_f`, into a single class of `Γ_{f,0}`, and for `p ∈ L` the unit
`ζ_p = μ(p) / (f₀' φ₀)^* ρ(p)` of `U₀` satisfies `ζ_p^n = 1` for some `n ≥ 1` and is locally
constant with values `n`-th roots of unity.

## Main results

* `SharpChartOverBase.IsExact.exists_chart_of_isNormalizedBaseChange`: for an exact sharp chart `c`
  of `W` at `w` and `w₀ ∈ W₀` over `w`, there are an étale `π₀ : B₀' ⟶ B₀`, a point `w₀'`, an exact
  sharp chart `c₀` of `W₀'` at `w₀'` and data `h`, `ι`, `μ`, `ρ` comparing the monomials of `c₀`
  with those of `c`.

## Implementation notes

* In [ATW_relative] the morphism `h` lands in an open neighbourhood of `x̃` in `U`; since a
  morphism into such a neighbourhood is a morphism into `U` with the same pullbacks of monomials,
  the statement is made with `h : U₀ ⟶ U`.
* The base of the étale base change is `(B₀', π₀⁻¹(D₀)_red)` with structure morphism `π₀ ≫ s_{B₀}`,
  where `s_{B₀} : B₀ ⟶ Spec k` is that of `B₀`, and divisor `Mori.preimageDivisor π₀ D₀.supp`, as
  in `ToroidalChartOverBase.exists_chart_of_isEtaleBaseChange`.
* Group completions are `Algebra.GrothendieckAddGroup`, and `θᵍᵖ` is
  `Algebra.GrothendieckAddGroup.lift (of ∘ θ)`. The saturated base lattice `L` is the preimage of
  the torsion subgroup of `Qᵍᵖ / θᵍᵖ(ℤ^r)`, as in `ToroidalChartOverBase.gradedLocalModel`, so
  `Γ_f = Qᵍᵖ / L` is its index type; the condition on `ι` says that `q, q'` of the same class have
  `ι(q), ι(q')` of the same class.
* `μ` and `ρ` are monoid homomorphisms from `Multiplicative Qᵍᵖ` and `Multiplicative L`. The
  pullback `(f₀' φ₀)^*` on units is `Units.map` of `(φ₀ ≫ f₀').appTop`. Local constancy of `ζ_p`
  says that every point of `U₀` has an open neighbourhood `O` on which `ζ_p` restricts to the image
  of an `n`-th root of unity `ξ ∈ k` under the structure morphism `O ⟶ Spec k`.
* The monomial `χ^q` on `U` is the pullback of `AddMonoidAlgebra.of' k Q q ∈ k[Q] = Γ(𝔸_Q)` along
  `ψ` and the projection of the model to `𝔸_Q`, as in `SharpChartOverBase`.
* [ATW_relative] works over `ℂ`; here `k` is algebraically closed of characteristic zero, the
  setting of `ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace AlgebraizationChartAux

/-- A unit of a `k`-scheme with `ζ ^ n = 1` equals a constant `n`-th root of unity near each
point (`k` algebraically closed of characteristic zero). -/
private theorem exists_eq_algebraMap_of_pow_eq_one {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {R : Type*} [CommRing R] [IsLocalRing R] (a : k →+* R) (z : R) (n : ℕ)
    (hn : 0 < n) (hz : z ^ n = 1) : ∃ ξ : k, ξ ^ n = 1 ∧ z = a ξ := by
  classical
  let P : Polynomial k := Polynomial.X ^ n - 1
  have hmonic : P.Monic := by
    simpa [P] using Polynomial.monic_X_pow_sub_C (1 : k) hn.ne'
  have hsep : P.Separable := by
    simpa [P] using Polynomial.separable_X_pow_sub_C (1 : k) (Nat.cast_ne_zero.2 hn.ne') one_ne_zero
  have hprod : ∏ ξ ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C ξ) = P := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      IsAlgClosed.card_roots_eq_natDegree
    refine Eq.trans ?_ h1
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hsep).dedup]
  have hroot : ∀ ξ ∈ P.roots.toFinset, ξ ^ n = 1 := by
    intro ξ hξ
    have := (Polynomial.mem_roots hmonic.ne_zero).1 (Multiset.mem_toFinset.1 hξ)
    simpa [P, sub_eq_zero] using this
  have hz0 : ∏ ξ ∈ P.roots.toFinset, (z - a ξ) = 0 := by
    have h2 := congrArg (Polynomial.eval₂ a z) hprod
    simp only [Polynomial.eval₂_finset_prod, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h2
    rw [h2]
    simp [P, hz]
  have hex : ∃ ξ ∈ P.roots.toFinset, z - a ξ = 0 := by
    by_cases hnu : ∃ ξ ∈ P.roots.toFinset, ¬ IsUnit (z - a ξ)
    · obtain ⟨ξ₀, hξ₀, hnu₀⟩ := hnu
      refine ⟨ξ₀, hξ₀, ?_⟩
      have hunit : ∀ ξ ∈ P.roots.toFinset.erase ξ₀, IsUnit (z - a ξ) := by
        intro ξ hξ
        by_contra hnu'
        have hne : ξ ≠ ξ₀ := (Finset.mem_erase.1 hξ).1
        have h1 : z - a ξ ∈ IsLocalRing.maximalIdeal R := hnu'
        have h2 : z - a ξ₀ ∈ IsLocalRing.maximalIdeal R := hnu₀
        have h3 : a ξ₀ - a ξ ∈ IsLocalRing.maximalIdeal R := by
          have := Ideal.sub_mem _ h1 h2
          simpa using this
        have h4 : IsUnit (a ξ₀ - a ξ) := by
          rw [← map_sub]
          exact (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm hne))).map a
        exact (IsLocalRing.mem_maximalIdeal _).1 h3 h4
      rw [← Finset.mul_prod_erase _ _ hξ₀] at hz0
      have hu : IsUnit (∏ ξ ∈ P.roots.toFinset.erase ξ₀, (z - a ξ)) :=
        Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one hunit
      exact (hu.mul_left_eq_zero).1 hz0
    · have hnu' : ∀ ξ ∈ P.roots.toFinset, IsUnit (z - a ξ) := fun ξ hξ => by
        by_contra h
        exact hnu ⟨ξ, hξ, h⟩
      have : IsUnit (∏ ξ ∈ P.roots.toFinset, (z - a ξ)) :=
        Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one hnu'
      rw [hz0] at this
      exact absurd this not_isUnit_zero
  obtain ⟨ξ, hξ, hzξ⟩ := hex
  exact ⟨ξ, hroot ξ hξ, sub_eq_zero.1 hzξ⟩

private theorem topIso_hom_appTop {X : Scheme.{u}} (O : X.Opens) (iU : O ⟶ ⊤) (t : Γ(X, ⊤)) :
    O.topIso.hom (O.ι.appTop t) = X.presheaf.map iU.op t := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem exists_open_eq_const_of_pow_eq_one {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (ζ : Γ(X, ⊤)) (n : ℕ) (hn : 0 < n)
    (hζ : ζ ^ n = 1) (y : X) :
    ∃ (O : X.Opens) (ξ : k), y ∈ O ∧ ξ ^ n = 1 ∧
      O.ι.appTop ζ = (O.ι ≫ s).appTop ((Scheme.ΓSpecIso (.of k)).inv ξ) := by
  let κ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom
  let g : Γ(X, ⊤) →+* X.presheaf.stalk y := (X.presheaf.germ ⊤ y trivial).hom
  have hz : (g ζ) ^ n = 1 := by rw [← map_pow, hζ, map_one]
  obtain ⟨ξ, hξ, hzξ⟩ := exists_eq_algebraMap_of_pow_eq_one (g.comp κ) (g ζ) n hn hz
  obtain ⟨O, hyO, iU, iV, hOeq⟩ := TopCat.Presheaf.germ_eq X.presheaf (U := ⊤) (V := ⊤) y
    (show y ∈ (⊤ : X.Opens) from trivial) (show y ∈ (⊤ : X.Opens) from trivial) ζ (κ ξ) hzξ
  refine ⟨O, ξ, hyO, hξ, ?_⟩
  have hiV : iV = iU := Subsingleton.elim _ _
  rw [hiV] at hOeq
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  apply (ConcreteCategory.bijective_of_isIso (Scheme.Opens.topIso O).hom).1
  rw [topIso_hom_appTop O iU, topIso_hom_appTop O iU]
  exact hOeq

open Algebra in
/-- The saturated base lattice `L = {l ∈ Qᵍᵖ : n l ∈ θᵍᵖ(ℤ^r) for some n ≥ 1}`. -/
private noncomputable abbrev satLattice {ι Q : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) :
    AddSubgroup (GrothendieckAddGroup Q) :=
  (AddCommGroup.torsion (GrothendieckAddGroup Q ⧸
    (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)).range)).comap
    (QuotientAddGroup.mk' _)

private theorem gg_lift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) (x : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of x) = f x := by
  have h := DFunLike.congr_fun
    ((Algebra.GrothendieckAddGroup.lift (M := M) (G := G)).symm_apply_apply f) x
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  exact h

open Algebra in
private theorem mem_satLattice_iff {ι Q : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q)
    (x : GrothendieckAddGroup Q) :
    x ∈ satLattice θ ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)).range := by
  rw [AddSubgroup.mem_comap, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  refine exists_congr fun n => and_congr_right fun hn => ?_
  rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]

open Algebra in
/-- A homomorphism of monoids sending the base generators into the image of the new base
respects the classes modulo the saturated base lattices. -/
private theorem class_map {ι ι' Q Q' : Type*} [AddCommMonoid Q] [AddCommMonoid Q']
    (θ : (ι →₀ ℕ) →+ Q) (θ' : (ι' →₀ ℕ) →+ Q') (κ : Q →+ Q')
    (hgen : ∀ i, ∃ b : ι' →₀ ℕ, κ (θ (Finsupp.single i 1)) = θ' b) (q q' : Q)
    (h : (QuotientAddGroup.mk (GrothendieckAddGroup.of q) :
        GrothendieckAddGroup Q ⧸ satLattice θ) = QuotientAddGroup.mk (GrothendieckAddGroup.of q')) :
    (QuotientAddGroup.mk (GrothendieckAddGroup.of (κ q)) :
        GrothendieckAddGroup Q' ⧸ satLattice θ') =
      QuotientAddGroup.mk (GrothendieckAddGroup.of (κ q')) := by
  classical
  choose b hb using hgen
  let ϑ : (ι →₀ ℕ) →+ (ι' →₀ ℕ) := Finsupp.liftAddHom fun i => multiplesHom _ (b i)
  have hϑ : κ.comp θ = θ'.comp ϑ := by
    refine Finsupp.addHom_ext fun i n => ?_
    have h1 : Finsupp.single i n = n • Finsupp.single i (1 : ℕ) := by simp
    simp only [AddMonoidHom.comp_apply, h1, map_nsmul]
    rw [hb i]
    simp [ϑ]
  let κg : GrothendieckAddGroup Q →+ GrothendieckAddGroup Q' :=
    GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q')).comp κ)
  have hκg : ∀ x, κg (GrothendieckAddGroup.of x) = GrothendieckAddGroup.of (κ x) := fun x =>
    gg_lift_of _ x
  have hcomm : κg.comp (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) =
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q')).comp θ')).comp
        (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := ι' →₀ ℕ)).comp ϑ)) := by
    apply GrothendieckAddGroup.lift.symm.injective
    refine AddMonoidHom.ext fun a => ?_
    simp only [GrothendieckAddGroup.lift_symm_apply, AddMonoidHom.comp_apply, gg_lift_of, hκg]
    rw [← AddMonoidHom.comp_apply κ θ, hϑ]; rfl
  have hmap : ∀ x ∈ satLattice θ, κg x ∈ satLattice θ' := by
    intro x hx
    obtain ⟨n, hn, z, hz⟩ := (mem_satLattice_iff θ x).1 hx
    refine (mem_satLattice_iff θ' _).2 ⟨n, hn, ?_⟩
    refine ⟨(GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := ι' →₀ ℕ)).comp ϑ)) z, ?_⟩
    have := congrArg κg hz
    rw [map_nsmul] at this
    rw [← this]
    exact (DFunLike.congr_fun hcomm z).symm
  rw [QuotientAddGroup.eq] at h ⊢
  have := hmap _ h
  rwa [map_add, map_neg, hκg, hκg] at this

private theorem equiv_gen {ι ι' Q Q' : Type*} [AddCommMonoid Q] [AddCommMonoid Q']
    (θ : (ι →₀ ℕ) →+ Q) (θ' : (ι' →₀ ℕ) →+ Q') (e : Q ≃+ Q') (ε : ι ≃ ι')
    (hgen : ∀ i, e (θ (Finsupp.single i 1)) = θ' (Finsupp.single (ε i) 1)) (a : ι →₀ ℕ) :
    e (θ a) = θ' (Finsupp.domCongr ε a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single i n =>
    have h1 : Finsupp.single i n = n • Finsupp.single i (1 : ℕ) := by simp
    rw [h1, map_nsmul, map_nsmul, map_nsmul, hgen i, Finsupp.domCongr_apply]
    rw [← map_nsmul]
    simp [Finsupp.mapDomain_single]

open Algebra in
private theorem isExact_iff_monoid {ι Q : Type*} [AddCommMonoid Q] [IsCancelAdd Q]
    (θ : (ι →₀ ℕ) →+ Q) :
    (∀ q : Q, GrothendieckAddGroup.of q ∈ Set.range
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) → q ∈ Set.range θ) ↔
    ∀ (q : Q) (a b : ι →₀ ℕ), q + θ b = θ a → q ∈ Set.range θ := by
  constructor
  · intro h q a b hab
    apply h
    refine ⟨GrothendieckAddGroup.of a - GrothendieckAddGroup.of b, ?_⟩
    rw [map_sub, gg_lift_of, gg_lift_of]
    show GrothendieckAddGroup.of (θ a) - GrothendieckAddGroup.of (θ b) = _
    rw [← hab, map_add]
    abel
  · intro h q ⟨z, hz⟩
    obtain ⟨a, b, rfl⟩ := Helpers_lem_tzn1_base_change_chart_integral_closure.gg_exists z
    rw [map_sub, gg_lift_of, gg_lift_of] at hz
    refine h q a b (GrothendieckAddGroup.of_injective ?_)
    rw [map_add]
    simp only [AddMonoidHom.comp_apply] at hz
    rw [← hz]
    abel

open Algebra in
/-- Exactness of `θ` is transported along an isomorphism of the data. -/
private theorem isExact_transfer {ι ι' Q Q' : Type*} [AddCommMonoid Q] [AddCommMonoid Q']
    [IsCancelAdd Q] [IsCancelAdd Q']
    (θ : (ι →₀ ℕ) →+ Q) (θ' : (ι' →₀ ℕ) →+ Q') (e : Q ≃+ Q') (ε : ι ≃ ι')
    (h : ∀ a, e (θ a) = θ' (Finsupp.domCongr ε a))
    (hex : ∀ q : Q, GrothendieckAddGroup.of q ∈ Set.range
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) → q ∈ Set.range θ) :
    ∀ q' : Q', GrothendieckAddGroup.of q' ∈ Set.range
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q')).comp θ')) →
        q' ∈ Set.range θ' := by
  rw [isExact_iff_monoid] at hex ⊢
  intro q' a' b' hab'
  have hdc : ∀ c : ι' →₀ ℕ, Finsupp.domCongr ε (Finsupp.domCongr ε.symm c) = c := by
    intro c; ext i; simp [Finsupp.domCongr_apply]
  have key : e.symm q' + θ (Finsupp.domCongr ε.symm b') = θ (Finsupp.domCongr ε.symm a') := by
    apply e.injective
    rw [map_add, e.apply_symm_apply, h, h, hdc, hdc]
    exact hab'
  obtain ⟨c, hc⟩ := hex _ _ _ key
  refine ⟨Finsupp.domCongr ε c, ?_⟩
  rw [← h, hc, e.apply_symm_apply]

private theorem restrict_aux {U' U Z : Scheme.{u}} (ι : U' ⟶ U) (P : U ⟶ Z) (Q' : U' ⟶ Z)
    (y : U') (S : Set Z) (hQ : Q' = ι ≫ P) (h : P.base (ι.base y) ∉ S) : Q'.base y ∉ S := by
  subst hQ; exact h

/-- Restriction of a sharp chart to an open neighbourhood of its point. -/
private noncomputable def restrictChart {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : SharpChartOverBase sB DB f DW w) (O : c.U.Opens) (hx : c.x ∈ O) :
    SharpChartOverBase sB DB f DW w :=
  haveI : Etale c.φ := c.etale_φ
  haveI : Etale c.ψ := c.etale_ψ
  { toToroidalChartOverBase :=
      { c.toToroidalChartOverBase with
        U := O.toScheme
        φ := O.ι ≫ c.φ
        etale_φ := inferInstance
        mem_range := ⟨⟨c.x, hx⟩, c.φ_x⟩
        range_subset := by
          rintro _ ⟨y, rfl⟩
          exact c.range_subset ⟨O.ι.base y, rfl⟩
        ψ := O.ι ≫ c.ψ
        etale_ψ := inferInstance
        pr_comp_ψ := by
          simpa only [Category.assoc] using congrArg (O.ι ≫ ·) c.pr_comp_ψ
        comap_eq := by
          have h := congrArg (fun J => J.comap O.ι) c.comap_eq
          simp only [← Scheme.IdealSheafData.comap_comp] at h
          rw [← Scheme.IdealSheafData.comap_comp, Category.assoc]
          exact h }
    x := ⟨c.x, hx⟩
    φ_x := c.φ_x
    isSharpAddMonoid := c.isSharpAddMonoid
    not_mem_basicOpen_u := c.not_mem_basicOpen_u
    not_mem_basicOpen_monomial := fun q hq =>
      restrict_aux O.ι _ _ ⟨c.x, hx⟩ _ (by exact Category.assoc _ _ _)
        (c.not_mem_basicOpen_monomial q hq) }

/-- The same chart, regarded at another point of the image of `φ`. -/
private noncomputable def repoint {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (w' : W) (hw' : w' ∈ Set.range c.φ.base) :
    ToroidalChartOverBase sB DB f DW w' :=
  { c with
    isBaseChart :=
      { mem := by
          obtain ⟨x, rfl⟩ := hw'
          exact c.range_subset ⟨x, rfl⟩
        smooth := c.isBaseChart.smooth
        comap_monoidToricBoundary := c.isBaseChart.comap_monoidToricBoundary }
    mem_range := hw' }

/-- The chart of an étale base change, in terms of the chart `cA` it comes from. -/
private theorem etale_chart_data {k : Type u} [Field k] {B₀ W₀ B₁ W₁ : Scheme.{u}}
    {sB₀ : B₀ ⟶ Spec (.of k)} {D₀ : Mori.Divisor B₀} {f₀ : W₀ ⟶ B₀} {DW₀ : W₀.IdealSheafData}
    {π : B₁ ⟶ B₀} {g : W₁ ⟶ W₀} {f₁ : W₁ ⟶ B₁} {DW₁ : W₁.IdealSheafData}
    (hB₀ : IsSNCBase sB₀ D₀) (hDW₀ : IsReduced DW₀.subscheme) [Etale π] [IsAffine B₁]
    (h : IsEtaleBaseChange f₀ DW₀ π g f₁ DW₁) (w₁ : W₁) {w₀ : W₀}
    (cA : ToroidalChartOverBase sB₀ D₀ f₀ DW₀ w₀) (hw : g.base w₁ ∈ Set.range cA.φ.base) :
    ∃ (c₁ : ToroidalChartOverBase (π ≫ sB₀) (Mori.preimageDivisor π D₀.supp) f₁ DW₁ w₁)
      (hV : c₁.V = π ⁻¹ᵁ cA.V) (hr : c₁.r = cA.r) (ι₁ : cA.Q ≃+ c₁.Q)
      (eU : c₁.U ≅ pullback (cA.φ ≫ f₀) π),
      c₁.φ ≫ g = eU.hom ≫ pullback.fst (cA.φ ≫ f₀) π ≫ cA.φ ∧
      c₁.φ ≫ f₁ = eU.hom ≫ pullback.snd (cA.φ ≫ f₀) π ∧
      (∀ i : Fin cA.r, c₁.u (Fin.cast hr.symm i) =
        B₁.presheaf.map (homOfLE hV.le).op (π.app cA.V (cA.u i))) ∧
      (∀ i : Fin cA.r, ι₁ (cA.θ (Finsupp.single ⟨i⟩ 1)) =
        c₁.θ (Finsupp.single ⟨Fin.cast hr.symm i⟩ 1)) ∧
      ∀ q : cA.Q, (eU.hom ≫ pullback.fst (cA.φ ≫ f₀) π).appTop (ExactCriterionAux.chi cA q) =
        ExactCriterionAux.chi c₁ (ι₁ q) := by
  obtain ⟨c₁, hV, hr, ι₁, hm, eU, hu, hθ, hφg, hφf, hmon, -⟩ :=
    ToroidalChartOverBase.exists_chart_of_isEtaleBaseChange hB₀ hDW₀ h w₁
      (repoint cA (g.base w₁) hw)
  refine ⟨c₁, hV, hr, ι₁, eU, hφg, hφf, hu, hθ, fun q => ?_⟩
  have := hmon q
  simp only [ExactCriterionAux.chi, ExactCriterionAux.prQ, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply] at this ⊢
  exact this

set_option maxHeartbeats 1000000 in
/-- The étale base change step: the chart `cA` of `W₀` at `w₀` becomes, after the étale cover on
which the units `ε` have the characters `ρ`, a sharp chart `c₂` of the étale base change. -/
private theorem etale_step {k : Type u} [Field k] [CharZero k] {B₀ W₀ : Scheme.{u}}
    {sB₀ : B₀ ⟶ Spec (.of k)} {D₀ : Mori.Divisor B₀} {f₀ : W₀ ⟶ B₀} {DW₀ : W₀.IdealSheafData}
    (hB₀ : IsSNCBase sB₀ D₀) (hDW₀ : IsReduced DW₀.subscheme)
    {w₀ : W₀} (cA : SharpChartOverBase sB₀ D₀ f₀ DW₀ w₀)
    (V₃ : B₀.Opens) (hV₃ : V₃ ≤ cA.V) (hb₀ : f₀.base w₀ ∈ V₃)
    {ι : Type*} [Finite ι] {L : Type*} [AddCommGroup L] [AddGroup.FG L]
    (ϑ₀ : (ι →₀ ℤ) →+ L) (hϑ₀ : Function.Injective ϑ₀) (ε : ι → Γ(B₀, V₃)ˣ) :
    ∃ (B₀' : Scheme.{u}) (π₀ : B₀' ⟶ B₀) (b₀' : B₀') (W₀' : Scheme.{u}) (p₀ : W₀' ⟶ W₀)
      (f₀' : W₀' ⟶ B₀') (DW₀' : W₀'.IdealSheafData) (w₀' : W₀')
      (c₂ : SharpChartOverBase (π₀ ≫ sB₀) (Mori.preimageDivisor π₀ D₀.supp) f₀' DW₀' w₀')
      (hπ : π₀ ⁻¹ᵁ V₃ = ⊤) (q₁ : c₂.U ⟶ cA.U) (ι₁ : cA.Q →+ c₂.Q)
      (ρ : Multiplicative L →* (Γ(B₀', ⊤))ˣ),
      Etale π₀ ∧ IsAffine B₀' ∧ ConnectedSpace B₀' ∧ π₀.base b₀' = f₀.base w₀ ∧
      IsEtaleBaseChange f₀ DW₀ π₀ p₀ f₀' DW₀' ∧ p₀.base w₀' = w₀ ∧ f₀'.base w₀' = b₀' ∧
      (cA.IsExact → c₂.IsExact) ∧ c₂.V = ⊤ ∧
      c₂.φ ≫ p₀ = q₁ ≫ cA.φ ∧ c₂.φ ≫ f₀' ≫ π₀ = q₁ ≫ cA.φ ≫ f₀ ∧ q₁.base c₂.x = cA.x ∧
      (∀ q : cA.Q, q₁.appTop (ExactCriterionAux.chi cA.toToroidalChartOverBase q) =
        ExactCriterionAux.chi c₂.toToroidalChartOverBase (ι₁ q)) ∧
      (∀ b : ULift.{u} (Fin cA.r) →₀ ℕ, ∃ b' : ULift.{u} (Fin c₂.r) →₀ ℕ,
        ι₁ (cA.θ b) = c₂.θ b') ∧
      ∀ i, (ρ (.ofAdd (ϑ₀ (Finsupp.single i 1))) : Γ(B₀', ⊤)) =
        π₀.appLE V₃ ⊤ hπ.ge (ε i : Γ(B₀, V₃)) := by
  classical
  haveI : IsLocallyNoetherian B₀ := by
    haveI := hB₀.isVariety
    haveI : LocallyOfFiniteType sB₀ := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian sB₀
  obtain ⟨B₀', π₀, hπ, b₀', ρ, hét, haff, hconn, hπb, hρ⟩ :=
    exists_etale_isAffine_connectedSpace_units_hom sB₀ V₃ (f₀.base w₀) hb₀ ϑ₀ hϑ₀ ε
  haveI := hét
  haveI := haff
  let p₀ : pullback f₀ π₀ ⟶ W₀ := pullback.fst f₀ π₀
  let f₀' : pullback f₀ π₀ ⟶ B₀' := pullback.snd f₀ π₀
  have hbc' : IsEtaleBaseChange f₀ DW₀ π₀ p₀ f₀' (DW₀.comap p₀).radical :=
    ⟨IsPullback.of_hasPullback f₀ π₀, rfl⟩
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := cA.φ ≫ f₀) (g := π₀)
    cA.x b₀' (by
      rw [hπb]
      show f₀.base (cA.φ.base cA.x) = _
      rw [cA.φ_x])
  let Θ : pullback (cA.φ ≫ f₀) π₀ ⟶ pullback f₀ π₀ :=
    pullback.lift (pullback.fst (cA.φ ≫ f₀) π₀ ≫ cA.φ) (pullback.snd (cA.φ ≫ f₀) π₀)
      (by rw [Category.assoc]; exact pullback.condition)
  have hΘ1 : Θ ≫ p₀ = pullback.fst (cA.φ ≫ f₀) π₀ ≫ cA.φ := pullback.lift_fst _ _ _
  have hΘ2 : Θ ≫ f₀' = pullback.snd (cA.φ ≫ f₀) π₀ := pullback.lift_snd _ _ _
  let w₀' : ↑(pullback f₀ π₀) := Θ.base z
  have hp₀ : p₀.base w₀' = w₀ := by
    have := congrArg (fun m => m.base z) hΘ1
    refine this.trans ?_
    show cA.φ.base ((pullback.fst (cA.φ ≫ f₀) π₀).base z) = w₀
    rw [hz1, cA.φ_x]
  have hf₀' : f₀'.base w₀' = b₀' := by
    have := congrArg (fun m => m.base z) hΘ2
    exact this.trans hz2
  obtain ⟨c₁, hV, hr, ι₁, eU, hφg', hφf', hu, hθ, hchi'⟩ :=
    etale_chart_data hB₀ hDW₀ hbc' w₀' cA.toToroidalChartOverBase
      ⟨cA.x, by rw [hp₀]; exact cA.φ_x⟩
  have hφΘ : c₁.φ = eU.hom ≫ Θ := by
    refine pullback.hom_ext ?_ ?_
    · show c₁.φ ≫ p₀ = (eU.hom ≫ Θ) ≫ p₀
      rw [hφg', Category.assoc, hΘ1]
    · show c₁.φ ≫ f₀' = (eU.hom ≫ Θ) ≫ f₀'
      rw [hφf', Category.assoc, hΘ2]
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : c₁.U ⟶ cA.U, q₁ = eU.hom ≫ pullback.fst (cA.φ ≫ f₀) π₀ :=
    ⟨_, rfl⟩
  have hx₂ : eU.hom.base (eU.inv.base z) = z := congrArg (fun m => m.base z) eU.inv_hom_id
  have hq₁x : q₁.base (eU.inv.base z) = cA.x := by
    rw [hq₁]
    show (pullback.fst (cA.φ ≫ f₀) π₀).base (eU.hom.base (eU.inv.base z)) = cA.x
    rw [hx₂, hz1]
  have hφx : c₁.φ.base (eU.inv.base z) = w₀' := by
    rw [hφΘ]
    show Θ.base (eU.hom.base (eU.inv.base z)) = Θ.base z
    rw [hx₂]
  have hq₁φ : c₁.φ ≫ p₀ = q₁ ≫ cA.φ := by rw [hq₁, hφg', Category.assoc]
  have hq₁φf : c₁.φ ≫ f₀' ≫ π₀ = q₁ ≫ cA.φ ≫ f₀ := by
    rw [← Category.assoc, hφf', hq₁, Category.assoc, Category.assoc, ← pullback.condition]
  have hchi : ∀ q : cA.Q, q₁.appTop (ExactCriterionAux.chi cA.toToroidalChartOverBase q) =
      ExactCriterionAux.chi c₁ (ι₁ q) := by
    intro q; rw [hq₁]; exact hchi' q
  have hsharp : IsSharpAddMonoid c₁.Q := by
    haveI : Subsingleton (AddUnits cA.Q) := cA.isSharpAddMonoid
    exact Function.Injective.subsingleton (f := AddUnits.map (ι₁.symm : c₁.Q →+ cA.Q))
      (AddUnits.map_injective ι₁.symm.injective)
  have hnu : ∀ i : Fin c₁.r, f₀'.base w₀' ∉ B₀'.basicOpen (c₁.u i) := by
    intro i hi
    have hi' := hu (Fin.cast hr i)
    rw [show Fin.cast hr.symm (Fin.cast hr i) = i from Fin.ext rfl] at hi'
    rw [hi', Scheme.basicOpen_res] at hi
    have h2 : f₀'.base w₀' ∈ B₀'.basicOpen (π₀.app cA.V (cA.u (Fin.cast hr i))) := hi.2
    rw [← Scheme.preimage_basicOpen] at h2
    apply cA.not_mem_basicOpen_u (Fin.cast hr i)
    have h3 : π₀.base (f₀'.base w₀') ∈ B₀.basicOpen (cA.u (Fin.cast hr i)) := h2
    rwa [hf₀', hπb] at h3
  have hmono : ∀ q' : c₁.Q, q' ≠ 0 → ¬ ExactCriterionAux.NV c₁ (eU.inv.base z) q' := by
    intro q' hq' hnv
    have hq : ι₁.symm q' ≠ 0 := fun h => hq' (by rw [← ι₁.apply_symm_apply q', h, map_zero])
    have h1 : ExactCriterionAux.NV c₁ (eU.inv.base z) (ι₁ (ι₁.symm q')) := by
      rwa [ι₁.apply_symm_apply]
    have h2 := (ExactCriterionAux.nv_of_comp_eq cA.toToroidalChartOverBase c₁ q₁ (ι₁.symm q')
      (ι₁ (ι₁.symm q')) 1 (by rw [Units.val_one, one_mul]; exact hchi _) (eU.inv.base z)).1 h1
    rw [hq₁x] at h2
    exact cA.not_mem_basicOpen_monomial _ hq h2
  let c₂ : SharpChartOverBase (π₀ ≫ sB₀) (Mori.preimageDivisor π₀ D₀.supp) f₀'
      (DW₀.comap p₀).radical w₀' :=
    { toToroidalChartOverBase := c₁
      x := eU.inv.base z
      φ_x := hφx
      isSharpAddMonoid := hsharp
      not_mem_basicOpen_u := hnu
      not_mem_basicOpen_monomial := fun q' hq' hnv => hmono q' hq' hnv }
  let εe : ULift.{u} (Fin cA.r) ≃ ULift.{u} (Fin c₁.r) :=
    Equiv.ulift.trans ((finCongr hr.symm).trans Equiv.ulift.symm)
  have hrel : ∀ a, ι₁ (cA.θ a) = c₁.θ (Finsupp.domCongr εe a) :=
    equiv_gen cA.θ c₁.θ ι₁ εe (fun j => hθ j.down)
  have hgen : ∀ b : ULift.{u} (Fin cA.r) →₀ ℕ, ∃ b' : ULift.{u} (Fin c₁.r) →₀ ℕ,
      ι₁ (cA.θ b) = c₁.θ b' := fun b => ⟨_, hrel b⟩
  have hexact : cA.IsExact → c₂.IsExact := fun hex =>
    isExact_transfer cA.θ c₁.θ ι₁ εe hrel hex
  have hVtop : c₁.V = ⊤ := by
    rw [hV]
    have h1 : π₀ ⁻¹ᵁ V₃ ≤ π₀ ⁻¹ᵁ cA.V := fun x hx => hV₃ hx
    rw [hπ] at h1
    exact top_le_iff.1 h1
  exact ⟨B₀', π₀, b₀', _, p₀, f₀', _, w₀', c₂, hπ, q₁, ι₁.toAddMonoidHom, ρ, hét, haff, hconn,
    hπb, hbc', hp₀, hf₀', hexact, hVtop, hq₁φ, hq₁φf, hq₁x, hchi, hgen, hρ⟩

open Algebra in
private theorem exists_extend_hom {M : Type*} [AddCommMonoid M] {G : Type*} [CommGroup G]
    (m : Multiplicative M →* G) :
    ∃ μ : Multiplicative (GrothendieckAddGroup M) →* G, ∀ x : M,
      μ (Multiplicative.ofAdd (GrothendieckAddGroup.of x)) = m (Multiplicative.ofAdd x) := by
  let m' : M →+ Additive G :=
    { toFun := fun x => Additive.ofMul (m (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun a b => by simp [ofAdd_add] }
  refine ⟨{ toFun := fun x => (GrothendieckAddGroup.lift m' x.toAdd).toMul
            map_one' := by simp
            map_mul' := fun a b => by simp }, fun x => ?_⟩
  show (GrothendieckAddGroup.lift m' (GrothendieckAddGroup.of x)).toMul = _
  rw [gg_lift_of]
  rfl

open Algebra in
private theorem exists_dual_of_exact {Q ι : Type*} [AddCommMonoid Q] [IsToricAddMonoid Q]
    (θ : (ι →₀ ℕ) →+ Q)
    (hinj : Function.Injective
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)))
    (hexact : ∀ q : Q, GrothendieckAddGroup.of q ∈ Set.range
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) → q ∈ Set.range θ)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∃ s : GrothendieckAddGroup Q →+ ℝ, (∀ q : Q, 0 ≤ s (GrothendieckAddGroup.of q)) ∧
      ∀ i, s (GrothendieckAddGroup.of (θ (Finsupp.single i 1))) = t i := by
  have := IsToricAddMonoid.image_dual_eq_nonneg_of_exact θ hinj hexact
  have ht' : t ∈ {t : ι → ℝ | ∀ i, 0 ≤ t i} := ht
  rw [← this] at ht'
  obtain ⟨s, hs, hst⟩ := ht'
  exact ⟨s, hs, fun i => congrFun hst i⟩

open Algebra in
private theorem of_theta_mem_satLattice {ι Q : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q)
    (b : ι →₀ ℕ) : GrothendieckAddGroup.of (θ b) ∈ satLattice θ := by
  refine (mem_satLattice_iff θ _).2 ⟨1, one_pos, GrothendieckAddGroup.of b, ?_⟩
  rw [one_nsmul]
  exact gg_lift_of _ b

open Algebra in
/-- If two characters of `Qᵍᵖ` and of the saturated base lattice agree on the images of the base
generators, then their quotient has a positive power equal to `1` on the lattice. -/
private theorem zeta_pow_eq_one {ι Q : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q)
    {R : Type*} [CommGroup R] (M : Multiplicative (GrothendieckAddGroup Q) →* R)
    (N : Multiplicative (satLattice θ) →* R)
    (hgen : ∀ i : ι, M (Multiplicative.ofAdd (GrothendieckAddGroup.of (θ (Finsupp.single i 1)))) =
      N (Multiplicative.ofAdd ⟨GrothendieckAddGroup.of (θ (Finsupp.single i 1)),
        of_theta_mem_satLattice θ _⟩))
    (p : satLattice θ) :
    ∃ n : ℕ, 0 < n ∧ (M (Multiplicative.ofAdd (p : GrothendieckAddGroup Q)) /
      N (Multiplicative.ofAdd p)) ^ n = 1 := by
  have h1 : ∀ b : ι →₀ ℕ, M (Multiplicative.ofAdd (GrothendieckAddGroup.of (θ b))) =
      N (Multiplicative.ofAdd ⟨GrothendieckAddGroup.of (θ b), of_theta_mem_satLattice θ b⟩) := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero =>
      have e : (⟨GrothendieckAddGroup.of (θ 0), of_theta_mem_satLattice θ 0⟩ : satLattice θ) = 0 :=
        Subtype.ext (by simp)
      rw [e]; simp
    | add f g hf hg =>
      have e : (⟨GrothendieckAddGroup.of (θ (f + g)), of_theta_mem_satLattice θ (f + g)⟩ :
          satLattice θ) = ⟨GrothendieckAddGroup.of (θ f), of_theta_mem_satLattice θ f⟩ +
            ⟨GrothendieckAddGroup.of (θ g), of_theta_mem_satLattice θ g⟩ :=
        Subtype.ext (by simp)
      rw [e, ofAdd_add, map_mul, ← hf, ← hg, map_add, map_add, ofAdd_add, map_mul]
    | single i n =>
      have e : (⟨GrothendieckAddGroup.of (θ (Finsupp.single i n)),
          of_theta_mem_satLattice θ _⟩ : satLattice θ) =
          n • ⟨GrothendieckAddGroup.of (θ (Finsupp.single i 1)), of_theta_mem_satLattice θ _⟩ :=
        Subtype.ext (by
          have : Finsupp.single i n = n • Finsupp.single i (1 : ℕ) := by simp
          rw [AddSubgroup.coe_nsmul]
          show GrothendieckAddGroup.of (θ (Finsupp.single i n)) = _
          rw [this, map_nsmul, map_nsmul])
      rw [e, ofAdd_nsmul, map_pow, ← hgen i]
      have : GrothendieckAddGroup.of (θ (Finsupp.single i n)) =
          n • GrothendieckAddGroup.of (θ (Finsupp.single i 1)) := by
        have : Finsupp.single i n = n • Finsupp.single i (1 : ℕ) := by simp
        rw [this, map_nsmul, map_nsmul]
      rw [this, ofAdd_nsmul, map_pow]
  obtain ⟨n, hn, z, hz⟩ := (mem_satLattice_iff θ p).1 p.2
  obtain ⟨a, b, rfl⟩ := Helpers_lem_tzn1_base_change_chart_integral_closure.gg_exists z
  refine ⟨n, hn, ?_⟩
  have hz' : GrothendieckAddGroup.of (θ a) - GrothendieckAddGroup.of (θ b) =
      n • (p : GrothendieckAddGroup Q) := by
    rw [map_sub, gg_lift_of, gg_lift_of] at hz
    exact hz
  have e : n • p = ⟨GrothendieckAddGroup.of (θ a), of_theta_mem_satLattice θ a⟩ -
      ⟨GrothendieckAddGroup.of (θ b), of_theta_mem_satLattice θ b⟩ :=
    Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_sub]; exact hz'.symm)
  have hM : M (Multiplicative.ofAdd (n • (p : GrothendieckAddGroup Q))) =
      M (Multiplicative.ofAdd (p : GrothendieckAddGroup Q)) ^ n := by
    rw [ofAdd_nsmul, map_pow]
  have hN : N (Multiplicative.ofAdd (n • p)) = N (Multiplicative.ofAdd p) ^ n := by
    rw [ofAdd_nsmul, map_pow]
  rw [div_pow, ← hM, ← hN, ← hz', e, ofAdd_sub, ofAdd_sub, map_div, map_div, h1, h1]
  exact div_self' _

private theorem isUnit_restr_of_le {X : Scheme.{u}} {U V : X.Opens} (f : Γ(X, U))
    (hV : V ≤ X.basicOpen f) :
    IsUnit (X.presheaf.map (homOfLE (hV.trans (X.basicOpen_le f))).op f) := by
  have h := RingedSpace.isUnit_res_basicOpen X.toRingedSpace f
  have h2 := h.map (X.presheaf.map (homOfLE hV).op).hom
  convert h2 using 1
  erw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

private theorem presheaf_map_top_injective {X : Scheme.{u}} (P : X.Opens) (hP : ⊤ ≤ P)
    (a b : Γ(X, ⊤))
    (h : X.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op a =
      X.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op b) : a = b := by
  have h2 := congrArg (X.presheaf.map (homOfLE hP).op).hom h
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp] at h2
  have : (homOfLE (le_top : P ≤ ⊤)).op ≫ (homOfLE hP).op = 𝟙 _ := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id] at h2
  exact h2

private theorem mem_finset_inf {X : Type*} [TopologicalSpace X] {J : Type*} (s : Finset J)
    (U : J → TopologicalSpace.Opens X) (x : X) (h : ∀ j ∈ s, x ∈ U j) : x ∈ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact trivial
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    exact ⟨h a (Finset.mem_insert_self _ _), ih fun j hj => h j (Finset.mem_insert_of_mem hj)⟩

/-- A neighbourhood of `b` on which finitely many sections not vanishing at `b` are units. -/
private theorem exists_nbhd_units_of_mem {B : Scheme.{u}} {V₂ : B.Opens} {J : Type*}
    (S : Finset J) (v : J → Γ(B, V₂)) (W : B.Opens) (b : B) (hb : b ∈ V₂) (hbW : b ∈ W)
    (hv : ∀ j ∈ S, b ∈ B.basicOpen (v j)) :
    ∃ (V₃ : B.Opens) (h₃ : V₃ ≤ V₂), V₃ ≤ W ∧ b ∈ V₃ ∧
      ∀ j ∈ S, IsUnit (B.presheaf.map (homOfLE h₃).op (v j)) := by
  refine ⟨V₂ ⊓ W ⊓ S.inf (fun j => B.basicOpen (v j)),
    inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right, ⟨⟨hb, hbW⟩,
      mem_finset_inf S _ b hv⟩, fun j hj => ?_⟩
  have hle : V₂ ⊓ W ⊓ S.inf (fun j => B.basicOpen (v j)) ≤ B.basicOpen (v j) :=
    inf_le_right.trans (Finset.inf_le hj)
  exact isUnit_restr_of_le (v j) hle

private theorem isUnit_restr_mul_prod {B : Scheme.{u}} {V₂ V₃ : B.Opens} (h₃ : V₃ ≤ V₂)
    {J : Type*} (S : Finset J) (v : J → Γ(B, V₂)) (e : (Γ(B, V₂))ˣ) (a : J → ℕ)
    (hv : ∀ j ∈ S, IsUnit (B.presheaf.map (homOfLE h₃).op (v j))) :
    IsUnit (B.presheaf.map (homOfLE h₃).op (↑e * ∏ j ∈ S, v j ^ a j)) := by
  rw [map_mul, map_prod]
  refine IsUnit.mul (e.isUnit.map _) ?_
  exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    (fun j hj => by rw [map_pow]; exact (hv j hj).pow _)

open Algebra in
private theorem satLattice_fg {Q : Type*} [AddCommMonoid Q] [IsToricAddMonoid Q]
    (S : AddSubgroup (GrothendieckAddGroup Q)) : AddGroup.FG S := by
  haveI : Module.Finite ℤ (GrothendieckAddGroup Q) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 inferInstance)
  haveI : IsNoetherian ℤ (GrothendieckAddGroup Q) := inferInstance
  have : Module.Finite ℤ (AddSubgroup.toIntSubmodule S) := inferInstance
  exact Module.Finite.iff_addGroup_fg.1 this

open Algebra in
/-- The homomorphism `ℤ^r → L` sending `e_i` to `θᵍᵖ(e_i)` is injective. -/
private theorem exists_theta_hom {ι Q : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q)
    (hinj : Function.Injective
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ))) :
    ∃ ϑ₀ : (ι →₀ ℤ) →+ satLattice θ, Function.Injective ϑ₀ ∧ ∀ i : ι,
      ((ϑ₀ (Finsupp.single i 1) : satLattice θ) : GrothendieckAddGroup Q) =
        GrothendieckAddGroup.of (θ (Finsupp.single i 1)) := by
  classical
  let ϑ₀ : (ι →₀ ℤ) →+ satLattice θ := Finsupp.liftAddHom fun i =>
    zmultiplesHom (satLattice θ) ⟨GrothendieckAddGroup.of (θ (Finsupp.single i 1)),
      of_theta_mem_satLattice θ _⟩
  have hϑ : ∀ (i : ι) (z : ℤ), ((ϑ₀ (Finsupp.single i z) : satLattice θ) :
      GrothendieckAddGroup Q) = z • GrothendieckAddGroup.of (θ (Finsupp.single i 1)) := by
    intro i z
    simp only [ϑ₀, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
    rfl
  obtain ⟨ψ, ρ, hρψ, hψs, -⟩ := exists_retraction ι
  refine ⟨ϑ₀, ?_, fun i => ?_⟩
  · intro a b hab
    have hab' : ((ϑ₀ a : satLattice θ) : GrothendieckAddGroup Q) = (ϑ₀ b : satLattice θ) :=
      congrArg Subtype.val hab
    have key : ∀ c : ι →₀ ℤ, ((ϑ₀ c : satLattice θ) : GrothendieckAddGroup Q) =
        GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ) (ψ c) := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, AddSubgroup.coe_add, hf, hg, map_add, map_add]
      | single i z =>
        rw [hϑ, hψs, map_zsmul, gg_lift_of]
        rfl
    rw [key, key] at hab'
    have := hinj hab'
    rw [← hρψ a, ← hρψ b, this]
  · have := hϑ i 1
    rwa [one_smul] at this

private theorem appTop_comp2 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (t : Γ(C, ⊤)) :
    (a ≫ b).appTop t = a.appTop (b.appTop t) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

private theorem appTop_comp3 {A B C D E : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (d : D ⟶ E) (t : Γ(E, ⊤)) :
    ((a ≫ b ≫ c) ≫ d).appTop t = a.appTop (b.appTop (c.appTop (d.appTop t))) := by
  rw [Category.assoc, appTop_comp2, appTop_comp2, appTop_comp2]

/-- Transport of a unit of the base through the pullbacks along `q₁` and `r`. -/
private theorem pullback_unit_eq {B U₁ U₂ B' : Scheme.{u}} (p : U₁ ⟶ B) (q₁ : U₂ ⟶ U₁)
    (r : U₂ ⟶ B') (π : B' ⟶ B) (hcomm : r ≫ π = q₁ ≫ p) (V₂ V₃ : B.Opens) (h₃ : V₃ ≤ V₂)
    (hp : ⊤ ≤ p ⁻¹ᵁ V₂) (hπ : π ⁻¹ᵁ V₃ = ⊤) (E : Γ(B, V₂)) (m : Γ(U₁, ⊤))
    (hm : U₁.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ V₂ ≤ ⊤)).op m = p.app V₂ E)
    (ε' : Γ(B, V₃)) (hε' : ε' = B.presheaf.map (homOfLE h₃).op E) :
    q₁.appTop m = r.appTop (π.appLE V₃ ⊤ hπ.ge ε') := by
  have h1 : m = p.appLE V₂ ⊤ hp E :=
    presheaf_map_top_injective _ hp _ _ (by rw [hm, ExactCriterionAux.map_top_appLE])
  have hq : ⊤ ≤ (q₁ ≫ p) ⁻¹ᵁ V₂ := fun y _ => hp (Set.mem_univ _)
  have hr : ⊤ ≤ (r ≫ π) ⁻¹ᵁ V₃ := fun y _ => by
    have : π.base (r.base y) ∈ V₃ := by
      have hy : r.base y ∈ π ⁻¹ᵁ V₃ := hπ ▸ trivial
      exact hy
    exact this
  have hr₂ : ⊤ ≤ (r ≫ π) ⁻¹ᵁ V₂ := fun y hy => h₃ (hr hy)
  rw [h1, hε', ExactCriterionAux.appTop_appLE q₁ p V₂ hp hq,
    ExactCriterionAux.appTop_appLE r π V₃ hπ.ge hr, ExactCriterionAux.appLE_restrict (r ≫ π) V₃ V₂
      h₃ hr hr₂]
  exact ExactCriterionAux.appLE_congr hcomm.symm V₂ hq hr₂ E

end AlgebraizationChartAux

set_option maxHeartbeats 4000000 in
/-- **An exact sharp chart after a base modification and an étale base change.** Let `(W, D_W, f)`
be a log smooth `B`-scheme, `β₀` a base modification with base change `g₀ : W₀ ⟶ W`,
`f₀ : W₀ ⟶ B₀`, `c` an exact sharp chart of `W` at `w` with saturated base lattice `L`, and
`w₀ ∈ W₀` over `w`. Then there are an étale `π₀ : B₀' ⟶ B₀` with `B₀'` affine and connected, a
point `b₀'` over `f₀(w₀)`, the étale base change `W₀'` of `W₀` along `π₀` with projection `p₀`, a
point `w₀'` over `w₀` and `b₀'`, an exact sharp chart `c₀` of `W₀'` at `w₀'` with `V₀ = B₀'`, a
morphism `h : U₀ ⟶ U` with `φ ∘ h = g₀ ∘ p₀ ∘ φ₀` and `h(x̃₀) = x̃`, and homomorphisms
`ι : Q → Q₀`, `μ : Qᵍᵖ → 𝒪(U₀)ˣ`, `ρ : L → 𝒪(B₀')ˣ` with (i) `h^* χ^q = μ(q) χ^{ι(q)}`,
(ii) `ι` respects the classes modulo the saturated base lattices, and (iii) for `p ∈ L` the unit
`μ(p) / (f₀' φ₀)^* ρ(p)` has `n`-th power `1` for some `n ≥ 1` and is locally constant with values
`n`-th roots of unity. -/
@[mmp "lem_tzn1_or_algebraization_general_chart"]
public theorem SharpChartOverBase.IsExact.exists_chart_of_isNormalizedBaseChange {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {B W B₀ W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB₀ : B₀ ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β₀ : B₀ ⟶ B} {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀}
    {DW₀ : W₀.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hβ₀ : IsBaseModification sB sB₀ DB D₀ β₀)
    (hbc : IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀) {w : W}
    {c : SharpChartOverBase sB DB f DW w} (hc : c.IsExact) (w₀ : W₀) (hw₀ : g₀.base w₀ = w) :
    ∃ (B₀' : Scheme.{u}) (π₀ : B₀' ⟶ B₀) (b₀' : B₀') (W₀' : Scheme.{u}) (p₀ : W₀' ⟶ W₀)
      (f₀' : W₀' ⟶ B₀') (DW₀' : W₀'.IdealSheafData) (w₀' : W₀')
      (c₀ : SharpChartOverBase (π₀ ≫ sB₀) (Mori.preimageDivisor π₀ D₀.supp) f₀' DW₀' w₀')
      (h : c₀.U ⟶ c.U) (ι : c.Q →+ c₀.Q)
      (μ : Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* (Γ(c₀.U, ⊤))ˣ)
      (ρ : Multiplicative ↥((AddCommGroup.torsion (Algebra.GrothendieckAddGroup c.Q ⧸
          (Algebra.GrothendieckAddGroup.lift
            ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range)).comap
          (QuotientAddGroup.mk' _)) →* (Γ(B₀', ⊤))ˣ),
      Etale π₀ ∧ IsAffine B₀' ∧ ConnectedSpace B₀' ∧ π₀.base b₀' = f₀.base w₀ ∧
      IsEtaleBaseChange f₀ DW₀ π₀ p₀ f₀' DW₀' ∧ p₀.base w₀' = w₀ ∧ f₀'.base w₀' = b₀' ∧
      c₀.IsExact ∧ c₀.V = ⊤ ∧
      h ≫ c.φ = c₀.φ ≫ p₀ ≫ g₀ ∧ h.base c₀.x = c.x ∧
      -- (i) `h^* χ^q = μ(q) χ^{ι(q)}`
      (∀ q : c.Q,
        (h ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)) =
        ↑(μ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q))) *
          (c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫ pullback.snd
            (c₀.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom
                ((Scheme.ΓSpecIso (.of k)).inv ≫ (c₀.V.ι ≫ π₀ ≫ sB₀).appTop).hom
                fun i : ULift.{u} (Fin c₀.r) ↦ c₀.V.topIso.inv (c₀.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c₀.r) →₀ ℕ)) ⟶
                  Γ(c₀.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c₀.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c₀.Q))).inv
            (AddMonoidAlgebra.of' k c₀.Q (ι q)))) ∧
      -- (ii) `ι` maps each class `Q_c` into a single class of `Γ_{f,0}`
      (∀ q q' : c.Q,
        (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q) :
            Algebra.GrothendieckAddGroup c.Q ⧸
              (AddCommGroup.torsion (Algebra.GrothendieckAddGroup c.Q ⧸
                (Algebra.GrothendieckAddGroup.lift
                  ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range)).comap
                (QuotientAddGroup.mk' _)) =
          QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q') →
        (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (ι q)) :
            Algebra.GrothendieckAddGroup c₀.Q ⧸
              (AddCommGroup.torsion (Algebra.GrothendieckAddGroup c₀.Q ⧸
                (Algebra.GrothendieckAddGroup.lift
                  ((Algebra.GrothendieckAddGroup.of (M := c₀.Q)).comp c₀.θ)).range)).comap
                (QuotientAddGroup.mk' _)) =
          QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (ι q'))) ∧
      -- (iii) `ζ_p = μ(p) / (f₀' φ₀)^* ρ(p)` is a locally constant `n`-th root of unity
      ∀ p : ↥((AddCommGroup.torsion (Algebra.GrothendieckAddGroup c.Q ⧸
          (Algebra.GrothendieckAddGroup.lift
            ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range)).comap
          (QuotientAddGroup.mk' _)), ∃ n : ℕ, 0 < n ∧
        (μ (Multiplicative.ofAdd (p : Algebra.GrothendieckAddGroup c.Q)) /
          Units.map (c₀.φ ≫ f₀').appTop.hom.toMonoidHom (ρ (Multiplicative.ofAdd p))) ^ n = 1 ∧
        ∀ y : c₀.U, ∃ (O : c₀.U.Opens) (ξ : k), y ∈ O ∧ ξ ^ n = 1 ∧
          O.ι.appTop ↑(μ (Multiplicative.ofAdd (p : Algebra.GrothendieckAddGroup c.Q)) /
            Units.map (c₀.φ ≫ f₀').appTop.hom.toMonoidHom (ρ (Multiplicative.ofAdd p))) =
          (O.ι ≫ c₀.φ ≫ f₀' ≫ π₀ ≫ sB₀).appTop ((Scheme.ΓSpecIso (.of k)).inv ξ) := by
  classical
  subst hw₀
  haveI := c.etale_φ
  obtain ⟨O, hxO, hO⟩ :=
    Helpers_lem_tzn1_al_submanifold_base_change_codim.exists_open_fibre_eq c.φ c.x
  let c' := AlgebraizationChartAux.restrictChart c O hxO
  have hc' : c'.IsExact := hc
  have hx' : ∀ y : c'.U, c'.φ.base y = g₀.base w₀ ↔ y = c'.x := by
    intro y
    constructor
    · intro hy
      have h1 : c.φ.base (O.ι.base y) = c.φ.base c.x := by rw [c.φ_x]; exact hy
      exact Subtype.ext (hO _ y.2 h1)
    · rintro rfl; exact c'.φ_x
  obtain ⟨c'', hV, hm, ϑ, ε, ι'', γ, hu, hι'', hsat₁, hsat₂, hsat₃, hγet, hγ, hχ, hz⟩ :=
    ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange hW hβ₀ hbc w₀
      c'.toToroidalChartOverBase
  obtain ⟨cA, hV₀, σ, h₁, ιA, μA, hexA, hrange, hu₀, hh₁φ, hh₁x, hmonA, hιθA, hμθA⟩ :=
    ToroidalChartOverBase.exists_isExact_sharpChartOverBase_of_cone_subset hβ₀ hbc
      c'.toToroidalChartOverBase c'.x hx' c'' hV ϑ ε ι'' γ hu hι'' hsat₁ hsat₂ hsat₃ hγ (fun q => (hχ q).imp fun _ h => h.1)
      (by
        intro y hy0 _
        obtain ⟨s, hs0, hsθ⟩ := AlgebraizationChartAux.exists_dual_of_exact c'.θ
          c'.injective_gp hc'
          (fun i : ULift.{u} (Fin c'.r) => ∑ j : Fin c''.r,
            (ϑ (Finsupp.single i 1) ⟨j⟩ : ℝ) * y j)
          (fun i => Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hy0 j))
        refine ⟨s, hs0, fun q hq => ?_, fun i => hsθ ⟨i⟩⟩
        by_cases hq0 : q = 0
        · subst hq0; simp
        · exact absurd hq (c'.not_mem_basicOpen_monomial q hq0))
  have hbV'' : f₀.base w₀ ∈ c''.V := c''.isBaseChart.mem
  have hbW : f₀.base w₀ ∈ cA.V := cA.isBaseChart.mem
  let S : Finset (Fin c''.r) := (Finset.univ.map σ)ᶜ
  have hv : ∀ j ∈ S, f₀.base w₀ ∈ B₀.basicOpen (c''.u j) := by
    intro j hj
    by_contra hnot
    apply Finset.mem_compl.1 hj
    have : j ∈ Set.range σ := by rw [hrange]; exact hnot
    obtain ⟨j', hj'⟩ := this
    exact Finset.mem_map.2 ⟨j', Finset.mem_univ _, hj'⟩
  obtain ⟨V₃, h₃, hV₃W, hb₃, hunits⟩ := AlgebraizationChartAux.exists_nbhd_units_of_mem S
    (fun j => c''.u j) cA.V (f₀.base w₀) hbV'' hbW hv
  have hE : ∀ i : ULift.{u} (Fin c.r), IsUnit (B₀.presheaf.map (homOfLE h₃).op
      (↑(ε i.down) * ∏ j ∈ S, c''.u j ^ ϑ (Finsupp.single i 1) ⟨j⟩)) := fun i =>
    AlgebraizationChartAux.isUnit_restr_mul_prod h₃ S (fun j => c''.u j) (ε i.down)
      (fun j => ϑ (Finsupp.single i 1) ⟨j⟩) hunits
  let ε' : ULift.{u} (Fin c.r) → (Γ(B₀, V₃))ˣ := fun i => (hE i).unit
  have hε' : ∀ i : ULift.{u} (Fin c.r), (ε' i : Γ(B₀, V₃)) = B₀.presheaf.map (homOfLE h₃).op
      (↑(ε i.down) * ∏ j ∈ S, c''.u j ^ ϑ (Finsupp.single i 1) ⟨j⟩) := fun i => (hE i).unit_spec
  haveI : AddGroup.FG (AlgebraizationChartAux.satLattice c.θ) :=
    AlgebraizationChartAux.satLattice_fg _
  obtain ⟨ϑ₀, hϑ₀inj, hϑ₀⟩ := AlgebraizationChartAux.exists_theta_hom c.θ c.injective_gp
  obtain ⟨B₀', π₀, b₀', W₀', p₀, f₀', DW₀', w₀', c₂, hπ, q₁, ι₁, ρ, hét, haff, hconn, hπb, hbc',
    hp₀, hf₀', hexE, hVtop, hq₁φ, hq₁φf, hq₁x, hchi, hgen, hρ⟩ :=
    AlgebraizationChartAux.etale_step hβ₀.isSNCBase_source (hbc.isLogSmoothOver hW hβ₀).isReduced
      cA V₃ hV₃W hb₃ ϑ₀ hϑ₀inj ε'
  let μB : Multiplicative c.Q →* (Γ(c₂.U, ⊤))ˣ :=
    (Units.map q₁.appTop.hom.toMonoidHom).comp μA
  obtain ⟨μ, hμ⟩ := AlgebraizationChartAux.exists_extend_hom μB
  have hp : ⊤ ≤ (cA.φ ≫ f₀) ⁻¹ᵁ c''.V := fun y _ => hV₀ (cA.range_subset ⟨y, rfl⟩)
  have hcomm : (c₂.φ ≫ f₀') ≫ π₀ = q₁ ≫ cA.φ ≫ f₀ := by rw [Category.assoc]; exact hq₁φf
  have hgenζ : ∀ i : ULift.{u} (Fin c.r),
      μ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single i 1)))) =
        ((Units.map (c₂.φ ≫ f₀').appTop.hom.toMonoidHom).comp ρ)
          (Multiplicative.ofAdd ⟨Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single i 1)),
            AlgebraizationChartAux.of_theta_mem_satLattice c.θ _⟩) := by
    intro i
    have hsub : (⟨Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single i 1)),
        AlgebraizationChartAux.of_theta_mem_satLattice c.θ _⟩ :
          AlgebraizationChartAux.satLattice c.θ) = ϑ₀ (Finsupp.single i 1) :=
      Subtype.ext (hϑ₀ i).symm
    rw [hsub]
    apply Units.ext
    have key := AlgebraizationChartAux.pullback_unit_eq (cA.φ ≫ f₀) q₁ (c₂.φ ≫ f₀') π₀ hcomm
      c''.V V₃ h₃ hp hπ _ _ (hμθA i.down) _ (hε' i)
    have hρi := hρ i
    simp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe]
    rw [hρi, hμ]
    exact key
  obtain ⟨h₁', rfl⟩ : ∃ h : cA.U ⟶ O.toScheme, h = h₁ := ⟨h₁, rfl⟩
  have hrestr : ∀ q : c.Q, O.ι.appTop (ExactCriterionAux.chi c.toToroidalChartOverBase q) =
      ExactCriterionAux.chi c'.toToroidalChartOverBase q := by
    intro q
    have hm : O.ι ≫ ExactCriterionAux.prQ c.toToroidalChartOverBase =
        ExactCriterionAux.prQ c'.toToroidalChartOverBase := by
      exact (Category.assoc _ _ _).symm
    have := congrArg (fun m => m.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
      (AddMonoidAlgebra.of' k c.Q q))) hm
    rw [AlgebraizationChartAux.appTop_comp2] at this
    exact this
  refine ⟨B₀', π₀, b₀', W₀', p₀, f₀', DW₀', w₀', c₂, q₁ ≫ h₁' ≫ O.ι, ι₁.comp ιA, μ, ρ, hét, haff,
    hconn, hπb, hbc', hp₀, hf₀', hexE hexA, hVtop, ?_, ?_, ?_, ?_, ?_⟩
  · calc (q₁ ≫ h₁' ≫ O.ι) ≫ c.φ = q₁ ≫ h₁' ≫ c'.φ := by
          rw [Category.assoc, Category.assoc]; rfl
      _ = q₁ ≫ cA.φ ≫ g₀ := congrArg (fun m => q₁ ≫ m) hh₁φ
      _ = (q₁ ≫ cA.φ) ≫ g₀ := (Category.assoc _ _ _).symm
      _ = (c₂.φ ≫ p₀) ≫ g₀ := by rw [hq₁φ]
      _ = c₂.φ ≫ p₀ ≫ g₀ := Category.assoc _ _ _
  · show O.ι.base (h₁'.base (q₁.base c₂.x)) = c.x
    rw [hq₁x]
    exact congrArg O.ι.base hh₁x
  · intro q
    have h1 : h₁'.appTop (ExactCriterionAux.chi c'.toToroidalChartOverBase q) =
        ↑(μA (Multiplicative.ofAdd q)) * ExactCriterionAux.chi cA.toToroidalChartOverBase
          (ιA q) := by
      have e := AlgebraizationChartAux.appTop_comp2 h₁'
        (ExactCriterionAux.prQ c'.toToroidalChartOverBase)
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c'.Q))).inv (AddMonoidAlgebra.of' k c'.Q q))
      exact e.symm.trans (hmonA q)
    have h2 : q₁.appTop (h₁'.appTop (ExactCriterionAux.chi c'.toToroidalChartOverBase q)) =
        ↑(μ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q))) *
          ExactCriterionAux.chi c₂.toToroidalChartOverBase ((ι₁.comp ιA) q) := by
      rw [h1, map_mul, hchi (ιA q), hμ]
      rfl
    rw [← hrestr q] at h2
    rw [AlgebraizationChartAux.appTop_comp3]
    exact h2
  · intro q q' hqq'
    refine AlgebraizationChartAux.class_map c.θ c₂.θ (ι₁.comp ιA) (fun i => ?_) q q' hqq'
    obtain ⟨b', hb'⟩ := hgen (∑ j : Fin cA.r, Finsupp.single ⟨j⟩
      (ϑ (Finsupp.single ⟨i.down⟩ 1) ⟨σ j⟩))
    exact ⟨b', (congrArg ι₁ (hιθA i.down)).trans hb'⟩
  · intro p
    obtain ⟨n, hn, hpn⟩ := AlgebraizationChartAux.zeta_pow_eq_one c.θ μ
      ((Units.map (c₂.φ ≫ f₀').appTop.hom.toMonoidHom).comp ρ) hgenζ p
    have hpn' : (μ (Multiplicative.ofAdd (p : Algebra.GrothendieckAddGroup c.Q)) /
        Units.map (c₂.φ ≫ f₀').appTop.hom.toMonoidHom (ρ (Multiplicative.ofAdd p))) ^ n = 1 :=
      hpn
    refine ⟨n, hn, hpn', fun y => ?_⟩
    obtain ⟨O', ξ, hyO, hξ, heq⟩ := AlgebraizationChartAux.exists_open_eq_const_of_pow_eq_one
      (c₂.φ ≫ f₀' ≫ π₀ ≫ sB₀)
      (↑(μ (Multiplicative.ofAdd (p : Algebra.GrothendieckAddGroup c.Q)) /
        Units.map (c₂.φ ≫ f₀').appTop.hom.toMonoidHom (ρ (Multiplicative.ofAdd p))) :
          Γ(c₂.U, ⊤)) n hn (by rw [← Units.val_pow_eq_pow_val, hpn', Units.val_one]) y
    exact ⟨O', ξ, hyO, hξ, heq⟩

end MMP
