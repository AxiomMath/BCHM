module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.RingTheory.DiscreteValuationRing.DominatingNoetherianLocalDomain
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.Normal
public import MMP.AlgebraicGeometry.Toroidal.Chart.MonomialNonZeroDivisor
import all MMP.AlgebraicGeometry.Toroidal.Exactification.ExactConeCriterion
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.HenselizationMonomialNeZero

/-!
# A dominating valuation on a base change chart

Let `(W, D_W, f)` be a log smooth `B`-scheme, `β : (B'', D'') ⟶ (B, D_B)` a base modification and
`(W'', D_W'', f'')`, with `g : W'' ⟶ W`, the base change of `(W, D_W, f)` along `β`. Let
`w'' ∈ W''`, `w = g(w'')`, `b'' = f''(w'')`, and let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart of
`W` at `w`, with `u = (u_1, …, u_r)` and `φ : U ⟶ W`, such that `x̃ ∈ U` is the only point of
`U` over `w`. Put `F = {q ∈ Q : χ^q(ψ(x̃)) ≠ 0}`, `σ_F = {s ∈ Hom(Qᵍᵖ, ℝ) : s(Q) ≥ 0, s(F) = 0}`
and `θ^* : σ_F → ℝ^r`, `s ↦ (s(θ(e_i)))_i`.

Let `(V'', v, Q'', θ'', m'', φ'', ψ'')` be a toroidal chart of `W''` at `w''`, with
`v = (v_1, …, v_{r''})`, `φ'' : U'' ⟶ W''`, `V'' ⊆ β⁻¹(V)` and
`β^* u_i = ε_i ∏_j v_j^{a_{ij}}` for units `ε_i` on `V''`, `γ : U'' ⟶ U ×_W W''` with
`φ'' = pr_{W''} ∘ γ`, and `ι'' : Q → Q''` such that `(pr_U ∘ γ)^* ψ^* χ^q` is a unit times
`ψ''^* χ^{ι''(q)}` for every `q ∈ Q`. Let `J = {j : v_j(b'') = 0}`. Then there are `s ∈ σ_F` and
`y ∈ ℝ^J` with `y_j > 0` for all `j ∈ J` and `θ^*(s)_i = ∑_{j ∈ J} a_{ij} y_j` for all `i`.

The proof takes a discrete valuation `ν` of the function field of the normal local domain
`𝒪_{U'', x''}`, `x''` a point of `U''` over `w''`, dominating it, and puts
`s(q) = ν((pr_U ∘ γ)^* ψ^* χ^q)` and `y_j = ν((f'' ∘ φ'')^* v_j)`.

## Main results

* `ToroidalChartOverBase.exists_pos_cone_point_of_isNormalizedBaseChange`: a point of `θ^*(σ_F)`
  of the form `(∑_j a_{ij} y_j)_i` with `y_j > 0` exactly for `j ∈ J`.

## Implementation notes

* `ℕ^r` is `ULift (Fin r) →₀ ℕ` and `e_i` is `Finsupp.single i 1`, as in `IsBaseChart`. The
  exponent `a_{ij}` is the `j`-th coordinate of `ϑ(e_i)` for a homomorphism
  `ϑ : ℕ^r → ℕ^{r''}`, and the chart of `W''` with the data `ϑ`, `ε`, `ι''`, `γ` are recorded in
  the form of the conclusion of `ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange`.
* A section vanishes at a point when the point is not in its basic open set, so
  `J = {j : f''(w'') ∉ D(v_j)}` and `q ∈ F` iff the image of `x̃` in `𝔸_Q` lies in `D(χ^q)`.
* An element `s` of `σ_F` is an additive map `Qᵍᵖ → ℝ` on the Grothendieck group, non-negative
  on `Q` and zero on `F`. The vector `y ∈ ℝ^J` is a vector `y ∈ ℝ^{r''}` vanishing off `J`, so
  that `∑_{j ∈ J} a_{ij} y_j = ∑_j a_{ij} y_j`; this is the form of the cone hypothesis of
  `ToroidalChartOverBase.exists_isExact_sharpChartOverBase_of_cone_subset`.
* No hypothesis `J ≠ ∅` is imposed: for `J = ∅` the statement holds with `s = 0`, `y = 0`.
* The base field is any algebraically closed field of characteristic `0`, the hypothesis under
  which the base change is log smooth, `IsNormalizedBaseChange.isLogSmoothOver`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace FlattenValuationAux

open ExactCriterionAux

/-- A noetherian local domain which is not a field carries a `ℕ`-valued additive valuation, zero
exactly on units among the nonzero elements. -/
private theorem exists_nat_val (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (hR : ¬ IsField R) :
    ∃ ν : R → ℕ, (∀ a b, a ≠ 0 → b ≠ 0 → ν (a * b) = ν a + ν b) ∧ (∀ a, IsUnit a → ν a = 0) ∧
      (∀ a, a ≠ 0 → ¬ IsUnit a → 0 < ν a) := by
  classical
  obtain ⟨O, hO, hle⟩ :=
    exists_isDiscreteValuationRing_range_le_valuationSubring R (FractionRing R) hR
  have hmem : ∀ a : R, algebraMap R (FractionRing R) a ∈ O := by
    intro a
    exact (LocalSubring.le_def.mp hle).choose ⟨a, rfl⟩
  let φ : R →+* O := (algebraMap R (FractionRing R)).codRestrict O.toSubring hmem
  have hφ : ∀ a, (φ a : FractionRing R) = algebraMap R (FractionRing R) a := fun a => rfl
  have hinj : ∀ a, a ≠ 0 → φ a ≠ 0 := by
    intro a ha h
    apply ha
    apply IsFractionRing.injective R (FractionRing R)
    have := congrArg (fun x : O => (x : FractionRing R)) h
    simpa [hφ] using this
  have hmax : ∀ a, a ∈ IsLocalRing.maximalIdeal R → φ a ∈ IsLocalRing.maximalIdeal O := by
    intro a ha
    have hlt := valuation_lt_one_of_mem_maximalIdeal R (FractionRing R) O hle a ha
    exact (ValuationSubring.valuation_lt_one_iff O (φ a)).mpr hlt
  haveI : IsDiscreteValuationRing O := hO
  refine ⟨fun a => (IsDiscreteValuationRing.addVal O (φ a)).toNat, ?_, ?_, ?_⟩
  · intro a b ha hb
    have h1 : IsDiscreteValuationRing.addVal O (φ a) ≠ ⊤ := by
      rw [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]; exact hinj a ha
    have h2 : IsDiscreteValuationRing.addVal O (φ b) ≠ ⊤ := by
      rw [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]; exact hinj b hb
    simp only [map_mul, AddValuation.map_mul]
    exact ENat.toNat_add h1 h2
  · intro a ha
    have : IsDiscreteValuationRing.addVal O (φ a) = 0 :=
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (ha.map φ)
    simp [this]
  · intro a ha0 hau
    have h1 : IsDiscreteValuationRing.addVal O (φ a) ≠ ⊤ := by
      rw [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]; exact hinj a ha0
    have h2 : IsDiscreteValuationRing.addVal O (φ a) ≠ 0 := by
      rw [Ne, IsDiscreteValuationRing.addVal_eq_zero_iff]
      intro hu
      have := hmax a ((IsLocalRing.mem_maximalIdeal _).mpr hau)
      exact ((IsLocalRing.mem_maximalIdeal _).mp this) hu
    rcases Nat.eq_zero_or_pos (IsDiscreteValuationRing.addVal O (φ a)).toNat with h | h
    · exfalso; apply h2; rw [← ENat.coe_toNat h1, h]; rfl
    · exact h

private theorem nu_prod {R : Type*} [CommRing R] [IsDomain R] (ν : R → ℕ)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → ν (a * b) = ν a + ν b) (hu : ∀ a, IsUnit a → ν a = 0)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ≠ 0) :
    ν (∏ i ∈ s, f i) = ∑ i ∈ s, ν (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hu 1 isUnit_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [hmul _ _ (hf a (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem pow_ne_zero' {R : Type*} [CommRing R] [IsDomain R] (a : R) (ha : a ≠ 0) (n : ℕ) :
    a ^ n ≠ 0 := pow_ne_zero n ha

private theorem nu_pow {R : Type*} [CommRing R] [IsDomain R] (ν : R → ℕ)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → ν (a * b) = ν a + ν b) (hu : ∀ a, IsUnit a → ν a = 0)
    (a : R) (ha : a ≠ 0) (n : ℕ) : ν (a ^ n) = n * ν a := by
  induction n with
  | zero => simpa using hu 1 isUnit_one
  | succ n ih => rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih]; ring

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The germ of a monomial of a toroidal chart is nonzero at every point. -/
private theorem germ_chi_ne_zero (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (q : c.Q)
    [Nontrivial (c.U.presheaf.stalk x)] :
    c.U.presheaf.germ ⊤ x trivial (chi c q) ≠ 0 := by
  intro h
  have h0 : c.U.presheaf.germ ⊤ x trivial (chi c q) = c.U.presheaf.germ ⊤ x trivial 0 := by
    rw [h, map_zero]
  obtain ⟨Y, hxY, i1, i2, hY⟩ := TopCat.Presheaf.germ_eq c.U.presheaf (U := ⊤) (V := ⊤) x
    (show x ∈ (⊤ : c.U.Opens) from trivial) (show x ∈ (⊤ : c.U.Opens) from trivial) _ _ h0
  have hnz := ToroidalChartOverBase.monomial_mem_nonZeroDivisors c Y q
  have e1 : (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appLE ⊤ Y
         le_top ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
           (AddMonoidAlgebra.of' k c.Q q)) = 0 := by
    have : (c.U.presheaf.map i1.op) (chi c q) = 0 := by rw [hY, map_zero]
    exact this
  rw [e1] at hnz
  have h1 : (1 : Γ(c.U, Y)) = 0 := (mem_nonZeroDivisors_iff.mp hnz).2 1 (by simp)
  have h2 := congrArg (c.U.presheaf.germ Y x hxY) h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- The stalks of the source of a toroidal chart are noetherian domains. -/
private theorem stalk_isDomain_isNoetherianRing (c : ToroidalChartOverBase sB DB f DW w)
    (x : c.U) : IsDomain (c.U.presheaf.stalk x) ∧ IsNoetherianRing (c.U.presheaf.stalk x) := by
  haveI := c.etale_ψ
  haveI := c.locallyOfFiniteType_aux'
  haveI := c.isBaseChart.smooth
  haveI : IsNormal (𝔸(ULift.{u} (Fin c.m); pullback
    (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))) :=
    isNormal_affineSpace_pullback_of_smooth _ c.θ _
  haveI : IsNormal c.U := isNormal_of_etale c.ψ
  haveI : IsLocallyNoetherian c.U :=
    LocallyOfFiniteType.isLocallyNoetherian ((c.φ ≫ f) ≫ sB)
  exact ⟨IsNormal.stalk_isDomain x, inferInstance⟩

/-- The germ of a monomial at `x` is a unit iff the monomial does not vanish at `x`. -/
private theorem isUnit_germ_chi_iff (c : ToroidalChartOverBase sB DB f DW w) (x : c.U)
    (q : c.Q) : IsUnit (c.U.presheaf.germ ⊤ x trivial (chi c q)) ↔ NV c x q := by
  rw [nv_iff]
  exact (Scheme.mem_basicOpen c.U (chi c q) x trivial).symm

end FlattenValuationAux

/-- **A dominating valuation on a base change chart.** Let `β` be a base modification with base
change `g : W'' ⟶ W` of a log smooth `(W, D_W, f)`, `c = (V, u, Q, θ, m, φ, ψ)` a toroidal chart
of `W` at `g(w'')` with `x̃` the only point of `U` over `g(w'')`, and
`c'' = (V'', v, Q'', θ'', m'', φ'', ψ'')` a toroidal chart of `W''` at `w''` with
`β^* u_i = ε_i ∏_j v_j^{ϑ(e_i)_j}` and `γ : U'' ⟶ U ×_W W''` with `φ'' = pr_{W''} ∘ γ` and
`(pr_U ∘ γ)^* χ^q` a unit times `χ^{ι''(q)}`. Then there are `s ∈ σ_F` and `y`, positive at the
`j` with `v_j(f'' w'') = 0` and zero elsewhere, with `s(θ(e_i)) = ∑_j ϑ(e_i)_j y_j` for all `i`. -/
@[mmp "lem_tzn1_or_flatten_valuation"]
public theorem ToroidalChartOverBase.exists_pos_cone_point_of_isNormalizedBaseChange
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W}
    {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hW'' : IsNormalizedBaseChange f DW β D'' g f'' DW'') {w'' : W''}
    (c : ToroidalChartOverBase sB DB f DW (g.base w'')) (x : c.U)
    (hx : ∀ y : c.U, c.φ.base y = g.base w'' ↔ y = x)
    (c'' : ToroidalChartOverBase sB'' D'' f'' DW'' w'') (hV : c''.V ≤ β ⁻¹ᵁ c.V)
    (ϑ : (ULift.{u} (Fin c.r) →₀ ℕ) →+ (ULift.{u} (Fin c''.r) →₀ ℕ))
    (ε : Fin c.r → (Γ(B'', c''.V))ˣ) (ι'' : c.Q →+ c''.Q) (γ : c''.U ⟶ pullback c.φ g)
    (hu : ∀ i : Fin c.r, B''.presheaf.map (homOfLE hV).op (β.app c.V (c.u i)) =
      ↑(ε i) * ∏ j : Fin c''.r, c''.u j ^ ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩)
    (hγ : γ ≫ pullback.snd c.φ g = c''.φ)
    (hχ : ∀ q : c.Q, ∃ e : (Γ(c''.U, ⊤))ˣ,
      (γ ≫ pullback.fst c.φ g ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)) =
      ↑e * (c''.ψ ≫ (𝔸(ULift.{u} (Fin c''.m); _) ↘ _) ≫ pullback.snd
          (c''.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c''.V.ι ≫ sB'').appTop).hom
              fun i : ULift.{u} (Fin c''.r) ↦ c''.V.topIso.inv (c''.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c''.r) →₀ ℕ)) ⟶
                Γ(c''.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c''.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c''.Q))).inv
          (AddMonoidAlgebra.of' k c''.Q (ι'' q)))) :
    ∃ (s : Algebra.GrothendieckAddGroup c.Q →+ ℝ) (y : Fin c''.r → ℝ),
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
      (∀ j : Fin c''.r, f''.base w'' ∉ B''.basicOpen (c''.u j) → 0 < y j) ∧
      (∀ j : Fin c''.r, f''.base w'' ∈ B''.basicOpen (c''.u j) → y j = 0) ∧
      ∀ i : Fin c.r, s (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single ⟨i⟩ 1))) =
        ∑ j : Fin c''.r, (ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩ : ℝ) * y j := by
  classical
  by_cases hJ : ∀ j : Fin c''.r, f''.base w'' ∈ B''.basicOpen (c''.u j)
  · exact ⟨0, 0, fun q => by simp, fun q _ => by simp, fun j hj => absurd (hJ j) hj,
      fun j _ => rfl, fun i => by simp⟩
  obtain ⟨j0, hj0⟩ := not_forall.mp hJ
  obtain ⟨x'', hx''⟩ := c''.mem_range
  have hgf : g ≫ f = f'' ≫ β := ExactCriterionAux.comm_of_baseChange hW''
  have hhφ : (γ ≫ pullback.fst c.φ g) ≫ c.φ = c''.φ ≫ g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hγ]
  have hfst : (γ ≫ pullback.fst c.φ g).base x'' = x := by
    refine (hx _).1 ?_
    have h2 : c.φ.base ((γ ≫ pullback.fst c.φ g).base x'') = g.base (c''.φ.base x'') :=
      congrArg (fun m => m.base x'') hhφ
    rw [hx''] at h2
    exact h2
  have hxw : (c''.φ ≫ f'').base x'' = f''.base w'' := by
    show f''.base (c''.φ.base x'') = _
    rw [hx'']
  obtain ⟨hdom, hnoeth⟩ := FlattenValuationAux.stalk_isDomain_isNoetherianRing c'' x''
  haveI := hdom
  haveI := hnoeth
  let G : Γ(c''.U, ⊤) →+* c''.U.presheaf.stalk x'' := (c''.U.presheaf.germ ⊤ x'' trivial).hom
  have hG : ∀ a, G a = c''.U.presheaf.germ ⊤ x'' trivial a := fun _ => rfl
  have hNVj : ∀ j : Fin c''.r, ExactCriterionAux.NV c'' x'' (c''.θ (Finsupp.single ⟨j⟩ 1)) ↔
      f''.base w'' ∈ B''.basicOpen (c''.u j) := by
    intro j
    rw [ExactCriterionAux.nv_theta_single, hxw]
  have hunitj : ∀ j : Fin c''.r, IsUnit (G (ExactCriterionAux.chi c'' (c''.θ (Finsupp.single ⟨j⟩ 1)))) ↔
      f''.base w'' ∈ B''.basicOpen (c''.u j) := by
    intro j
    rw [hG, FlattenValuationAux.isUnit_germ_chi_iff, hNVj]
  have hnej : ∀ q, G (ExactCriterionAux.chi c'' q) ≠ 0 := fun q =>
    FlattenValuationAux.germ_chi_ne_zero c'' x'' q
  have hnf : ¬ IsField (c''.U.presheaf.stalk x'') := by
    intro hF
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel (hnej (c''.θ (Finsupp.single ⟨j0⟩ 1)))
    exact hj0 ((hunitj j0).1 (isUnit_iff_exists_inv.2 ⟨b, hb⟩))
  obtain ⟨ν, hmul, hunit, hpos⟩ := FlattenValuationAux.exists_nat_val _ hnf
  let aχ : c.Q → Γ(c''.U, ⊤) := fun q => (γ ≫ pullback.fst c.φ g).appTop (ExactCriterionAux.chi c q)
  have hne : ∀ q, G (aχ q) ≠ 0 := by
    intro q
    obtain ⟨e, he⟩ := hχ q
    have he' : aχ q = ↑e * ExactCriterionAux.chi c'' (ι'' q) := he
    rw [he', map_mul]
    exact mul_ne_zero (e.isUnit.map G).ne_zero (hnej _)
  have hadd : ∀ q q', aχ (q + q') = aχ q * aχ q' := by
    intro q q'
    simp only [aχ, ExactCriterionAux.chi_add, map_mul]
  have hzero : aχ 0 = 1 := by
    simp only [aχ, ExactCriterionAux.chi_zero, map_one]
  let sQ : c.Q →+ ℝ :=
    { toFun := fun q => (ν (G (aχ q)) : ℝ)
      map_zero' := by
        simp only [hzero, map_one]
        rw [hunit 1 isUnit_one]; simp
      map_add' := by
        intro q q'
        rw [hadd, map_mul, hmul _ _ (hne q) (hne q')]
        push_cast; rfl }
  have hs : ∀ q, Algebra.GrothendieckAddGroup.lift sQ (Algebra.GrothendieckAddGroup.of q) =
      (ν (G (aχ q)) : ℝ) := fun q => ExactCriterionAux.grothendieck_lift_of sQ q
  refine ⟨Algebra.GrothendieckAddGroup.lift sQ,
    fun j => (ν (G (ExactCriterionAux.chi c'' (c''.θ (Finsupp.single ⟨j⟩ 1)))) : ℝ),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hs]
    exact Nat.cast_nonneg _
  · intro q hq
    rw [hs]
    have hmem : x'' ∈ c''.U.basicOpen (aχ q) := by
      have h1 := Scheme.preimage_basicOpen (γ ≫ pullback.fst c.φ g) (ExactCriterionAux.chi c q)
      have h2 : x'' ∈ (γ ≫ pullback.fst c.φ g) ⁻¹ᵁ c.U.basicOpen (ExactCriterionAux.chi c q) := by
        show (γ ≫ pullback.fst c.φ g).base x'' ∈ c.U.basicOpen (ExactCriterionAux.chi c q)
        rw [hfst]
        exact (ExactCriterionAux.nv_iff c x q).1 hq
      rw [h1] at h2
      exact h2
    have hu : IsUnit (G (aχ q)) := (Scheme.mem_basicOpen c''.U (aχ q) x'' trivial).1 hmem
    rw [hunit _ hu]; simp
  · intro j hj
    have hnu : ¬ IsUnit (G (ExactCriterionAux.chi c'' (c''.θ (Finsupp.single ⟨j⟩ 1)))) :=
      fun h => hj ((hunitj j).1 h)
    exact Nat.cast_pos.2 (hpos _ (hnej _) hnu)
  · intro j hj
    beta_reduce
    rw [hunit _ ((hunitj j).2 hj)]; simp
  · intro i
    beta_reduce
    rw [hs]
    set h := γ ≫ pullback.fst c.φ g with hh
    have hp : ⊤ ≤ (c''.φ ≫ f'') ⁻¹ᵁ c''.V := ExactCriterionAux.range_le c''
    have hpβ : ⊤ ≤ ((c''.φ ≫ f'') ≫ β) ⁻¹ᵁ c.V := fun y hy => hV (hp hy)
    have hh1 : ⊤ ≤ (h ≫ c.φ ≫ f) ⁻¹ᵁ c.V := fun y _ =>
      ExactCriterionAux.range_le c (Set.mem_univ (h.base y))
    let pb := (c''.φ ≫ f'').appLE c''.V ⊤ hp
    have hmor : h ≫ c.φ ≫ f = (c''.φ ≫ f'') ≫ β := by
      rw [← Category.assoc, hhφ, Category.assoc, hgf, ← Category.assoc]
    have hLHS : aχ (c.θ (Finsupp.single ⟨i⟩ 1)) =
        pb (↑(ε i) * ∏ j : Fin c''.r, c''.u j ^ ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩) := by
      show h.appTop (ExactCriterionAux.chi c _) = _
      rw [ExactCriterionAux.chi_theta_single_eq_appLE,
        ExactCriterionAux.appTop_appLE h (c.φ ≫ f) c.V (ExactCriterionAux.range_le c) hh1,
        ExactCriterionAux.appLE_congr hmor c.V hh1 hpβ,
        ExactCriterionAux.appLE_comp_left (c''.φ ≫ f'') β c.V c''.V hV hp hpβ]
      exact congrArg pb (hu i)
    have hGexp : G (aχ (c.θ (Finsupp.single ⟨i⟩ 1))) = G (pb ↑(ε i)) *
        ∏ j : Fin c''.r, G (ExactCriterionAux.chi c'' (c''.θ (Finsupp.single ⟨j⟩ 1))) ^
          ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩ := by
      rw [hLHS, map_mul, map_prod, map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, map_pow, ExactCriterionAux.chi_theta_single_eq_appLE]
    have hε : IsUnit (G (pb ↑(ε i))) := ((ε i).isUnit.map pb.hom).map G
    have hnepow : ∀ j ∈ (Finset.univ : Finset (Fin c''.r)),
        G (ExactCriterionAux.chi c'' (c''.θ (Finsupp.single ⟨j⟩ 1))) ^
          ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩ ≠ 0 := fun j _ =>
      FlattenValuationAux.pow_ne_zero' _ (hnej (c''.θ (Finsupp.single ⟨j⟩ 1))) _
    rw [hGexp, hmul _ _ hε.ne_zero (Finset.prod_ne_zero_iff.mpr hnepow), hunit _ hε,
      FlattenValuationAux.nu_prod ν hmul hunit _ _ hnepow, zero_add]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FlattenValuationAux.nu_pow ν hmul hunit _ (hnej _)]
    push_cast
    ring

end MMP
