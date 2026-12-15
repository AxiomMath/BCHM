module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAction
public import MMP.RingTheory.Henselian.HenselizationCotangent
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.BranchComponents
public import MMP.AlgebraicGeometry.Toric.BoundaryComponents
public import MMP.AlgebraicGeometry.DiagonalizableAction.StabilizerDegreesAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.HenselizationMonomialNeZeroAux
import all MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction
import all MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAction

/-!
# Graded chart models carry toroidal actions

Let `(V, u_1, …, u_r)` be a base chart (`IsBaseChart`), `P` a toric monoid with a homomorphism
`θ : ℕ^r → P` as in `ToroidalChartOverBase`, `χ : P → X(H)` a homomorphism with `χ ∘ θ = 0` and
`m ≥ 0`. The diagonalizable group `H` acts on the model `M = V ×_{𝔸^r} 𝔸_P × 𝔸^m` through `χ` on
the monomials `χ^p` and trivially on `V` and `𝔸^m`. This action on the log smooth `B`-scheme
`(M, ∂M, pr_V)` (`IsBaseChart.isLogSmoothOver_toroidalModel`) is toroidal (`IsToroidalActionAt`) at
every closed point.

## Main results

* `IsBaseChart.isToroidalActionAt_toroidalModel`: the action of `H` on the model through `χ` is
  toroidal at every `k`-point.

## Implementation notes

* The group `H` is the diagonalizable group `Spec k[N]` of an abelian group `N = X(H)`, viewed
  over `Spec k`, and the action is a `CategoryTheory.ModObj` structure on `M` viewed over `Spec k`
  through `pr_V ≫ sB`. Abramovich–Karu take `H` finite (a finite subgroup of the torus); the
  argument does not use finiteness, so `N` is any abelian group.
* The model, its boundary `∂M` and the projections `pr_V : M → V ⊆ B` and `ϖ : M → 𝔸_P` are
  written exactly as in `IsBaseChart.isLogSmoothOver_toroidalModel`.
* The action is described by the properties that determine it: it commutes with the projection
  `M → V` (`H` acts trivially on `V`), the pullback `ϖ^* χ^p` of every monomial is homogeneous of
  degree `χ(p)` (`homogeneousSections`), and every coordinate `z_j` of `𝔸^m` is invariant. A
  morphism to `M` is determined by its composites with `M → V`, with `ϖ` (on the affine `𝔸_P`, by
  the pullbacks of the `χ^p`) and by the pullbacks of the `z_j`, so these conditions determine the
  action uniquely; the action with these properties exists.
* Closed points are represented by `k`-points, as in `IsToroidalActionAt`. Abramovich–Karu work
  over `ℂ`; the statement is made over any field `k`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

section Aux

open IsLocalRing TopologicalSpace

private theorem toroidal_cotangent_aux {O : Type*} [CommRing O] [IsLocalRing O]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra O Rh]
    [IsHenselization O (ResidueField O) Rh] (δ : O →+* O)
    (hδ : ∀ s ∈ maximalIdeal O, δ s ∈ maximalIdeal O)
    (σ : Rh →+* Rh) (hσ : σ.comp (algebraMap O Rh) = (algebraMap O Rh).comp δ)
    (𝔅 : Ideal Rh) (h𝔅 : ∀ s : O, algebraMap O Rh (δ s - s) ∈ 𝔅) :
    ∀ a ∈ maximalIdeal Rh, Ideal.Quotient.mk 𝔅 (σ a - a) ∈
      ((maximalIdeal Rh).map (Ideal.Quotient.mk 𝔅)) ^ 2 := by
  have hσm : ∀ a ∈ maximalIdeal Rh, σ a ∈ maximalIdeal Rh := by
    intro a ha
    rw [← IsHenselization.map_maximalIdeal (R := O) (L := ResidueField O)] at ha
    refine Submodule.span_induction (p := fun a _ => σ a ∈ maximalIdeal Rh) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨c, hc, rfl⟩
      have : σ (algebraMap O Rh c) = algebraMap O Rh (δ c) :=
        congrFun (congrArg DFunLike.coe hσ) c
      rw [this, ← IsHenselization.map_maximalIdeal (R := O) (L := ResidueField O)]
      exact Ideal.mem_map_of_mem _ (hδ c hc)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x y _ hy; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy
  have hσm2 : ∀ a ∈ maximalIdeal Rh ^ 2, σ a ∈ maximalIdeal Rh ^ 2 := by
    intro a ha
    rw [pow_two] at ha ⊢
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [map_mul]; exact Ideal.mul_mem_mul (hσm x hx) (hσm y hy)
    · rw [map_add]; exact add_mem hx hy
  intro a ha
  obtain ⟨q, hq⟩ :=
    (MMP.bijective_quotientMap_maximalIdeal_pow_henselization (R := O) (Rh := Rh) 2).2
    (Ideal.Quotient.mk _ a)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hq
  have hem : algebraMap O Rh s - a ∈ maximalIdeal Rh ^ 2 := hq
  have hσs : σ (algebraMap O Rh s) = algebraMap O Rh (δ s) :=
    congrFun (congrArg DFunLike.coe hσ) s
  have h1 : σ a - a = algebraMap O Rh (δ s - s) -
      (σ (algebraMap O Rh s - a) - (algebraMap O Rh s - a)) := by
    rw [map_sub, map_sub, hσs]; ring
  rw [h1, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (h𝔅 s), zero_sub]
  refine neg_mem ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (sub_mem (hσm2 _ hem) hem)

private theorem adjoin_of'_eq_top (k P : Type*) [Field k] [AddCommMonoid P] :
    Algebra.adjoin k (Set.range (AddMonoidAlgebra.of' k P)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using AddMonoidAlgebra.induction_on with
  | of g => exact Algebra.subset_adjoin ⟨g, rfl⟩
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | smul r f hf => exact Subalgebra.smul_mem _ (hf trivial) r

/-- Two morphisms into the model are equal when they agree on `V`, on the monomials of `𝔸_P`,
on the structure map to `k` and on the coordinates of `𝔸^m`. -/
private theorem eq_of_model {k P : Type u} [Field k] [AddCommMonoid P] {W S0 : Scheme.{u}}
    (a : W ⟶ S0) (c : Spec (CommRingCat.of (AddMonoidAlgebra k P)) ⟶ S0) {n : Type u}
    {T : Scheme.{u}} (f g : T ⟶ 𝔸(n; pullback a c))
    (h1 : f ≫ (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
      g ≫ (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.fst a c)
    (h2 : f ≫ (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.snd a c ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k P))) =
      g ≫ (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.snd a c ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k P))))
    (h3 : ∀ q : P, f.appTop (((𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.snd a c).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P q))) =
      g.appTop (((𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.snd a c).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P q))))
    (h4 : ∀ j : n, f.appTop (AffineSpace.coord (pullback a c) j) =
      g.appTop (AffineSpace.coord (pullback a c) j)) : f = g := by
  apply AffineSpace.hom_ext _ h4
  apply pullback.hom_ext
  · simpa using h1
  · refine Helpers_lem_tzn1_qt_stabilizer_degrees.eq_of_forall_appTop_inv_eq
      (AddMonoidAlgebra.of' k P) (adjoin_of'_eq_top k P) _ _ ?_ ?_
    · simpa using h2
    · intro q
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      simp only [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h3 ⊢
      exact h3 q

private theorem appTop_fromSpecStalk_aux (X : Scheme.{u}) (pt : X) {R : Type u} [CommRing R]
    (g : X.presheaf.stalk pt ⟶ CommRingCat.of R) (s : Γ(X, ⊤)) :
    (Spec.map g ≫ X.fromSpecStalk pt).appTop s =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (g ((X.presheaf.germ ⊤ pt trivial) s)) := by
  rw [Scheme.Hom.comp_appTop]
  have h2 : (X.fromSpecStalk pt).appTop s = (Scheme.ΓSpecIso (X.presheaf.stalk pt)).inv
      (X.presheaf.germ ⊤ pt trivial s) := by
    rw [Scheme.fromSpecStalk_appTop]
    rfl
  rw [CommRingCat.comp_apply, h2]
  exact (congr($(Scheme.ΓSpecIso_inv_naturality g) _)).symm

private theorem fromSpecStalk_congr_aux (X : Scheme.{u}) {y z : X} (e : y = z) :
    Spec.map (X.presheaf.stalkCongr (Inseparable.of_eq e)).hom ≫ X.fromSpecStalk y =
      X.fromSpecStalk z := by
  subst e
  simp

private theorem spec_delta_aux {X : Scheme.{u}} (φ : X ⟶ X) (pt : X) (hφ : φ pt = pt) :
    Spec.map ((X.presheaf.stalkCongr (Inseparable.of_eq hφ.symm)).hom ≫ φ.stalkMap pt) ≫
      X.fromSpecStalk pt = X.fromSpecStalk pt ≫ φ := by
  rw [Spec.map_comp, Category.assoc, fromSpecStalk_congr_aux X hφ.symm]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk φ

private theorem germ_delta_aux {X : Scheme.{u}} (φ : X ⟶ X) (pt : X) (hφ : φ pt = pt)
    (s : Γ(X, ⊤)) :
    ((X.presheaf.stalkCongr (Inseparable.of_eq hφ.symm)).hom ≫ φ.stalkMap pt).hom
      (X.presheaf.germ ⊤ pt trivial s) = X.presheaf.germ ⊤ pt trivial (φ.appTop s) := by
  have h := Scheme.Hom.germ_stalkMap_apply φ ⊤ pt trivial s
  have h2 : (X.presheaf.stalkCongr (Inseparable.of_eq hφ.symm)).hom
      (X.presheaf.germ ⊤ pt trivial s) = X.presheaf.germ ⊤ (φ pt) trivial s := by
    simp only [TopCat.Presheaf.stalkCongr_hom]
    exact congr($(TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := ⊤) (x := φ pt)
      (y := pt) trivial (specializes_of_eq hφ)) s)
  rw [CommRingCat.comp_apply, h2]
  exact h

private theorem delta_sub_mem_span_aux {M : Scheme.{u}} (φ : M ⟶ M) (pt : M)
    (δ : M.presheaf.stalk pt ⟶ M.presheaf.stalk pt)
    (K1 : Spec.map δ ≫ M.fromSpecStalk pt = M.fromSpecStalk pt ≫ φ)
    (hδ : ∀ t : Γ(M, ⊤),
      δ (M.presheaf.germ ⊤ pt trivial t) = M.presheaf.germ ⊤ pt trivial (φ.appTop t))
    {ι : Type*} (z : ι → Γ(M, ⊤))
    (hcheck : ∀ (T : Scheme.{u}) (f : T ⟶ M),
      (∀ q, f.appTop (φ.appTop (z q)) = f.appTop (z q)) → f ≫ φ = f)
    (s : M.presheaf.stalk pt) :
    δ s - s ∈ Ideal.span (Set.range fun q =>
        δ (M.presheaf.germ ⊤ pt trivial (z q)) - M.presheaf.germ ⊤ pt trivial (z q)) := by
  obtain ⟨J, hJ⟩ : ∃ J : Ideal (M.presheaf.stalk pt), J = Ideal.span (Set.range fun q =>
        δ (M.presheaf.germ ⊤ pt trivial (z q)) - M.presheaf.germ ⊤ pt trivial (z q)) := ⟨_, rfl⟩
  rw [← hJ]
  have key : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ M.fromSpecStalk pt) ≫ φ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ M.fromSpecStalk pt := by
    apply hcheck
    intro q
    have hmem : δ (M.presheaf.germ ⊤ pt trivial (z q)) -
        M.presheaf.germ ⊤ pt trivial (z q) ∈ J := by
      rw [hJ]; exact Ideal.subset_span ⟨q, rfl⟩
    rw [appTop_fromSpecStalk_aux, appTop_fromSpecStalk_aux, ← hδ]
    congr 1
    exact Ideal.Quotient.eq.2 hmem
  rw [Category.assoc, ← K1, ← Category.assoc, ← Spec.map_comp] at key
  have key2 := (cancel_mono (M.fromSpecStalk pt)).1 key
  have key3 := Spec.map_injective key2
  have := congr($key3 s)
  exact Ideal.Quotient.eq.1 (show Ideal.Quotient.mk J (δ s) = Ideal.Quotient.mk J s from this)

private theorem isUnit_of'_grp {k G : Type*} [Field k] [AddCommGroup G] (g : G) :
    IsUnit (AddMonoidAlgebra.of' k G g) := by
  refine ⟨⟨AddMonoidAlgebra.of' k G g, AddMonoidAlgebra.of' k G (-g), ?_, ?_⟩, rfl⟩
  · simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  · simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

private theorem support_eq_closure_compl {k Q : Type u} [Field k] [AddCommMonoid Q] :
    ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ := by
  unfold monoidToricBoundary
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

private theorem mem_support_of_of'_mem {k Q : Type u} [Field k] [AddCommMonoid Q]
    (y : Spec (.of (AddMonoidAlgebra k Q))) (p : Q) (hp : AddMonoidAlgebra.of' k Q p ∈ y.asIdeal) :
    y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
  rw [support_eq_closure_compl]
  refine subset_closure ?_
  rintro ⟨t, rfl⟩
  have h1 : (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of (M := Q)))
      (AddMonoidAlgebra.of' k Q p) ∈ t.asIdeal := hp
  have h2 : (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of (M := Q)))
      (AddMonoidAlgebra.of' k Q p) = AddMonoidAlgebra.of' k (Algebra.GrothendieckAddGroup Q)
        (Algebra.GrothendieckAddGroup.of p) := by
    simp [AddMonoidAlgebra.of'_apply]; rfl
  rw [h2] at h1
  exact t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (isUnit_of'_grp _))

private theorem exists_mem_support_iff {k Q : Type u} [Field k] [AddCommMonoid Q]
    [IsToricAddMonoid Q] :
    ∃ q₀ : Q, ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset Q, AddSubmonoid.closure (s : Set Q) = ⊤ := by
    obtain ⟨s, hs⟩ := IsAddFG.out (M := Q)
    have key : ∀ x, x ∈ AddSubsemigroup.closure (s : Set Q) →
        x ∈ AddSubmonoid.closure (s : Set Q) := by
      intro x hx
      induction hx using AddSubsemigroup.closure_induction with
      | mem x hx => exact AddSubmonoid.subset_closure hx
      | add x y _ _ hx hy => exact add_mem hx hy
    exact ⟨s, eq_top_iff.2 fun x _ => key x (by rw [hs]; trivial)⟩
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rw [Subtype.range_coe]; exact hs
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (Subtype.val : s → Q) hg
  refine ⟨∑ i : s, (i : Q), fun y => ?_⟩
  have hopen : IsClosed (Set.range (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ := by
    rw [hrange]
    exact (PrimeSpectrum.basicOpen _).isOpen.isClosed_compl
  rw [support_eq_closure_compl, hopen.closure_eq, Set.mem_compl_iff, hrange]
  exact not_not

/-- A point of `𝔸_Q` on which a monomial `χ^p` vanishes lies on an irreducible component of the
toric boundary whose ideal contains `χ^p`. -/
private theorem exists_component_of_mem {k Q : Type u} [Field k] [AddCommMonoid Q]
    [IsToricAddMonoid Q] (y : Spec (.of (AddMonoidAlgebra k Q))) (p : Q)
    (hp : AddMonoidAlgebra.of' k Q p ∈ y.asIdeal) :
    ∃ E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
      Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
        (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) E ∧
      y ∈ (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) ∧
      AddMonoidAlgebra.of' k Q p ∈
        PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
  obtain ⟨hD, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  obtain ⟨q₀, hq₀⟩ := exists_mem_support_iff (k := k) (Q := Q)
  have hy := y.isPrime
  obtain ⟨𝔓, h𝔓, h𝔓y⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {AddMonoidAlgebra.of' k Q p} ≤ y.asIdeal from
      (Ideal.span_singleton_le_iff_mem _).2 hp)
  haveI : 𝔓.IsPrime := h𝔓.1.1
  have hh : 𝔓.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ 𝔓 h𝔓
  have hp𝔓 : AddMonoidAlgebra.of' k Q p ∈ 𝔓 := h𝔓.1.2 (Ideal.mem_span_singleton_self _)
  have hq𝔓 : AddMonoidAlgebra.of' k Q q₀ ∈ 𝔓 :=
    (hq₀ ⟨𝔓, inferInstance⟩).1 (mem_support_of_of'_mem ⟨𝔓, inferInstance⟩ p hp𝔓)
  obtain ⟨𝔮, h𝔮, h𝔮𝔓⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {AddMonoidAlgebra.of' k Q q₀} ≤ 𝔓 from
      (Ideal.span_singleton_le_iff_mem _).2 hq𝔓)
  haveI : 𝔮.IsPrime := h𝔮.1.1
  have h𝔮𝔓' : 𝔮 = 𝔓 := by
    by_contra hne
    have hlt : 𝔮 < 𝔓 := lt_of_le_of_ne h𝔮𝔓 hne
    have hqbot : (⊥ : Ideal (AddMonoidAlgebra k Q)) < 𝔮 := by
      refine bot_lt_iff_ne_bot.2 fun h => ?_
      have : AddMonoidAlgebra.of' k Q q₀ ∈ (⊥ : Ideal (AddMonoidAlgebra k Q)) :=
        h ▸ h𝔮.1.2 (Ideal.mem_span_singleton_self _)
      have hne0 : AddMonoidAlgebra.of' k Q q₀ ≠ 0 := by
        rw [AddMonoidAlgebra.of'_apply]; exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero
      exact hne0 ((Ideal.mem_bot).1 this)
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hqbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h3 : (1 : ℕ∞) ≤ 𝔮.height := le_trans (by simp) h1
    have : (2 : ℕ∞) ≤ 𝔓.height := le_trans (calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ 𝔮.height + 1 := by gcongr) h2
    exact absurd (this.trans hh) (by norm_num)
  subst h𝔮𝔓'
  have hsup : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      PrimeSpectrum.zeroLocus ((Ideal.span {AddMonoidAlgebra.of' k Q q₀} : Ideal _) : Set _) := by
    ext z
    rw [hq₀ z, PrimeSpectrum.zeroLocus_span]
    exact (Set.singleton_subset_iff (a := AddMonoidAlgebra.of' k Q q₀)
      (s := (z.asIdeal : Set (AddMonoidAlgebra k Q)))).symm
  let E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) :=
    ⟨PrimeSpectrum.zeroLocus (𝔮 : Set _),
      (PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical 𝔮 h𝔮.1.1.isRadical).2 h𝔮.1.1,
      PrimeSpectrum.isClosed_zeroLocus _⟩
  have hvE : PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) = 𝔮 := by
    rw [show (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) = PrimeSpectrum.zeroLocus (𝔮 : Set _)
      from rfl, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, h𝔮.1.1.radical]
  refine ⟨E, ⟨?_, fun W hW hEW => ?_⟩, ?_, ?_⟩
  · rw [hsup]
    exact PrimeSpectrum.zeroLocus_anti_mono h𝔮.1.2
  · have hWp : (PrimeSpectrum.vanishingIdeal (W : Set (Spec (.of (AddMonoidAlgebra k Q))))).IsPrime :=
      PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.1 W.isIrreducible
    have hIW : Ideal.span {AddMonoidAlgebra.of' k Q q₀} ≤
        PrimeSpectrum.vanishingIdeal (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) := by
      refine (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal _ _).1 ?_
      rw [← hsup]
      exact hW
    have h1 : PrimeSpectrum.vanishingIdeal (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ≤ 𝔮 := by
      have := PrimeSpectrum.vanishingIdeal_anti_mono
        (show (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ W from hEW)
      rwa [hvE] at this
    have h2 : 𝔮 ≤ PrimeSpectrum.vanishingIdeal (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) :=
      h𝔮.2 ⟨hWp, hIW⟩ h1
    exact (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal _ _).2 h2
  · exact h𝔓y
  · rw [hvE]; exact hp𝔓

private theorem span_map_eq_aux {R : Type*} [CommRing R] (σ : R →+* R) {ι : Type*} (g u : ι → R)
    (hu : ∀ i, IsUnit (u i)) (h : ∀ i, σ (g i) = u i * g i) :
    (Ideal.span (Set.range g)).map σ = Ideal.span (Set.range g) := by
  rw [Ideal.map_span]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [h i]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := hu i
    have : g i = (↑v⁻¹ : R) * σ (g i) := by
      rw [h i, ← hv, ← mul_assoc]; simp
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)

/-- Ring-theoretic core of the toroidality of the model: the branches are the extensions of the
component ideals, the action multiplies each monomial by a unit and fixes everything modulo the
monomials that vanish at the point. -/
private theorem simple_toroidal_of_branches {k P : Type u} [Field k] [AddCommMonoid P]
    [IsToricAddMonoid P] {O : Type u} [CommRing O] [IsLocalRing O] {Rh : Type u} [CommRing Rh]
    [IsLocalRing Rh] [Algebra O Rh] [IsHenselization O (ResidueField O) Rh]
    (σ0 : AddMonoidAlgebra k P →+* O) (y : Spec (.of (AddMonoidAlgebra k P)))
    (hy : ∀ r, σ0 r ∈ maximalIdeal O → r ∈ y.asIdeal)
    (δ : O →+* O) (hδ : ∀ s ∈ maximalIdeal O, δ s ∈ maximalIdeal O)
    (σ : Rh →+* Rh) (hσ : σ.comp (algebraMap O Rh) = (algebraMap O Rh).comp δ)
    (v : P → O) (hv : ∀ q, IsUnit (v q))
    (hδσ : ∀ q, δ (σ0 (AddMonoidAlgebra.of' k P q)) = v q * σ0 (AddMonoidAlgebra.of' k P q))
    (hv1 : ∀ q, v q = 1 ∨ σ0 (AddMonoidAlgebra.of' k P q) ∈ maximalIdeal O)
    (hJ : ∀ s : O, δ s - s ∈ Ideal.span (Set.range fun q : P =>
      δ (σ0 (AddMonoidAlgebra.of' k P q)) - σ0 (AddMonoidAlgebra.of' k P q)))
    (𝒮 : Set (Ideal Rh))
    (h𝒮 : 𝒮 = {𝔭 | ∃ E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))),
        Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k P))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k P)))) ⊆
            (monoidToricBoundary k P).support) E ∧
        y ∈ (E : Set (Spec (.of (AddMonoidAlgebra k P)))) ∧
        𝔭 = (PrimeSpectrum.vanishingIdeal
          (E : Set (Spec (.of (AddMonoidAlgebra k P))))).map
            ((algebraMap O Rh).comp σ0)}) :
    (∀ 𝔭 ∈ 𝒮, 𝔭.map σ = 𝔭) ∧
      ∀ a ∈ maximalIdeal Rh, Ideal.Quotient.mk (sSup 𝒮) (σ a - a) ∈
        ((maximalIdeal Rh).map (Ideal.Quotient.mk (sSup 𝒮))) ^ 2 := by
  have hσq : ∀ q, σ (algebraMap O Rh (σ0 (AddMonoidAlgebra.of' k P q))) =
      algebraMap O Rh (v q) * algebraMap O Rh (σ0 (AddMonoidAlgebra.of' k P q)) := by
    intro q
    have := congrFun (congrArg DFunLike.coe hσ) (σ0 (AddMonoidAlgebra.of' k P q))
    simp only [RingHom.comp_apply] at this
    rw [this, hδσ, map_mul]
  refine ⟨fun 𝔭 h𝔭 => ?_, ?_⟩
  · rw [h𝒮] at h𝔭
    obtain ⟨E, hE, -, rfl⟩ := h𝔭
    obtain ⟨G, -, φ, -, -, -, hI⟩ :=
      exists_isToricAddMonoid_of_maximal_subset_support_monoidToricBoundary k P E hE
    rw [hI, Ideal.map_span]
    have h1 : (⇑((algebraMap O Rh).comp σ0) '' (AddMonoidAlgebra.of' k P '' (G : Set P)ᶜ)) =
        Set.range (fun q : ((G : Set P)ᶜ : Set P) =>
          algebraMap O Rh (σ0 (AddMonoidAlgebra.of' k P q))) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, RingHom.comp_apply, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [h1]
    exact span_map_eq_aux σ _ (fun q => algebraMap O Rh (v q.1))
      (fun q => (hv q.1).map _) (fun q => hσq q.1)
  · apply toroidal_cotangent_aux δ hδ σ hσ
    intro s
    have hs := hJ s
    have hle : Ideal.span (Set.range fun q : P =>
        δ (σ0 (AddMonoidAlgebra.of' k P q)) - σ0 (AddMonoidAlgebra.of' k P q)) ≤
        Ideal.comap (algebraMap O Rh) (sSup 𝒮) := by
      rw [Ideal.span_le]
      rintro _ ⟨q, rfl⟩
      show algebraMap O Rh (δ (σ0 (AddMonoidAlgebra.of' k P q)) -
        σ0 (AddMonoidAlgebra.of' k P q)) ∈ sSup 𝒮
      rw [hδσ, ← sub_one_mul, map_mul]
      rcases hv1 q with h | h
      · rw [h, sub_self, map_zero, zero_mul]; exact zero_mem _
      · obtain ⟨E, hE, hyE, hpE⟩ := exists_component_of_mem y q (hy _ h)
        refine Ideal.mul_mem_left _ _ ?_
        refine (le_sSup (show _ ∈ 𝒮 from ?_) : _ ≤ sSup 𝒮)
          (Ideal.mem_map_of_mem ((algebraMap O Rh).comp σ0) hpE)
        rw [h𝒮]
        exact ⟨E, hE, hyE, rfl⟩
    exact hle hs

end Aux

section Core

open Helpers_lem_tzn1_qt_stabilizer_degrees

private lemma appTop_smul_eq_of_mem_hom {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (χ : M) (X : Over (Spec (.of k))) [ModObj (Tor k M) X]
    {s : Γ(X.left, ⊤)} (hs : s ∈ homogeneousSections χ X ⊤) :
    (ModObj.smul (M := Tor k M) (X := X)).left.appTop s =
      ((fst (Tor k M) X).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) *
      (snd (Tor k M) X).left.appTop s := by
  have E : _ = _ := hs
  refine presheaf_map_top_injective
    ((ModObj.smul (M := Tor k M) (X := X)).left ⁻¹ᵁ ⊤ ⊓ (snd (Tor k M) X).left ⁻¹ᵁ ⊤)
    (by simp) ?_
  refine Eq.trans ?_ (E.trans ?_)
  · rfl
  · rw [map_mul]; rfl

private theorem appTop_lift_smul_gen {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (χ : M) (X : Over (Spec (.of k))) [ModObj (Tor k M) X]
    {s : Γ(X.left, ⊤)} (hs : s ∈ homogeneousSections χ X ⊤) {Y : Over (Spec (.of k))}
    (x : Y ⟶ X) (t : Y ⟶ Tor k M) :
    (lift t x ≫ ModObj.smul (M := Tor k M) (X := X)).left.appTop s =
      t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M χ)) * x.left.appTop s := by
  have h1 := congr(Scheme.Hom.appTop (Over.Hom.left $(lift_fst t x)))
  have h2 := congr(Scheme.Hom.appTop (Over.Hom.left $(lift_snd t x)))
  simp only [Over.comp_left, Scheme.Hom.comp_appTop] at h1 h2 ⊢
  rw [CommRingCat.comp_apply, appTop_smul_eq_of_mem_hom χ X hs, map_mul]
  have h1' := fun z => congr($h1 z)
  have h2' := fun z => congr($h2 z)
  simp only [CommRingCat.comp_apply] at h1' h2'
  exact congrArg₂ (· * ·) (h1' _) (h2' s)

/-- The action of a `k`-point `g` of `H = Spec k[N]` on a graded section: the pullback of a
homogeneous section of degree `n` along the automorphism `g ·` is the section multiplied by the
constant `g^* χ_n`. -/
private theorem appTop_act_of_mem_hom {k : Type u} [Field k] {N : Type u} [AddCommMonoid N]
    (X : Over (Spec (.of k))) [ModObj (Tor k N) X] (g : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k N)
    (n : N) {s : Γ(X.left, ⊤)} (hs : s ∈ homogeneousSections n X ⊤) :
    (lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := Tor k N) (X := X)).left.appTop s =
      (toUnit X).left.appTop (g.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
        (AddMonoidAlgebra.of' k N n))) * s := by
  have h := appTop_lift_smul_gen n X hs (𝟙 X) (toUnit X ≫ g)
  rw [Over.comp_left, Scheme.Hom.comp_appTop] at h
  refine h.trans ?_
  rw [Over.comp_left]
  simp only [CommRingCat.comp_apply, Over.id_left, Scheme.Hom.id_appTop]
  rfl

attribute [local instance] Hom.group

private noncomputable abbrev germRing {k P : Type u} [Field k] [AddCommMonoid P]
    {W S0 : Scheme.{u}} (a : W ⟶ S0) (c : Spec (CommRingCat.of (AddMonoidAlgebra k P)) ⟶ S0)
    {n : Type u} (pt : 𝔸(n; pullback a c)) :
    AddMonoidAlgebra k P →+* (𝔸(n; pullback a c)).presheaf.stalk pt :=
  ((𝔸(n; pullback a c)).presheaf.germ ⊤ pt trivial).hom.comp
    (((𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.snd a c).appTop.hom.comp
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv.hom)

private noncomputable abbrev stalkAct {M : Scheme.{u}} (φ : M ⟶ M) (pt : M) (hg : φ pt = pt) :
    M.presheaf.stalk pt →+* M.presheaf.stalk pt :=
  ((M.presheaf.stalkCongr (Inseparable.of_eq hg.symm)).hom ≫ φ.stalkMap pt).hom

/-- The data of the action of a stabilizer element on the stalk of the model at the fixed point. -/
private theorem model_core {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {P : Type u} [AddCommMonoid P] {W S0 : Scheme.{u}} (a : W ⟶ S0)
    (c : Spec (CommRingCat.of (AddMonoidAlgebra k P)) ⟶ S0) {n : Type u}
    (sM : 𝔸(n; pullback a c) ⟶ Spec (.of k))
    (hπ : (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.snd a c ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k P))) = sM)
    (χ : P →+ N)
    [ModObj (Tor k N) (Over.mk sM)]
    (hV1 : (ModObj.smul (M := Tor k N) (X := Over.mk sM)).left ≫
        (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
      (snd (Tor k N) (Over.mk sM)).left ≫
        (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.fst a c)
    (hhom : ∀ p : P, ((𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.snd a c).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P p)) ∈
      homogeneousSections (χ p) (Over.mk sM) ⊤)
    (hz : ∀ j : n, AffineSpace.coord (pullback a c) j ∈ homogeneousSections (0 : N) (Over.mk sM) ⊤)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk sM) (g : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k N)
    (hx : x ≫ lift (toUnit (Over.mk sM) ≫ g) (𝟙 _) ≫ ModObj.smul (M := Tor k N)
      (X := Over.mk sM) = x) (pt : 𝔸(n; pullback a c))
    (hpt : x.left (IsLocalRing.closedPoint k) = pt)
    (φ : 𝔸(n; pullback a c) ⟶ 𝔸(n; pullback a c))
    (hφ : φ = (lift (toUnit (Over.mk sM) ≫ g) (𝟙 _) ≫ ModObj.smul (M := Tor k N)
        (X := Over.mk sM)).left) :
    ∀ hg : φ pt = pt,
    ∃ v : P → (𝔸(n; pullback a c)).presheaf.stalk pt,
      (∀ q, IsUnit (v q)) ∧
      (∀ q, stalkAct φ pt hg (germRing a c pt (AddMonoidAlgebra.of' k P q)) =
        v q * germRing a c pt (AddMonoidAlgebra.of' k P q)) ∧
      (∀ q, v q = 1 ∨ germRing a c pt (AddMonoidAlgebra.of' k P q) ∈
        IsLocalRing.maximalIdeal ((𝔸(n; pullback a c)).presheaf.stalk pt)) ∧
      (∀ s, stalkAct φ pt hg s - s ∈
        Ideal.span (Set.range fun q : P =>
          stalkAct φ pt hg (germRing a c pt (AddMonoidAlgebra.of' k P q)) -
          germRing a c pt (AddMonoidAlgebra.of' k P q))) ∧
      (∀ s ∈ IsLocalRing.maximalIdeal ((𝔸(n; pullback a c)).presheaf.stalk pt),
        stalkAct φ pt hg s ∈ IsLocalRing.maximalIdeal
            ((𝔸(n; pullback a c)).presheaf.stalk pt)) := by
  intro hg
  have hφw : φ ≫ sM = sM := by
    rw [hφ]; exact Over.w (lift (toUnit (Over.mk sM) ≫ g) (𝟙 _) ≫ ModObj.smul (M := Tor k N)
        (X := Over.mk sM))
  have hφ1 : φ ≫ (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
      (𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.fst a c := by
    rw [hφ, Over.comp_left, Category.assoc, hV1, ← Category.assoc, ← Over.comp_left,
      lift_snd]
    simp
  have hcom : ∀ (m : N) (s : Γ((Over.mk sM).left, ⊤)), s ∈ homogeneousSections m (Over.mk sM) ⊤ →
      φ.appTop s = (toUnit (Over.mk sM)).left.appTop (g.left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N m))) * s := by
    intro m s hs
    rw [hφ]
    exact appTop_act_of_mem_hom (Over.mk sM) g m hs
  have hunit : ∀ m : N, IsUnit (g.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
      (AddMonoidAlgebra.of' k N m))) := by
    intro m
    refine IsUnit.of_mul_eq_one (g.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
      (AddMonoidAlgebra.of' k N (-m)))) ?_
    rw [← character_add g m (-m), add_neg_cancel, character_zero g]
  have hone : g.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
      (AddMonoidAlgebra.of' k N 0)) = 1 := character_zero g
  have hcheck : ∀ (T : Scheme.{u}) (f : T ⟶ 𝔸(n; pullback a c)),
      (∀ q : P, f.appTop (φ.appTop (((𝔸(n; pullback a c) ↘ pullback a c) ≫
        pullback.snd a c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
          (AddMonoidAlgebra.of' k P q)))) = f.appTop (((𝔸(n; pullback a c) ↘ pullback a c) ≫
        pullback.snd a c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
          (AddMonoidAlgebra.of' k P q)))) → f ≫ φ = f := by
    intro T f hf
    refine eq_of_model a c (f ≫ φ) f ?_ ?_ ?_ ?_
    · rw [Category.assoc, hφ1]
    · rw [hπ, Category.assoc, hφw]
    · intro q
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact hf q
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hcom 0 _ (hz j), hone]
      simp
  have hxφ : x.left ≫ φ = x.left := by
    have := congrArg Over.Hom.left hx
    rw [hφ]; simpa [Over.comp_left] using this
  have hxπ : x.left ≫ (toUnit (Over.mk sM)).left = 𝟙 _ := by
    have := congrArg Over.Hom.left (Subsingleton.elim (x ≫ toUnit (Over.mk sM)) (𝟙 _))
    rw [Over.comp_left, Over.id_left] at this
    exact this
  haveI := isDomain_Γ_unit (k := k)
  refine ⟨fun q => ((𝔸(n; pullback a c)).presheaf.germ ⊤ pt trivial).hom ((toUnit (Over.mk sM)).left.appTop
    (g.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
      (AddMonoidAlgebra.of' k N (χ q))))), ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    exact ((hunit (χ q)).map (toUnit (Over.mk sM)).left.appTop.hom).map _
  · intro q
    have h1 := germ_delta_aux φ pt hg (((𝔸(n; pullback a c) ↘ pullback a c) ≫
      pullback.snd a c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
        (AddMonoidAlgebra.of' k P q)))
    refine h1.trans ?_
    rw [hcom (χ q) _ (hhom q), map_mul]
    rfl
  · intro q
    by_cases hc : g.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
        (AddMonoidAlgebra.of' k N (χ q))) = 1
    · left
      show ((𝔸(n; pullback a c)).presheaf.germ ⊤ pt trivial).hom ((toUnit (Over.mk sM)).left.appTop
        (g.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
          (AddMonoidAlgebra.of' k N (χ q))))) = 1
      rw [hc, map_one, map_one]
    · right
      subst hpt
      set sq := ((𝔸(n; pullback a c) ↘ pullback a c) ≫ pullback.snd a c).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P q))
        with hsq
      set cc := g.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
        (AddMonoidAlgebra.of' k N (χ q))) with hcc
      have hfix : x.left.appTop (φ.appTop sq) = x.left.appTop sq := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hxφ]
      have hc' : x.left.appTop ((toUnit (Over.mk sM)).left.appTop cc) = cc := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hxπ]; simp
      rw [hcom (χ q) sq (hhom q), map_mul, hc'] at hfix
      have h0 : x.left.appTop sq = 0 := by
        have : (cc - 1) * x.left.appTop sq = 0 := by rw [sub_mul, hfix, one_mul, sub_self]
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) hc
        · exact h
      by_contra hnm
      have hu0 : IsUnit (germRing a c (x.left (IsLocalRing.closedPoint k))
          (AddMonoidAlgebra.of' k P q)) := by
        by_contra h'
        exact hnm ((IsLocalRing.mem_maximalIdeal _).2 h')
      have hu : IsUnit (((𝔸(n; pullback a c)).presheaf.germ ⊤
          (x.left (IsLocalRing.closedPoint k)) trivial).hom sq) := hu0
      have hu2 := hu.map (Scheme.Hom.stalkMap x.left (IsLocalRing.closedPoint k)).hom
      have key := Scheme.Hom.germ_stalkMap_apply x.left ⊤ (IsLocalRing.closedPoint k) trivial sq
      have h0' : (x.left.app ⊤).hom sq = 0 := h0
      rw [h0', map_zero] at key
      have hz : IsUnit (0 : ((𝟙_ (Over (Spec (.of k)))).left).presheaf.stalk
          (IsLocalRing.closedPoint k)) := by
        rw [← key]; exact hu2
      have hnt : ∀ x0 : Spec (.of k), Nontrivial ((Spec (.of k)).presheaf.stalk x0) :=
        fun _ => inferInstance
      haveI := hnt (IsLocalRing.closedPoint k)
      have hz' : IsUnit (0 : (Spec (.of k)).presheaf.stalk
          (IsLocalRing.closedPoint k : Spec (.of k))) := hz
      exact not_isUnit_zero hz'
  · intro s
    exact delta_sub_mem_span_aux φ pt
      (((𝔸(n; pullback a c)).presheaf.stalkCongr (Inseparable.of_eq hg.symm)).hom ≫
        φ.stalkMap pt)
      (spec_delta_aux φ pt hg) (germ_delta_aux φ pt hg) _ hcheck s
  · intro s hs
    haveI : IsLocalHom (stalkAct φ pt hg) := by
      show IsLocalHom (((𝔸(n; pullback a c)).presheaf.stalkCongr (Inseparable.of_eq hg.symm)).hom ≫
        φ.stalkMap pt).hom
      rw [CommRingCat.hom_comp]
      haveI : IsLocalHom (φ.stalkMap pt).hom := inferInstance
      haveI : IsLocalHom ((𝔸(n; pullback a c)).presheaf.stalkCongr
          (Inseparable.of_eq hg.symm)).hom.hom := isLocalHom_of_iso _
      infer_instance
    by_contra h
    have hu : IsUnit (stalkAct φ pt hg s) := by
      by_contra h'
      exact h ((IsLocalRing.mem_maximalIdeal _).2 h')
    exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal s).1 hs)
      (IsLocalHom.map_nonunit s hu)

/-- The germ at `y` of the pullback of `χ ∈ S` along `ρ : Y ⟶ Spec S` is a unit iff `χ` does not
vanish at `ρ y`. -/
private theorem isUnit_germ_iff_aux {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (ρ : Y ⟶ Spec (CommRingCat.of S)) (y : Y) (s : S) :
    IsUnit ((Y.presheaf.germ ⊤ y trivial).hom
      (ρ.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s))) ↔ s ∉ (ρ y).asIdeal := by
  have hmem : ρ y ∈ (Spec (CommRingCat.of S)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s) ↔ s ∉ (ρ y).asIdeal := by
    rw [basicOpen_eq_of_affine]
    exact PrimeSpectrum.mem_basicOpen _ _
  rw [← hmem]
  have h2 : y ∈ ρ ⁻¹ᵁ (Spec (CommRingCat.of S)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s) ↔ ρ y ∈ (Spec (CommRingCat.of S)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s) := Iff.rfl
  rw [← h2, Scheme.preimage_basicOpen]
  exact (Scheme.mem_basicOpen Y _ y (U := ⊤) trivial).symm

end Core

attribute [local instance] Hom.group

/-- **Graded chart models carry toroidal actions.** Let `(V, u)` be a base chart, `P` a toric
monoid with `θ : ℕ^r → P` injective on group completions and sending no basis vector to a unit,
`χ : P → N` a homomorphism with `χ ∘ θ = 0` and `m ≥ 0`. Let `H = Spec k[N]` act on the model
`M = V ×_{𝔸^r} 𝔸_P × 𝔸^m` over `V`, with `ϖ^* χ^p` homogeneous of degree `χ(p)` and the
coordinates `z_j` invariant. Then the action is toroidal with respect to
`∂M = V ×_{𝔸^r} ∂𝔸_P × 𝔸^m` at every `k`-point of `M`. -/
@[mmp "lem_tzn1_qt_model_toroidal"]
public theorem IsBaseChart.isToroidalActionAt_toroidalModel {k : Type u} [Field k]
    {N : Type u} [AddCommGroup N] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {b : B} {V : B.Opens} {r : ℕ} {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u)
    (P : Type u) [AddCommMonoid P] [IsToricAddMonoid P] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ P)
    (hθ : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)))
    (hθ' : ∀ i : ULift.{u} (Fin r), ¬ IsAddUnit (θ (Finsupp.single i 1)))
    (χ : P →+ N) (hχ : χ.comp θ = 0) (m : ℕ) :
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_P ⟶ 𝔸^r` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k P)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- the projection `pr_V : M ⟶ V ⊆ B`
    let prV : 𝔸(ULift.{u} (Fin m); pullback a c) ⟶ B :=
      (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
    -- the projection `ϖ : M ⟶ 𝔸_P`
    let prP : 𝔸(ULift.{u} (Fin m); pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
      (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    ∀ [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (prV ≫ sB))],
      -- `H` acts trivially on `V`
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (prV ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
        (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (Over.mk (prV ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c →
      -- `H` acts on `χ^p` through the character `χ(p)`
      (∀ p : P, prP.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
          (AddMonoidAlgebra.of' k P p)) ∈ homogeneousSections (χ p) (Over.mk (prV ≫ sB)) ⊤) →
      -- `H` acts trivially on `𝔸^m`
      (∀ j : ULift.{u} (Fin m), AffineSpace.coord (pullback a c) j ∈
          homogeneousSections (0 : N) (Over.mk (prV ≫ sB)) ⊤) →
      ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (prV ≫ sB),
        IsToroidalActionAt ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (prV ≫ sB) ((monoidToricBoundary k P).comap prP) x := by
  intro a c prV prP _inst hV1 hhom hz x
  have hπ : (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.snd a c ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k P))) = prV ≫ sB := by
    have h1 : c ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k P))) := by
      show Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun t => ?_)
      exact (AddMonoidAlgebra.mapDomainAlgHom k k θ).commutes t
    have h2 : a ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) = V.ι ≫ sB :=
      Helpers_lem_tzn1_cb_monomial_nonzerodivisor.baseChartMap_comp_aux' sB V u
    calc (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.snd a c ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k P)))
        = (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.snd a c ≫ c ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) := by rw [h1]
      _ = (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ a ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) := by
          rw [← Category.assoc (pullback.snd a c) c, ← pullback.condition, Category.assoc]
      _ = prV ≫ sB := by rw [h2]; simp [prV]
  have shared : ∀ (g : 𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (hx : x ≫ lift (toUnit (Over.mk (prV ≫ sB)) ≫ g) (𝟙 _) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := Over.mk (prV ≫ sB)) = x)
      (hg : (lift (toUnit (Over.mk (prV ≫ sB)) ≫ g) (𝟙 _) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := Over.mk (prV ≫ sB))).left (x.left (IsLocalRing.closedPoint k)) =
          x.left (IsLocalRing.closedPoint k))
      (Rh : Type u) [CommRing Rh] [IsLocalRing Rh]
      [Algebra ((𝔸(ULift.{u} (Fin m); pullback a c)).presheaf.stalk
        (x.left (IsLocalRing.closedPoint k))) Rh]
      [IsLocalRing.IsHenselization ((𝔸(ULift.{u} (Fin m); pullback a c)).presheaf.stalk
        (x.left (IsLocalRing.closedPoint k)))
        (IsLocalRing.ResidueField ((𝔸(ULift.{u} (Fin m); pullback a c)).presheaf.stalk
          (x.left (IsLocalRing.closedPoint k)))) Rh]
      (σ : Rh →+* Rh),
      σ.comp (algebraMap ((𝔸(ULift.{u} (Fin m); pullback a c)).presheaf.stalk
        (x.left (IsLocalRing.closedPoint k))) Rh) =
        (algebraMap ((𝔸(ULift.{u} (Fin m); pullback a c)).presheaf.stalk
          (x.left (IsLocalRing.closedPoint k))) Rh).comp
          (((𝔸(ULift.{u} (Fin m); pullback a c)).presheaf.stalkCongr (.of_eq hg.symm)).hom ≫
            (lift (toUnit (Over.mk (prV ≫ sB)) ≫ g) (𝟙 _) ≫ ModObj.smul
              (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
              (X := Over.mk (prV ≫ sB))).left.stalkMap (x.left (IsLocalRing.closedPoint k))).hom →
      (∀ 𝔭 ∈ IdealSheafData.branches ((monoidToricBoundary k P).comap prP)
          (x.left (IsLocalRing.closedPoint k)) Rh, 𝔭.map σ = 𝔭) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal Rh,
        Ideal.Quotient.mk (sSup (IdealSheafData.branches ((monoidToricBoundary k P).comap prP)
          (x.left (IsLocalRing.closedPoint k)) Rh)) (σ a - a) ∈
          ((IsLocalRing.maximalIdeal Rh).map (Ideal.Quotient.mk
            (sSup (IdealSheafData.branches ((monoidToricBoundary k P).comap prP)
              (x.left (IsLocalRing.closedPoint k)) Rh)))) ^ 2 := by
    intro g hx hg Rh _ _ _ _ σ hσ
    obtain ⟨v, hv, hδσ, hv1, hJ, hδ⟩ := model_core a c (prV ≫ sB) hπ χ hV1 hhom hz x g hx
      (x.left (IsLocalRing.closedPoint k)) rfl _ rfl hg
    have hbr := IsBaseChart.branches_toroidalModel_eq_map_vanishingIdeal hV P θ m
      (x.left (IsLocalRing.closedPoint k)) Rh
    dsimp only at hbr
    have hy : ∀ r, germRing a c (x.left (IsLocalRing.closedPoint k)) r ∈
        IsLocalRing.maximalIdeal ((𝔸(ULift.{u} (Fin m); pullback a c)).presheaf.stalk
          (x.left (IsLocalRing.closedPoint k))) →
        r ∈ (prP (x.left (IsLocalRing.closedPoint k))).asIdeal := by
      intro r hr
      by_contra hr'
      exact ((IsLocalRing.mem_maximalIdeal _).1 hr) ((isUnit_germ_iff_aux prP _ r).2 hr')
    exact simple_toroidal_of_branches (germRing a c _) _ hy _ hδ σ hσ v hv hδσ hv1 hJ _ hbr
  have hxof : ∀ g, g ∈ pointStabilizer ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (Over.mk (prV ≫ sB)) x → x ≫ lift (toUnit (Over.mk (prV ≫ sB)) ≫ g) (𝟙 _) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := Over.mk (prV ≫ sB)) = x := by
    intro g hgx
    rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hgx
    rw [← Category.assoc, comp_lift, ← Category.assoc,
      Subsingleton.elim (x ≫ toUnit _) (𝟙 _)]
    simpa using hgx
  unfold IsToroidalActionAt IsSimpleActionAt
  refine ⟨?_, ?_⟩
  · intro g hgx
    intro hg Rh _ _ _ _ σ hσ 𝔭 h𝔭
    exact (shared g (hxof g hgx) hg Rh σ hσ).1 𝔭 h𝔭
  · intro g hgx
    intro hg Rh _ _ _ _ σ hσ a ha
    exact (shared g (hxof g hgx) hg Rh σ hσ).2 a ha

end MMP
