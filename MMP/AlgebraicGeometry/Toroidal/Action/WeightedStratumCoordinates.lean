module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleActionSemiInvariantMonomials
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCoordinateRing
import all MMP.AlgebraicGeometry.DiagonalizableAction.FiniteGroupCharacterGrading

/-!
# Weighted stratum coordinates at a fixed point of a toroidal chart

Let `k` be an algebraically closed field of characteristic zero, let `N` be a finite abelian group
and let `H = Spec k[N]` be the diagonalizable group with character group `X(H) = N`. Let
`f : S → B` be a morphism of `k`-schemes, let `D_B` be a divisor on `B`, `D_S` a closed subscheme
of `S` and `s ∈ S`, and let `c = (V, u, Q, θ, m, ξ, ψ₀)` be a toroidal chart of `(S, D_S, f)` at
`s` over `(B, D_B)` (`ToroidalChartOverBase`): `V ⊆ B` is open, `u = (u_1, …, u_r)` are
functions on `V` defining `u : V → 𝔸^r`, `Q` is a commutative monoid with a homomorphism
`θ : ℕ^r → Q`, `m` is a natural number, `ξ : S̃ → S` is a morphism and
`ψ₀ : S̃ → V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is an étale morphism, where `𝔸_Q = Spec k[Q]`. Suppose that `H`
acts on `S̃`. For `h ∈ H(k)` let `ρ_h` be the pullback of functions along `x ↦ h · x`, and for
`q ∈ Q` let `χ^q` be the monomial of `q` on `𝔸_Q`. Let `w̃` be an `H`-fixed `k`-point of `S̃`, let
`𝔪 ⊆ 𝒪_{S̃,w̃}` be the maximal ideal and `E = 𝔪/𝔪²` the cotangent space, and let `𝔪_V` be the
maximal ideal of the local ring of `V` at `f(ξ(w̃))`. Let `E₁ ⊆ E` be the subspace spanned by the
classes of the pullbacks of the elements of `𝔪_V` along `f ∘ ξ = pr_V ∘ ψ₀`, where `pr_V` is the
projection to `V`, and of the functions `ψ₀^* χ^q - χ^q(ψ₀(w̃))`, `q ∈ Q`. Then there are functions
`y_1, …, y_m ∈ 𝒪(S̃)` vanishing at `w̃` and characters `λ_1, …, λ_m ∈ X(H)` with
`ρ_h(y_j) = λ_j(h) y_j` for all `h` and all `j`, such that `E = E₁ + ∑_j k [y_j]`.

## Main results

* `ToroidalChartOverBase.exists_semiInvariant_span_cotangentSpace_eq_top`: the cotangent space `E`
  of `S̃` at an `H`-fixed `k`-point `w̃` is spanned by `E₁` together with the classes of `m`
  semi-invariant functions vanishing at `w̃`.

## Implementation notes

* `ToroidalChartOverBase.exists_semiInvariant_span_cotangentSpace_eq_top` holds for an arbitrary
  toroidal chart `c` with an `H`-action on `S̃` and an `H`-fixed `k`-point `w̃`. Unlike [AT14,
  Theorem 3.6.11], it does not assume that the action is simple at `w̃` (`IsSimpleActionAt`), and
  it makes no hypotheses on `B`, `D_B` or `D_S`, or on the equivariance of `ξ`.
* The value `λ(h)` of a character `λ` at `h ∈ H(k)` is regarded as a constant function on `S̃`.
* `f ∘ ξ` is written `pr_V ∘ ψ₀ : S̃ → V` (`ToroidalChartOverBase.pr_comp_ψ`), and its pullback on
  local rings is `AlgebraicGeometry.Scheme.Hom.stalkMap` at `w̃`. Global functions on `S̃` enter
  `E` through their germs at `w̃`. The constant `χ^q(ψ₀(w̃))` is the value of `ψ₀^* χ^q` at `w̃`,
  pulled back along the structure morphism `S̃ → Spec k`.
* `E = 𝔪/𝔪²` is `IsLocalRing.CotangentSpace`, a vector space over the residue field, which is `k`
  since `w̃` is a `k`-point; `E = E₁ + ∑_j k [y_j]` is expressed by saying that the classes of the
  pullbacks of the elements of `𝔪_V`, of the functions `ψ₀^* χ^q - χ^q(ψ₀(w̃))` and of the `y_j`
  span `E`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*, arXiv:1407.2629][AT14]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

section Helpers

open IsLocalRing

/-- The germ at `x` of a global function. -/
private noncomputable abbrev germT (X : Scheme.{u}) (x : X) : Γ(X, ⊤) ⟶ X.presheaf.stalk x :=
  X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)

private theorem mem_of_eq_zero' {R : Type*} [CommRing R] (I : Ideal R) {x : R} (h : x = 0) :
    x ∈ I := h ▸ I.zero_mem

/-- The classes of a set `T` of generators of the maximal ideal span the cotangent space. -/
private theorem span_toCotangent_eq_top {A : Type*} [CommRing A] [IsLocalRing A] (T : Set A)
    (hT1 : ∀ t ∈ T, t ∈ maximalIdeal A) (hT2 : maximalIdeal A ≤ Ideal.span T) :
    Submodule.span (ResidueField A)
      ((maximalIdeal A).toCotangent '' {e : maximalIdeal A | (e : A) ∈ T} :
        Set (CotangentSpace A)) = ⊤ := by
  set L := Submodule.span (ResidueField A)
      ((maximalIdeal A).toCotangent '' {e : maximalIdeal A | (e : A) ∈ T} :
        Set (CotangentSpace A)) with hL
  have key : ∀ e ∈ Ideal.span T, ∃ h : e ∈ maximalIdeal A,
      (maximalIdeal A).toCotangent ⟨e, h⟩ ∈ L := by
    intro e he
    induction he using Submodule.span_induction with
    | mem t ht =>
      exact ⟨hT1 t ht, Submodule.subset_span ⟨⟨t, hT1 t ht⟩, ht, rfl⟩⟩
    | zero =>
      refine ⟨zero_mem _, ?_⟩
      rw [show (⟨0, zero_mem _⟩ : maximalIdeal A) = 0 from rfl, map_zero]
      exact L.zero_mem
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨add_mem hx1 hy1, ?_⟩
      have : (maximalIdeal A).toCotangent ⟨x + y, add_mem hx1 hy1⟩ =
        (maximalIdeal A).toCotangent ⟨x, hx1⟩ + (maximalIdeal A).toCotangent ⟨y, hy1⟩ := by
        rw [← map_add]; rfl
      rw [this]; exact add_mem hx2 hy2
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨Ideal.mul_mem_left _ a hx1, ?_⟩
      have : (maximalIdeal A).toCotangent ⟨a • x, Ideal.mul_mem_left _ a hx1⟩ =
        a • (maximalIdeal A).toCotangent ⟨x, hx1⟩ := by
        rw [← map_smul]; rfl
      rw [this]
      exact L.smul_of_tower_mem a hx2
  rw [eq_top_iff]
  rintro v -
  obtain ⟨⟨e, he⟩, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal A) v
  obtain ⟨h, hm⟩ := key e (hT2 he)
  exact hm

/-- If `S1` together with `m` vectors `w j = ∑ l, F (j, l)` spans `E`, then `S1` together with `m`
vectors, each zero or some `F i`, spans `E`. -/
private theorem exists_select_basis {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {N : Type*} [Fintype N] {m : ℕ}
    (S1 : Set E) (w : Fin m → E) (F : Fin m × N → E)
    (hw : ∀ j, w j = ∑ l, F (j, l))
    (hspan : Submodule.span K (S1 ∪ Set.range w) = ⊤) :
    ∃ g : Fin m → Option (Fin m × N),
      Submodule.span K (S1 ∪ Set.range (fun j => ((g j).elim 0 F))) = ⊤ := by
  classical
  set E1 : Submodule K E := Submodule.span K S1 with hE1
  let π := E1.mkQ
  have hπS : ∀ x ∈ S1, π x = 0 := fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)
  have hQw : Submodule.span K (Set.range (fun j => π (w j))) = ⊤ := by
    rw [eq_top_iff]
    have h1 : Submodule.map π (Submodule.span K (S1 ∪ Set.range w)) = ⊤ := by
      rw [hspan, Submodule.map_top, LinearMap.range_eq_top]; exact Submodule.mkQ_surjective _
    rw [← h1, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx | ⟨j, rfl⟩, rfl⟩
    · rw [hπS x hx]; exact zero_mem _
    · exact Submodule.subset_span ⟨j, rfl⟩
  set T : Set (E ⧸ E1) := Set.range (fun i : Fin m × N => π (F i)) with hT
  have hTtop : Submodule.span K T = ⊤ := by
    rw [eq_top_iff, ← hQw, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show π (w j) ∈ _
    rw [hw j, map_sum]
    exact sum_mem fun l _ => Submodule.subset_span ⟨(j, l), rfl⟩
  obtain ⟨b, hbT, hbspan, hbli⟩ := exists_linearIndependent K T
  have hbtop : Submodule.span K b = ⊤ := hbspan.trans hTtop
  have hTfin : T.Finite := Set.finite_range _
  haveI : Module.Finite K (E ⧸ E1) :=
    Module.finite_def.2 (hTtop ▸ Submodule.fg_span hTfin)
  have hrank : Module.finrank K (E ⧸ E1) ≤ m := by
    have := finrank_range_le_card (R := K) (fun j : Fin m => π (w j))
    rwa [Set.finrank, hQw, finrank_top, Fintype.card_fin] at this
  haveI : Finite b := (hbli.set_finite_of_isNoetherian).to_subtype
  haveI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ m :=
    (hbli.fintype_card_le_finrank).trans hrank
  obtain ⟨e⟩ : Nonempty (b ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  have hidx : ∀ β : b, ∃ i : Fin m × N, π (F i) = β := fun β => hbT β.2
  choose idx hidx using hidx
  refine ⟨fun j => if h : ∃ β, e β = j then some (idx h.choose) else none, ?_⟩
  set y : Fin m → E := fun j => (((fun j => if h : ∃ β, e β = j then some (idx h.choose) else none) j).elim 0 F) with hy
  have hmem : ∀ β : b, F (idx β) ∈ Submodule.span K (S1 ∪ Set.range y) := by
    intro β
    have hex : ∃ β', e β' = e β := ⟨β, rfl⟩
    have : y (e β) = F (idx β) := by
      simp only [hy]
      rw [dif_pos hex]
      have : hex.choose = β := e.injective hex.choose_spec
      rw [this]; rfl
    rw [← this]
    exact Submodule.subset_span (Or.inr ⟨e β, rfl⟩)
  set L := Submodule.span K (S1 ∪ Set.range y) with hL
  have hE1L : E1 ≤ L := Submodule.span_mono Set.subset_union_left
  have hmapL : Submodule.map π L = ⊤ := by
    rw [eq_top_iff, ← hbtop, Submodule.span_le]
    intro β hβ
    refine ⟨F (idx ⟨β, hβ⟩), hmem ⟨β, hβ⟩, hidx ⟨β, hβ⟩⟩
  rw [eq_top_iff]
  intro v _
  have : v ∈ Submodule.comap π (Submodule.map π L) := by
    rw [hmapL]; trivial
  rwa [Submodule.comap_map_mkQ, sup_eq_right.2 hE1L] at this

/-- The kernel of a retraction of a ring is generated by the defects of generators of the ring. -/
private theorem ker_eq_span_of_closure {B F : Type*} [CommRing B] [CommRing F] (ε : B →+* F)
    (κ : F →+* B) (hεκ : ∀ c, ε (κ c) = c) (G : Set B) (hG : Subring.closure G = ⊤) :
    RingHom.ker ε = Ideal.span ((fun g => g - κ (ε g)) '' G) := by
  set J := Ideal.span ((fun g => g - κ (ε g)) '' G) with hJ
  have hle : J ≤ RingHom.ker ε := by
    rw [hJ, Ideal.span_le]
    rintro _ ⟨g, -, rfl⟩
    simp [hεκ]
  refine le_antisymm (fun b hb => ?_) hle
  have key : ∀ b : B, b - κ (ε b) ∈ J := by
    intro b
    have hb : b ∈ Subring.closure G := hG ▸ Subring.mem_top b
    induction hb using Subring.closure_induction with
    | mem g hg => exact Ideal.subset_span ⟨g, hg, rfl⟩
    | zero => simp
    | one => simp
    | add x y _ _ hx hy =>
      have : x + y - κ (ε (x + y)) = (x - κ (ε x)) + (y - κ (ε y)) := by
        simp only [map_add]; ring
      rw [this]; exact add_mem hx hy
    | neg x _ hx =>
      have : -x - κ (ε (-x)) = -(x - κ (ε x)) := by simp only [map_neg]; ring
      rw [this]; exact neg_mem hx
    | mul x y _ _ hx hy =>
      have : x * y - κ (ε (x * y)) = (x - κ (ε x)) * y + κ (ε x) * (y - κ (ε y)) := by
        simp only [map_mul]; ring
      rw [this]
      exact add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy)
  have := key b
  rw [RingHom.mem_ker.1 hb, map_zero, sub_zero] at this
  exact this

/-- A function on a scheme vanishing at a `k`-point has its germ in the maximal ideal. -/
private theorem germ_mem_maximalIdeal_of_appTop_eq_zero {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Spec (.of k) ⟶ Y) (pt : Spec (.of k)) (b : Γ(Y, ⊤)) (hb : p.appTop b = 0) :
    germT Y (p pt) b ∈ maximalIdeal (Y.presheaf.stalk (p pt)) := by
  have hst : (p.stalkMap pt) (Y.presheaf.germ ⊤ (p pt) trivial b) =
      (Spec (.of k)).presheaf.germ ⊤ pt trivial (p.appTop b) :=
    Scheme.Hom.germ_stalkMap_apply p ⊤ pt trivial b
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := hu.map (p.stalkMap pt).hom
  change IsUnit ((p.stalkMap pt) (Y.presheaf.germ ⊤ (p pt) trivial b)) at this
  rw [hst, hb, map_zero] at this
  exact not_isUnit_zero this

/-- The maximal ideal of the stalk of an affine scheme at a `k`-point is generated by the germs of
the defects `g - s^*(p^* g)` of generators `g` of the ring of functions. -/
private theorem maximalIdeal_stalk_eq_span {k : Type u} [Field k] {Y : Scheme.{u}} [IsAffine Y]
    (s : Y ⟶ Spec (.of k)) (p : Spec (.of k) ⟶ Y) (hp : p ≫ s = 𝟙 _) (pt : Spec (.of k))
    (G : Set Γ(Y, ⊤)) (hG : Subring.closure G = ⊤) :
    maximalIdeal (Y.presheaf.stalk (p pt)) =
      Ideal.span ((fun g => germT Y (p pt) (g - s.appTop (p.appTop g))) '' G) := by
  set z : Y := p pt with hz
  letI : Algebra Γ(Y, ⊤) (Y.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨z, trivial⟩ : (⊤ : Y.Opens))
  haveI := (isAffineOpen_top Y).isLocalization_stalk (⟨z, trivial⟩ : (⊤ : Y.Opens))
  set 𝔭 := ((isAffineOpen_top Y).primeIdealOf (⟨z, trivial⟩ : (⊤ : Y.Opens))).asIdeal with h𝔭
  have h1 : maximalIdeal (Y.presheaf.stalk z) =
      Ideal.map (algebraMap Γ(Y, ⊤) (Y.presheaf.stalk z)) 𝔭 :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 _).symm
  have hgerm : ∀ b : Γ(Y, ⊤),
      algebraMap Γ(Y, ⊤) (Y.presheaf.stalk z) b = Y.presheaf.germ ⊤ z trivial b :=
    fun b => rfl
  have hst : ∀ b : Γ(Y, ⊤), (p.stalkMap pt) (Y.presheaf.germ ⊤ z trivial b) =
      (Spec (.of k)).presheaf.germ ⊤ pt trivial (p.appTop b) :=
    fun b => Scheme.Hom.germ_stalkMap_apply p ⊤ pt trivial b
  have hunit : ∀ b : Γ(Y, ⊤), p.appTop b ≠ 0 → IsUnit (p.appTop b) := by
    intro b hb
    let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    rw [← isUnit_map_iff e]
    refine isUnit_iff_ne_zero.2 ?_
    intro h0
    exact hb (e.injective (h0.trans (map_zero e).symm))
  have hmem : ∀ b : Γ(Y, ⊤), b ∈ 𝔭 ↔ p.appTop b = 0 := by
    intro b
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Y.presheaf.stalk z) 𝔭 b, hgerm]
    constructor
    · intro hb
      by_contra hne
      have hu := (hunit b hne).map ((Spec (.of k)).presheaf.germ ⊤ pt trivial).hom
      rw [← hst b] at hu
      exact ((mem_maximalIdeal _).1 hb) (isUnit_of_map_unit (p.stalkMap pt).hom _ hu)
    · intro h0
      exact germ_mem_maximalIdeal_of_appTop_eq_zero p pt b h0
  have hεκ : ∀ c, p.appTop.hom (s.appTop.hom c) = c := by
    intro c
    have := congrArg Scheme.Hom.appTop hp
    rw [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this c
  have h2 : 𝔭 = RingHom.ker p.appTop.hom := by
    ext b; rw [hmem, RingHom.mem_ker]
  rw [h1, h2, ker_eq_span_of_closure p.appTop.hom s.appTop.hom hεκ G hG, Ideal.map_span,
    ← Set.image_comp]
  rfl

open MonoidalCategory CartesianMonoidalCategory in
/-- A `k`-point fixed by `H` is fixed by every `ρ_h`. -/
private theorem w_appTop_rho {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    (X : Over (Spec (.of k))) [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hfix : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := X) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w)
    (h : Pt k N) (s : Γ(X.left, ⊤)) :
    w.left.appTop (rho X h s) = w.left.appTop s := by
  have h1 : w ≫ act X h = w := by
    calc w ≫ act X h = lift (w ≫ toUnit X ≫ h) w ≫ ModObj.smul (M := DT k N) (X := X) := by
          rw [act, ell, ← Category.assoc, comp_lift, Category.comp_id]
      _ = lift h w ≫ ModObj.smul (M := DT k N) (X := X) := by
          rw [← Category.assoc w (toUnit X) h, toUnit_unique (w ≫ toUnit X) (𝟙 _),
            Category.id_comp]
      _ = h ≫ (lift (𝟙 (DT k N)) (toUnit (DT k N) ≫ w) ≫ ModObj.smul (M := DT k N) (X := X)) := by
          rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc,
            toUnit_unique (h ≫ toUnit (DT k N)) (𝟙 _), Category.id_comp]
      _ = h ≫ toUnit (DT k N) ≫ w := by rw [hfix]
      _ = w := by
          rw [← Category.assoc, toUnit_unique (h ≫ toUnit (DT k N)) (𝟙 _), Category.id_comp]
  have h2 := congrArg (fun t => t.left.appTop) h1
  simp only [Over.comp_left, Scheme.Hom.comp_appTop] at h2
  have := ConcreteCategory.congr_hom h2 s
  exact this

open MonoidalCategory CartesianMonoidalCategory in
/-- The homogeneous pieces of a function vanishing at a fixed point vanish there. -/
private theorem exists_pieces {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u}
    [AddCommGroup N] [Fintype N]
    (X : Over (Spec (.of k))) [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hfix : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := X) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w)
    (a : Γ(X.left, ⊤)) (ha : w.left.appTop a = 0) :
    ∃ F : N → Γ(X.left, ⊤), (∑ l, F l = a) ∧ (∀ l, w.left.appTop (F l) = 0) ∧
      ∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        l, (lift (toUnit X ≫ h) (𝟙 X) ≫
          ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
            (X := X)).left.appTop (F l) =
          (toUnit X ≫ h).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
            (AddMonoidAlgebra.of' k N l)) * F l := by
  classical
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity k (AddMonoid.exponent N) := inferInstance
  haveI : Finite (Pt k N) := finite_pt (k := k) (M := N)
  haveI : Fintype (Pt k N) := Fintype.ofFinite _
  refine ⟨fun l => proj0 X l a, sum_proj0 X a, fun l => ?_, fun h l => ?_⟩
  · beta_reduce
    rw [proj0_apply, map_mul, map_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => ?_)
    rw [map_mul, w_appTop_rho X w hfix g a, ha, mul_zero]
  · have := rho_of_mem X (proj0_mem X l a) h
    rw [appTop_toUnit_pt]
    exact this

/-- The stalk map of `ψ` sends the germ of the defect `g - s^*(p^* g)` of a function on the target
to the germ of the defect of its pullback. -/
private theorem stalkMap_germT_defect {k : Type u} [Field k] {X M : Scheme.{u}} (ψ : X ⟶ M)
    (s : M ⟶ Spec (.of k)) (sU : X ⟶ Spec (.of k)) (hψs : ψ ≫ s = sU)
    (w : Spec (.of k) ⟶ X) (pt : Spec (.of k)) (g : Γ(M, ⊤)) :
    (ψ.stalkMap (w pt)) (germT M (ψ (w pt)) (g - s.appTop ((w ≫ ψ).appTop g))) =
      germT X (w pt) (ψ.appTop g - sU.appTop (w.appTop (ψ.appTop g))) := by
  have e1 := Scheme.Hom.germ_stalkMap_apply ψ ⊤ (w pt) trivial
    (g - s.appTop ((w ≫ ψ).appTop g))
  refine e1.trans ?_
  congr 1
  show ψ.appTop (g - s.appTop ((w ≫ ψ).appTop g)) = _
  rw [map_sub]
  congr 1
  have := congrArg Scheme.Hom.appTop hψs
  rw [Scheme.Hom.comp_appTop] at this
  exact ConcreteCategory.congr_hom this _

private theorem map_map_eq' {C : Type*} [Category C] (F : Cᵒᵖ ⥤ CommRingCat.{u}) {a b c d : Cᵒᵖ}
    (f1 : a ⟶ b) (f2 : b ⟶ c) (g1 : a ⟶ d) (g2 : d ⟶ c) (h : f1 ≫ f2 = g1 ≫ g2) (s : F.obj a) :
    F.map f2 (F.map f1 s) = F.map g2 (F.map g1 s) := by
  have := congr_arg (fun t => F.map t s) h
  simpa using this

private theorem topIso_inv_restrict' {B : Scheme.{u}} (V₀ V : B.Opens) (hle : V₀ ≤ V)
    (s : Γ(B, V)) :
    V₀.topIso.inv (B.presheaf.map (homOfLE hle).op s) =
      (B.homOfLE hle).appTop (V.topIso.inv s) := by
  simp only [Scheme.Opens.topIso_inv, eqToHom_op, homOfLE_leOfHom, Scheme.homOfLE_app,
    TopologicalSpace.Opens.map_top]
  exact map_map_eq' B.presheaf _ _ _ _ (Subsingleton.elim _ _) s

/-- Stalk maps in a commutative square whose lower right morphism is an open immersion. -/
private theorem stalk_square {X Y Z T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ T) (f' : X ⟶ Z)
    (g' : Z ⟶ T) (hc : f ≫ g = f' ≫ g') (x : X) [IsOpenImmersion g']
    (ξ : Z.presheaf.stalk (f' x)) :
    ∃ η : T.presheaf.stalk (g (f x)),
      (f.stalkMap x) ((g.stalkMap (f x)) η) = (f'.stalkMap x) ξ ∧ (IsUnit η → IsUnit ξ) := by
  have hpt : (f ≫ g) x = (f' ≫ g') x := by rw [hc]
  let ι := T.presheaf.stalkCongr (Inseparable.of_eq hpt)
  have e2 : (f ≫ g).stalkMap x = ι.hom ≫ (f' ≫ g').stalkMap x :=
    Scheme.Hom.stalkMap_congr_hom _ _ hc x
  have e1 := Scheme.Hom.stalkMap_comp f g x
  have e3 := Scheme.Hom.stalkMap_comp f' g' x
  haveI : IsIso (g'.stalkMap (f' x)) := IsOpenImmersion.instIsIsoCommRingCatStalkMap g' (f' x)
  obtain ⟨ζ, hζ⟩ := (ConcreteCategory.bijective_of_isIso (g'.stalkMap (f' x))).2 ξ
  have key : ∀ a, (f.stalkMap x) ((g.stalkMap (f x)) a) =
      (f'.stalkMap x) ((g'.stalkMap (f' x)) (ι.hom a)) := by
    intro a
    have h1 := ConcreteCategory.congr_hom e1 a
    have h2 := ConcreteCategory.congr_hom e2 a
    have h3 := ConcreteCategory.congr_hom e3 (ι.hom a)
    exact h1.symm.trans (h2.trans h3)
  have hιζ : ι.hom (ι.inv ζ) = ζ := Iso.inv_hom_id_apply ι ζ
  refine ⟨ι.inv ζ, (key _).trans (congrArg (⇑(f'.stalkMap x).hom)
    ((congrArg (⇑(g'.stalkMap (f' x)).hom) hιζ).trans hζ)), fun hu => ?_⟩
  have h1 : IsUnit ζ := hιζ ▸ hu.map ι.hom.hom
  exact hζ ▸ h1.map (g'.stalkMap (f' x)).hom

/-- The pullback of `a : V' ⟶ T`, `b : S ⟶ T` restricts over an open immersion `h : W ⟶ V'`. -/
private theorem isPullback_pullback_map {T V' S W : Scheme.{u}} (a : V' ⟶ T) (b : S ⟶ T)
    (h : W ⟶ V') (a'' : W ⟶ T) (ha : a'' = h ≫ a) :
    IsPullback (pullback.map a'' b a b h (𝟙 S) (𝟙 T) (by simp [ha]) (by simp))
      (pullback.fst a'' b) (pullback.fst a b) h := by
  have h1 : pullback.map a'' b a b h (𝟙 S) (𝟙 T) (by simp [ha]) (by simp) ≫ pullback.fst a b =
      pullback.fst a'' b ≫ h := by simp
  have h2 : pullback.map a'' b a b h (𝟙 S) (𝟙 T) (by simp [ha]) (by simp) ≫ pullback.snd a b =
      pullback.snd a'' b := by simp
  refine IsPullback.of_right (h₁₂ := pullback.snd a b) (h₂₂ := a) (v₁₃ := b) ?_ h1
    (IsPullback.of_hasPullback a b).flip
  rw [h2, ← ha]
  exact (IsPullback.of_hasPullback a'' b).flip

section Model

variable {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ}
  (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ)

/-- The ring map `k[ℕ^r] ⟶ 𝒪(V)`, `x_i ↦ u_i`, of a base chart. -/
private noncomputable abbrev phiV : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶
    Γ(V.toScheme, ⊤) :=
  CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down))

/-- The morphism `u : V ⟶ 𝔸^r` of a base chart. -/
private noncomputable abbrev aV :
    V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (phiV sB V u)

private theorem phiV_restrict (V₀ : B.Opens) (hle : V₀ ≤ V) :
    phiV sB V₀ (fun i => B.presheaf.map (homOfLE hle).op (u i)) =
      phiV sB V u ≫ (B.homOfLE hle).appTop := by
  have e1 : (V₀.ι ≫ sB).appTop = (V.ι ≫ sB).appTop ≫ (B.homOfLE hle).appTop := by
    rw [← Scheme.homOfLE_ι B hle, Category.assoc, Scheme.Hom.comp_appTop]
  unfold phiV
  apply CommRingCat.hom_ext
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · refine (MvPolynomial.eval₂_C _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (⇑(B.homOfLE hle).appTop.hom) (MvPolynomial.eval₂_C _ _ _)).symm
    exact ConcreteCategory.congr_hom e1 _
  · refine (MvPolynomial.eval₂_X _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (⇑(B.homOfLE hle).appTop.hom) (MvPolynomial.eval₂_X _ _ _)).symm
    exact topIso_inv_restrict' V₀ V hle _

/-- The morphism `V₀ ⟶ 𝔸^r` given by the restrictions of `u` to an open `V₀ ≤ V` is the composite
of the inclusion `V₀ ⟶ V` with `u : V ⟶ 𝔸^r`. -/
private theorem aV_restrict (V₀ : B.Opens) (hle : V₀ ≤ V) :
    aV sB V₀ (fun i => B.presheaf.map (homOfLE hle).op (u i)) = B.homOfLE hle ≫ aV sB V u := by
  have hnat : B.homOfLE hle ≫ V.toScheme.toSpecΓ =
      V₀.toScheme.toSpecΓ ≫ Spec.map (B.homOfLE hle).appTop := Scheme.toSpecΓ_naturality _
  calc aV sB V₀ (fun i => B.presheaf.map (homOfLE hle).op (u i))
      = V₀.toScheme.toSpecΓ ≫ Spec.map (phiV sB V u ≫ (B.homOfLE hle).appTop) :=
        congrArg (fun t => V₀.toScheme.toSpecΓ ≫ Spec.map t) (phiV_restrict sB V u V₀ hle)
    _ = V₀.toScheme.toSpecΓ ≫ Spec.map (B.homOfLE hle).appTop ≫ Spec.map (phiV sB V u) :=
        congrArg (fun t => V₀.toScheme.toSpecΓ ≫ t) (Spec.map_comp _ _)
    _ = (V₀.toScheme.toSpecΓ ≫ Spec.map (B.homOfLE hle).appTop) ≫ Spec.map (phiV sB V u) :=
        (Category.assoc _ _ _).symm
    _ = (B.homOfLE hle ≫ V.toScheme.toSpecΓ) ≫ Spec.map (phiV sB V u) :=
        congrArg (fun t => t ≫ Spec.map (phiV sB V u)) hnat.symm
    _ = B.homOfLE hle ≫ aV sB V u := Category.assoc _ _ _

/-- The morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`. -/
private noncomputable abbrev bQ :
    Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))

/-- The model `V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. -/
private noncomputable abbrev Mdl : Scheme.{u} :=
  𝔸(ULift.{u} (Fin m); pullback (aV sB V u) (bQ (k := k) θ))

private noncomputable abbrev prVm : Mdl sB V u θ m ⟶ V.toScheme :=
  (𝔸(ULift.{u} (Fin m); pullback (aV sB V u) (bQ (k := k) θ)) ↘
    pullback (aV sB V u) (bQ (k := k) θ)) ≫ pullback.fst (aV sB V u) (bQ (k := k) θ)

private noncomputable abbrev prQm : Mdl sB V u θ m ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
  (𝔸(ULift.{u} (Fin m); pullback (aV sB V u) (bQ (k := k) θ)) ↘
    pullback (aV sB V u) (bQ (k := k) θ)) ≫ pullback.snd (aV sB V u) (bQ (k := k) θ)

private noncomputable abbrev sMm : Mdl sB V u θ m ⟶ Spec (.of k) := prVm sB V u θ m ≫ V.ι ≫ sB

private noncomputable abbrev monoM (q : Q) : Γ(Mdl sB V u θ m, ⊤) :=
  (prQm sB V u θ m).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
    (AddMonoidAlgebra.of' k Q q))

private noncomputable abbrev coordM (j : ULift.{u} (Fin m)) : Γ(Mdl sB V u θ m, ⊤) :=
  AffineSpace.coord (pullback (aV sB V u) (bQ (k := k) θ)) j

/-- The generators of the maximal ideal of the model at a `k`-point. -/
private noncomputable def genSet (p : Spec (.of k) ⟶ Mdl sB V u θ m) (pt : Spec (.of k)) :
    Set ((Mdl sB V u θ m).presheaf.stalk (p pt)) :=
  (prVm sB V u θ m).stalkMap (p pt) ''
      (maximalIdeal (V.toScheme.presheaf.stalk (prVm sB V u θ m (p pt)))) ∪
    Set.range (fun q : Q => germT (Mdl sB V u θ m) (p pt)
      (monoM sB V u θ m q - (sMm sB V u θ m).appTop (p.appTop (monoM sB V u θ m q)))) ∪
    Set.range (fun j : ULift.{u} (Fin m) => germT (Mdl sB V u θ m) (p pt)
      (coordM sB V u θ m j - (sMm sB V u θ m).appTop (p.appTop (coordM sB V u θ m j))))

private theorem model_maximalIdeal_le_of_affine (hV : IsAffineOpen V)
    (p : Spec (.of k) ⟶ Mdl sB V u θ m) (hp : p ≫ sMm sB V u θ m = 𝟙 _) (pt : Spec (.of k)) :
    maximalIdeal ((Mdl sB V u θ m).presheaf.stalk (p pt)) ≤ Ideal.span (genSet sB V u θ m p pt) := by
  obtain ⟨hMaff, -, hgen⟩ := IsAffineOpen.coordinateRing_affineSpace_pullback sB hV
    (fun i : ULift.{u} (Fin r) => u i.down) θ (ULift.{u} (Fin m))
  haveI : IsAffine (Mdl sB V u θ m) := hMaff
  rw [maximalIdeal_stalk_eq_span _ p hp pt _ hgen]
  clear hgen hMaff
  have hεκ : ∀ x, p.appTop ((sMm sB V u θ m).appTop x) = x := by
    intro x
    have := congrArg Scheme.Hom.appTop hp
    rw [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this x
  have hεV : ∀ x, (p ≫ prVm sB V u θ m).appTop ((V.ι ≫ sB).appTop x) = x := by
    intro x
    have := congrArg Scheme.Hom.appTop (show (p ≫ prVm sB V u θ m) ≫ V.ι ≫ sB = 𝟙 _ by
      rw [Category.assoc]; exact hp)
    rw [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this x
  have hsM : ∀ x, (sMm sB V u θ m).appTop x = (prVm sB V u θ m).appTop ((V.ι ≫ sB).appTop x) := by
    intro x
    exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (prVm sB V u θ m) (V.ι ≫ sB)) x
  refine Ideal.span_le.2 ?_
  rintro _ ⟨g, hg, rfl⟩
  beta_reduce
  rcases hg with (((⟨c, rfl⟩ | ⟨f, rfl⟩) | ⟨q, rfl⟩) | ⟨l, rfl⟩)
  · have h0 : ((Scheme.ΓSpecIso (.of k)).inv ≫ (prVm sB V u θ m ≫ V.ι ≫ sB).appTop).hom c -
        (sMm sB V u θ m).appTop (p.appTop (((Scheme.ΓSpecIso (.of k)).inv ≫
          (prVm sB V u θ m ≫ V.ι ≫ sB).appTop).hom c)) = 0 := by
      show (sMm sB V u θ m).appTop ((Scheme.ΓSpecIso (.of k)).inv c) -
        (sMm sB V u θ m).appTop (p.appTop ((sMm sB V u θ m).appTop
          ((Scheme.ΓSpecIso (.of k)).inv c))) = 0
      rw [hεκ, sub_self]
    exact mem_of_eq_zero' _ ((congrArg (germT (Mdl sB V u θ m) (p pt)) h0).trans (map_zero _))
  · refine Ideal.subset_span (Or.inl (Or.inl ⟨germT V.toScheme
      (prVm sB V u θ m (p pt)) (f - (V.ι ≫ sB).appTop ((p ≫ prVm sB V u θ m).appTop f)), ?_, ?_⟩))
    · exact germ_mem_maximalIdeal_of_appTop_eq_zero (p ≫ prVm sB V u θ m) pt _ (by
        rw [map_sub, hεV, sub_self])
    · have e1 := Scheme.Hom.germ_stalkMap_apply (prVm sB V u θ m) ⊤ (p pt) trivial
        (f - (V.ι ≫ sB).appTop ((p ≫ prVm sB V u θ m).appTop f))
      refine e1.trans ?_
      congr 1
      show (prVm sB V u θ m).appTop _ = _
      rw [map_sub, ← hsM]
      rfl
  · exact Ideal.subset_span (Or.inl (Or.inr ⟨q, rfl⟩))
  · exact Ideal.subset_span (Or.inr ⟨l, rfl⟩)

/-- The maximal ideal of the local ring of the model at a `k`-point is generated by `genSet`
(for an arbitrary, not necessarily affine, open `V`). -/
private theorem model_maximalIdeal_le
    (p : Spec (.of k) ⟶ Mdl sB V u θ m) (hp : p ≫ sMm sB V u θ m = 𝟙 _) (pt : Spec (.of k)) :
    maximalIdeal ((Mdl sB V u θ m).presheaf.stalk (p pt)) ≤ Ideal.span (genSet sB V u θ m p pt) := by
  obtain ⟨V₀, hV₀, hv₀, hle⟩ : ∃ V₀ : B.Opens, IsAffineOpen V₀ ∧
      V.ι (prVm sB V u θ m (p pt)) ∈ V₀ ∧ V₀ ≤ V := by
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset
      (X := B) (x := V.ι (prVm sB V u θ m (p pt))) (U := V) (prVm sB V u θ m (p pt)).2
    exact ⟨W, hW, hxW, hWV⟩
  set u₀ : Fin r → Γ(B, V₀) := fun i => B.presheaf.map (homOfLE hle).op (u i) with hu₀
  have ha : aV sB V₀ u₀ = B.homOfLE hle ≫ aV sB V u := aV_restrict sB V u V₀ hle
  let h : V₀.toScheme ⟶ V.toScheme := B.homOfLE hle
  let jP := pullback.map (aV sB V₀ u₀) (bQ (k := k) θ) (aV sB V u) (bQ θ) h (𝟙 _) (𝟙 _)
    (by simp [ha, h]) (by simp)
  have hjP := isPullback_pullback_map (aV sB V u) (bQ (k := k) θ) h (aV sB V₀ u₀) ha
  let jM : Mdl sB V₀ u₀ θ m ⟶ Mdl sB V u θ m := AffineSpace.map (ULift.{u} (Fin m)) jP
  have hjM : IsPullback jM (prVm sB V₀ u₀ θ m) (prVm sB V u θ m) h :=
    (AffineSpace.isPullback_map jP).paste_vert hjP
  haveI : IsOpenImmersion jM := MorphismProperty.of_isPullback hjM.flip inferInstance
  have hsM : jM ≫ sMm sB V u θ m = sMm sB V₀ u₀ θ m :=
    calc jM ≫ prVm sB V u θ m ≫ V.ι ≫ sB = (jM ≫ prVm sB V u θ m) ≫ V.ι ≫ sB :=
          (Category.assoc _ _ _).symm
      _ = (prVm sB V₀ u₀ θ m ≫ h) ≫ V.ι ≫ sB := congrArg (· ≫ V.ι ≫ sB) hjM.w
      _ = prVm sB V₀ u₀ θ m ≫ h ≫ V.ι ≫ sB := Category.assoc _ _ _
      _ = prVm sB V₀ u₀ θ m ≫ (h ≫ V.ι) ≫ sB :=
          congrArg (prVm sB V₀ u₀ θ m ≫ ·) (Category.assoc _ _ _).symm
      _ = prVm sB V₀ u₀ θ m ≫ V₀.ι ≫ sB :=
          congrArg (fun t => prVm sB V₀ u₀ θ m ≫ t ≫ sB) (Scheme.homOfLE_ι B hle)
  have hQ : jM ≫ prQm sB V u θ m = prQm sB V₀ u₀ θ m :=
    calc jM ≫ (𝔸(ULift.{u} (Fin m); pullback (aV sB V u) (bQ (k := k) θ)) ↘
          pullback (aV sB V u) (bQ (k := k) θ)) ≫ pullback.snd (aV sB V u) (bQ (k := k) θ)
        = (jM ≫ (𝔸(ULift.{u} (Fin m); pullback (aV sB V u) (bQ (k := k) θ)) ↘
          pullback (aV sB V u) (bQ (k := k) θ))) ≫ pullback.snd (aV sB V u) (bQ (k := k) θ) :=
          (Category.assoc _ _ _).symm
      _ = ((𝔸(ULift.{u} (Fin m); pullback (aV sB V₀ u₀) (bQ (k := k) θ)) ↘
          pullback (aV sB V₀ u₀) (bQ (k := k) θ)) ≫ jP) ≫
            pullback.snd (aV sB V u) (bQ (k := k) θ) :=
          congrArg (· ≫ pullback.snd (aV sB V u) (bQ (k := k) θ))
            (AffineSpace.isPullback_map jP).w
      _ = _ := by simp [jP]
  have hmono : ∀ q, jM.appTop (monoM sB V u θ m q) = monoM sB V₀ u₀ θ m q := fun q =>
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop jM (prQm sB V u θ m)) _).symm.trans
      (by rw [hQ])
  have hcoord : ∀ j, jM.appTop (coordM sB V u θ m j) = coordM sB V₀ u₀ θ m j := fun j =>
    AffineSpace.map_appTop_coord jP j
  have hrange : Set.range (p ≫ prVm sB V u θ m) ⊆ Set.range h := by
    rintro _ ⟨a, rfl⟩
    exact @Eq.subst _ (fun a' => (p ≫ prVm sB V u θ m) a' ∈ Set.range h) pt a
      (Subsingleton.elim pt a) ⟨⟨V.ι (prVm sB V u θ m (p pt)), hv₀⟩,
        Subtype.ext ((Scheme.homOfLE_apply hle _).trans (Scheme.Opens.ι_apply V _))⟩
  let w0 : Spec (.of k) ⟶ V₀.toScheme := IsOpenImmersion.lift h (p ≫ prVm sB V u θ m) hrange
  have hw0 : w0 ≫ h = p ≫ prVm sB V u θ m := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨p'', hp''⟩ : ∃ p'' : Spec (.of k) ⟶ Mdl sB V₀ u₀ θ m, p'' ≫ jM = p :=
    ⟨hjM.lift p w0 hw0.symm, hjM.lift_fst _ _ _⟩
  subst hp''
  have hp0 : p'' ≫ sMm sB V₀ u₀ θ m = 𝟙 _ :=
    calc p'' ≫ sMm sB V₀ u₀ θ m = p'' ≫ (jM ≫ sMm sB V u θ m) := by rw [hsM]
      _ = (p'' ≫ jM) ≫ sMm sB V u θ m := (Category.assoc _ _ _).symm
      _ = 𝟙 _ := hp
  have hB₀ := model_maximalIdeal_le_of_affine sB V₀ u₀ θ m hV₀ p'' hp0 pt
  haveI : IsIso (jM.stalkMap (p'' pt)) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap jM (p'' pt)
  have hbij := ConcreteCategory.bijective_of_isIso (jM.stalkMap (p'' pt))
  have hsubset : genSet sB V₀ u₀ θ m p'' pt ⊆
      (jM.stalkMap (p'' pt)).hom '' genSet sB V u θ m (p'' ≫ jM) pt := by
    rintro _ ((⟨η'', hη'', rfl⟩ | ⟨q, rfl⟩) | ⟨j, rfl⟩)
    · obtain ⟨η, hηe, hηu⟩ := stalk_square jM (prVm sB V u θ m) (prVm sB V₀ u₀ θ m) h hjM.w
        (p'' pt) η''
      refine ⟨(prVm sB V u θ m).stalkMap (jM (p'' pt)) η,
        Or.inl (Or.inl ⟨η, ?_, rfl⟩), hηe⟩
      exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun hu =>
        mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hη'') (hηu hu))
    · exact ⟨_, Or.inl (Or.inr ⟨q, rfl⟩),
        (stalkMap_germT_defect jM (sMm sB V u θ m) (sMm sB V₀ u₀ θ m) hsM p'' pt
          (monoM sB V u θ m q)).trans
          (congrArg (fun z => germT (Mdl sB V₀ u₀ θ m) (p'' pt)
            (z - (sMm sB V₀ u₀ θ m).appTop (p''.appTop z))) (hmono q))⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩,
        (stalkMap_germT_defect jM (sMm sB V u θ m) (sMm sB V₀ u₀ θ m) hsM p'' pt
          (coordM sB V u θ m j)).trans
          (congrArg (fun z => germT (Mdl sB V₀ u₀ θ m) (p'' pt)
            (z - (sMm sB V₀ u₀ θ m).appTop (p''.appTop z))) (hcoord j))⟩
  intro o ho
  have h1 : (jM.stalkMap (p'' pt)).hom o ∈
      maximalIdeal ((Mdl sB V₀ u₀ θ m).presheaf.stalk (p'' pt)) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact ((mem_maximalIdeal _).1 ho) (isUnit_of_map_unit (jM.stalkMap (p'' pt)).hom _ hu)
  have h3 : Ideal.span (genSet sB V₀ u₀ θ m p'' pt) ≤
      Ideal.map (jM.stalkMap (p'' pt)).hom (Ideal.span (genSet sB V u θ m (p'' ≫ jM) pt)) :=
    (Ideal.span_mono hsubset).trans (Ideal.map_span _ _).ge
  have h4 : o ∈ Ideal.comap (jM.stalkMap (p'' pt)).hom
      (Ideal.map (jM.stalkMap (p'' pt)).hom
        (Ideal.span (genSet sB V u θ m (p'' ≫ jM) pt))) := h3 (hB₀ h1)
  exact (Ideal.comap_map_of_bijective _ hbij).le h4

end Model

end Helpers

/-- **Weighted stratum coordinates.** Let `H = Spec k[N]` be a finite diagonalizable group over
an algebraically closed field `k` of characteristic zero, let `c = (V, u, Q, θ, m, ξ, ψ₀)` be a
toroidal chart of `f` with an `H`-action on its source `S̃`, and let `w̃` be an `H`-fixed `k`-point
of `S̃`. For `q ∈ Q` let `χ^q` be the monomial of `q` on `𝔸_Q = Spec k[Q]`, and for `h ∈ H(k)` let
`ρ_h` be the pullback of functions along `x ↦ h · x`. Let `E₁` be the subspace of the cotangent
space `E = 𝔪_{w̃}/𝔪_{w̃}²` spanned by the classes of the pullbacks of `𝔪_{V,f(ξ(w̃))}` and of the
`ψ₀^* χ^q - χ^q(ψ₀(w̃))`, `q ∈ Q`. Then there are `y_1, …, y_m ∈ 𝒪(S̃)` vanishing at `w̃` and
`λ_1, …, λ_m ∈ X(H) = N` with `ρ_h(y_j) = λ_j(h) y_j` for all `h` and `j`, such that
`E = E₁ + ∑_j k [y_j]`. -/
@[mmp "lem_tzn1_qt_simple_chart_coordinates"]
public theorem ToroidalChartOverBase.exists_semiInvariant_span_cotangentSpace_eq_top
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N]
    {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B}
    {DS : S.IdealSheafData} {s : S} (c : ToroidalChartOverBase sB DB f DS s)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (Over.mk (c.φ ≫ f ≫ sB))]
    (w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (c.φ ≫ f ≫ sB))
    -- `w̃` is fixed by `H`
    (hfix : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w') ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (c.φ ≫ f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w') :
    -- the point `w̃ ∈ S̃`
    let x : c.U := w'.left (IsLocalRing.closedPoint k)
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤))
    -- the morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`
    let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    -- the projection `pr_V : V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ V`
    let prV : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ c.V.toScheme :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b
    -- the projection `ϖ : V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
    -- `ρ_h`, the pullback along `x ↦ h · x` on `𝒪(S̃)`
    let ρ : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
          Γ(c.U, ⊤) → Γ(c.U, ⊤) := fun h ↦
      (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 (Over.mk (c.φ ≫ f ≫ sB))) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (c.φ ≫ f ≫ sB))).left.appTop
    -- the value `λ(h)` of a character `λ ∈ N = X(H)` at `h`, as a constant function on `S̃`
    let chr : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) → N → Γ(c.U, ⊤) :=
      fun h l ↦ (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N l))
    -- the monomials `ψ₀^* χ^q` on `S̃`
    let mon : c.Q → Γ(c.U, ⊤) := fun q ↦ c.ψ.appTop (prQ.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))
    -- the germ at `w̃` of a function on `S̃`
    let germ : Γ(c.U, ⊤) → c.U.presheaf.stalk x := fun g ↦ c.U.presheaf.germ ⊤ x trivial g
    -- the constant function on `S̃` with the value of `g` at `w̃`
    let val : Γ(c.U, ⊤) → Γ(c.U, ⊤) := fun g ↦ (c.φ ≫ f ≫ sB).appTop (w'.left.appTop g)
    ∃ (y : Fin c.m → Γ(c.U, ⊤)) (wt : Fin c.m → N),
      -- `y_j(w̃) = 0`
      (∀ j, w'.left.appTop (y j) = 0) ∧
      -- `ρ_h(y_j) = λ_j(h) y_j`
      (∀ h j, ρ h (y j) = chr h (wt j) * y j) ∧
      -- `E = E₁ + ∑_j k [y_j]`
      Submodule.span (IsLocalRing.ResidueField (c.U.presheaf.stalk x))
        (((IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)).toCotangent ''
          {e | (e : c.U.presheaf.stalk x) ∈
            (c.ψ ≫ prV).stalkMap x '' (IsLocalRing.maximalIdeal
              (c.V.toScheme.presheaf.stalk ((c.ψ ≫ prV) x))) ∨
            (∃ q : c.Q, (e : c.U.presheaf.stalk x) = germ (mon q - val (mon q))) ∨
            ∃ j, (e : c.U.presheaf.stalk x) = germ (y j)}) :
          Set (IsLocalRing.CotangentSpace (c.U.presheaf.stalk x))) = ⊤ := by
  intro x a b prV prQ ρ chr mon germ val
  classical
  haveI : Fintype N := Fintype.ofFinite N
  haveI := c.etale_ψ
  have hw : w'.left ≫ (c.φ ≫ f ≫ sB) = 𝟙 (Spec (.of k)) := by
    have := Over.w w'
    simpa using this
  have hev : ∀ s : Γ(Spec (.of k), ⊤), w'.left.appTop ((c.φ ≫ f ≫ sB).appTop s) = s := by
    intro s
    have := congrArg Scheme.Hom.appTop hw
    rw [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this s
  have hψs : c.ψ ≫ sMm sB c.V c.u c.θ c.m = c.φ ≫ f ≫ sB := by
    have h0 := congrArg (fun t => t ≫ sB) c.pr_comp_ψ
    simpa only [Category.assoc] using h0
  have hψapp : ∀ s, c.ψ.appTop ((sMm sB c.V c.u c.θ c.m).appTop s) =
      (c.φ ≫ f ≫ sB).appTop s := by
    intro s
    have := congrArg Scheme.Hom.appTop hψs
    rw [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this s
  let p : Spec (.of k) ⟶ Mdl sB c.V c.u c.θ c.m := w'.left ≫ c.ψ
  have hp : p ≫ sMm sB c.V c.u c.θ c.m = 𝟙 _ :=
    calc p ≫ sMm sB c.V c.u c.θ c.m = w'.left ≫ (c.ψ ≫ sMm sB c.V c.u c.θ c.m) :=
          Category.assoc _ _ _
      _ = 𝟙 _ := by rw [hψs]; exact hw
  have hpt : ∀ g, p.appTop g = w'.left.appTop (c.ψ.appTop g) := fun g =>
    ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop w'.left c.ψ) g
  have hB : IsLocalRing.maximalIdeal ((Mdl sB c.V c.u c.θ c.m).presheaf.stalk (c.ψ x)) ≤
      Ideal.span (genSet sB c.V c.u c.θ c.m p (IsLocalRing.closedPoint k)) :=
    model_maximalIdeal_le sB c.V c.u c.θ c.m p hp (IsLocalRing.closedPoint k)
  have hA : Ideal.map (c.ψ.stalkMap x).hom
      (IsLocalRing.maximalIdeal ((Mdl sB c.V c.u c.θ c.m).presheaf.stalk (c.ψ x))) =
      IsLocalRing.maximalIdeal (c.U.presheaf.stalk x) := by
    letI : Algebra ((Mdl sB c.V c.u c.θ c.m).presheaf.stalk (c.ψ x)) (c.U.presheaf.stalk x) :=
      (c.ψ.stalkMap x).hom.toAlgebra
    haveI : Algebra.FormallyUnramified ((Mdl sB c.V c.u c.θ c.m).presheaf.stalk (c.ψ x))
        (c.U.presheaf.stalk x) := AlgebraicGeometry.FormallyUnramified.stalkMap c.ψ x
    haveI : Algebra.EssFiniteType ((Mdl sB c.V c.u c.θ c.m).presheaf.stalk (c.ψ x))
        (c.U.presheaf.stalk x) := AlgebraicGeometry.LocallyOfFiniteType.stalkMap c.ψ x
    haveI : IsLocalHom (algebraMap ((Mdl sB c.V c.u c.θ c.m).presheaf.stalk (c.ψ x))
        (c.U.presheaf.stalk x)) := inferInstanceAs (IsLocalHom (c.ψ.stalkMap x).hom)
    exact Algebra.FormallyUnramified.map_maximalIdeal
  let zc : Fin c.m → Γ(c.U, ⊤) := fun j => c.ψ.appTop (coordM sB c.V c.u c.θ c.m ⟨j⟩)
  let wg : Fin c.m → Γ(c.U, ⊤) := fun j => zc j - val (zc j)
  let TA : Set (c.U.presheaf.stalk x) := (c.ψ ≫ prV).stalkMap x ''
    (IsLocalRing.maximalIdeal (c.V.toScheme.presheaf.stalk ((c.ψ ≫ prV) x)) :
      Set (c.V.toScheme.presheaf.stalk ((c.ψ ≫ prV) x)))
  let TB : Set (c.U.presheaf.stalk x) := Set.range fun q : c.Q => germ (mon q - val (mon q))
  let TC : Set (c.U.presheaf.stalk x) := Set.range fun j : Fin c.m => germ (wg j)
  have hval : ∀ g, w'.left.appTop (g - val g) = 0 := by
    intro g
    rw [map_sub]
    show w'.left.appTop g - w'.left.appTop ((c.φ ≫ f ≫ sB).appTop (w'.left.appTop g)) = 0
    rw [hev, sub_self]
  have hgerm_mem : ∀ g, w'.left.appTop g = 0 → germ g ∈ IsLocalRing.maximalIdeal
      (c.U.presheaf.stalk x) := fun g hg =>
    germ_mem_maximalIdeal_of_appTop_eq_zero w'.left (IsLocalRing.closedPoint k) g hg
  have hT1 : ∀ t ∈ TA ∪ TB ∪ TC, t ∈ IsLocalRing.maximalIdeal (c.U.presheaf.stalk x) := by
    rintro t ((⟨η, hη, rfl⟩ | ⟨q, rfl⟩) | ⟨j, rfl⟩)
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact ((IsLocalRing.mem_maximalIdeal _).1 hη)
        (isUnit_of_map_unit ((c.ψ ≫ prV).stalkMap x).hom _ hu)
    · exact hgerm_mem _ (hval _)
    · exact hgerm_mem _ (hval _)
  have hgen : (c.ψ.stalkMap x).hom '' genSet sB c.V c.u c.θ c.m p (IsLocalRing.closedPoint k) ⊆
      TA ∪ TB ∪ TC := by
    rintro _ ⟨e, he, rfl⟩
    rcases he with ((⟨η, hη, rfl⟩ | ⟨q, rfl⟩) | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl ⟨η, hη, (ConcreteCategory.congr_hom
        (Scheme.Hom.stalkMap_comp c.ψ (prVm sB c.V c.u c.θ c.m) x) η)⟩)
    · exact Or.inl (Or.inr ⟨q, (stalkMap_germT_defect c.ψ (sMm sB c.V c.u c.θ c.m)
        (c.φ ≫ f ≫ sB) hψs w'.left (IsLocalRing.closedPoint k)
        (monoM sB c.V c.u c.θ c.m q)).symm⟩)
    · exact Or.inr ⟨j.down, (stalkMap_germT_defect c.ψ (sMm sB c.V c.u c.θ c.m)
        (c.φ ≫ f ≫ sB) hψs w'.left (IsLocalRing.closedPoint k)
        (coordM sB c.V c.u c.θ c.m j)).symm⟩
  have hT2 : IsLocalRing.maximalIdeal (c.U.presheaf.stalk x) ≤ Ideal.span (TA ∪ TB ∪ TC) := by
    rw [← hA]
    exact (Ideal.map_mono hB).trans ((Ideal.map_span _ _).le.trans (Ideal.span_mono hgen))
  have hspanT := span_toCotangent_eq_top (TA ∪ TB ∪ TC) hT1 hT2
  have hwg : ∀ j, w'.left.appTop (wg j) = 0 := fun j => hval _
  choose F hFsum hFvan hFeig using fun j : Fin c.m =>
    exists_pieces (Over.mk (c.φ ≫ f ≫ sB)) w' hfix (wg j) (hwg j)
  have mem_w : ∀ j, germ (wg j) ∈ IsLocalRing.maximalIdeal (c.U.presheaf.stalk x) :=
    fun j => hgerm_mem _ (hwg j)
  have mem_F : ∀ j l, germ (F j l) ∈ IsLocalRing.maximalIdeal (c.U.presheaf.stalk x) :=
    fun j l => hgerm_mem _ (hFvan j l)
  let wE : Fin c.m → IsLocalRing.CotangentSpace (c.U.presheaf.stalk x) := fun j =>
    (IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)).toCotangent ⟨germ (wg j), mem_w j⟩
  let FE : Fin c.m × N → IsLocalRing.CotangentSpace (c.U.presheaf.stalk x) := fun jl =>
    (IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)).toCotangent
      ⟨germ (F jl.1 jl.2), mem_F jl.1 jl.2⟩
  let S1 : Set (IsLocalRing.CotangentSpace (c.U.presheaf.stalk x)) :=
    (IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)).toCotangent ''
      {e | (e : c.U.presheaf.stalk x) ∈ TA ∨ (e : c.U.presheaf.stalk x) ∈ TB}
  have hset : ((IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)).toCotangent ''
      {e : IsLocalRing.maximalIdeal (c.U.presheaf.stalk x) |
        (e : c.U.presheaf.stalk x) ∈ TA ∪ TB ∪ TC} :
      Set (IsLocalRing.CotangentSpace (c.U.presheaf.stalk x))) = S1 ∪ Set.range wE := by
    ext v
    constructor
    · rintro ⟨e, ((he | he) | ⟨j, hj⟩), rfl⟩
      · exact Or.inl ⟨e, Or.inl he, rfl⟩
      · exact Or.inl ⟨e, Or.inr he, rfl⟩
      · refine Or.inr ⟨j, ?_⟩
        have : (⟨germ (wg j), mem_w j⟩ : IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)) = e :=
          Subtype.ext hj
        exact congrArg _ this
    · rintro (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨e, he.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inl (Or.inr h)), rfl⟩
      · exact ⟨⟨germ (wg j), mem_w j⟩, Or.inr ⟨j, rfl⟩, rfl⟩
  have hspan : Submodule.span (IsLocalRing.ResidueField (c.U.presheaf.stalk x))
      (S1 ∪ Set.range wE) = ⊤ := by
    rw [← hset]; exact hspanT
  have hw : ∀ j, wE j = ∑ l, FE (j, l) := by
    intro j
    have h1 : (⟨germ (wg j), mem_w j⟩ : IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)) =
        ∑ l, (⟨germ (F j l), mem_F j l⟩ : IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      show (germT c.U x).hom (wg j) = ∑ l, (germT c.U x).hom (F j l)
      rw [← map_sum, hFsum j]
    show (IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)).toCotangent _ = _
    rw [h1, map_sum]
  obtain ⟨g, hg⟩ := exists_select_basis S1 wE FE hw hspan
  refine ⟨fun j => (g j).elim 0 (fun jl => F jl.1 jl.2), fun j => (g j).elim 0 Prod.snd,
    ?_, ?_, ?_⟩
  · intro j
    beta_reduce
    cases hgj : g j with
    | none => exact map_zero _
    | some jl => exact hFvan jl.1 jl.2
  · intro h j
    beta_reduce
    cases hgj : g j with
    | none =>
      have hρ0 : ρ h 0 = 0 := map_zero _
      exact hρ0.trans (mul_zero _).symm
    | some jl => exact hFeig jl.1 h jl.2
  · rw [eq_top_iff, ← hg]
    refine Submodule.span_le.2 ?_
    rintro v (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
    · refine Submodule.subset_span ⟨e, ?_, rfl⟩
      rcases he with he | he
      · exact Or.inl he
      · obtain ⟨q, hq⟩ := he
        exact Or.inr (Or.inl ⟨q, hq.symm⟩)
    · cases hgj : g j with
      | none => simp only [hgj, Option.elim_none]; exact zero_mem _
      | some jl =>
        simp only [hgj, Option.elim_some]
        refine Submodule.subset_span ⟨⟨germ (F jl.1 jl.2), mem_F _ _⟩, Or.inr (Or.inr ⟨j, ?_⟩), rfl⟩
        simp [hgj]

end MMP
