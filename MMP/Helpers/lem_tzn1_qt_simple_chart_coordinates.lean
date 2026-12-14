module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_simple_chart_coordinates`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_simple_chart_coordinates` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_simple_chart_coordinates

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open IsLocalRing

  AlgebraicGeometry



section Helpers


/-- The germ at `x` of a global function. -/
noncomputable abbrev germT (X : Scheme.{u}) (x : X) : Γ(X, ⊤) ⟶ X.presheaf.stalk x :=
  X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)

theorem mem_of_eq_zero' {R : Type*} [CommRing R] (I : Ideal R) {x : R} (h : x = 0) :
    x ∈ I := h ▸ I.zero_mem

/-- The classes of a set `T` of generators of the maximal ideal span the cotangent space. -/
theorem span_toCotangent_eq_top {A : Type*} [CommRing A] [IsLocalRing A] (T : Set A)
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

/-- Choosing, among finitely many homogeneous pieces of `m` elements, at most `m` of them which
span a vector space modulo a subspace. -/
theorem exists_select_basis {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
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
theorem ker_eq_span_of_closure {B F : Type*} [CommRing B] [CommRing F] (ε : B →+* F)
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
theorem germ_mem_maximalIdeal_of_appTop_eq_zero {k : Type u} [Field k] {Y : Scheme.{u}}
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
theorem maximalIdeal_stalk_eq_span {k : Type u} [Field k] {Y : Scheme.{u}} [IsAffine Y]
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

open MonoidalCategory CartesianMonoidalCategory in

/-- The stalk map of `ψ` sends the germ of the defect `g - s^*(p^* g)` of a function on the target
to the germ of the defect of its pullback. -/
theorem stalkMap_germT_defect {k : Type u} [Field k] {X M : Scheme.{u}} (ψ : X ⟶ M)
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

theorem map_map_eq' {C : Type*} [Category C] (F : Cᵒᵖ ⥤ CommRingCat.{u}) {a b c d : Cᵒᵖ}
    (f1 : a ⟶ b) (f2 : b ⟶ c) (g1 : a ⟶ d) (g2 : d ⟶ c) (h : f1 ≫ f2 = g1 ≫ g2) (s : F.obj a) :
    F.map f2 (F.map f1 s) = F.map g2 (F.map g1 s) := by
  have := congr_arg (fun t => F.map t s) h
  simpa using this

theorem topIso_inv_restrict' {B : Scheme.{u}} (V₀ V : B.Opens) (hle : V₀ ≤ V)
    (s : Γ(B, V)) :
    V₀.topIso.inv (B.presheaf.map (homOfLE hle).op s) =
      (B.homOfLE hle).appTop (V.topIso.inv s) := by
  simp only [Scheme.Opens.topIso_inv, eqToHom_op, homOfLE_leOfHom, Scheme.homOfLE_app,
    TopologicalSpace.Opens.map_top]
  exact map_map_eq' B.presheaf _ _ _ _ (Subsingleton.elim _ _) s

/-- Stalk maps in a commutative square whose lower right morphism is an open immersion. -/
theorem stalk_square {X Y Z T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ T) (f' : X ⟶ Z)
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
theorem isPullback_pullback_map {T V' S W : Scheme.{u}} (a : V' ⟶ T) (b : S ⟶ T)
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

variable {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ)

/-- The ring map `k[ℕ^r] ⟶ 𝒪(V)`, `x_i ↦ u_i`, of a base chart. -/
noncomputable abbrev phiV : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶
    Γ(V.toScheme, ⊤) :=
  CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down))

/-- The morphism `u : V ⟶ 𝔸^r` of a base chart. -/
noncomputable abbrev aV :
    V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (phiV sB V u)

theorem phiV_restrict (V₀ : B.Opens) (hle : V₀ ≤ V) :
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

/-- Restricting a base chart to a smaller open compatibly with `u`. -/
theorem aV_restrict (V₀ : B.Opens) (hle : V₀ ≤ V) :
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
noncomputable abbrev bQ :
    Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))

/-- The model `V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. -/
noncomputable abbrev Mdl : Scheme.{u} :=
  𝔸(ULift.{u} (Fin m); pullback (aV sB V u) (bQ (k := k) θ))

noncomputable abbrev prVm : Mdl sB V u θ m ⟶ V.toScheme :=
  (𝔸(ULift.{u} (Fin m); pullback (aV sB V u) (bQ (k := k) θ)) ↘
    pullback (aV sB V u) (bQ (k := k) θ)) ≫ pullback.fst (aV sB V u) (bQ (k := k) θ)

noncomputable abbrev prQm : Mdl sB V u θ m ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
  (𝔸(ULift.{u} (Fin m); pullback (aV sB V u) (bQ (k := k) θ)) ↘
    pullback (aV sB V u) (bQ (k := k) θ)) ≫ pullback.snd (aV sB V u) (bQ (k := k) θ)

noncomputable abbrev sMm : Mdl sB V u θ m ⟶ Spec (.of k) := prVm sB V u θ m ≫ V.ι ≫ sB

noncomputable abbrev monoM (q : Q) : Γ(Mdl sB V u θ m, ⊤) :=
  (prQm sB V u θ m).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
    (AddMonoidAlgebra.of' k Q q))

noncomputable abbrev coordM (j : ULift.{u} (Fin m)) : Γ(Mdl sB V u θ m, ⊤) :=
  AffineSpace.coord (pullback (aV sB V u) (bQ (k := k) θ)) j

/-- The generators of the maximal ideal of the model at a `k`-point. -/
noncomputable def genSet (p : Spec (.of k) ⟶ Mdl sB V u θ m) (pt : Spec (.of k)) :
    Set ((Mdl sB V u θ m).presheaf.stalk (p pt)) :=
  (prVm sB V u θ m).stalkMap (p pt) ''
      (maximalIdeal (V.toScheme.presheaf.stalk (prVm sB V u θ m (p pt)))) ∪
    Set.range (fun q : Q => germT (Mdl sB V u θ m) (p pt)
      (monoM sB V u θ m q - (sMm sB V u θ m).appTop (p.appTop (monoM sB V u θ m q)))) ∪
    Set.range (fun j : ULift.{u} (Fin m) => germT (Mdl sB V u θ m) (p pt)
      (coordM sB V u θ m j - (sMm sB V u θ m).appTop (p.appTop (coordM sB V u θ m j))))



end Model

end Helpers

end Helpers_lem_tzn1_qt_simple_chart_coordinates
