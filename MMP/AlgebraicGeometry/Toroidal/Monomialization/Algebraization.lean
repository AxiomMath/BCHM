module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DSaturated
public import MMP.AlgebraicGeometry.Toroidal.Exactification.ExactSharpChart
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.NonmonomialLocus
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.TameIdeal
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.BaseType
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.BaseTypeZeroLocus
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.AlgebraizationExactChart
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.TameEtaleDescent
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.AlgebraizationGenerators
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.HomogenizationAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux
import all MMP.AlgebraicGeometry.Toroidal.Monomialization.TameEtaleDescent
import all MMP.AlgebraicGeometry.Toroidal.FormalCompletion.DSaturatedDescent

/-!
# Algebraization after a base modification

Let `k` be an algebraically closed field of characteristic `0` and `(W, D_W, f)` a log smooth
`B`-scheme over an SNC base `(B, D_B)` over `k`. Let `𝒦 ⊆ 𝒪_W` be an ideal that is saturated under
all local logarithmic derivations of `W` over `B` (`IsLogDSaturated`), `β₀ : (B₀, D₀) ⟶ (B, D_B)`
a base modification and `(W₀, D_{W₀}, f₀)` with `g₀ : W₀ ⟶ W` the base change of `W` along `β₀`
(`IsNormalizedBaseChange`); put `𝒦₀ := 𝒦 𝒪_{W₀}`. Let `w ∈ W`, put `b := f(w)` and assume that no
point of the non-monomial locus `N(𝒦₀)` (`nonMonomialLocus`) lies over a generization `b' ≠ b` of
`b`. If `w` has an exact sharp chart `c` (`SharpChartOverBase.IsExact`) with étale map `φ : U ⟶ W`
and point `x̃ ∈ U` such that `κ(x̃) = κ(b)`, then `𝒦₀` is tame (`IsTameAt`) at every point
`w₀ ∈ W₀` over `w`.

## Main results

* `IsLogDSaturated.isTameAt_comap_of_isNormalizedBaseChange`: `𝒦₀` is tame at every point of `W₀`
  over `w`.

## Implementation notes

* The ideal `𝒦₀ = 𝒦 𝒪_{W₀}` is `𝒦.comap g₀`, the pullback used by `nonMonomialLocus` and
  `IsTameAt`.
* A point `w₀'` of `W₀` lies over `b'` when `f(g₀(w₀')) = b'`, so the condition that no point of
  `N(𝒦₀)` lies over a generization `b' ≠ b` of `b` reads: for every `w₀' ∈ N(𝒦₀)`,
  `f(g₀(w₀')) ⤳ f(w)` implies `f(g₀(w₀')) = f(w)`.
* The condition `κ(x̃) = κ(b)` reads: the map of residue fields `κ(f(φ(x̃))) ⟶ κ(x̃)` induced by
  `φ ≫ f` is an isomorphism, where `f(φ(x̃)) = f(w) = b`.
* `𝒦` is not assumed coherent: ideal sheaves are quasi-coherent and `W` is locally noetherian, so
  `𝒦` is coherent automatically.
* Abramovich–Temkin–Włodarczyk work over `ℂ`; the field `k` is any algebraically closed field of
  characteristic `0`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace AlgGenAux

private theorem exists_mul_mem_of_germ_mem_map {X : Scheme} {V : X.Opens} (hV : IsAffineOpen V)
    (x : X) (hx : x ∈ V) (J : Ideal Γ(X, V)) (a : Γ(X, V))
    (ha : X.presheaf.germ V x hx a ∈ J.map (X.presheaf.germ V x hx).hom) :
    ∃ s : Γ(X, V), x ∈ X.basicOpen s ∧ s * a ∈ J := by
  letI : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have h := (IsLocalization.mem_map_algebraMap_iff (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I := J) (z := X.presheaf.germ V x hx a)).1 ha
  obtain ⟨⟨⟨j, hj⟩, ⟨m, hm⟩⟩, hjm⟩ := h
  have e : algebraMap Γ(X, V) (X.presheaf.stalk x) (a * m - j) = 0 := by
    rw [map_sub, map_mul]
    exact sub_eq_zero.2 hjm
  obtain ⟨⟨c, hc'⟩, hc⟩ :=
    (IsLocalization.map_eq_zero_iff (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ _).1 e
  refine ⟨c * m, ?_, ?_⟩
  · rw [Scheme.mem_basicOpen X _ x hx]
    have h1 := IsLocalization.map_units (X.presheaf.stalk x)
      (⟨c, hc'⟩ : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
    have h2 := IsLocalization.map_units (X.presheaf.stalk x)
      (⟨m, hm⟩ : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
    show IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk x) (c * m))
    rw [map_mul]
    exact h1.mul h2
  · have : c * m * a = c * j := by
      have := hc
      simp only [mul_sub] at this
      rw [sub_eq_zero] at this
      calc c * m * a = c * (a * m) := by ring
        _ = c * j := this
    rw [this]; exact J.mul_mem_left _ hj

private theorem isUnit_appLE_basicOpen {X : Scheme} {V : X.Opens} (s : Γ(X, V))
    (e : (⊤ : (X.basicOpen s).toScheme.Opens) ≤ (X.basicOpen s).ι ⁻¹ᵁ V) :
    IsUnit ((Scheme.Hom.appLE (X.basicOpen s).ι V ⊤ e) s) := by
  rw [Scheme.Opens.ι_appLE]
  have key : ∀ W' : X.Opens, ∀ (h : W' = X.basicOpen s) (hle : W' ≤ V),
      IsUnit (X.presheaf.map (homOfLE hle).op s) := by
    intro W' h hle
    subst h
    exact RingedSpace.isUnit_res_basicOpen X.toRingedSpace s
  exact key _ (by simp) _

private theorem eq_ofIdealTop_of_ideal_eq {X : Scheme} [IsAffine X] {I : X.IdealSheafData}
    {J : Ideal Γ(X, ⊤)} (h : I.ideal ⟨⊤, isAffineOpen_top X⟩ = J) :
    I = Scheme.IdealSheafData.ofIdealTop J := by
  refine (Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply I).symm.trans ?_
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply, h,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply]

/-- Generators of the stalk of an ideal sheaf at `x` that are sections over a neighbourhood
generate the ideal sheaf on a smaller neighbourhood. -/
private theorem exists_open_comap_eq_span {X : Scheme.{u}} [IsLocallyNoetherian X]
    (K : X.IdealSheafData) (x : X) (U : X.Opens) (hxU : x ∈ U) {ι : Type*} [Finite ι]
    (g : ι → Γ(X, U))
    (hgen : IdealSheafData.stalk K x =
      Ideal.span (Set.range fun i => (X.presheaf.germ U x hxU) (g i))) :
    ∃ (O : X.Opens) (hxO : x ∈ O) (hOU : O ≤ U),
      K.comap O.ι = Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range fun i =>
          (Scheme.Hom.appLE O.ι U ⊤ (fun y _ => hOU y.2)) (g i))) := by
  classical
  have h1 : ∀ i, ∃ (V : X.affineOpens) (_ : x ∈ V.1) (hVU : V.1 ≤ U),
      X.presheaf.map (homOfLE hVU).op (g i) ∈ K.ideal V := by
    intro i
    have hmem : X.presheaf.germ U x hxU (g i) ∈ IdealSheafData.stalk K x := by
      rw [hgen]; exact Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨V, hxV, hVU, -, hg⟩ :=
      Helpers_lem_tzn1_mk_gluing.exists_affine_mem_ideal_of_germ_mem_stalk K x U hxU (g i) hmem
        ⊤ trivial
    exact ⟨V, hxV, hVU, hg⟩
  choose V hxV hVU hgV using h1
  let U' : X.Opens := ⟨(U : Set X) ∩ ⋂ i, ((V i).1 : Set X),
    U.isOpen.inter (isOpen_iInter_of_finite fun i => (V i).1.isOpen)⟩
  have hxU' : x ∈ U' := ⟨hxU, Set.mem_iInter.2 fun i => hxV i⟩
  obtain ⟨V0, hV0, hxV0, hsub⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := U') hxU'
  have hV0U : V0 ≤ U := fun y hy => (hsub hy).1
  have hV0Vi : ∀ i, V0 ≤ (V i).1 := fun i y hy => Set.mem_iInter.1 (hsub hy).2 i
  let gV : ι → Γ(X, V0) := fun i => X.presheaf.map (homOfLE hV0U).op (g i)
  have hgV' : ∀ i, gV i ∈ K.ideal ⟨V0, hV0⟩ := by
    intro i
    have := Ideal.mem_map_of_mem (X.presheaf.map (homOfLE (hV0Vi i)).op).hom (hgV i)
    have e : X.presheaf.map (homOfLE (hV0Vi i)).op (X.presheaf.map (homOfLE (hVU i)).op (g i)) =
        gV i := Helpers_lem_tzn1_mk_gluing.res_res _ _ _
    have h2 : (K.ideal (V i)).map (X.presheaf.map (homOfLE (hV0Vi i)).op).hom =
        K.ideal ⟨V0, hV0⟩ := K.map_ideal (U := ⟨V0, hV0⟩) (V := V i) (hV0Vi i)
    rw [h2] at this
    rw [← e]; exact this
  haveI : IsNoetherianRing Γ(X, V0) := IsLocallyNoetherian.component_noetherian ⟨V0, hV0⟩
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (K.ideal ⟨V0, hV0⟩) : (K.ideal ⟨V0, hV0⟩).FG)
  have hJmap : (Ideal.span (Set.range gV)).map (X.presheaf.germ V0 x hxV0).hom =
      Ideal.span (Set.range fun i => (X.presheaf.germ U x hxU) (g i)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hV0U) x hxV0 (g i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hV0U) x hxV0 (g i)⟩
  have h5 : ∀ j ∈ T, ∃ s : Γ(X, V0), x ∈ X.basicOpen s ∧ s * j ∈ Ideal.span (Set.range gV) := by
    intro j hj
    apply exists_mul_mem_of_germ_mem_map hV0 x hxV0 _ j
    have hjI : j ∈ K.ideal ⟨V0, hV0⟩ := by rw [← hT]; exact Ideal.subset_span hj
    have : X.presheaf.germ V0 x hxV0 j ∈ IdealSheafData.stalk K x := by
      rw [IdealSheafData.stalk_eq_map_germ K x ⟨V0, hV0⟩ hxV0]
      exact Ideal.mem_map_of_mem _ hjI
    rw [hgen, ← hJmap] at this
    exact this
  choose! s hxs hsJ using h5
  have hprod : ∀ T' : Finset Γ(X, V0), T' ⊆ T → x ∈ X.basicOpen (∏ j ∈ T', s j) := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty, Scheme.basicOpen_one]; exact hxV0
    | insert a T' ha ih =>
      intro hsub'
      rw [Finset.prod_insert ha, Scheme.basicOpen_mul]
      exact ⟨hxs a (hsub' (Finset.mem_insert_self _ _)),
        ih (fun z hz => hsub' (Finset.mem_insert_of_mem hz))⟩
  set s0 : Γ(X, V0) := ∏ j ∈ T, s j with hs0
  have hxO : x ∈ X.basicOpen s0 := hprod T le_rfl
  have hOV : X.basicOpen s0 ≤ V0 := X.basicOpen_le s0
  have hOaff : IsAffineOpen (X.basicOpen s0) := hV0.basicOpen s0
  refine ⟨X.basicOpen s0, hxO, hOV.trans hV0U, ?_⟩
  haveI : IsAffine (X.basicOpen s0).toScheme := hOaff
  have hle : (⊤ : (X.basicOpen s0).toScheme.Opens) ≤ (X.basicOpen s0).ι ⁻¹ᵁ V0 :=
    fun y _ => hOV y.2
  apply eq_ofIdealTop_of_ideal_eq
  rw [Stacks.IdealSheaf.ideal_comap_appLE K (X.basicOpen s0).ι ⟨V0, hV0⟩
    ⟨⊤, isAffineOpen_top _⟩ hle]
  have hφ : ∀ i, (Scheme.Hom.appLE (X.basicOpen s0).ι U ⊤
      (fun y _ => (hOV.trans hV0U) y.2)) (g i) =
      (Scheme.Hom.appLE (X.basicOpen s0).ι V0 ⊤ hle) (gV i) := by
    intro i
    have := Scheme.Hom.map_appLE (X.basicOpen s0).ι hle (homOfLE hV0U).op
    exact (congrArg (fun F => F.hom (g i)) this).symm
  have hrange : (Set.range fun i => (Scheme.Hom.appLE (X.basicOpen s0).ι U ⊤
      (fun y _ => (hOV.trans hV0U) y.2)) (g i)) =
      Set.range fun i => (Scheme.Hom.appLE (X.basicOpen s0).ι V0 ⊤ hle) (gV i) := by
    ext z; simp only [Set.mem_range, hφ]
  rw [hrange]
  apply le_antisymm
  · rw [← hT, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have h := Ideal.mem_map_of_mem (Scheme.Hom.appLE (X.basicOpen s0).ι V0 ⊤ hle).hom (hsJ j hj)
    rw [Ideal.map_span, ← Set.range_comp] at h
    have hu : IsUnit ((Scheme.Hom.appLE (X.basicOpen s0).ι V0 ⊤ hle) (s j)) :=
      isUnit_of_dvd_unit (map_dvd (Scheme.Hom.appLE (X.basicOpen s0).ι V0 ⊤ hle).hom
        (Finset.dvd_prod_of_mem s hj)) (isUnit_appLE_basicOpen s0 hle)
    rw [map_mul] at h
    exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_map_of_mem _ (hgV' i)

private theorem iUnion_ne_univ_of_irreducible {B : Type*} [TopologicalSpace B]
    [IrreducibleSpace B] {ι : Type*} [Finite ι] (Z : ι → Set B) (hc : ∀ i, IsClosed (Z i))
    (hne : ∀ i, Z i ≠ Set.univ) : (⋃ i, Z i) ≠ Set.univ := by
  classical
  intro huniv
  haveI := Fintype.ofFinite ι
  obtain ⟨z, hz, hsub⟩ := (isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ B)) (Finset.univ.image Z)
    (fun z hz => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hc i)
    (by
      rw [← huniv]; intro y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
      exact ⟨Z i, by simp, hi⟩)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  exact hne i (Set.eq_univ_of_univ_subset hsub)

/-- If the stalk of an ideal sheaf at a point of a toroidal chart is generated by elements of base
type, then on a neighbourhood the ideal sheaf is generated by finitely many global sections whose
zero loci lie over the boundary or over a proper closed subset of the base. -/
private theorem exists_comap_eq_span_of_isOfBaseType {k : Type u} [Field k] {B W : Scheme.{u}}
    [CharZero k] {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W}
    [IrreducibleSpace B] (c : ToroidalChartOverBase sB DB f DW w) (x : c.U)
    (Kc : c.U.IdealSheafData) (G : Finset (c.U.presheaf.stalk x))
    (hG : ∀ g ∈ G, c.IsOfBaseType x g)
    (hK : IdealSheafData.stalk Kc x = Ideal.span (G : Set (c.U.presheaf.stalk x))) :
    ∃ (O : c.U.Opens) (_ : x ∈ O) (Z : Set B) (n : ℕ) (g : Fin n → Γ(O.toScheme, ⊤)),
      IsClosed Z ∧ Z ≠ Set.univ ∧
      Kc.comap O.ι = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range g)) ∧
      ∀ i, ((O.toScheme.basicOpen (g i) : Set O.toScheme))ᶜ ⊆
        (O.ι ≫ c.φ).base ⁻¹' DW.support ∪ ((O.ι ≫ c.φ) ≫ f).base ⁻¹' Z := by
  classical
  haveI : IsLocallyNoetherian c.U := FormalDescentGeo.isLocallyNoetherian_U c
  let G' : Finset (c.U.presheaf.stalk x) := G.filter (· ≠ 0)
  have hK' : IdealSheafData.stalk Kc x = Ideal.span (G' : Set (c.U.presheaf.stalk x)) := by
    rw [hK]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro g hg
      by_cases h0 : g = 0
      · subst h0; exact zero_mem _
      · have hg' : g ∈ G := hg
        exact Ideal.subset_span (by simp [G', hg', h0])
    · exact Ideal.span_mono (fun g hg => (Finset.mem_filter.1 hg).1)
  have h2 : ∀ g : G', ∃ (U₁ : c.U.Opens) (hx : x ∈ U₁) (g₁ : Γ(c.U, U₁)),
      c.U.presheaf.germ U₁ x hx g₁ = g.1 ∧ ∃ Z : Set B, IsClosed Z ∧ Z ≠ Set.univ ∧
        (U₁ : Set c.U) \ c.U.basicOpen g₁ ⊆ c.φ.base ⁻¹' DW.support ∪ (c.φ ≫ f).base ⁻¹' Z := by
    intro g
    have hg := Finset.mem_filter.1 g.2
    exact (hG g.1 hg.1).exists_zeroLocus_subset hg.2
  choose U₁ hxU₁ g₁ hg₁ Z hZc hZne hZsub using h2
  let U : c.U.Opens := ⟨⋂ i, ((U₁ i : c.U.Opens) : Set c.U),
    isOpen_iInter_of_finite fun i => (U₁ i).isOpen⟩
  have hxU : x ∈ U := Set.mem_iInter.2 fun i => hxU₁ i
  have hUle : ∀ i, U ≤ U₁ i := fun i y hy => Set.mem_iInter.1 hy i
  let gU : G' → Γ(c.U, U) := fun i => c.U.presheaf.map (homOfLE (hUle i)).op (g₁ i)
  have hgU : ∀ i, c.U.presheaf.germ U x hxU (gU i) = i.1 := by
    intro i
    rw [TopCat.Presheaf.germ_res_apply]
    exact hg₁ i
  have hgen : IdealSheafData.stalk Kc x =
      Ideal.span (Set.range fun i => c.U.presheaf.germ U x hxU (gU i)) := by
    rw [hK']
    congr 1
    ext z
    simp only [Set.mem_range, hgU, Finset.mem_coe]
    constructor
    · intro hz; exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2
  obtain ⟨O, hxO, hOU, heq⟩ := exists_open_comap_eq_span Kc x U hxU gU hgen
  haveI : Fintype G' := inferInstance
  let e : G' ≃ Fin (Fintype.card G') := Fintype.equivFin G'
  refine ⟨O, hxO, ⋃ i, Z i, Fintype.card G',
    fun j => (Scheme.Hom.appLE O.ι U ⊤ (fun y _ => hOU y.2)) (gU (e.symm j)),
    isClosed_iUnion_of_finite hZc, iUnion_ne_univ_of_irreducible Z hZc hZne, ?_, ?_⟩
  · rw [heq]
    congr 2
    ext z
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, by simp⟩
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
  · intro j y hy
    beta_reduce at hy
    set i := e.symm j
    have hy' : O.ι.base y ∉ c.U.basicOpen (gU i) := by
      intro hmem
      have key := Scheme.basicOpen_appLE O.ι ⊤ U (fun y _ => hOU y.2) (gU i)
      have hmem' : y ∈ (⊤ ⊓ O.ι ⁻¹ᵁ c.U.basicOpen (gU i) : O.toScheme.Opens) := ⟨trivial, hmem⟩
      rw [← key] at hmem'
      exact hy hmem'
    have hyU : O.ι.base y ∈ U := hOU y.2
    have hyU1 : O.ι.base y ∈ (U₁ i : Set c.U) := hUle i hyU
    have hyb : O.ι.base y ∉ c.U.basicOpen (g₁ i) := by
      intro hmem
      apply hy'
      rw [Scheme.basicOpen_res]
      exact ⟨hyU, hmem⟩
    rcases hZsub i ⟨hyU1, hyb⟩ with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Set.mem_iUnion.2 ⟨i, h2⟩)

end AlgGenAux

open AlgGenAux

/-- **Algebraization after a base modification.** Let `(W, D_W, f)` be a log smooth `B`-scheme
over an algebraically closed field of characteristic `0`, `𝒦` an ideal saturated under all local
logarithmic derivations, `β₀ : (B₀, D₀) ⟶ (B, D_B)` a base modification and `(W₀, D_{W₀}, f₀)` with
`g₀ : W₀ ⟶ W` the base change along `β₀`. Let `w ∈ W` be such that no point of `N(𝒦 𝒪_{W₀})` lies
over a generization of `f(w)` other than `f(w)`, and let `c` be an exact sharp chart at `w` whose
point `x̃` has `κ(x̃) = κ(f(w))`. Then `𝒦 𝒪_{W₀}` is tame at every point `w₀` of `W₀` over `w`. -/
@[mmp "lem_tzn1_or_algebraization_general"]
public theorem IsLogDSaturated.isTameAt_comap_of_isNormalizedBaseChange {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B₀ W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB₀ : B₀ ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β₀ : B₀ ⟶ B} {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀}
    {DW₀ : W₀.IdealSheafData} {K : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsLogDSaturated f DW K)
    (hβ₀ : IsBaseModification sB sB₀ DB D₀ β₀)
    (hbc : IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀) {w : W}
    (hN : ∀ w₀' ∈ nonMonomialLocus sB₀ D₀ f₀ DW₀ (K.comap g₀),
      f.base (g₀.base w₀') ⤳ f.base w → f.base (g₀.base w₀') = f.base w)
    (c : SharpChartOverBase sB DB f DW w) (hc : c.IsExact)
    (hκ : IsIso ((c.φ ≫ f).residueFieldMap c.x))
    (w₀ : W₀) (hw₀ : g₀.base w₀ = w) :
    IsTameAt f₀ DW₀ (K.comap g₀) w₀ := by
  classical
  obtain ⟨B₀', π₀, b₀', W₀', p₀, f₀', DW₀', w₀', c₀, h, ι, μ, ρ, hπet, hπaff, hπconn, -, hπbc,
    hp₀w, -, hc₀, -, hh, hhx, hι, hcls, hζ⟩ :=
    SharpChartOverBase.IsExact.exists_chart_of_isNormalizedBaseChange hW hβ₀ hbc hc w₀ hw₀
  haveI := hπet
  haveI := hπaff
  haveI := hπconn
  have hζ' : ∀ p : ↥((AddCommGroup.torsion (Algebra.GrothendieckAddGroup c.Q ⧸
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range)).comap
        (QuotientAddGroup.mk' _)),
      ∃ (O : c₀.U.Opens) (ξ : k), c₀.x ∈ O ∧
        O.ι.appTop ↑(μ (Multiplicative.ofAdd (p : Algebra.GrothendieckAddGroup c.Q)) /
          Units.map (c₀.φ ≫ f₀').appTop.hom.toMonoidHom (ρ (Multiplicative.ofAdd p))) =
        (O.ι ≫ c₀.φ ≫ f₀' ≫ π₀ ≫ sB₀).appTop ((Scheme.ΓSpecIso (.of k)).inv ξ) := by
    intro p
    obtain ⟨n, -, -, hy⟩ := hζ p
    obtain ⟨O, ξ, hyO, -, he⟩ := hy c₀.x
    exact ⟨O, ξ, hyO, he⟩
  obtain ⟨G, hGb, hGeq⟩ :=
    IsLogDSaturated.exists_finset_isOfBaseType_stalk_eq_span hW hβ₀ hbc hc hκ hπbc hc₀ h ι μ ρ
      hh hhx hι hcls hζ' hK hN
  haveI : IrreducibleSpace B₀' :=
    EtaleDescentAux.irreducibleSpace_of_etale sB₀ hβ₀.isSNCBase_source.isSmoothScheme π₀
  obtain ⟨O, hxO, Z, n, g, hZc, hZne, heq, hzero⟩ :=
    exists_comap_eq_span_of_isOfBaseType c₀.toToroidalChartOverBase c₀.x
      (K.comap (c₀.φ ≫ p₀ ≫ g₀)) G hGb (by rw [hGeq])
  have hkey : IsTameAt f₀' DW₀' ((K.comap g₀).comap p₀) w₀' := by
    haveI := c₀.etale_φ
    refine ⟨O.toScheme, O.ι ≫ c₀.φ, inferInstance, ⟨⟨c₀.x, hxO⟩, ?_⟩, Z, hZc, hZne, n, g, ?_,
      hzero⟩
    · exact c₀.φ_x
    · simp only [Scheme.IdealSheafData.comap_comp] at heq ⊢
      exact heq
  have := hπbc.isTameAt_of_isTameAt_comap hβ₀.isSNCBase_source hkey
  rwa [hp₀w] at this

end MMP
