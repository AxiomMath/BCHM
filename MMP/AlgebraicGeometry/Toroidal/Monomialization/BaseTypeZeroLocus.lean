module
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.BaseType
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.Normal
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct

/-!
# Zero loci of elements of base type

Let `c` be a toroidal chart (`ToroidalChartOverBase`) of a scheme `W` with ideal sheaf `DW` and
a morphism `f : W ⟶ B` to a base `B`, with étale chart map `c.φ : c.U ⟶ W`. The zero locus of a
nonzero germ of base type (`ToroidalChartOverBase.IsOfBaseType`) on the open subscheme `c.U`
lies in the union of two sets: the preimage under `c.φ` of the support of `DW`, and the preimage
under `c.φ ≫ f` of a proper closed subset of `B`.

## Main results

* `ToroidalChartOverBase.IsOfBaseType.exists_zeroLocus_subset`: a nonzero germ of base type at
  a point is the germ of a section over an open neighbourhood of that point, and there is a
  proper closed subset `Z` of `B` such that the zero locus of the section is contained in the
  union of `c.φ ⁻¹' DW.support` and `(c.φ ≫ f) ⁻¹' Z`.

## Implementation notes

The zero locus of a section over an open set is the complement in that open set of the basic open
of the section.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

private lemma exists_range_mul_of_isIntegral {A L : Type*} [CommRing A] [Field L] (σ : A →+* L)
    {ι : Type*} (s : Finset ι) (z : ι → L) (hz : ∀ i ∈ s, IsIntegral σ.range (z i))
    (x : L) (hx0 : x ≠ 0) (hx : x ∈ Subring.closure (Set.range σ ∪ z '' ↑s)) :
    ∃ α : A, σ α ≠ 0 ∧ ∃ t ∈ Subring.closure (Set.range σ ∪ z '' ↑s), σ α = x * t := by
  classical
  set R : Subring L := σ.range with hR
  have hrange : Set.range (algebraMap R L) = Set.range σ := by
    ext y
    constructor
    · rintro ⟨⟨_, ⟨a, rfl⟩⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨σ a, a, rfl⟩, rfl⟩
  set S : Subalgebra R L := Algebra.adjoin R (z '' ↑s) with hS
  have hSclos : (S : Set L) = Subring.closure (Set.range σ ∪ z '' ↑s) := by
    have := Algebra.adjoin_eq_ring_closure (R := R) (A := L) (z '' ↑s)
    rw [hrange] at this
    rw [← this]; rfl
  have hxS : x ∈ S := by rw [← SetLike.mem_coe, hSclos]; exact hx
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin (by
    rintro _ ⟨i, hi, rfl⟩; exact hz i hi)
  let x' : S := ⟨x, hxS⟩
  have hx'0 : x' ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := R) (I := Ideal.span {x'}) hx'0
    (Ideal.subset_span rfl) (Algebra.IsIntegral.isIntegral x')
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton'.mp hr
  obtain ⟨α, hα⟩ := r.2
  refine ⟨α, ?_, t'.1, ?_, ?_⟩
  · rw [hα]; exact fun h => hr0 (Subtype.ext h)
  · have : t'.1 ∈ (S : Set L) := t'.2
    rwa [hSclos] at this
  · have := congrArg Subtype.val ht'
    simp only [Subalgebra.coe_mul] at this
    rw [hα, mul_comm]
    exact this.symm

private lemma exists_nonunit_germ_of_integral {X : Scheme.{u}} [IsIntegral X]
    {A : Type*} [CommRing A] (σ : A →+* Γ(X, ⊤))
    {ι : Type*} (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (e : ι → Γ(X, ⊤)) (a b c : ι → A) (n : ι → ℕ) (hn : ∀ i ∈ s, 0 < n i)
    (hrel : ∀ i ∈ s, e i ^ n i * σ (b i) = e i₀ ^ n i * σ (c i))
    (hy₀ : ∃ y₀ : X, ∀ i ∈ s, IsUnit (X.presheaf.germ ⊤ y₀ trivial (e i)) ∧
      IsUnit (X.presheaf.germ ⊤ y₀ trivial (σ (b i))))
    (hG : ∑ i ∈ s, σ (a i) * e i ≠ 0) :
    ∃ α : A, σ α ≠ 0 ∧ ∀ y : X,
      (∀ i ∈ s, IsUnit (X.presheaf.germ ⊤ y trivial (e i)) ∧
        IsUnit (X.presheaf.germ ⊤ y trivial (σ (b i)))) →
      ¬ IsUnit (X.presheaf.germ ⊤ y trivial (∑ i ∈ s, σ (a i) * e i)) →
      ¬ IsUnit (X.presheaf.germ ⊤ y trivial (σ α)) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hy₀
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨y₀, trivial⟩⟩
  set ε : Γ(X, ⊤) →+* X.functionField := (X.germToFunctionField ⊤).hom with hε
  have hεinj : Function.Injective ε := Scheme.germToFunctionField_injective X ⊤
  have hεgerm : ∀ (y : X) (f : Γ(X, ⊤)), ε f =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ ⊤ y trivial f) := by
    intro y f
    exact (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := ⊤) trivial f).symm
  have hιinj : ∀ y : X, Function.Injective (algebraMap (X.presheaf.stalk y) X.functionField) :=
    fun y => IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  set σL : A →+* X.functionField := ε.comp σ with hσL
  have hne : ∀ f : Γ(X, ⊤), IsUnit (X.presheaf.germ ⊤ y₀ trivial f) → ε f ≠ 0 := by
    intro f hf h0
    rw [hεgerm y₀ f] at h0
    have := hιinj y₀ (h0.trans (map_zero _).symm)
    exact hf.ne_zero this
  have he0 : ε (e i₀) ≠ 0 := hne _ (hy₀ i₀ hi₀).1
  have hbne : ∀ i ∈ s, σL (b i) ≠ 0 := fun i hi => hne _ (hy₀ i hi).2
  set B : A := ∏ j ∈ s, b j with hBdef
  have hB : σL B ≠ 0 := by
    rw [hBdef, map_prod]; exact Finset.prod_ne_zero_iff.mpr hbne
  let z : ι → X.functionField := fun i => σL (b i) * (ε (e i) / ε (e i₀))
  let ab : ι → A := fun i => a i * ∏ j ∈ s.erase i, b j
  let H : X.functionField := ∑ i ∈ s, σL (ab i) * z i
  have hsum : ∑ i ∈ s, σL (a i) * ε (e i) = ε (∑ i ∈ s, σ (a i) * e i) := by
    simp [map_sum, hσL]
  have hH : H = σL B * (∑ i ∈ s, σL (a i) * ε (e i)) / ε (e i₀) := by
    simp only [H, ab, z, map_mul]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : σL B = σL (b i) * σL (∏ j ∈ s.erase i, b j) := by
      rw [← map_mul, hBdef, Finset.mul_prod_erase s b hi]
    rw [this]; ring
  have hz : ∀ i ∈ s, IsIntegral σL.range (z i) := by
    intro i hi
    refine IsIntegral.of_pow (hn i hi) ?_
    obtain ⟨m, hm⟩ : ∃ m, n i = m + 1 := ⟨n i - 1, by have := hn i hi; omega⟩
    have hr := congrArg ε (hrel i hi)
    simp only [map_mul, map_pow] at hr
    have key : z i ^ n i = σL (b i ^ m * c i) := by
      simp only [z, map_mul, map_pow, mul_pow, div_pow]
      have h1 : σL (b i) ≠ 0 := hbne i hi
      have h2 : ε (e i₀) ^ n i ≠ 0 := pow_ne_zero _ he0
      have hr' : ε (e i) ^ n i * σL (b i) = ε (e i₀) ^ n i * σL (c i) := hr
      rw [hm] at hr' h2 ⊢
      field_simp
      linear_combination (σL (b i))^ (m) * hr'
    rw [key]
    exact isIntegral_algebraMap (x := (⟨σL (b i ^ m * c i), _, rfl⟩ : σL.range))
  have hHmem : H ∈ Subring.closure (Set.range σL ∪ z '' ↑s) :=
    Subring.sum_mem _ fun i hi => Subring.mul_mem _
      (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨i, hi, rfl⟩))
  have hG' : ε (∑ i ∈ s, σ (a i) * e i) ≠ 0 := (map_ne_zero_iff ε hεinj).mpr hG
  have hH0 : H ≠ 0 := by
    rw [hH, hsum]
    exact div_ne_zero (mul_ne_zero hB hG') he0
  obtain ⟨α, hα0, t, ht, hαt⟩ := exists_range_mul_of_isIntegral σL s z hz H hH0 hHmem
  refine ⟨α, fun h => hα0 (by simp [hσL, h]), ?_⟩
  intro y hy hGy hunit
  set ιy := algebraMap (X.presheaf.stalk y) X.functionField with hιy
  obtain ⟨u, hu⟩ := (hy i₀ hi₀).1
  have hε0 : ε (e i₀) = ιy ↑u := by rw [hεgerm y, ← hu]
  have hu' : ιy ↑u * ιy ↑u⁻¹ = 1 := by rw [← map_mul]; simp
  have hinv : ιy ↑u⁻¹ = (ε (e i₀))⁻¹ := by
    rw [hε0]; exact eq_inv_of_mul_eq_one_right hu'
  have hrng : Subring.closure (Set.range σL ∪ z '' ↑s) ≤ ιy.range := by
    rw [Subring.closure_le]
    rintro _ (⟨a', rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨X.presheaf.germ ⊤ y trivial (σ a'), (hεgerm y (σ a')).symm⟩
    · refine ⟨X.presheaf.germ ⊤ y trivial (σ (b i)) *
        (X.presheaf.germ ⊤ y trivial (e i) * ↑u⁻¹), ?_⟩
      show ιy _ = σL (b i) * (ε (e i) / ε (e i₀))
      rw [map_mul, map_mul, hinv, ← hεgerm y (σ (b i)), ← hεgerm y (e i), div_eq_mul_inv]
      rfl
  obtain ⟨tY, htY⟩ := hrng ht
  have hsplit : ιy (X.presheaf.germ ⊤ y trivial (σ α)) =
      ιy (X.presheaf.germ ⊤ y trivial (σ B) *
        X.presheaf.germ ⊤ y trivial (∑ i ∈ s, σ (a i) * e i) * ↑u⁻¹ * tY) := by
    rw [← hεgerm]
    have : ε (σ α) = σL α := rfl
    rw [this, hαt, hH, hsum, ← htY]
    simp only [map_mul]
    rw [hinv, ← hεgerm y (σ B), ← hεgerm y (∑ i ∈ s, σ (a i) * e i)]
    have : σL B = ε (σ B) := rfl
    rw [this]; ring
  have := hιinj y hsplit
  rw [this] at hunit
  apply hGy
  have h2 : X.presheaf.germ ⊤ y trivial (σ B) *
        X.presheaf.germ ⊤ y trivial (∑ i ∈ s, σ (a i) * e i) * ↑u⁻¹ * tY =
      X.presheaf.germ ⊤ y trivial (∑ i ∈ s, σ (a i) * e i) *
        (X.presheaf.germ ⊤ y trivial (σ B) * ↑u⁻¹ * tY) := by ring
  rw [h2] at hunit
  exact isUnit_of_mul_isUnit_left hunit

private lemma exists_sub_of_grothendieck {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    refine ⟨y.1, (y.2 : M), ?_⟩
    have h : (Algebra.GrothendieckAddGroup.of y.1 -
        Algebra.GrothendieckAddGroup.of (y.2 : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk y.1 (0 : (⊤ : AddSubmonoid M)) -
          AddLocalization.mk (y.2 : M) (0 : (⊤ : AddSubmonoid M)) := rfl
    rw [h, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

private lemma exists_add_eq_of_of_eq {M : Type*} [AddCommMonoid M] {x y : M}
    (h : Algebra.GrothendieckAddGroup.of x = Algebra.GrothendieckAddGroup.of y) :
    ∃ t : M, x + t = y + t := by
  have : AddLocalization.mk x (0 : (⊤ : AddSubmonoid M)) = AddLocalization.mk y 0 := h
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at this
  obtain ⟨c, hc⟩ := this
  refine ⟨c, ?_⟩
  simpa [add_comm, add_left_comm] using hc

private lemma exists_relation_of_nsmul_mem_range {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) {q q' : Q} {n : ℕ}
    (h : n • (Algebra.GrothendieckAddGroup.of q - Algebra.GrothendieckAddGroup.of q') ∈
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)).range) :
    ∃ (a b : P) (t : Q), n • q + θ b + t = n • q' + θ a + t := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, b, rfl⟩ := exists_sub_of_grothendieck v
  have hl : ∀ p : P, Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)
      (Algebra.GrothendieckAddGroup.of p) = Algebra.GrothendieckAddGroup.of (θ p) := by
    intro p
    have h1 := (Algebra.GrothendieckAddGroup.lift (M := P)
      (G := Algebra.GrothendieckAddGroup Q)).symm_apply_apply
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)
    rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h1
    exact DFunLike.congr_fun h1 p
  rw [map_sub, hl, hl] at hv
  obtain ⟨t, ht⟩ := exists_add_eq_of_of_eq (M := Q) (x := n • q + θ b) (y := n • q' + θ a) (by
    simp only [map_add, map_nsmul]
    rw [← sub_eq_zero] at hv ⊢
    rw [smul_sub] at hv
    have : (n • Algebra.GrothendieckAddGroup.of q + Algebra.GrothendieckAddGroup.of (θ b)) -
      (n • Algebra.GrothendieckAddGroup.of q' + Algebra.GrothendieckAddGroup.of (θ a)) =
      -(Algebra.GrothendieckAddGroup.of (θ a) - Algebra.GrothendieckAddGroup.of (θ b) -
      (n • Algebra.GrothendieckAddGroup.of q - n • Algebra.GrothendieckAddGroup.of q')) := by abel
    rw [this, hv, neg_zero])
  exact ⟨a, b, t, ht⟩

private lemma exists_isIntegral_open {Y : Scheme.{u}} [IsNormal Y] [IsLocallyNoetherian Y]
    (z : Y) (O : Y.Opens) (hz : z ∈ O) :
    ∃ U₁ : Y.Opens, z ∈ U₁ ∧ U₁ ≤ O ∧ IsIntegral U₁.toScheme := by
  obtain ⟨V, hV, hzV, hVO⟩ := exists_isAffineOpen_mem_and_subset hz
  have : IsAffine V.toScheme := hV
  have : IsNormal V.toScheme := isNormal_of_etale V.ι
  have : IsNoetherian V.toScheme := ⟨⟩
  obtain ⟨ι, _, W, _, hint, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_finite_coproduct_integral_normal V.toScheme).mp inferInstance
  obtain ⟨⟨i, w⟩, hw⟩ := (sigmaMk W).surjective (e.hom ⟨z, hzV⟩)
  rw [sigmaMk_mk] at hw
  let j : W i ⟶ Y := Limits.Sigma.ι W i ≫ e.inv ≫ V.ι
  have := hint i
  have hjz : j w = z := by
    change V.ι (e.inv (Limits.Sigma.ι W i w)) = z
    rw [hw]
    change (e.hom ≫ e.inv ≫ V.ι) ⟨z, hzV⟩ = z
    rw [e.hom_inv_id_assoc]
    rfl
  haveI : IsOpenImmersion j := inferInstance
  have hjO : j.opensRange ≤ O := by
    rintro _ ⟨a, rfl⟩
    exact hVO (e.inv (Limits.Sigma.ι W i a)).2
  refine ⟨j.opensRange, ⟨w, hjz⟩, hjO, ?_⟩
  haveI : IsReduced Y := isReduced_of_isNormal Y
  haveI : IrreducibleSpace j.opensRange :=
    haveI : IsIrreducible (Set.range j) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (W i)).image j j.continuous.continuousOn
    Subtype.irreducibleSpace this
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma isUnit_germ_of_mem_range_torus {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    (p : Spec (.of (AddMonoidAlgebra k Q)))
    (hp : p ∈ Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base) (q : Q) :
    IsUnit ((Spec (.of (AddMonoidAlgebra k Q))).presheaf.germ ⊤ p trivial
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) := by
  rw [← Scheme.mem_basicOpen (Spec (.of (AddMonoidAlgebra k Q))) (U := ⊤) _ p trivial,
    basicOpen_eq_of_affine]
  obtain ⟨p', rfl⟩ := hp
  change (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))) p') ∈
      PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k Q q)
  rw [PrimeSpectrum.mem_basicOpen]
  intro h
  have hu : IsUnit (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q)) (AddMonoidAlgebra.of' k Q q)) := by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.of'_apply,
      AddMonoidAlgebra.mapDomain_single]
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single
      (-(Algebra.GrothendieckAddGroup.of q : Algebra.GrothendieckAddGroup Q)) 1) ?_
    rw [AddMonoidAlgebra.single_mul_single]
    simp
    rfl
  exact p'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

private lemma isUnit_germ_appTop_of_mem_range_torus {k : Type u} [Field k] {Q : Type u}
    [AddCommMonoid Q] {X : Scheme.{u}} (ρ : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) (y : X)
    (hy : ρ y ∈ Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base) (q : Q) :
    IsUnit (X.presheaf.germ ⊤ y trivial
      (ρ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q)))) := by
  have h := Scheme.Hom.germ_stalkMap_apply ρ ⊤ y trivial
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))
  have hu := (isUnit_germ_of_mem_range_torus (ρ y) hy q).map (ρ.stalkMap y).hom
  exact h ▸ hu

/-- The morphism `u : V ⟶ 𝔸^r` of the base chart of a toroidal chart. -/
private noncomputable abbrev chartU {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤))

/-- The projection `U ⟶ M ⟶ 𝔸_Q` of a toroidal chart. -/
private noncomputable abbrev chartρ {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    c.U ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
  c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
    pullback.snd (chartU c) (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))

/-- The projection `U ⟶ M ⟶ V` of a toroidal chart. -/
private noncomputable abbrev chartH {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    c.U ⟶ c.V.toScheme :=
  c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
    pullback.fst (chartU c) (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))

/-- The monomial `χ^q` pulled back to a global section of `U`. -/
private noncomputable def chartE {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (q : c.Q) :
    Γ(c.U, ⊤) :=
  (chartρ c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
    (AddMonoidAlgebra.of' k c.Q q))

private lemma isOfBaseType_iff {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (x : c.U)
    (g : c.U.presheaf.stalk x) :
    c.IsOfBaseType x g ↔ ∃ (S : Finset c.Q) (a : c.Q → B.presheaf.stalk ((c.φ ≫ f).base x)),
    (∀ q ∈ S, ∀ q' ∈ S, ∃ n : ℕ, 0 < n ∧
      n • (Algebra.GrothendieckAddGroup.of q - Algebra.GrothendieckAddGroup.of q') ∈
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) ∧
    g = ∑ q ∈ S, (c.φ ≫ f).stalkMap x (a q) * c.U.presheaf.germ ⊤ x trivial (chartE c q) :=
  Iff.rfl

private lemma appTop_spec_map_inv {R S : CommRingCat} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) :=
  (congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso_inv_naturality f)).symm

private lemma chartE_add {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (q q' : c.Q) :
    chartE c (q + q') = chartE c q * chartE c q' := by
  unfold chartE
  have : AddMonoidAlgebra.of' k c.Q (q + q') =
      AddMonoidAlgebra.of' k c.Q q * AddMonoidAlgebra.of' k c.Q q' := by
    simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one]
  rw [this]
  simp only [map_mul]

private lemma chartE_θ {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (p : ULift.{u} (Fin c.r) →₀ ℕ) :
    chartE c (c.θ p) = (chartH c).appTop ((chartU c).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).inv
        (AddMonoidAlgebra.of' k _ p))) := by
  have h1 : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
      (AddMonoidAlgebra.of' k c.Q (c.θ p)) =
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).inv
          (AddMonoidAlgebra.of' k _ p)) := by
    rw [appTop_spec_map_inv]
    congr 1
    change _ = AddMonoidAlgebra.mapDomainRingHom k c.θ (AddMonoidAlgebra.of' k _ p)
    rw [AddMonoidAlgebra.mapDomainRingHom_apply]
    simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single]
  have h2 : chartρ c ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)) =
      chartH c ≫ chartU c := by
    simp only [chartρ, chartH, Category.assoc, pullback.condition]
  unfold chartE
  rw [h1]
  have h3 := congrArg (fun φ => (Scheme.Hom.appTop φ).hom
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).inv
      (AddMonoidAlgebra.of' k _ p))) h2
  exact h3

private lemma isUnit_germ_chartE {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (y : c.U)
    (hy : y ∉ c.φ.base ⁻¹' DW.support) (q : c.Q) :
    IsUnit (c.U.presheaf.germ ⊤ y trivial (chartE c q)) := by
  refine isUnit_germ_appTop_of_mem_range_torus (chartρ c) y ?_ q
  by_contra hmem
  apply hy
  have h := congrArg Scheme.IdealSheafData.support c.comap_eq
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_comap] at h
  have h3 := SetLike.ext_iff.mp h y
  have h4 : ((monoidToricBoundary k c.Q).support : Set (Spec (.of (AddMonoidAlgebra k c.Q)))) =
      closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := c.Q))))).base)ᶜ :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  refine h3.mpr ?_
  show chartρ c y ∈ ((monoidToricBoundary k c.Q).support : Set (Spec (.of (AddMonoidAlgebra k c.Q))))
  rw [h4]
  exact subset_closure hmem

private lemma germ_appLE {X Y : Scheme.{u}} (G : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ G ⁻¹ᵁ U) (y : X) (hy : y ∈ V) (hGy : G y ∈ U) (s : Γ(Y, U)) :
    X.presheaf.germ V y hy (G.appLE U V e s) =
      G.stalkMap y (Y.presheaf.germ U (G y) hGy s) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [TopCat.Presheaf.germ_res_apply]

private lemma isUnit_germ_appTop_map {X Y : Scheme.{u}} (G : X ⟶ Y) (y : X) (E : Γ(Y, ⊤)) :
    IsUnit (X.presheaf.germ ⊤ y trivial (G.appTop E)) ↔
      IsUnit (Y.presheaf.germ ⊤ (G y) trivial E) := by
  have h := Scheme.Hom.germ_stalkMap_apply G ⊤ y trivial E
  refine ⟨fun hu => isUnit_of_map_unit (G.stalkMap y).hom _ ?_,
    fun hu => h ▸ hu.map (G.stalkMap y).hom⟩
  rwa [h]

private lemma not_isUnit_germ_zero (X : Scheme.{u}) (y : X) :
    ¬ IsUnit (X.presheaf.germ ⊤ y trivial (0 : Γ(X, ⊤))) := by
  rw [map_zero]
  exact not_isUnit_zero

private lemma isUnit_of_isUnit_stalkMap {X Y : Scheme.{u}} (G : X ⟶ Y) (x : X)
    (a : Y.presheaf.stalk (G x)) (h : IsUnit ((G.stalkMap x).hom a)) : IsUnit a :=
  isUnit_of_map_unit (G.stalkMap x).hom a h

/-- The ring homomorphism pulling back sections of `B` over `V'` to the open subscheme `U₁`. -/
private noncomputable def sectionPullback {Y B : Scheme.{u}} (F : Y ⟶ B) (U₁ : Y.Opens)
    (V' : B.Opens) (hU : U₁ ≤ F ⁻¹ᵁ V') : Γ(B, V') →+* Γ(U₁.toScheme, ⊤) :=
  ((U₁.ι ≫ F).appLE V' ⊤ (fun x _ => hU x.2)).hom

/-- The sum `∑ (F^* s_i) χ_i` as a section of `Y` over `U₁`. -/
private noncomputable def sumSection {Y B : Scheme.{u}} (F : Y ⟶ B) (U₁ : Y.Opens)
    (V' : B.Opens) (hU : U₁ ≤ F ⁻¹ᵁ V') {ι : Type*} (S : Finset ι) (s : ι → Γ(B, V'))
    (E : ι → Γ(Y, ⊤)) : Γ(Y, U₁) :=
  ∑ i ∈ S, F.appLE V' U₁ hU (s i) * Y.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op (E i)

private lemma exists_section_of_isOpenImmersion {V₀ B X : Scheme.{u}} (j : V₀ ⟶ B)
    [IsOpenImmersion j] (V' : B.Opens) (hV' : V' ≤ j.opensRange) (K : X ⟶ V₀) (F' : X ⟶ B)
    (hF' : K ≫ j = F') (e : (⊤ : X.Opens) ≤ F' ⁻¹ᵁ V') (t : Γ(V₀, ⊤)) :
    ∃ s : Γ(B, V'), F'.appLE V' ⊤ e s = K.appTop t := by
  subst hF'
  haveI := Scheme.Hom.isIso_app j V' hV'
  refine ⟨(inv (j.app V')).hom (V₀.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ V' ≤ ⊤)).op t), ?_⟩
  rw [Scheme.Hom.comp_appLE]
  have h1 := Scheme.Hom.map_appLE K (U := j ⁻¹ᵁ V') (U' := ⊤) (V := ⊤) e
    (homOfLE (le_top : j ⁻¹ᵁ V' ≤ ⊤)).op
  have h2 := congrArg (fun φ => φ.hom t) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2 ⊢
  have h3 : (j.app V').hom ((inv (j.app V')).hom
      (V₀.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ V' ≤ ⊤)).op t)) =
      V₀.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ V' ≤ ⊤)).op t :=
    IsIso.inv_hom_id_apply _ _
  rw [h3, h2]
  exact congrArg (fun φ => φ.hom t) (Stacks.Descent.appLE_top_top K _)

private lemma chartE_zero {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    chartE c 0 = 1 := by
  unfold chartE
  have : AddMonoidAlgebra.of' k c.Q 0 = 1 := by
    rw [AddMonoidAlgebra.of'_apply]; rfl
  rw [this]
  simp only [map_one]

private lemma chartE_nsmul {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (n : ℕ) (q : c.Q) :
    chartE c (n • q) = chartE c q ^ n := by
  induction n with
  | zero => rw [zero_smul, chartE_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, chartE_add, ih, pow_succ]

private lemma lft_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] : LocallyOfFiniteType f :=
  inferInstance

private lemma chart_isNormal_isLocallyNoetherian {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    IsNormal c.U ∧ IsLocallyNoetherian c.U := by
  haveI : Smooth (chartU c) := c.isBaseChart.smooth
  haveI := c.etale_ψ
  haveI : IsNormal 𝔸(ULift.{u} (Fin c.m); pullback (chartU c)
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))) :=
    isNormal_affineSpace_pullback_of_smooth (chartU c) c.θ (ULift.{u} (Fin c.m))
  refine ⟨isNormal_of_etale c.ψ, ?_⟩
  haveI : IsNoetherianRing (AddMonoidAlgebra k c.Q) :=
    (isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k c.Q).2.1
  haveI : Smooth (pullback.snd (chartU c)
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback (chartU c) _) ‹_›
  haveI h1 : LocallyOfFiniteType c.ψ := inferInstance
  haveI h2 : LocallyOfFiniteType (𝔸(ULift.{u} (Fin c.m); pullback (chartU c)
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))) ↘
      pullback (chartU c)
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))) :=
    inferInstance
  haveI h3 : LocallyOfFiniteType (pullback.snd (chartU c)
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))) :=
    lft_of_smooth _
  haveI : LocallyOfFiniteType (chartρ c) :=
    MorphismProperty.comp_mem _ _ _ h1 (MorphismProperty.comp_mem _ _ _ h2 h3)
  exact LocallyOfFiniteType.isLocallyNoetherian (chartρ c)

private lemma exists_closed_subset_of_isIntegral_open
    {Y B : Scheme.{u}} (F : Y ⟶ B) (U₁ : Y.Opens) [IsIntegral U₁.toScheme]
    (V' : B.Opens) (hU : U₁ ≤ F ⁻¹ᵁ V') (Δ : Set Y)
    {ι : Type*} (S : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ S) (E : ι → Γ(Y, ⊤)) (s : ι → Γ(B, V'))
    (n : ι → ℕ) (hn : ∀ i ∈ S, 0 < n i) (bb cc : ι → Γ(B, V'))
    (hrel' : ∀ i ∈ S, ∃ t : Γ(Y, ⊤),
      (∀ y : Y, y ∈ U₁ → y ∉ Δ → IsUnit (Y.presheaf.germ ⊤ y trivial t)) ∧
      U₁.ι.appTop t * ((U₁.ι.appTop (E i)) ^ n i * sectionPullback F U₁ V' hU (bb i)) =
      U₁.ι.appTop t * ((U₁.ι.appTop (E i₀)) ^ n i * sectionPullback F U₁ V' hU (cc i)))
    (hbunit : ∀ i ∈ S, ∃ t : Γ(Y, ⊤), U₁.ι.appTop t = sectionPullback F U₁ V' hU (bb i) ∧
      ∀ y : Y, y ∈ U₁ → y ∉ Δ → IsUnit (Y.presheaf.germ ⊤ y trivial t))
    (hE : ∀ y : Y, y ∈ U₁ → y ∉ Δ → ∀ i ∈ S, IsUnit (Y.presheaf.germ ⊤ y trivial (E i)))
    (x : Y) (hx : x ∈ U₁)
    (hg0 : Y.presheaf.germ U₁ x hx (sumSection F U₁ V' hU S s E) ≠ 0) :
    ∃ Z : Set B, IsClosed Z ∧ Z ≠ Set.univ ∧
      (U₁ : Set Y) \ Y.basicOpen (sumSection F U₁ V' hU S s E) ⊆ Δ ∪ F.base ⁻¹' Z := by
  classical
  by_cases hΔ : ∃ y₀ : Y, y₀ ∈ U₁ ∧ y₀ ∉ Δ
  swap
  · refine ⟨∅, isClosed_empty, ?_, ?_⟩
    · intro h
      have : F.base x ∈ (Set.univ : Set B) := trivial
      rw [← h] at this
      exact this
    · intro y hy
      left
      by_contra h
      exact hΔ ⟨y, hy.1, h⟩
  obtain ⟨y₀, hy₀U, hy₀Δ⟩ := hΔ
  set σ := sectionPullback F U₁ V' hU with hσ
  let e : ι → Γ(U₁.toScheme, ⊤) := fun i => U₁.ι.appTop (E i)
  have hGgood : ∀ y : Y, ∀ hy : y ∈ U₁, y ∉ Δ → ∀ i ∈ S,
      IsUnit (U₁.toScheme.presheaf.germ ⊤ ⟨y, hy⟩ trivial (e i)) ∧
      IsUnit (U₁.toScheme.presheaf.germ ⊤ ⟨y, hy⟩ trivial (σ (bb i))) := by
    intro y hy hyΔ i hi
    refine ⟨(isUnit_germ_appTop_map U₁.ι ⟨y, hy⟩ (E i)).mpr (hE y hy hyΔ i hi), ?_⟩
    obtain ⟨t, ht, hu⟩ := hbunit i hi
    rw [← ht]
    exact (isUnit_germ_appTop_map U₁.ι ⟨y, hy⟩ t).mpr (hu y hy hyΔ)
  haveI : Nonempty (⊤ : U₁.toScheme.Opens) := ⟨⟨⟨y₀, hy₀U⟩, trivial⟩⟩
  have hrel : ∀ i ∈ S, (U₁.ι.appTop (E i)) ^ n i * σ (bb i) =
      (U₁.ι.appTop (E i₀)) ^ n i * σ (cc i) := by
    intro i hi
    obtain ⟨t, htu, hteq⟩ := hrel' i hi
    have hne : U₁.ι.appTop t ≠ 0 := by
      intro h0
      have hu := (isUnit_germ_appTop_map U₁.ι ⟨y₀, hy₀U⟩ t).mpr (htu y₀ hy₀U hy₀Δ)
      rw [h0] at hu
      exact not_isUnit_germ_zero _ _ hu
    exact mul_left_cancel₀ hne hteq
  have hGeq : U₁.ι.appLE U₁ ⊤ (fun x _ => x.2) (sumSection F U₁ V' hU S s E) =
      ∑ i ∈ S, σ (s i) * e i := by
    unfold sumSection
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul]
    congr 1
    · have := Scheme.Hom.appLE_comp_appLE U₁.ι F V' U₁ ⊤ hU (fun x _ => x.2)
      exact congrArg (fun φ => φ.hom (s i)) this
    · have := Scheme.Hom.map_appLE U₁.ι (U := U₁) (U' := ⊤) (V := ⊤) (fun x _ => x.2)
        (homOfLE (le_top : U₁ ≤ ⊤)).op
      have h2 := congrArg (fun φ => φ.hom (E i)) this
      refine h2.trans ?_
      exact congrArg (fun φ => φ.hom (E i)) (Stacks.Descent.appLE_top_top U₁.ι _)
  have hG0 : ∑ i ∈ S, σ (s i) * e i ≠ 0 := by
    intro h
    rw [← hGeq] at h
    apply hg0
    have h1 := germ_appLE U₁.ι U₁ ⊤ (fun x _ => x.2) ⟨x, hx⟩ trivial hx
      (sumSection F U₁ V' hU S s E)
    rw [h, map_zero] at h1
    haveI : IsIso (U₁.ι.stalkMap ⟨x, hx⟩) :=
      IsOpenImmersion.instIsIsoCommRingCatStalkMap U₁.ι ⟨x, hx⟩
    have hinj : Function.Injective (U₁.ι.stalkMap ⟨x, hx⟩).hom :=
      (ConcreteCategory.bijective_of_isIso (U₁.ι.stalkMap ⟨x, hx⟩)).1
    exact hinj (h1.symm.trans (map_zero _).symm)
  obtain ⟨α, hα0, hα⟩ := exists_nonunit_germ_of_integral σ S i₀ hi₀ e s bb cc n hn hrel
    ⟨⟨y₀, hy₀U⟩, fun i hi => hGgood y₀ hy₀U hy₀Δ i hi⟩ hG0
  have hσα : ∀ (y' : U₁.toScheme) (hy : F.base y'.1 ∈ V'), IsUnit (B.presheaf.germ V' (F.base y'.1) hy α) →
      IsUnit (U₁.toScheme.presheaf.germ ⊤ y' trivial (σ α)) := by
    intro y' hy hu
    have h3 := germ_appLE (U₁.ι ≫ F) V' ⊤ (fun x _ => hU x.2) y' trivial hy α
    exact h3 ▸ hu.map _
  refine ⟨closure ((V' : Set B) \ (B.basicOpen α : Set B)), isClosed_closure, ?_, ?_⟩
  · intro hZ
    haveI : Nonempty (⊤ : U₁.toScheme.Opens) := ⟨⟨⟨y₀, hy₀U⟩, trivial⟩⟩
    set η : U₁.toScheme := genericPoint U₁.toScheme with hη
    have hpV : F.base η.1 ∈ V' := hU η.2
    have hp : F.base η.1 ∈ B.basicOpen α := by
      rw [Scheme.mem_basicOpen B α _ hpV]
      by_contra hnu
      have h3 := germ_appLE (U₁.ι ≫ F) V' ⊤ (fun x _ => hU x.2) η trivial hpV α
      have h4 : ¬ IsUnit (U₁.toScheme.presheaf.germ ⊤ η trivial (σ α)) := by
        intro hu
        have hu' : IsUnit (((U₁.ι ≫ F).stalkMap η).hom
          (B.presheaf.germ V' ((U₁.ι ≫ F) η) hpV α)) := by
          rw [← h3]; exact hu
        exact hnu (isUnit_of_isUnit_stalkMap (U₁.ι ≫ F) η _ hu')
      exact h4 (isUnit_iff_ne_zero.mpr (fun h0 => hα0
        (Scheme.germToFunctionField_injective U₁.toScheme ⊤ (h0.trans (map_zero _).symm))))
    have hnot : F.base η.1 ∉ closure ((V' : Set B) \ (B.basicOpen α : Set B)) := by
      intro hcl
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hcl (B.basicOpen α : Set B)
        (B.basicOpen α).isOpen hp
      exact hq2.2 hq1
    rw [hZ] at hnot
    exact hnot (Set.mem_univ _)
  · intro y hy
    by_cases hyΔ : y ∈ Δ
    · exact Or.inl hyΔ
    · right
      have hyU : y ∈ U₁ := hy.1
      have hyg : y ∉ Y.basicOpen (sumSection F U₁ V' hU S s E) := hy.2
      have hnu : ¬ IsUnit (U₁.toScheme.presheaf.germ ⊤ ⟨y, hyU⟩ trivial (∑ i ∈ S, σ (s i) * e i)) := by
        rw [← hGeq]
        intro hu
        have h1 := germ_appLE U₁.ι U₁ ⊤ (fun x _ => x.2) ⟨y, hyU⟩ trivial hyU
          (sumSection F U₁ V' hU S s E)
        rw [h1] at hu
        exact hyg ((Scheme.mem_basicOpen Y _ y hyU).mpr
          (isUnit_of_isUnit_stalkMap U₁.ι ⟨y, hyU⟩ _ hu))
      have h2 := hα ⟨y, hyU⟩ (fun i hi => hGgood y hyU hyΔ i hi) hnu
      apply subset_closure
      refine ⟨hU hyU, ?_⟩
      intro hb
      exact h2 (hσα ⟨y, hyU⟩ (hU hyU) ((Scheme.mem_basicOpen B α _ (hU hyU)).mp hb))

private lemma mem_finset_inf_opens {X : Type*} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (U : ι → TopologicalSpace.Opens X) (b : X) (h : ∀ i, b ∈ U i) :
    b ∈ S.inf U := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    exact ⟨h a, ih⟩

/-- A nonzero germ `g` of base type at `x` is the germ of a section `g₁` on an open neighbourhood
`U₁` of `x`, and there is a proper closed subset `Z` of `B` such that the zero locus
`U₁ \ c.U.basicOpen g₁` of `g₁` lies in `c.φ ⁻¹' DW.support ∪ (c.φ ≫ f) ⁻¹' Z`. -/
@[mmp "lem_tzn1_or_base_type_zero_locus"]
public theorem ToroidalChartOverBase.IsOfBaseType.exists_zeroLocus_subset {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} {c : ToroidalChartOverBase sB DB f DW w} {x : c.U}
    {g : c.U.presheaf.stalk x} (hg : c.IsOfBaseType x g) (hg₀ : g ≠ 0) :
    ∃ (U₁ : c.U.Opens) (hx : x ∈ U₁) (g₁ : Γ(c.U, U₁)), c.U.presheaf.germ U₁ x hx g₁ = g ∧
      ∃ Z : Set B, IsClosed Z ∧ Z ≠ Set.univ ∧
        (U₁ : Set c.U) \ c.U.basicOpen g₁ ⊆ c.φ.base ⁻¹' DW.support ∪ (c.φ ≫ f).base ⁻¹' Z := by
  classical
  obtain ⟨S, a, hcong, hgeq⟩ := (isOfBaseType_iff c x g).mp hg
  obtain ⟨hN, hLN⟩ := chart_isNormal_isLocallyNoetherian c
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hg₀
    rw [hgeq, h, Finset.sum_empty]
  obtain ⟨i₀, hi₀⟩ := hSne
  have hex : ∀ q : c.Q, ∃ (U : B.Opens) (hb : (c.φ ≫ f).base x ∈ U) (s : Γ(B, U)),
      B.presheaf.germ U ((c.φ ≫ f).base x) hb s = a q :=
    fun q => B.presheaf.germ_exist (a q)
  choose Uq hUq sq hsq using hex
  have hbV : (c.φ ≫ f).base x ∈ c.V := c.range_subset ⟨x, rfl⟩
  have hinf : (c.φ ≫ f).base x ∈ S.inf Uq := mem_finset_inf_opens S Uq _ hUq
  let V' : B.Opens := c.V ⊓ S.inf Uq
  have hbV' : (c.φ ≫ f).base x ∈ V' := ⟨hbV, hinf⟩
  have hVle : ∀ q ∈ S, V' ≤ Uq q := fun q hq => inf_le_right.trans (Finset.inf_le hq)
  let s' : c.Q → Γ(B, V') := fun q =>
    if hq : q ∈ S then B.presheaf.map (homOfLE (hVle q hq)).op (sq q) else 0
  have hs' : ∀ q ∈ S, B.presheaf.germ V' ((c.φ ≫ f).base x) hbV' (s' q) = a q := by
    intro q hq
    simp only [s', dif_pos hq]
    rw [TopCat.Presheaf.germ_res_apply]
    exact hsq q
  obtain ⟨U₁, hxU₁, hU₁le, hInt⟩ := exists_isIntegral_open (Y := c.U) x
    ((c.φ ≫ f) ⁻¹ᵁ V') hbV'
  have hV'le : V' ≤ c.V.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact inf_le_left
  have hFK : (U₁.ι ≫ chartH c) ≫ c.V.ι = U₁.ι ≫ c.φ ≫ f := by
    rw [Category.assoc]
    congr 1
    simp only [chartH, Category.assoc]
    exact c.pr_comp_ψ
  have hR : ∀ p : ULift.{u} (Fin c.r) →₀ ℕ, ∃ s : Γ(B, V'),
      sectionPullback (c.φ ≫ f) U₁ V' hU₁le s = U₁.ι.appTop (chartE c (c.θ p)) := by
    intro p
    rw [chartE_θ]
    obtain ⟨s, hs⟩ := exists_section_of_isOpenImmersion c.V.ι V' hV'le (U₁.ι ≫ chartH c)
      (U₁.ι ≫ c.φ ≫ f) hFK (fun x _ => hU₁le x.2)
      ((chartU c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k
        (ULift.{u} (Fin c.r) →₀ ℕ)))).inv (AddMonoidAlgebra.of' k _ p)))
    exact ⟨s, hs⟩
  choose bsec hbsec using hR
  have hrelq : ∀ q ∈ S, ∃ (n : ℕ) (a b : ULift.{u} (Fin c.r) →₀ ℕ) (t : c.Q),
      0 < n ∧ n • q + c.θ b + t = n • i₀ + c.θ a + t := by
    intro q hq
    obtain ⟨n, hn, hmem⟩ := hcong q hq i₀ hi₀
    obtain ⟨a', b', t, ht⟩ := exists_relation_of_nsmul_mem_range c.θ hmem
    exact ⟨n, a', b', t, hn, ht⟩
  choose! nn ea eb tt hnn hrelq' using hrelq
  have hgerm : c.U.presheaf.germ U₁ x hxU₁ (sumSection (c.φ ≫ f) U₁ V' hU₁le S s' (chartE c)) =
      g := by
    rw [hgeq]
    unfold sumSection
    rw [map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [map_mul]
    congr 1
    · rw [germ_appLE (c.φ ≫ f) V' U₁ hU₁le x hxU₁ hbV' (s' q), hs' q hq]
    · rw [TopCat.Presheaf.germ_res_apply]
  haveI := hInt
  have hrel' : ∀ i ∈ S, ∃ t : Γ(c.U, ⊤),
      (∀ y : c.U, y ∈ U₁ → y ∉ c.φ.base ⁻¹' DW.support →
        IsUnit (c.U.presheaf.germ ⊤ y trivial t)) ∧
      U₁.ι.appTop t * ((U₁.ι.appTop (chartE c i)) ^ nn i *
        sectionPullback (c.φ ≫ f) U₁ V' hU₁le (bsec (eb i))) =
      U₁.ι.appTop t * ((U₁.ι.appTop (chartE c i₀)) ^ nn i *
        sectionPullback (c.φ ≫ f) U₁ V' hU₁le (bsec (ea i))) := by
    intro i hi
    refine ⟨chartE c (tt i), fun y _ hy => isUnit_germ_chartE c y hy _, ?_⟩
    have h1 := congrArg (chartE c) (hrelq' i hi)
    rw [chartE_add, chartE_add, chartE_add, chartE_add, chartE_nsmul, chartE_nsmul] at h1
    have key : chartE c (tt i) * (chartE c i ^ nn i * chartE c (c.θ (eb i))) =
        chartE c (tt i) * (chartE c i₀ ^ nn i * chartE c (c.θ (ea i))) := by
      linear_combination h1
    have := congrArg (fun z => U₁.ι.appTop z) key
    simp only [map_mul, map_pow] at this
    rw [hbsec, hbsec]
    exact this
  have hbunit : ∀ i ∈ S, ∃ t : Γ(c.U, ⊤),
      U₁.ι.appTop t = sectionPullback (c.φ ≫ f) U₁ V' hU₁le (bsec (eb i)) ∧
      ∀ y : c.U, y ∈ U₁ → y ∉ c.φ.base ⁻¹' DW.support →
        IsUnit (c.U.presheaf.germ ⊤ y trivial t) := by
    intro i hi
    exact ⟨chartE c (c.θ (eb i)), (hbsec _).symm, fun y _ hy => isUnit_germ_chartE c y hy _⟩
  have hE : ∀ y : c.U, y ∈ U₁ → y ∉ c.φ.base ⁻¹' DW.support → ∀ i ∈ S,
      IsUnit (c.U.presheaf.germ ⊤ y trivial (chartE c i)) :=
    fun y _ hy i _ => isUnit_germ_chartE c y hy i
  obtain ⟨Z, hZc, hZne, hZsub⟩ := exists_closed_subset_of_isIntegral_open (c.φ ≫ f) U₁ V'
    hU₁le (c.φ.base ⁻¹' DW.support) S i₀ hi₀ (chartE c) s' nn hnn (fun i => bsec (eb i))
    (fun i => bsec (ea i)) hrel' hbunit hE x hxU₁ (by rw [hgerm]; exact hg₀)
  exact ⟨U₁, hxU₁, _, hgerm, Z, hZc, hZne, hZsub⟩

end MMP
