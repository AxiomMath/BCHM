module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.BlowupMap
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.Charts
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.StableAffineOpenGrading
public import MMP.RingTheory.NoetherNormalization.IntegralClosureFinite
import all MMP.AlgebraicGeometry.DiagonalizableAction.InvariantsFG
import all MMP.AlgebraicGeometry.GoodQuotient.ClosedInvariant

/-!
# The quotient of the torific blow-up is finite over the blow-up of the quotient

Let `T = Spec k[M]` act on an integral `k`-scheme `Z` locally of finite type, with a good quotient
`π : Z → Y`, let `l` be a finite family of degrees with `∑ j, l j = 0`, let `𝓘 ⊆ 𝒪_Z` be an ideal
sheaf with `𝓘(π⁻¹ V) = ∏ j, R_{l j} · R` for affine opens `V ⊆ Y`, `π⁻¹ V = Spec R`, let `J ⊆ 𝒪_Y`
be the descended ideal sheaf and `ε : Bl_J Y → Y` its blow-up, and let `b : Z^tor → Z` be the
normalized blow-up of `Z` along `𝓘`, with a `T`-action making `b` equivariant. Let
`q : Z^tor → Bl_J Y` be the unique morphism with `ε ∘ q = π ∘ b`, which exists by
`IsGoodQuotient.exists_unique_comp_blowUpToBase_eq_normalizedBlowUp`.

Suppose that `q` factors as a good quotient `π^tor : Z^tor → Y^tor` followed by an affine morphism
`p' : Y^tor → Bl_J Y`. Over a chart `D_+(g_μ) = Spec (C_μ)_0` of `Bl_J Y`, where
`q⁻¹(D_+(g_μ)) = Spec C'_μ`, one has `p'⁻¹(D_+(g_μ)) = Spec (C'_μ)_0`. The ring `(C'_μ)_0` is
integral over `(C_μ)_0`: an equation of integral dependence over `C_μ` of an invariant element
gives one over `(C_μ)_0` by taking degree-`0` components. It is also a finitely generated
`k`-algebra, being the invariants of the finitely generated `k`-algebra `C'_μ`, which is finite
over `C_μ` by finiteness of integral closure. So `(C'_μ)_0` is a finite `(C_μ)_0`-module, and
since the charts cover `Bl_J Y`, `p'` is finite.

## Main results

* `IsGoodQuotient.isFinite_of_isGoodQuotient_normalizedBlowUp`: `p'` is finite, and over each
  chart `D_+(g_μ)` of `Bl_J Y` the open `p'⁻¹(D_+(g_μ))` is the spectrum of the invariants of
  `Γ(Z^tor, q⁻¹(D_+(g_μ)))`, a finite module over `Γ(Bl_J Y, D_+(g_μ))`.

## Implementation notes

* The field `k` has characteristic zero and `Z` is locally of finite type over `k`. Finiteness of
  the integral closure of a finitely generated domain is used in characteristic zero, where the
  function field extensions involved are separable; Abramovich and Temkin work over `ℂ`.
* The morphism `q` is an argument characterized by `q ≫ ε = b ≫ π`; it is unique by
  `IsGoodQuotient.exists_unique_comp_blowUpToBase_eq_normalizedBlowUp`.
* Abramovich and Temkin also assume `p'⁻¹ W = Spec C_0` for every affine open `W ⊆ Bl_J Y` with
  `q⁻¹ W = Spec C`. This follows from `IsAffineHom p'`, `π^tor ≫ p' = q` and the definition of a
  good quotient (`IsGoodQuotient`), so it is not a hypothesis.
* By `IsGoodQuotient.exists_unique_comp_blowUpToBase_eq_normalizedBlowUp`, for nonzero generators
  `g` of `J_V` the ring `Γ(Z^tor, q⁻¹(D_+(g_μ)))` is `C'_μ` and `q` identifies
  `Γ(Bl_J Y, D_+(g_μ))` with `(C_μ)_0 ⊆ C'_μ`. Accordingly "`p'⁻¹(D_+(g_μ)) = Spec (C'_μ)_0`" is
  stated as: `p'⁻¹(D_+(g_μ))` is affine and the pull-back along `π^tor` maps its sections
  injectively onto the invariant sections `homogeneousSections 0` over `q⁻¹(D_+(g_μ))`; and
  "`(C'_μ)_0` is a finite `(C_μ)_0`-module" is finiteness of the ring map `p'.app (D_+(g_μ))`.
  These hold for any family `g` generating `J_V`, a generator `g_μ = 0` giving an empty chart.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.2.1
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u v

namespace MMP

private lemma decompose_map_aux2 {Ix M' N' S₁ S₂ : Type*} [DecidableEq Ix] [AddCommMonoid M']
    [AddCommMonoid N'] [SetLike S₁ M'] [AddSubmonoidClass S₁ M'] [SetLike S₂ N']
    [AddSubmonoidClass S₂ N']
    (ℳ : Ix → S₁) (𝒩 : Ix → S₂) [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (f : M' →+ N')
    (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 i) (x : M') (ψ : Ix) :
    (DirectSum.decompose 𝒩 (f x) ψ : N') = f (DirectSum.decompose ℳ x ψ) := by
  refine DirectSum.Decomposition.inductionOn ℳ
    (motive := fun x => (DirectSum.decompose 𝒩 (f x) ψ : N') = f (DirectSum.decompose ℳ x ψ))
    ?_ ?_ ?_ x
  · simp
  · intro i m
    by_cases h : i = ψ
    · subst h
      rw [DirectSum.decompose_of_mem_same ℳ m.2,
        DirectSum.decompose_of_mem_same 𝒩 (hf i _ m.2)]
    · rw [DirectSum.decompose_of_mem_ne ℳ m.2 h, DirectSum.decompose_of_mem_ne 𝒩 (hf i _ m.2) h,
        map_zero]
  · intro m m' hm hm'
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add]
    simp only [DirectSum.add_apply, AddMemClass.coe_add, map_add]
    rw [hm, hm']

/-- The components of a product with a degree-`0` element. -/
private lemma decompose_mul_of_mem_zero {ι A σ : Type*} [DecidableEq ι] [AddCommMonoid ι]
    [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMonoid 𝒜] {u : A} (hu0 : u ∈ 𝒜 0) (z : A) (ψ : ι) :
    (DirectSum.decompose 𝒜 (z * u) ψ : A) = (DirectSum.decompose 𝒜 z ψ : A) * u :=
  decompose_map_aux2 𝒜 𝒜 (AddMonoidHom.mulRight u) (fun i x hx => by
      have := SetLike.mul_mem_graded hx hu0
      rwa [add_zero] at this) z ψ

/-- In a graded ring, if `z * u` is homogeneous of degree `χ` for a regular element `u` of degree
`0`, then `z` is homogeneous of degree `χ`. -/
private lemma mem_of_mul_mem_of_isRegular {ι A σ : Type*} [DecidableEq ι] [AddCommMonoid ι]
    [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMonoid 𝒜] {u : A} (hu0 : u ∈ 𝒜 0) (hu : IsRegular u) {z : A} {χ : ι}
    (h : z * u ∈ 𝒜 χ) : z ∈ 𝒜 χ := by
  have hz : DirectSum.decompose 𝒜 z =
      DirectSum.of (fun i => 𝒜 i) χ (DirectSum.decompose 𝒜 z χ) := by
    ext ψ
    by_cases hψ : ψ = χ
    · subst hψ
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hψ]
      have h1 := decompose_mul_of_mem_zero 𝒜 hu0 z ψ
      rw [DirectSum.decompose_of_mem_ne 𝒜 h (Ne.symm hψ)] at h1
      have h2 : (DirectSum.decompose 𝒜 z ψ : A) = 0 :=
        hu.right (by simpa using h1.symm)
      simpa using h2
  have := (DirectSum.decompose 𝒜).symm_apply_apply z
  rw [hz, DirectSum.decompose_symm_of] at this
  rw [← this]
  exact (DirectSum.decompose 𝒜 z χ).2

set_option maxHeartbeats 1600000 in
/-- Ring-theoretic core: the invariants of a graded integral closure are finite over the
degree-`0` part of the graded subring. -/
private theorem finite_of_graded_chart {k : Type*} [Field k] [CharZero k] {M : Type*}
    [AddCommMonoid M] [DecidableEq M]
    {R Ra B R0 S : Type*} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [CommRing Ra] [IsDomain Ra] [Algebra R Ra] (a : R) [IsLocalization.Away a Ra]
    (C : Subalgebra R Ra) (hCfg : C.FG)
    [CommRing B] (β : R →+* B)
    (e : B ≃+* integralClosure C (FractionRing C))
    (he : ∀ r, (e (β r) : FractionRing C) = algebraMap C (FractionRing C) (algebraMap R C r))
    (GR : M → AddSubgroup R) (GRa : M → AddSubgroup Ra) (GB : M → AddSubgroup B)
    (hGBi : DirectSum.IsInternal GB) (hGBg : SetLike.GradedMonoid GB)
    (hβ : ∀ χ r, r ∈ GR χ → β r ∈ GB χ)
    (hk : ∀ c : k, β (algebraMap k R c) ∈ GB 0)
    (ha : a ∈ GR 0)
    (hdiv : ∀ χ z, z ∈ GRa χ → ∃ (n : ℕ) (r : R), r ∈ GR χ ∧
      z * algebraMap R Ra a ^ n = algebraMap R Ra r)
    (hCgr : ∀ c ∈ C, c ∈ AddSubgroup.closure (⋃ χ, (C : Set Ra) ∩ (GRa χ : Set Ra)))
    [CommRing R0] [CommRing S] (φ : R0 →+* S) (ι : S →+* B) (hι : Function.Injective ι)
    (hιr : Set.range ι = (GB 0 : Set B))
    (hrange : Set.range (fun x : R0 => (e (ι (φ x)) : FractionRing C)) =
      algebraMap C (FractionRing C) '' {c : C | (c : Ra) ∈ GRa 0}) :
    φ.Finite := by
  classical
  haveI : IsDomain C := inferInstance
  haveI : DirectSum.Decomposition GB := hGBi.chooseDecomposition
  haveI := hGBg
  letI : GradedRing GB := {}
  let ψ : C →+* B := e.symm.toRingHom.comp (algebraMap C (integralClosure C (FractionRing C)))
  have hψe : ∀ c : C, (e (ψ c) : FractionRing C) = algebraMap C (FractionRing C) c := by
    intro c
    show (e (e.symm (algebraMap C (integralClosure C (FractionRing C)) c)) :
      FractionRing C) = _
    rw [e.apply_symm_apply]; rfl
  have hψinj : ∀ (c : C) (b : B), (e b : FractionRing C) = algebraMap C (FractionRing C) c →
      b = ψ c := by
    intro c b h
    apply e.injective
    apply Subtype.ext
    rw [h, hψe]
  have hψβ : ∀ r : R, ψ (algebraMap R C r) = β r := fun r => (hψinj _ _ (he r)).symm
  letI : Algebra k B := (β.comp (algebraMap k R)).toAlgebra
  letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  haveI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType R C := (Subalgebra.fg_iff_finiteType C).1 hCfg
  haveI : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hψk : ∀ c : k, ψ (algebraMap k C c) = algebraMap k B c := fun c =>
    hψβ (algebraMap k R c)
  haveI : Module.Finite C (integralClosure C (FractionRing C)) :=
    finite_integralClosure_of_finiteType (k := k) (D := C) (K := FractionRing C)
      (L := FractionRing C)
  have hψfin : ψ.Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective e.symm.toRingHom e.symm.surjective)
      (RingHom.finite_algebraMap.2 inferInstance)
  haveI : Algebra.FiniteType k B := by
    rw [← RingHom.finiteType_algebraMap]
    have : algebraMap k B = ψ.comp (algebraMap k C) := by
      ext c; exact (hψk c).symm
    rw [this]
    exact RingHom.FiniteType.comp hψfin.to_finiteType
      (RingHom.finiteType_algebraMap.2 inferInstance)
  have hk' : ∀ c : k, algebraMap k B c ∈ GB 0 := hk
  let 𝒜 : M → Submodule k B := fun χ =>
    { (GB χ).toAddSubmonoid with
      smul_mem' := fun c x hx => by
        rw [Algebra.smul_def]
        have := hGBg.mul_mem (hk' c) hx
        rwa [zero_add] at this }
  have hi : DirectSum.IsInternal 𝒜 := hGBi
  have hg : SetLike.GradedMonoid 𝒜 :=
    { one_mem := hGBg.one_mem, mul_mem := fun _ _ _ _ hx hy => hGBg.mul_mem hx hy }
  obtain ⟨S0, hS0fg, hS0⟩ := exists_fg_subalgebra_eq_grade_zero 𝒜 hi hg
  haveI : IsDomain B := Function.Injective.isDomain e.toRingHom e.injective
  have hane : algebraMap R Ra a ≠ 0 :=
    (IsLocalization.Away.algebraMap_isUnit (S := Ra) a).ne_zero
  have hβa : IsRegular (β a) := by
    refine IsRegular.of_ne_zero fun h0 => ?_
    have h1 := he a
    rw [h0] at h1
    have h2 : algebraMap C (FractionRing C) (algebraMap R C a) = 0 := by
      rw [← h1]; simp
    have h3 := IsFractionRing.injective C (FractionRing C) (h2.trans (map_zero _).symm)
    exact hane (congrArg Subtype.val h3)
  have hhom : ∀ (χ : M) (z : Ra) (hzC : z ∈ C), z ∈ GRa χ → ψ ⟨z, hzC⟩ ∈ GB χ := by
    intro χ z hzC hz
    obtain ⟨n, r, hr, hzr⟩ := hdiv χ z hz
    have h1 : (⟨z, hzC⟩ : C) * algebraMap R C a ^ n = algebraMap R C r :=
      Subtype.ext (by simpa using hzr)
    have h2 := congrArg ψ h1
    rw [map_mul, map_pow, hψβ, hψβ] at h2
    have h3 : ψ ⟨z, hzC⟩ * β a ^ n ∈ GB χ := by rw [h2]; exact hβ χ r hr
    have h4 : β a ^ n ∈ GB 0 := by
      have := SetLike.pow_mem_graded n (hβ 0 a ha)
      rwa [smul_zero] at this
    exact mem_of_mul_mem_of_isRegular GB h4 (hβa.pow n) h3
  have hD : ∀ c : C, ∃ x : R0, ι (φ x) = (DirectSum.decompose GB (ψ c) 0 : B) := by
    have key : ∀ z ∈ AddSubgroup.closure (⋃ χ, (C : Set Ra) ∩ (GRa χ : Set Ra)),
        ∃ hz : z ∈ C, ∃ x : R0, ι (φ x) = (DirectSum.decompose GB (ψ ⟨z, hz⟩) 0 : B) := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨χ, hzC, hzχ⟩ := Set.mem_iUnion.1 hz
        refine ⟨hzC, ?_⟩
        have hh := hhom χ z hzC hzχ
        by_cases hχ : χ = 0
        · subst hχ
          rw [DirectSum.decompose_of_mem_same GB hh]
          have : algebraMap C (FractionRing C) ⟨z, hzC⟩ ∈
              Set.range (fun x : R0 => (e (ι (φ x)) : FractionRing C)) := by
            rw [hrange]; exact ⟨_, hzχ, rfl⟩
          obtain ⟨x, hx⟩ := this
          exact ⟨x, hψinj _ _ hx⟩
        · rw [DirectSum.decompose_of_mem_ne GB hh hχ]
          exact ⟨0, by simp⟩
      | zero =>
        refine ⟨zero_mem _, 0, ?_⟩
        have : ψ (⟨0, zero_mem _⟩ : C) = 0 := map_zero ψ
        rw [this]; simp
      | add x y hx hy ihx ihy =>
        obtain ⟨hxC, x1, hx1⟩ := ihx
        obtain ⟨hyC, y1, hy1⟩ := ihy
        refine ⟨add_mem hxC hyC, x1 + y1, ?_⟩
        have : ψ (⟨x + y, add_mem hxC hyC⟩ : C) = ψ ⟨x, hxC⟩ + ψ ⟨y, hyC⟩ :=
          map_add ψ (⟨x, hxC⟩ : C) ⟨y, hyC⟩
        rw [this, DirectSum.decompose_add]
        simp only [DirectSum.add_apply, AddMemClass.coe_add, map_add, hx1, hy1]
      | neg x hx ihx =>
        obtain ⟨hxC, x1, hx1⟩ := ihx
        refine ⟨neg_mem hxC, -x1, ?_⟩
        have : ψ (⟨-x, neg_mem hxC⟩ : C) = -ψ ⟨x, hxC⟩ := map_neg ψ (⟨x, hxC⟩ : C)
        have h2 : (DirectSum.decompose GB (-ψ ⟨x, hxC⟩) 0 : B) =
            -(DirectSum.decompose GB (ψ ⟨x, hxC⟩) 0 : B) := by
          have := map_neg (GradedRing.proj GB 0) (ψ ⟨x, hxC⟩)
          simpa [GradedRing.proj_apply] using this
        rw [this, h2, map_neg, map_neg, hx1]
    intro c
    obtain ⟨hz, h⟩ := key c.1 (hCgr c.1 c.2)
    exact h
  have hint : φ.IsIntegral := by
    intro s
    have hx0 : ι s ∈ GB 0 := by
      have : ι s ∈ Set.range ι := ⟨s, rfl⟩
      rw [hιr] at this
      exact this
    obtain ⟨P, hPm, hP⟩ := hψfin.to_isIntegral (ι s)
    have hcn : P.coeff P.natDegree = 1 := hPm.coeff_natDegree
    have hxpow : ∀ i : ℕ, (ι s) ^ i ∈ GB 0 := fun i => by
      have := SetLike.pow_mem_graded i hx0
      rwa [smul_zero] at this
    have hproj : ∀ (c : C) (i : ℕ), (DirectSum.decompose GB (ψ c * (ι s) ^ i) 0 : B) =
        (DirectSum.decompose GB (ψ c) 0 : B) * (ι s) ^ i := fun c i =>
      decompose_mul_of_mem_zero GB (hxpow i) _ 0
    choose! u hu using hD
    have hsum := hP
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hsum
    have h0 := congrArg (GradedRing.proj GB 0) hsum
    rw [map_add, map_sum, map_zero] at h0
    simp only [GradedRing.proj_apply, hproj] at h0
    rw [hcn, map_one, DirectSum.decompose_of_mem_same GB hGBg.one_mem, one_mul] at h0
    let n := P.natDegree
    let Q : Polynomial R0 := Polynomial.X ^ n +
      ∑ i : Fin n, Polynomial.C (u (P.coeff i)) * Polynomial.X ^ (i : ℕ)
    refine ⟨Q, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply hι
    rw [map_zero]
    have e1 : ι (Polynomial.eval₂ φ s Q) = (ι s) ^ n +
        ∑ i : Fin n, (DirectSum.decompose GB (ψ (P.coeff i)) 0 : B) * (ι s) ^ (i : ℕ) := by
      simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_add, map_pow,
        map_sum, map_mul, hu]
    rw [e1, Fin.sum_univ_eq_sum_range (fun i => (DirectSum.decompose GB (ψ (P.coeff i)) 0 : B) *
      (ι s) ^ i) n, add_comm]
    exact h0
  have hft : φ.FiniteType := by
    letI : Algebra R0 S := φ.toAlgebra
    obtain ⟨F, hF⟩ := hS0fg
    have hFmem : ∀ f ∈ F, ∃ t : S, ι t = f := by
      intro f hf
      have h1 : f ∈ S0 := hF ▸ Algebra.subset_adjoin hf
      have h' : f ∈ (S0 : Set B) := h1
      rw [hS0] at h'
      have : f ∈ Set.range ι := by rw [hιr]; exact h'
      exact this
    choose! g hg using hFmem
    refine ⟨⟨F.image g, ?_⟩⟩
    rw [eq_top_iff]
    intro s _
    have hs : ι s ∈ Algebra.adjoin k (F : Set B) := by
      rw [hF]
      have : ι s ∈ (S0 : Set B) := by
        rw [hS0]
        have : ι s ∈ Set.range ι := ⟨s, rfl⟩
        rw [hιr] at this
        exact this
      exact this
    have key : ∀ y ∈ Algebra.adjoin k (F : Set B),
        ∃ s' ∈ Algebra.adjoin R0 (↑(F.image g) : Set S), ι s' = y := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx =>
        exact ⟨g x, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem g hx)),
          hg x hx⟩
      | algebraMap c =>
        obtain ⟨x, hx⟩ := hD (algebraMap k C c)
        have h1 : ι (φ x) = algebraMap k B c := by
          rw [hx, hψk]; exact DirectSum.decompose_of_mem_same GB (hk' c)
        exact ⟨φ x, Subalgebra.algebraMap_mem _ x, h1⟩
      | add x y _ _ hx hy =>
        obtain ⟨s1, hs1, h1⟩ := hx
        obtain ⟨s2, hs2, h2⟩ := hy
        exact ⟨s1 + s2, add_mem hs1 hs2, by rw [map_add, h1, h2]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨s1, hs1, h1⟩ := hx
        obtain ⟨s2, hs2, h2⟩ := hy
        exact ⟨s1 * s2, mul_mem hs1 hs2, by rw [map_mul, h1, h2]⟩
    obtain ⟨s', hs', hss'⟩ := key _ hs
    have : s = s' := hι hss'.symm
    rw [this]; exact hs'
  exact RingHom.Finite.of_isIntegral_of_finiteType hint hft

private theorem appLE_congr_hom' {A B : Scheme} {φ ψ : A ⟶ B} (hφψ : φ = ψ) (U : B.Opens)
    (V : A.Opens) (e : V ≤ φ ⁻¹ᵁ U) (e' : V ≤ ψ ⁻¹ᵁ U) :
    φ.appLE U V e = ψ.appLE U V e' := by
  subst hφψ; rfl

private lemma appLE_comp_const_eq {A X B : Scheme} (a pr : A ⟶ X) (s : X ⟶ B)
    (hs : a ≫ s = pr ≫ s) (V : X.Opens) (O : A.Opens) (h1 : O ≤ a ⁻¹ᵁ V) (h2 : O ≤ pr ⁻¹ᵁ V)
    (hV : V ≤ s ⁻¹ᵁ ⊤) (c : Γ(B, ⊤)) :
    a.appLE V O h1 (s.appLE ⊤ V hV c) = pr.appLE V O h2 (s.appLE ⊤ V hV c) := by
  have e1 := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE a s ⊤ V O hV h1) c
  have e2 := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE pr s ⊤ V O hV h2) c
  have e3 := ConcreteCategory.congr_hom
    (appLE_congr_hom' hs ⊤ O (fun _ _ => trivial) (fun _ _ => trivial)) c
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1 e2
  rw [e1, e2, e3]

/-- The constant sections coming from the base field are invariant. -/
private theorem structure_section_mem_homogeneousSections {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (V : X.left.Opens) (c : Γ(Spec (.of k), ⊤)) :
    X.hom.appLE ⊤ V (fun _ _ => trivial) c ∈ homogeneousSections (0 : M) X V := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  have e1 : (ModObj.smul (M := G) (X := X)).left ≫ X.hom = (G ⊗ X).hom := Over.w _
  have e2 : (snd G X).left ≫ X.hom = (G ⊗ X).hom := Over.w _
  have hc : (AddMonoidAlgebra.of' k M 0) = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  unfold homogeneousSections
  change _ = _
  simp only [hc]
  erw [map_one, map_one, map_one]
  simp only [AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_comp, Function.comp_apply, one_mul]
  exact appLE_comp_const_eq (ModObj.smul (M := G) (X := X)).left (snd G X).left X.hom
    (e1.trans e2.symm) V _ inf_le_left inf_le_right (fun _ _ => trivial) c

/-- The finite-type property of the `k`-algebra structure of the sections of an affine open. -/
private theorem finiteType_structure {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] (U : X.left.Opens) (hU : IsAffineOpen U) :
    ((X.hom.appLE ⊤ U (fun _ _ => trivial)).hom.comp
      (Scheme.ΓSpecIso (.of k)).inv.hom).FiniteType := by
  refine RingHom.FiniteType.comp ?_ ?_
  · exact LocallyOfFiniteType.finiteType_appLE X.hom (isAffineOpen_top _) hU _
  · refine RingHom.FiniteType.of_surjective _ ?_
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2

/-- The affine blow-up algebra of an ideal of a noetherian ring is finitely generated. -/
private theorem affineBlowupAlgebra_fg {R Ra : Type*} [CommRing R] [IsNoetherianRing R]
    [CommRing Ra] [Algebra R Ra] (J : Ideal R) (a : R) [IsLocalization.Away a Ra] :
    (affineBlowupAlgebra J a Ra).FG := by
  classical
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian J : J.FG)
  let t : Ra := IsLocalization.mk' Ra (1 : R) ⟨a, Submonoid.mem_powers a⟩
  have hm : ∀ y : R, IsLocalization.mk' Ra y (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a) =
      algebraMap R Ra y * t := fun y => IsLocalization.mk'_eq_mul_mk'_one _ _
  let m : R → Ra := fun y => algebraMap R Ra y * t
  refine ⟨F.image m, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine Algebra.subset_adjoin ⟨y, hF ▸ Ideal.subset_span hy, ?_⟩
    exact (hm y).symm
  · unfold affineBlowupAlgebra
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rw [hm]
    rw [← hF] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem m hx))
    | zero => simp only [map_zero, zero_mul]; exact zero_mem _
    | add x y _ _ ihx ihy => rw [map_add, add_mul]; exact add_mem ihx ihy
    | smul r x _ ih =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact mul_mem (Subalgebra.algebraMap_mem _ r) ih

/-- Invariants of a good quotient over an open, along an equality of opens. -/
private theorem appLE_inj_range_of_eq {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {Z : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Z]
    {T : Scheme.{u}} (πt : Z.left ⟶ T) (U' : T.Opens)
    (h : Function.Injective (πt.app U') ∧
      Set.range (πt.app U') = (homogeneousSections (0 : M) Z (πt ⁻¹ᵁ U') : Set _))
    (O : Z.left.Opens) (hEq : πt ⁻¹ᵁ U' = O) (hle : O ≤ πt ⁻¹ᵁ U') :
    Function.Injective (πt.appLE U' O hle) ∧
      Set.range (πt.appLE U' O hle) = (homogeneousSections (0 : M) Z O : Set _) := by
  subst hEq
  rw [← Scheme.Hom.app_eq_appLE]
  exact h

private theorem appLE_appLE_apply' {Z B Y : Scheme.{u}} (q : Z ⟶ B) (ε : B ⟶ Y) (f : Z ⟶ Y)
    (hq : q ≫ ε = f) (A : Y.Opens) (W : B.Opens) (O : Z.Opens) (hW : W ≤ ε ⁻¹ᵁ A)
    (hO : O ≤ q ⁻¹ᵁ W) (hf : O ≤ f ⁻¹ᵁ A) (y : Γ(Y, A)) :
    q.appLE W O hO (ε.appLE A W hW y) = f.appLE A O hf y := by
  subst hq
  exact congrArg (fun φ => φ.hom y) (Scheme.Hom.appLE_comp_appLE q ε A W O hW hO)

/-- The affine-target description of finite morphisms. -/
private theorem hasAffineProperty_isFinite :
    HasAffineProperty @IsFinite
      (fun X _ f _ ↦ IsAffine X ∧ RingHom.Finite (f.appTop).hom) :=
  IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop

/-- A morphism with `(f.app W)` finite over an affine open with affine preimage restricts to a
finite morphism. -/
private theorem isFinite_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens)
    (hW : IsAffineOpen W) (hV : IsAffineOpen (f ⁻¹ᵁ W)) (hf : (f.app W).hom.Finite) :
    IsFinite (f ∣_ W) := by
  haveI : IsAffine ↑W := hW
  refine (@HasAffineProperty.iff_of_isAffine @IsFinite _ hasAffineProperty_isFinite _ _
    (f ∣_ W) _).2 ?_
  refine ⟨hV, ?_⟩
  rw [morphismRestrict_appTop]
  have h1 : W.ι ''ᵁ ⊤ = W := by simp
  have h2 : (f.app (W.ι ''ᵁ ⊤)).hom.Finite := by rw [h1]; exact hf
  refine RingHom.Finite.comp ?_ h2
  exact RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom _).op)).2

private theorem nonempty_basicOpen' {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} (a : Γ(X, U))
    (ha : a ≠ 0) : Nonempty (X.basicOpen a) := by
  by_contra h
  have h1 : X.basicOpen a = ⊥ := by
    rw [← TopologicalSpace.Opens.not_nonempty_iff_eq_bot]
    intro hne
    exact h (Set.nonempty_coe_sort.2 hne)
  exact ha ((basicOpen_eq_bot_iff a).1 h1)

/-- The nonzero elements of an ideal generate it. -/
private theorem span_range_nonzero' {A : Type*} [CommRing A] (J : Ideal A) :
    Ideal.span (Set.range (fun y : {y : A // y ∈ J ∧ y ≠ 0} => (y : A))) = J := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨y, rfl⟩
    exact y.2.1
  · intro z hz
    by_cases h0 : z = 0
    · rw [h0]; exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨⟨z, hz, h0⟩, rfl⟩

set_option maxHeartbeats 6400000 in
/-- **Finiteness over a nonzero chart.** -/
private theorem chart_finite {k : Type u} [Field k] [CharZero k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] [IsIntegral X.left]
    [LocallyOfFiniteType X.hom]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    {ι : Type*} [Fintype ι] {l : ι → M} (hl : ∑ j, l j = 0) (I : X.left.IdealSheafData)
    (hI : ∀ V : Y.affineOpens,
      I.ideal ⟨π ⁻¹ᵁ V.1, @IsAffineHom.isAffine_preimage _ _ π hπ.1 V.1 V.2⟩ =
        ∏ j, Ideal.span (homogeneousSections (l j) X (π ⁻¹ᵁ V.1) : Set Γ(X.left, π ⁻¹ᵁ V.1)))
    (J : Y.IdealSheafData)
    (hJ : ∀ V : Y.affineOpens, J.ideal V =
      Ideal.span {y : Γ(Y, V.1) | ∃ r : ι → Γ(X.left, π ⁻¹ᵁ V.1),
        (∀ j, r j ∈ homogeneousSections (l j) X (π ⁻¹ᵁ V.1)) ∧ π.app V.1 y = ∏ j, r j})
    (hX : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp I hX ≫ X.hom))]
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp I hX) rfl : Over.mk (normalizedBlowUp I hX ≫ X.hom) ⟶ X))
    (q : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX ⟶ blowUp J)
    (hq : q ≫ blowUpToBase J = normalizedBlowUp I hX ≫ π)
    {Ytor : Scheme.{u}} (p' : Ytor ⟶ blowUp J) [IsAffineHom p']
    (πtor : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX ⟶ Ytor)
    (hπtor : IsGoodQuotient (X := Over.mk (normalizedBlowUp I hX ≫ X.hom)) M πtor)
    (hπp : πtor ≫ p' = q)
    (V : Y.affineOpens) {κ : Type v} (g : κ → Γ(Y, V.1))
    (hg : Ideal.span (Set.range g) = J.ideal V) (μ : κ) (hμ : g μ ≠ 0) :
    (p'.app (blowUpChartOpen J V ⟨g μ, hg ▸ Ideal.subset_span ⟨μ, rfl⟩⟩).1).hom.Finite := by
  classical
  haveI hπaff : IsAffineHom π := hπ.1
  obtain ⟨q₀, hq₀, hu, -, hinv, hch⟩ :=
    IsGoodQuotient.exists_unique_comp_blowUpToBase_eq_normalizedBlowUp hπ hl I hI J hJ hX hb
  have hqq : q = q₀ := hu q hq
  subst hqq
  let κ' := {ν : κ // g ν ≠ 0}
  let g' : κ' → Γ(Y, V.1) := fun ν => g ν.1
  have hg' : Ideal.span (Set.range g') = J.ideal V := by
    rw [← hg]
    apply le_antisymm
    · exact Ideal.span_mono (by rintro _ ⟨ν, rfl⟩; exact ⟨ν.1, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨ν, rfl⟩
      by_cases h0 : g ν = 0
      · rw [h0]; exact zero_mem _
      · exact Ideal.subset_span ⟨⟨ν, h0⟩, rfl⟩
  have hg₀' : ∀ ν : κ', g' ν ≠ 0 := fun ν => ν.2
  have hmem : g μ ∈ J.ideal V := hg ▸ Ideal.subset_span ⟨μ, rfl⟩
  obtain ⟨hWaff, -, e, he, hinj, hrange⟩ := hch V κ' g' hg' hg₀' ⟨μ, hμ⟩
  obtain ⟨hgr, -⟩ := IsGoodQuotient.exists_affineCharts_normalizedBlowUp hπ hl I hI hX hb V g'
    (hg'.trans (hJ V)) hg₀'
  obtain ⟨-, hCgr0, -⟩ := hgr ⟨μ, hμ⟩
  rw [hg'] at hCgr0
  clear hch hgr hu
  let G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
  let Xt : Over (Spec (.of k)) := Over.mk (normalizedBlowUp I hX ≫ X.hom)
  let b : Xt.left ⟶ X.left := normalizedBlowUp I hX
  let U : X.left.Opens := π ⁻¹ᵁ V.1
  have hU : IsAffineOpen U := V.2.preimage π
  let a : Γ(X.left, U) := π.app V.1 (g μ)
  let W : (blowUp J).Opens := (blowUpChartOpen J V ⟨g μ, hmem⟩).1
  have hπinj : Function.Injective (π.app V.1) := (hπ.2.2 V.1 V.2).1
  have ha0 : a ≠ 0 := fun h => by
    have h' : π.app V.1 (g μ) = 0 := h
    exact hμ (hπinj (h'.trans (map_zero _).symm))
  haveI := nonempty_basicOpen' (X := X.left) a ha0
  haveI : IsDomain Γ(X.left, X.left.basicOpen a) := IsIntegral.component_integral _
  haveI hloc : IsLocalization.Away a Γ(X.left, X.left.basicOpen a) :=
    hU.isLocalization_basicOpen a
  letI algR : Algebra k Γ(X.left, U) :=
    ((X.hom.appLE ⊤ U (fun _ _ => trivial)).hom.comp
      (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
  haveI : Algebra.FiniteType k Γ(X.left, U) :=
    RingHom.finiteType_algebraMap.1 (finiteType_structure X U hU)
  haveI : IsNoetherianRing Γ(X.left, U) := Algebra.FiniteType.isNoetherianRing k _
  let C := affineBlowupAlgebra ((J.ideal V).map (π.app V.1).hom) a Γ(X.left, X.left.basicOpen a)
  have hCfg : C.FG := affineBlowupAlgebra_fg _ _
  have ha : a ∈ homogeneousSections (0 : M) X U := by
    have h1 : π.app V.1 (g μ) ∈ Set.range (π.app V.1) := ⟨_, rfl⟩
    rw [(hπ.2.2 V.1 V.2).2] at h1
    exact h1
  have hstX : (ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ U = (snd G X).left ⁻¹ᵁ U := by
    show ((ModObj.smul (M := G) (X := X)).left ≫ π) ⁻¹ᵁ V.1 = ((snd G X).left ≫ π) ⁻¹ᵁ V.1
    rw [hπ.2.1]
  obtain ⟨-, hX2⟩ := homogeneousSections_isInternal_basicOpen_of_stable hU hstX
  obtain ⟨-, -, -, hiff⟩ := hX2 a ha
  have hdiv : ∀ (χ : M) (z : Γ(X.left, X.left.basicOpen a)),
      z ∈ homogeneousSections χ X (X.left.basicOpen a) →
        ∃ (n : ℕ) (r : Γ(X.left, U)), r ∈ homogeneousSections χ X U ∧
          z * algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen a) a ^ n =
            algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen a) r := by
    intro χ z hz
    obtain ⟨n, r, hr, h⟩ := (hiff χ z).1 hz
    exact ⟨n, r, hr, h⟩
  have hWaff' : IsAffineOpen (q ⁻¹ᵁ W) := hWaff
  have hstXt : (ModObj.smul (M := G) (X := Xt)).left ⁻¹ᵁ (q ⁻¹ᵁ W) =
      (snd G Xt).left ⁻¹ᵁ (q ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hinv]
  obtain ⟨⟨hGBi, hGBg⟩, -⟩ := homogeneousSections_isInternal_basicOpen_of_stable hWaff' hstXt
  have hle : q ⁻¹ᵁ W ≤ b ⁻¹ᵁ U :=
    (q.preimage_mono (blowUpChartOpen_le J V ⟨g μ, hmem⟩)).trans_eq
      (by rw [← Scheme.Hom.comp_preimage, hq, Scheme.Hom.comp_preimage])
  haveI := hb
  have hβ : ∀ (χ : M) (r : Γ(X.left, U)), r ∈ homogeneousSections χ X U →
      (b.appLE U (q ⁻¹ᵁ W) hle).hom r ∈ homogeneousSections χ Xt (q ⁻¹ᵁ W) := fun χ r hr =>
    homogeneousSections_map (Over.homMk b rfl : Xt ⟶ X) χ hle r hr
  have hk : ∀ c : k, (b.appLE U (q ⁻¹ᵁ W) hle).hom (algebraMap k Γ(X.left, U) c) ∈
      homogeneousSections (0 : M) Xt (q ⁻¹ᵁ W) := fun c =>
    hβ 0 _ (structure_section_mem_homogeneousSections (X := X) U
      ((Scheme.ΓSpecIso (.of k)).inv.hom c))
  have hEq : q ⁻¹ᵁ W = πtor ⁻¹ᵁ (p' ⁻¹ᵁ W) := by rw [← Scheme.Hom.comp_preimage, hπp]
  have hle'' : q ⁻¹ᵁ W ≤ πtor ⁻¹ᵁ (p' ⁻¹ᵁ W) := le_of_eq hEq
  have hWp : IsAffineOpen (p' ⁻¹ᵁ W) := (blowUpChartOpen J V ⟨g μ, hmem⟩).2.preimage p'
  obtain ⟨hι, hιr⟩ := appLE_inj_range_of_eq (Z := Xt) (M := M) πtor (p' ⁻¹ᵁ W)
    (hπtor.2.2 (p' ⁻¹ᵁ W) hWp) (q ⁻¹ᵁ W) hEq.symm hle''
  have hιφ : ∀ x : Γ(blowUp J, W),
      (πtor.appLE (p' ⁻¹ᵁ W) (q ⁻¹ᵁ W) hle'').hom ((p'.app W).hom x) = (q.app W).hom x := by
    intro x
    rw [Scheme.Hom.app_eq_appLE p', Scheme.Hom.app_eq_appLE q]
    exact appLE_appLE_apply' πtor p' q hπp W (p' ⁻¹ᵁ W) (q ⁻¹ᵁ W) le_rfl hle'' le_rfl x
  have hrange' : Set.range (fun x : Γ(blowUp J, W) =>
      (e ((πtor.appLE (p' ⁻¹ᵁ W) (q ⁻¹ᵁ W) hle'').hom ((p'.app W).hom x)) :
        FractionRing C)) =
      algebraMap C (FractionRing C) ''
        {c : C | (c : Γ(X.left, X.left.basicOpen a)) ∈
          homogeneousSections (0 : M) X (X.left.basicOpen a)} := by
    have : (fun x : Γ(blowUp J, W) =>
        (e ((πtor.appLE (p' ⁻¹ᵁ W) (q ⁻¹ᵁ W) hle'').hom ((p'.app W).hom x)) :
          FractionRing C)) = fun c => (e ((q.app W).hom c) : FractionRing C) :=
      funext fun x => by rw [hιφ x]
    rw [this]
    exact hrange
  exact finite_of_graded_chart (k := k) (M := M) a C hCfg (b.appLE U (q ⁻¹ᵁ W) hle).hom e he
    (fun χ => homogeneousSections χ X U) (fun χ => homogeneousSections χ X (X.left.basicOpen a))
    (fun χ => homogeneousSections χ Xt (q ⁻¹ᵁ W)) hGBi hGBg hβ hk ha hdiv hCgr0
    (p'.app W).hom (πtor.appLE (p' ⁻¹ᵁ W) (q ⁻¹ᵁ W) hle'').hom hι hιr hrange'

/-- Let `T = Spec k[M]` act on an integral scheme `Z` locally of finite type over a field `k` of
characteristic zero, with good quotient `π : Z → Y`. Let `l` be a finite family of degrees with
`∑ j, l j = 0`, let `𝓘 ⊆ 𝒪_Z` be the ideal sheaf with `𝓘(π⁻¹ V) = ∏ j, R_{l j} · R` for affine
opens `V ⊆ Y`, and let `J ⊆ 𝒪_Y` be the descended ideal sheaf, with blow-up `ε : Bl_J Y → Y`. Let
`b : Z^tor → Z` be the normalized blow-up of `Z` along `𝓘`, with a `T`-action making `b`
equivariant, let `q : Z^tor → Bl_J Y` satisfy `q ≫ ε = b ≫ π`, and let `q = π^tor ≫ p'` with
`π^tor : Z^tor → Y^tor` a good quotient and `p'` affine. Then `p'` is finite, and over each
chart `W = D_+(g_μ)` of `Bl_J Y` the open `p'⁻¹ W` is affine with ring the invariants `(C'_μ)_0`
of `C'_μ = Γ(Z^tor, q⁻¹ W)`, a finite module over `Γ(Bl_J Y, W) = (C_μ)_0`. -/
@[mmp "lem_tzn1_qt_torific_quotient_finite"]
public theorem IsGoodQuotient.isFinite_of_isGoodQuotient_normalizedBlowUp {k : Type u}
    [Field k] [CharZero k] {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] [IsIntegral X.left]
    [LocallyOfFiniteType X.hom]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    {ι : Type*} [Fintype ι] {l : ι → M} (hl : ∑ j, l j = 0) (I : X.left.IdealSheafData)
    (hI : ∀ V : Y.affineOpens,
      I.ideal ⟨π ⁻¹ᵁ V.1, @IsAffineHom.isAffine_preimage _ _ π hπ.1 V.1 V.2⟩ =
        ∏ j, Ideal.span (homogeneousSections (l j) X (π ⁻¹ᵁ V.1) : Set Γ(X.left, π ⁻¹ᵁ V.1)))
    (J : Y.IdealSheafData)
    (hJ : ∀ V : Y.affineOpens, J.ideal V =
      Ideal.span {y : Γ(Y, V.1) | ∃ r : ι → Γ(X.left, π ⁻¹ᵁ V.1),
        (∀ j, r j ∈ homogeneousSections (l j) X (π ⁻¹ᵁ V.1)) ∧ π.app V.1 y = ∏ j, r j})
    (hX : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp I hX ≫ X.hom))]
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp I hX) rfl : Over.mk (normalizedBlowUp I hX ≫ X.hom) ⟶ X))
    (q : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX ⟶ blowUp J)
    (hq : q ≫ blowUpToBase J = normalizedBlowUp I hX ≫ π)
    {Ytor : Scheme.{u}} (p' : Ytor ⟶ blowUp J) [IsAffineHom p']
    (πtor : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX ⟶ Ytor)
    (hπtor : IsGoodQuotient (X := Over.mk (normalizedBlowUp I hX ≫ X.hom)) M πtor)
    (hπp : πtor ≫ p' = q) :
    IsFinite p' ∧
      ∀ (V : Y.affineOpens) (κ : Type v) (g : κ → Γ(Y, V.1))
        (hg : Ideal.span (Set.range g) = J.ideal V) (μ : κ),
        let W : (blowUp J).Opens :=
          (blowUpChartOpen J V ⟨g μ, hg ▸ Ideal.subset_span ⟨μ, rfl⟩⟩).1
        let hle : q ⁻¹ᵁ W ≤ πtor ⁻¹ᵁ (p' ⁻¹ᵁ W) :=
          le_of_eq (by rw [← Scheme.Hom.comp_preimage, hπp])
        -- `p'⁻¹(D_+(g_μ)) = Spec (C'_μ)_0`
        IsAffineOpen (p' ⁻¹ᵁ W) ∧
        Function.Injective (πtor.appLE (p' ⁻¹ᵁ W) (q ⁻¹ᵁ W) hle) ∧
        Set.range (πtor.appLE (p' ⁻¹ᵁ W) (q ⁻¹ᵁ W) hle) =
          (homogeneousSections (0 : M) (Over.mk (normalizedBlowUp I hX ≫ X.hom)) (q ⁻¹ᵁ W) :
            Set Γ((Over.mk (normalizedBlowUp I hX ≫ X.hom)).left, q ⁻¹ᵁ W)) ∧
        -- `(C'_μ)_0` is a finite `(C_μ)_0`-module
        (p'.app W).hom.Finite := by
  classical
  haveI hπaff : IsAffineHom π := hπ.1
  refine ⟨?_, ?_⟩
  · -- `p'` is finite, by the cover of `Bl_J Y` by the nonzero charts
    let κV : Y.affineOpens → Type u := fun V => {y : Γ(Y, V.1) // y ∈ J.ideal V ∧ y ≠ 0}
    let U : (Σ V : Y.affineOpens, κV V) → (blowUp J).affineOpens := fun i =>
      blowUpChartOpen J i.1 ⟨i.2.1, i.2.2.1⟩
    have hcover : ⨆ i, (U i).1 = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨U', hU'aff, hzU, -⟩ :=
        (TopologicalSpace.Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens)
          (show blowUpToBase J z ∈ (⊤ : Y.Opens) from trivial)
      let V : Y.affineOpens := ⟨U', hU'aff⟩
      have hcharts := (blowUpChartOpen_affineCharts J V
        (fun μ : κV V => (⟨μ.1, μ.2.1⟩ : J.ideal V)) (span_range_nonzero' _)).1
      have hz : z ∈ blowUpToBase J ⁻¹ᵁ U' := hzU
      rw [← hcharts] at hz
      obtain ⟨μ, hzμ⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, μ⟩, hzμ⟩
    refine (@HasAffineProperty.iff_of_iSup_eq_top @IsFinite _ hasAffineProperty_isFinite _ _ p' _
      U hcover).2 fun i => ?_
    haveI : IsAffine ↑(U i).1 := (U i).2
    refine (@HasAffineProperty.iff_of_isAffine @IsFinite _ hasAffineProperty_isFinite _ _
      (p' ∣_ (U i).1) _).1 ?_
    refine isFinite_restrict p' (U i).1 (U i).2 ((U i).2.preimage p') ?_
    exact chart_finite hπ hl I hI J hJ hX hb q hq p' πtor hπtor hπp i.1
      (fun y : κV i.1 => (y : Γ(Y, i.1.1))) (span_range_nonzero' _) i.2 i.2.2.2
  · intro V κ g hg μ W hle
    have hmem : g μ ∈ J.ideal V := hg ▸ Ideal.subset_span ⟨μ, rfl⟩
    have hEq : q ⁻¹ᵁ W = πtor ⁻¹ᵁ (p' ⁻¹ᵁ W) := by rw [← Scheme.Hom.comp_preimage, hπp]
    have hWaff : IsAffineOpen W := (blowUpChartOpen J V ⟨g μ, hmem⟩).2
    have hWp : IsAffineOpen (p' ⁻¹ᵁ W) := hWaff.preimage p'
    obtain ⟨hι, hιr⟩ := appLE_inj_range_of_eq (Z := Over.mk (normalizedBlowUp I hX ≫ X.hom))
      (M := M) πtor (p' ⁻¹ᵁ W) (hπtor.2.2 (p' ⁻¹ᵁ W) hWp) (q ⁻¹ᵁ W) hEq.symm hle
    refine ⟨hWp, hι, hιr, ?_⟩
    by_cases h0 : g μ = 0
    · obtain ⟨e0, -⟩ :=
        Helpers_lem_tzn1_qt_torific_quotient_charts_blowup_charts.exists_chartRingEquiv J V
          ⟨g μ, hmem⟩
      have hsub : Subsingleton Γ(Y, Y.basicOpen (g μ)) := by
        rw [h0, Scheme.basicOpen_zero]; infer_instance
      haveI : Subsingleton Γ(blowUp J, W) := e0.toEquiv.subsingleton
      have h10 : (1 : Γ(Ytor, p' ⁻¹ᵁ W)) = 0 := by
        rw [← map_one (p'.app W).hom, Subsingleton.elim (1 : Γ(blowUp J, W)) 0, map_zero]
      haveI : Subsingleton Γ(Ytor, p' ⁻¹ᵁ W) := subsingleton_of_zero_eq_one h10.symm
      exact RingHom.Finite.of_surjective _ (fun s => ⟨0, Subsingleton.elim _ _⟩)
    · exact chart_finite hπ hl I hI J hJ hX hb q hq p' πtor hπtor hπp V g hg μ h0

end MMP
