module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.Neighbourhood

/-!
# Shrinking an equivariant chart neighbourhood

Let the finite diagonalizable group `H = Spec k[N]` act on the `B`-scheme `(S, D_S, f)`, and let
`(S̃, ξ, w̃, V, u, Q, θ, m, ψ₀)` be an equivariant chart neighbourhood of the `k`-point `w` of `S`
(`EquivariantChartNeighborhood`). For `h ∈ H(k)` let `ρ_h : 𝒪(S̃) → 𝒪(S̃)` be the pullback
along `x ↦ h · x`. If `g ∈ 𝒪(S̃)` does not vanish at `w̃`, then the norm `g' = ∏_{h ∈ H} ρ_h(g)` is
`H`-invariant and does not vanish at `w̃`, the principal open `S̃' = D(g') ⊆ D(g)` is `H`-stable,
and the restricted data `(S̃', ξ|_{S̃'}, w̃, V, u, Q, θ, m, ψ₀|_{S̃'})` form again an equivariant
chart neighbourhood of `w`.

## Main results

* `EquivariantChartNeighborhood.exists_restrict_basicOpen_finprod`: the restriction of an
  equivariant chart neighbourhood to the principal open of the norm `∏_{h ∈ H} ρ_h(g)` of a
  function `g` not vanishing at `w̃` is an equivariant chart neighbourhood.

## Implementation notes

* As in `ToroidalChartOverBase.exists_equivariant_etale_neighborhood`, `H` is `Spec k[N]` for a
  finite abelian group `N`, over an algebraically closed field `k` of characteristic zero, so that
  `H` is the constant group scheme of its `k`-points `h : 𝟙_ ⟶ H`. The pullback `ρ_h` is `appTop`
  of `(lift (toUnit _ ≫ h) (𝟙 _) ≫ smul).left`, and `g' = ∏ᶠ h, ρ_h g`.
* "`g` does not vanish at `w̃`" is `w̃ ∈ D(g)`.
* The restricted chart neighbourhood is spelled out by the fields of
  `EquivariantChartNeighborhood` for the data `U := D(g')`, `φ := ι ≫ ξ`, `ψ := ι ≫ ψ₀`, with
  `ι : D(g') ⟶ S̃` the inclusion, and literally the same `V`, `u`, `Q`, `θ`, `m`; so those
  data, and the chart conditions `isBaseChart`, `injective_gp`, `not_isAddUnit` and
  `isAffineOpen_V`, are those of the given one. The remaining chart conditions (`range_subset`,
  `pr_comp_ψ`, and `mem_range`, which follows from the lift of `w̃`) are obtained from those of
  the given chart by composing with `ι`. `H`-stability of `D(g')` is an action of `H` on `D(g')`
  for which `ι` is equivariant, and `w̃` is recorded by its lift through `ι`.
* The associated data of the restricted chart neighbourhood (the face `F`, the henselization
  `R`, the ideals `𝔡`, `𝔞`, the cotangent space `E` and its subspaces `K̄`, `K'`) are the same as
  those of the given one: they depend only on `(V, u, Q, θ, m)`, on the point `ψ₀(w̃)`, and on the
  local ring at `w̃` together with the germs of `ξ` and `ψ₀`, and `ι` induces an isomorphism of
  local rings at `w̃` (`AlgebraicGeometry.IsOpenImmersion`, `Scheme.Hom.stalkMap`).

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

section Aux

attribute [local instance] Hom.group

/-- The orbit maps of `k`-points compose along the group law. -/
private lemma orbit_mul {C : Type*} [Category C] [CartesianMonoidalCategory C] {H U : C}
    [GrpObj H] [ModObj H U] (h h₀ : 𝟙_ C ⟶ H) :
    lift (toUnit U ≫ (h₀ * h)) (𝟙 U) ≫ ModObj.smul (M := H) (X := U) =
      (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)) ≫
        (lift (toUnit U ≫ h₀) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)) := by
  have e1 : ∀ (t : U ⟶ H), lift t (𝟙 U) ≫ ModObj.smul (M := H) (X := U) = t • (𝟙 U) :=
    fun t => (Hom.smul_def U t _).symm
  have e2 : ∀ (t : U ⟶ H) (x : U ⟶ U), x ≫ (t • (𝟙 U)) = (x ≫ t) • x := by
    intro t x
    rw [ModObj.comp_smul]; simp
  rw [e1 (toUnit U ≫ h), e1 (toUnit U ≫ h₀), e1, e2 ((toUnit U ≫ h₀)), MonObj.comp_mul, mul_smul]
  simp

private lemma orbit_one {C : Type*} [Category C] [CartesianMonoidalCategory C] {H U : C}
    [GrpObj H] [ModObj H U] :
    lift (toUnit U ≫ (1 : 𝟙_ C ⟶ H)) (𝟙 U) ≫ ModObj.smul (M := H) (X := U) = 𝟙 U := by
  have e1 : ∀ (t : U ⟶ H), lift t (𝟙 U) ≫ ModObj.smul (M := H) (X := U) = t • (𝟙 U) :=
    fun t => (Hom.smul_def U t _).symm
  rw [e1, MonObj.comp_one]
  simpa using one_smul (U ⟶ H) (𝟙 U)

private lemma exists_algHom_ker {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Module.Finite k A] (p : Ideal A) [p.IsPrime] : ∃ ψ : A →ₐ[k] k, RingHom.ker ψ = p := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  haveI : p.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  haveI : Module.Finite k (A ⧸ p) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ k p).toLinearMap
    Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral k (A ⧸ p) := Algebra.IsIntegral.of_finite k _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ p)
  let e : k ≃ₐ[k] (A ⧸ p) := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ p)) hb
  refine ⟨(e.symm : (A ⧸ p) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k p), ?_⟩
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

private lemma kpt_w {k A : Type u} [Field k] [CommRing A] [Algebra k A] (ψ : A →ₐ[k] k) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      𝟙 (Spec (.of k)) := by
  rw [← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of k)
  ext x
  simp

/-- The `k`-point of `Spec A` given by a `k`-algebra map `A → k`. -/
private noncomputable def kpt {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (ψ : A →ₐ[k] k) :
    𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of A)).asOver (Spec (.of k)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (by
    have := kpt_w ψ
    simp only [OverClass.asOver_hom, specOverSpec_over]
    exact this)

private lemma kpt_left_closedPoint {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (ψ : A →ₐ[k] k) (p : PrimeSpectrum A) (hp : p.asIdeal = RingHom.ker ψ) :
    (kpt ψ).left (IsLocalRing.closedPoint k) = p := by
  apply PrimeSpectrum.ext
  rw [hp]
  show (PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k)).asIdeal = _
  ext x
  simp [PrimeSpectrum.comap, IsLocalRing.closedPoint, RingHom.ker]

private lemma exists_kpt_eq {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (e : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of A)).asOver (Spec (.of k))) :
    ∃ ψ : A →ₐ[k] k, e = kpt ψ := by
  have hw := Over.w e
  simp only [OverClass.asOver_hom, specOverSpec_over] at hw
  have hpre : e.left = Spec.map (Spec.preimage (e.left : Spec (.of k) ⟶ Spec (.of A))) :=
    (Spec.map_preimage _).symm
  set q := Spec.preimage (e.left : Spec (.of k) ⟶ Spec (.of A)) with hq
  have h1 : CommRingCat.ofHom (algebraMap k A) ≫ q = 𝟙 (CommRingCat.of k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hpre, Spec.map_id]
    exact hw
  refine ⟨{ q.hom with commutes' := fun c => ?_ }, ?_⟩
  · have := congrArg (fun f => f.hom c) h1
    simpa using this
  · apply Over.OverMorphism.ext
    show e.left = _
    rw [hpre]
    rfl

private lemma finite_algHom {k N : Type*} [Field k] [AddCommGroup N] [Finite N] :
    Finite (AddMonoidAlgebra k N →ₐ[k] k) := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  let n := Fintype.card N
  have hn : 0 < n := Fintype.card_pos
  let S : Finset k := Polynomial.nthRootsFinset n (1 : k)
  let F : (AddMonoidAlgebra k N →ₐ[k] k) → (N → S) := fun ψ a =>
    ⟨ψ (AddMonoidAlgebra.single a 1), by
      rw [Polynomial.mem_nthRootsFinset hn]
      have : (AddMonoidAlgebra.single a (1:k)) ^ n = 1 := by
        rw [AddMonoidAlgebra.single_pow]
        simp [n, AddMonoidAlgebra.one_def]
      rw [← map_pow, this, map_one]⟩
  refine Finite.of_injective F ?_
  intro ψ₁ ψ₂ h
  apply AlgHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of a =>
    have := congrFun h a
    simpa [F] using congrArg Subtype.val this
  | add f g hf hg => simp [hf, hg]
  | smul c f hf => simp [hf]

private lemma eq_lift_snd_of_fst_mem_range {T H A : Scheme.{u}} (f : H ⟶ T) (g : A ⟶ T)
    (e : T ⟶ H) (he : e ≫ f = 𝟙 T) (y : ↑(pullback f g))
    (hy : (pullback.fst f g) y ∈ Set.range e) :
    y = (pullback.lift (g ≫ e) (𝟙 A) (by simp [he]) : A ⟶ pullback f g)
      ((pullback.snd f g) y) := by
  set q : A ⟶ pullback f g := pullback.lift (g ≫ e) (𝟙 A) (by simp [he]) with hq
  have hr : y ∈ Set.range (pullback.snd e (pullback.fst f g)) := by
    rw [Scheme.Pullback.range_snd]
    exact hy
  obtain ⟨z, rfl⟩ := hr
  have h1 : pullback.snd e (pullback.fst f g) ≫ pullback.fst f g =
      pullback.fst e (pullback.fst f g) ≫ e := (pullback.condition).symm
  have key : pullback.snd e (pullback.fst f g) =
      (pullback.snd e (pullback.fst f g) ≫ pullback.snd f g) ≫ q := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hq, pullback.lift_fst]
      rw [← pullback.condition_assoc, ← Category.assoc (pullback.snd e _) (pullback.fst f g), h1,
        Category.assoc, reassoc_of% he]
    · simp [hq]
  conv_lhs => rw [key]
  rfl

private lemma exists_modObj_of_mono {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {H U W : C} [MonObj H] [ModObj H U]
    (ι : W ⟶ U) [Mono ι] (s : H ⊗ W ⟶ W) (hs : s ≫ ι = (H ◁ ι) ≫ ModObj.smul (M := H) (X := U)) :
    ∃ _ : ModObj H W, IsModHom H ι := by
  letI inst : ModObj H W := ⟨s, ?_, ?_⟩
  · exact ⟨inst, ⟨hs⟩⟩
  · rw [← cancel_mono ι]
    simp only [Category.assoc]
    simp
    rw [hs, ← whisker_exchange_assoc]
    simp
  · rw [← cancel_mono ι]
    simp
    rw [hs, ← whisker_exchange_assoc]
    rw [← whiskerLeft_comp_assoc, hs]
    simp [associator_naturality_right_assoc]

private lemma restrict_smul_exists {T : Scheme.{u}} {H U W : Over T} [MonObj H] [ModObj H U]
    (hpt : ∀ p : H.left, ∃ e : 𝟙_ (Over T) ⟶ H, p ∈ Set.range e.left)
    (ι : W.left ⟶ U.left) [IsOpenImmersion ι] (hι : ι ≫ U.hom = W.hom)
    (g' : Γ(U.left, ⊤)) (hX : Set.range ι = (U.left.basicOpen g' : Set U.left))
    (hinv : ∀ e : 𝟙_ (Over T) ⟶ H,
      (lift (toUnit U ≫ e) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop g' = g') :
    ∃ _ : ModObj H W, IsModHom H (Over.homMk ι hι) := by
  have : Mono (Over.homMk ι hι : W ⟶ U) := Over.mono_of_mono_left _
  set ι' : W ⟶ U := Over.homMk ι hι with hι'
  let Φ : (H ⊗ W).left ⟶ U.left :=
    (H ◁ ι').left ≫ (ModObj.smul (M := H) (X := U)).left
  have hrange : Set.range Φ ⊆ Set.range ι := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨e, hye⟩ := hpt ((fst H W).left y)
    have he : e.left ≫ H.hom = 𝟙 T := Over.w e
    have hq := eq_lift_snd_of_fst_mem_range H.hom W.hom e.left he y hye
    have key : (lift (toUnit W ≫ e) (𝟙 W)).left ≫ Φ =
        ι ≫ (lift (toUnit U ≫ e) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left := by
      have h1 : lift (toUnit W ≫ e) (𝟙 W) ≫ H ◁ ι' = ι' ≫ lift (toUnit U ≫ e) (𝟙 U) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have h2 : (lift (toUnit W ≫ e) (𝟙 W) ≫ (H ◁ ι' ≫ ModObj.smul (M := H) (X := U))).left =
          (ι' ≫ (lift (toUnit U ≫ e) (𝟙 U) ≫ ModObj.smul (M := H) (X := U))).left := by
        rw [← Category.assoc, h1, Category.assoc]
      exact h2
    have hΦ : Φ y = (lift (toUnit U ≫ e) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left
        (ι ((snd H W).left y)) := by
      conv_lhs => rw [hq]
      exact congrArg (fun f => f ((snd H W).left y)) key
    rw [hΦ, hX]
    have hx : ι ((snd H W).left y) ∈ (U.left.basicOpen g' : Set U.left) := by
      rw [← hX]; exact ⟨_, rfl⟩
    have h4 : (lift (toUnit U ≫ e) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left ⁻¹ᵁ
        U.left.basicOpen g' = U.left.basicOpen g' := by
      rw [Scheme.preimage_basicOpen]
      congr 1
      exact hinv e
    have h5 : ι ((snd H W).left y) ∈ (lift (toUnit U ≫ e) (𝟙 U) ≫
        ModObj.smul (M := H) (X := U)).left ⁻¹ᵁ U.left.basicOpen g' := by
      rw [h4]; exact hx
    exact h5
  let sl : (H ⊗ W).left ⟶ W.left := IsOpenImmersion.lift ι Φ hrange
  have hsl : sl ≫ ι = Φ := IsOpenImmersion.lift_fac ι Φ hrange
  have hw : sl ≫ W.hom = (H ⊗ W).hom := by
    rw [← hι, ← Category.assoc, hsl]
    simp only [Φ, Category.assoc]
    rw [Over.w (ModObj.smul (M := H) (X := U))]
    exact Over.w (H ◁ ι')
  let s : H ⊗ W ⟶ W := Over.homMk sl hw
  exact exists_modObj_of_mono ι' s (Over.OverMorphism.ext hsl)

private lemma orbit_fixed {C : Type*} [Category C] [CartesianMonoidalCategory C] {H U : C}
    [MonObj H] [ModObj H U] (w : 𝟙_ C ⟶ U)
    (hw : lift (𝟙 H) (toUnit H ≫ w) ≫ ModObj.smul (M := H) (X := U) = toUnit H ≫ w)
    (h : 𝟙_ C ⟶ H) :
    w ≫ (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)) = w := by
  have h1 : w ≫ lift (toUnit U ≫ h) (𝟙 U) = lift h w := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [toUnit_unique (w ≫ toUnit U) (𝟙 _)]
    · simp
  have h3 : h ≫ lift (𝟙 H) (toUnit H ≫ w) = lift h w := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [toUnit_unique (h ≫ toUnit H) (𝟙 _)]
  have h2 := congrArg (fun x => h ≫ x) hw
  simp only [← Category.assoc, h3] at h2
  rw [← Category.assoc, h1, h2]
  simp [toUnit_unique (h ≫ toUnit H) (𝟙 _)]

private lemma orbitRing_mul {T : Scheme.{u}} {H U : Over T} [GrpObj H] [ModObj H U]
    (h h₀ : 𝟙_ (Over T) ⟶ H) (x : Γ(U.left, ⊤)) :
    (lift (toUnit U ≫ (h₀ * h)) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop x =
      (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop
        ((lift (toUnit U ≫ h₀) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop x) := by
  rw [orbit_mul h h₀, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

private lemma orbitRing_one {T : Scheme.{u}} {H U : Over T} [GrpObj H] [ModObj H U]
    (x : Γ(U.left, ⊤)) :
    (lift (toUnit U ≫ (1 : 𝟙_ (Over T) ⟶ H)) (𝟙 U) ≫
      ModObj.smul (M := H) (X := U)).left.appTop x = x := by
  rw [orbit_one]
  rfl

private lemma norm_invariant {T : Scheme.{u}} {H U : Over T} [GrpObj H] [ModObj H U]
    [Finite (𝟙_ (Over T) ⟶ H)] (g : Γ(U.left, ⊤)) (h₀ : 𝟙_ (Over T) ⟶ H) :
    (lift (toUnit U ≫ h₀) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop
      (∏ᶠ h : 𝟙_ (Over T) ⟶ H,
        (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop g) =
      ∏ᶠ h : 𝟙_ (Over T) ⟶ H,
        (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop g := by
  haveI := Fintype.ofFinite (𝟙_ (Over T) ⟶ H)
  rw [finprod_eq_prod_of_fintype, map_prod]
  refine Fintype.prod_equiv (Equiv.mulRight h₀) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulRight]
  exact (orbitRing_mul h₀ h g).symm

private lemma norm_mem_basicOpen {T : Scheme.{u}} {H U : Over T} [GrpObj H] [ModObj H U]
    [Finite (𝟙_ (Over T) ⟶ H)] (g : Γ(U.left, ⊤)) (x : U.left)
    (hx : ∀ h : 𝟙_ (Over T) ⟶ H,
      (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left x = x)
    (hg : x ∈ U.left.basicOpen g) :
    x ∈ U.left.basicOpen
      (∏ᶠ h : 𝟙_ (Over T) ⟶ H,
        (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop g) := by
  haveI := Fintype.ofFinite (𝟙_ (Over T) ⟶ H)
  rw [finprod_eq_prod_of_fintype]
  refine Finset.prod_induction _ (fun r => x ∈ U.left.basicOpen r) ?_ ?_ ?_
  · intro a b ha hb
    rw [Scheme.basicOpen_mul]
    exact ⟨ha, hb⟩
  · simp
  · intro h _
    have this : (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left ⁻¹ᵁ
        U.left.basicOpen g = U.left.basicOpen
          ((lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop g) :=
      Scheme.preimage_basicOpen _ g
    have hh : x ∈ (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left ⁻¹ᵁ
        U.left.basicOpen g := by
      show (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left x ∈
        U.left.basicOpen g
      rwa [hx h]
    beta_reduce
    rw [← this]
    exact hh

private lemma norm_basicOpen_le {T : Scheme.{u}} {H U : Over T} [GrpObj H] [ModObj H U]
    [Finite (𝟙_ (Over T) ⟶ H)] (g : Γ(U.left, ⊤)) :
    U.left.basicOpen
      (∏ᶠ h : 𝟙_ (Over T) ⟶ H,
        (lift (toUnit U ≫ h) (𝟙 U) ≫ ModObj.smul (M := H) (X := U)).left.appTop g) ≤
      U.left.basicOpen g := by
  haveI := Fintype.ofFinite (𝟙_ (Over T) ⟶ H)
  classical
  rw [finprod_eq_prod_of_fintype, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 1),
    Scheme.basicOpen_mul]
  refine inf_le_of_left_le ?_
  rw [orbitRing_one]

private lemma exists_kpoint_mem_range {k : Type u} [Field k] [IsAlgClosed k] {N : Type u}
    [AddCommGroup N] [Finite N]
    (p : ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))).left) :
    ∃ e : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      p ∈ Set.range e.left := by
  have hp : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨ψ, hψ⟩ := exists_algHom_ker (k := k) p.asIdeal
  exact ⟨kpt ψ, IsLocalRing.closedPoint k, kpt_left_closedPoint ψ p hψ.symm⟩

private lemma finite_kpoints {k : Type u} [Field k] {N : Type u} [AddCommGroup N] [Finite N] :
    Finite
      (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) := by
  haveI := finite_algHom (k := k) (N := N)
  refine Finite.of_surjective (fun ψ : AddMonoidAlgebra k N →ₐ[k] k => kpt ψ) ?_
  intro e
  obtain ⟨ψ, hψ⟩ := exists_kpt_eq e
  exact ⟨ψ, hψ.symm⟩

/-- A fixed `k`-point of `U` lying in the range of an equivariant open immersion `W ⟶ U` lifts to
a fixed `k`-point of `W`. -/
theorem exists_fixed_lift_of_range {k : Type u} [Field k] {H U W : Over (Spec (.of k))} [MonObj H]
    [ModObj H U] [ModObj H W] (ι : W ⟶ U) [Mono ι] [IsOpenImmersion ι.left] [IsModHom H ι]
    (w' : 𝟙_ (Over (Spec (.of k))) ⟶ U)
    (hfix : lift (𝟙 H) (toUnit H ≫ w') ≫ ModObj.smul (M := H) (X := U) = toUnit H ≫ w')
    (hw : Set.range w'.left ⊆ Set.range ι.left) :
    ∃ w'' : 𝟙_ (Over (Spec (.of k))) ⟶ W, w'' ≫ ι = w' ∧
      lift (𝟙 H) (toUnit H ≫ w'') ≫ ModObj.smul (M := H) (X := W) = toUnit H ≫ w'' := by
  let w''l : (𝟙_ (Over (Spec (.of k)))).left ⟶ W.left := IsOpenImmersion.lift ι.left w'.left hw
  have hw'' : w''l ≫ ι.left = w'.left := IsOpenImmersion.lift_fac _ _ hw
  have hover : w''l ≫ W.hom = (𝟙_ (Over (Spec (.of k)))).hom := by
    rw [← Over.w ι, ← Category.assoc, hw'']
    exact Over.w w'
  let w'' : 𝟙_ (Over (Spec (.of k))) ⟶ W := Over.homMk w''l hover
  have h1 : w'' ≫ ι = w' := Over.OverMorphism.ext hw''
  refine ⟨w'', h1, ?_⟩
  have hs : ModObj.smul (M := H) (X := W) ≫ ι = (H ◁ ι) ≫ ModObj.smul (M := H) (X := U) :=
    IsModHom.smul_hom (A := H) (f := ι)
  have hl : lift (𝟙 H) (toUnit H ≫ w'') ≫ H ◁ ι = lift (𝟙 H) (toUnit H ≫ w') := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [h1]
  apply (cancel_mono ι).1
  have e1 : (lift (𝟙 H) (toUnit H ≫ w'') ≫ ModObj.smul (M := H) (X := W)) ≫ ι =
      lift (𝟙 H) (toUnit H ≫ w'') ≫ (ModObj.smul (M := H) (X := W) ≫ ι) :=
    Category.assoc _ _ _
  rw [e1, hs, ← Category.assoc (lift (𝟙 H) (toUnit H ≫ w'')) (H ◁ ι), hl, hfix,
    Category.assoc (toUnit H) w'' ι, h1]

end Aux

/-- **Shrinking an equivariant chart neighbourhood.** Let `c` be an equivariant chart
neighbourhood of `w` for the action of `H = Spec k[N]`, and let `g ∈ 𝒪(S̃)` not vanish at `w̃`.
Then `g' = ∏_{h ∈ H} ρ_h(g)` is `H`-invariant and does not vanish at `w̃`, `D(g') ⊆ D(g)`, the
open `D(g')` is `H`-stable, and the data `(D(g'), ξ|_{D(g')}, w̃, V, u, Q, θ, m, ψ₀|_{D(g')})`
satisfy the conditions of an equivariant chart neighbourhood of `w`. -/
@[mmp "lem_tzn1_qt_equivariant_chart_shrink"]
public theorem EquivariantChartNeighborhood.exists_restrict_basicOpen_finprod {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N]
    {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    {DS : S.IdealSheafData} {w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)}
    (c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w)
    (g : Γ(c.U, ⊤)) (hg : c.w'.left (IsLocalRing.closedPoint k) ∈ c.U.basicOpen g) :
    let H := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    let ρ : (𝟙_ (Over (Spec (.of k))) ⟶ H) → Γ(c.U, ⊤) → Γ(c.U, ⊤) := fun h ↦
      (lift (toUnit _ ≫ h) (𝟙 _) ≫
        ModObj.smul (M := H) (X := Over.mk (c.φ ≫ f ≫ sB))).left.appTop
    let g' : Γ(c.U, ⊤) := ∏ᶠ h, ρ h g
    let X : c.U.Opens := c.U.basicOpen g'
    (∀ h, ρ h g' = g') ∧ c.w'.left (IsLocalRing.closedPoint k) ∈ X ∧
      X ≤ c.U.basicOpen g ∧
      IsAffine X.toScheme ∧ IsIntegral X.toScheme ∧
      Etale (X.ι ≫ c.φ) ∧ Etale (X.ι ≫ c.ψ) ∧
      DS.comap (X.ι ≫ c.φ) = ((monoidToricBoundary k c.Q).comap
        ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))).comap
        (X.ι ≫ c.ψ) ∧
      ∃ (_ : ModObj H (Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))),
        IsModHom H (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
          (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι) ∧
        IsModHom H (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
          (V := Over.mk (f ≫ sB)) (X.ι ≫ c.φ)) ∧
        ∃ w'' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB),
          w'' ≫ Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
            (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι = c.w' ∧
          lift (𝟙 H) (toUnit H ≫ w'') ≫
              ModObj.smul (M := H) (X := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB)) =
            toUnit H ≫ w'' ∧
          w'' ≫ Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
            (V := Over.mk (f ≫ sB)) (X.ι ≫ c.φ) = w := by
  intro H ρ g' X
  haveI : Finite (𝟙_ (Over (Spec (.of k))) ⟶ H) := finite_kpoints
  have hinv : ∀ h, ρ h g' = g' := fun h => norm_invariant (U := Over.mk (c.φ ≫ f ≫ sB)) g h
  have hfix : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ H,
      (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 _) ≫
        ModObj.smul (M := H) (X := Over.mk (c.φ ≫ f ≫ sB))).left
        (c.w'.left (IsLocalRing.closedPoint k)) = c.w'.left (IsLocalRing.closedPoint k) := by
    intro h
    have := orbit_fixed (U := Over.mk (c.φ ≫ f ≫ sB)) c.w' c.isFixed h
    exact congrArg (fun m => m.left (IsLocalRing.closedPoint k)) this
  have hmem : c.w'.left (IsLocalRing.closedPoint k) ∈ X :=
    norm_mem_basicOpen (U := Over.mk (c.φ ≫ f ≫ sB)) g _ hfix hg
  have hle : X ≤ c.U.basicOpen g := norm_basicOpen_le (U := Over.mk (c.φ ≫ f ≫ sB)) g
  have hrange : Set.range X.ι = (X : Set c.U) := Scheme.Opens.range_ι X
  haveI : IsAffine X.toScheme := (isAffineOpen_top c.U).basicOpen g'
  haveI : Nonempty X := ⟨⟨_, hmem⟩⟩
  haveI := c.etale_φ
  haveI := c.etale_ψ
  have hι : X.ι ≫ (c.φ ≫ f ≫ sB) = (X.ι ≫ c.φ) ≫ f ≫ sB := (Category.assoc _ _ _).symm
  obtain ⟨inst, hmod⟩ := restrict_smul_exists (H := H) (U := Over.mk (c.φ ≫ f ≫ sB))
    (W := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB)) exists_kpoint_mem_range X.ι hι g' hrange
    hinv
  refine ⟨hinv, hmem, hle, inferInstance, isIntegral_of_isOpenImmersion X.ι, inferInstance,
    inferInstance, ?_, inst, hmod, ?_, ?_⟩
  · exact (Scheme.IdealSheafData.comap_comp DS X.ι c.φ).trans
      ((congrArg (fun I => I.comap X.ι) c.comap_eq).trans
        (Scheme.IdealSheafData.comap_comp _ X.ι c.ψ).symm)
  · haveI := hmod
    haveI := c.isModHom
    exact inferInstanceAs (IsModHom H
      (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB)) (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι hι ≫
      Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ))
  · have hu : ∀ t : PrimeSpectrum k, t = IsLocalRing.closedPoint k := fun t => Subsingleton.elim _ _
    haveI := hmod
    haveI : Mono (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
        (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι hι) := Over.mono_of_mono_left _
    haveI : IsOpenImmersion (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
        (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι hι).left := inferInstanceAs (IsOpenImmersion X.ι)
    obtain ⟨w'', h1, hfx⟩ := exists_fixed_lift_of_range (H := H)
      (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB)) (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι hι)
      c.w' c.isFixed (by
        rintro _ ⟨t, rfl⟩
        change c.w'.left t ∈ Set.range X.ι
        rw [hrange, hu t]
        exact hmem)
    refine ⟨w'', h1, hfx, ?_⟩
    · show w'' ≫ (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
        (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι hι ≫ Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB))
          (V := Over.mk (f ≫ sB)) c.φ) = w
      rw [← Category.assoc, h1]
      exact c.w'_comp

end MMP
