module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStepGlue
public import MMP.AlgebraicGeometry.GoodQuotient.Basis
import all MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStepChart
import all MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantAlgebra

/-!
# Good quotients of cobordant blow-ups

Let `k` be an algebraically closed field of characteristic zero, let `(B, D_B)` be an SNC base over
`k` (`IsSNCBase`), and let `(W_n, T_n) → ⋯ → (W_0, 1)` be a cobordant sequence
(`CobordantSequence`) on a `B`-scheme `W_0` of finite type over `k`, where the torus `T_n = 𝔾ₘⁿ`
acts on `W_n`. Let `π : W_n → Y` be a good quotient (`IsGoodQuotient`) of `W_n` by `T_n`. Let `K`
be an ideal sheaf on `W_n` and `d` a natural number such that the ideal of sections
`J_e = weightedSectionIdeal K d e` of weight `e` of `K^{1/d}` is `T_n`-stable for every `e`. Let
`σ : W_{n+1} → W_n` be a cobordant blow-up (`IsCobordantBlowup`) along `K^{1/d}` with exceptional
coordinate `s ∈ Γ(W_{n+1}, 𝒪)`, and let `T_{n+1} = T_n × 𝔾ₘ` act on `W_{n+1}` so that `σ` is
equivariant along the projection `T_{n+1} → T_n` and `s` has weight `-1` for the last factor `𝔾ₘ`.
Let `𝒜 = ⨁_e 𝒜_e` be a graded `𝒪_Y`-algebra whose sections `𝒜_e(V)` over an affine open `V ⊆ Y` are
identified with the `T_n`-invariant sections of `J_e` over `π⁻¹(V)`.

Write `Proj_Y 𝒜` for the relative `Proj` of `𝒜` over `Y`. For an affine open `V ⊆ Y` and
`h ∈ 𝒜_E(V)` with `E > 0`, write `σ^* h = y s^E`, let `D(h)` be the open of `W_{n+1}` where `y`
does not vanish, and let `D_+(h)` be the basic open of `h` in `Proj_Y 𝒜`. Let `(𝒜(V)_h)_0` be the
degree-zero part of the homogeneous localization of `𝒜(V)` at `h`; it is identified with the ring
`𝒪(D(h))_0` of `T_{n+1}`-invariant functions on `D(h)`. Let `π_h : D(h) → D_+(h)` be the morphism
given by the inclusion `(𝒜(V)_h)_0 = 𝒪(D(h))_0 ⊆ 𝒪(D(h))`; these morphisms glue to a morphism
`π_{n+1} : W_{n+1} → Proj_Y 𝒜`.

Then `π_{n+1}` is a good quotient of `W_{n+1}` by `T_{n+1}`; in particular it is affine. Each
`D(h)` is `T_{n+1}`-stable, the `D(h)` cover `W_{n+1}`, and the opens `D_+(h)` form a basis of
`Proj_Y 𝒜` with `π_{n+1}⁻¹(D_+(h)) = D(h)` affine.

## Main results

* `IsGoodQuotient.isGoodQuotient_of_glue_localQuotientMaps`: every morphism `W_{n+1} ⟶ Proj_Y 𝒜`
  restricting to `π_h` on `D(h)` for every `h` is a good quotient of `W_{n+1}` by `T_{n+1}`, for
  every commutative monoid `M'` and every isomorphism of monoid objects `Spec k[M'] ≅ T_{n+1}`.

## Implementation notes

* The morphism `π_{n+1}` is taken to be any morphism `W_{n+1} ⟶ Proj_Y 𝒜` restricting to `π_h` on
  every `D(h)`; such a morphism is unique, so it is the morphism obtained by gluing the `π_h`.
* A good quotient (`IsGoodQuotient`) is affine by definition, so the affineness of `π_{n+1}` is
  part of its being a good quotient.
* The good-quotient property is asserted for every isomorphism of monoid objects
  `φ' : Spec k[M'] ≅ T_{n+1}` (for instance `M' = ℤⁿ⁺¹`), where `Spec k[M']` acts on `W_{n+1}`
  through `φ'` and the action of `T_{n+1}` on `W_{n+1}`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite Limits

universe u

namespace MMP

section GoodAux

/-- Two morphisms into `R` agree on an open `Q` of the source mapping into an affine open `Dp`
as soon as they induce the same map `Γ(R, Dp) ⟶ Γ(P, Q)`. -/
private theorem opens_ι_comp_ext {P R : Scheme.{u}} {f g : P ⟶ R} {Dp : R.Opens}
    (hDp : IsAffineOpen Dp) (Q : P.Opens) (hf : Q ≤ f ⁻¹ᵁ Dp) (hg : Q ≤ g ⁻¹ᵁ Dp)
    (h : Scheme.Hom.appLE f Dp Q hf = Scheme.Hom.appLE g Dp Q hg) : Q.ι ≫ f = Q.ι ≫ g := by
  have e1 := Scheme.Opens.toSpecΓ_SpecMap_appLE f Dp Q hf
  have e2 := Scheme.Opens.toSpecΓ_SpecMap_appLE g Dp Q hg
  rw [h] at e1
  haveI : IsIso Dp.toSpecΓ := by
    have : Dp.toSpecΓ = hDp.isoSpec.hom :=
      (hDp.isoSpec.comp_inv_eq.1 hDp.toSpecΓ_isoSpec_inv).trans (Category.id_comp _)
    rw [this]
    infer_instance
  have : Scheme.Hom.resLE f Dp Q hf = Scheme.Hom.resLE g Dp Q hg := by
    rw [← cancel_mono Dp.toSpecΓ, ← e1, ← e2]
  rw [← Scheme.Hom.resLE_comp_ι f hf, ← Scheme.Hom.resLE_comp_ι g hg, this]

/-- If `π'` restricts on an affine open `D` to `Spec ψ` followed by an open immersion onto the
affine open `Dp`, then `π'^* : Γ(R, Dp) → Γ(X', D)` is `ψ` up to a ring isomorphism. -/
private theorem exists_ringEquiv_appLE {X' R : Scheme.{u}} {A : Type u} [CommRing A]
    {π' : X' ⟶ R} {Dp : R.Opens} (hDp : IsAffineOpen Dp) {D : X'.Opens} (hD : IsAffineOpen D)
    (hDD : D ≤ π' ⁻¹ᵁ Dp) (ψ : A →+* Γ(X', D)) (j : Spec (.of A) ⟶ R) [IsOpenImmersion j]
    (hj : j.opensRange = Dp)
    (h : D.ι ≫ π' = D.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ j) :
    ∃ Φ : Γ(R, Dp) ≃+* A, ∀ z, Scheme.Hom.appLE π' Dp D hDD z = ψ (Φ z) := by
  have hrange : Set.range j = Set.range Dp.ι := by
    rw [Scheme.Opens.range_ι, ← hj]
    rfl
  let κ : Spec (.of A) ≅ Dp.toScheme := IsOpenImmersion.isoOfRangeEq j Dp.ι hrange
  have hκ : κ.hom ≫ Dp.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j Dp.ι hrange
  have e := Scheme.Opens.toSpecΓ_SpecMap_appLE π' Dp D hDD
  haveI : IsIso Dp.toSpecΓ := by
    have : Dp.toSpecΓ = hDp.isoSpec.hom :=
      (hDp.isoSpec.comp_inv_eq.1 hDp.toSpecΓ_isoSpec_inv).trans (Category.id_comp _)
    rw [this]
    infer_instance
  haveI : IsIso D.toSpecΓ := by
    have : D.toSpecΓ = hD.isoSpec.hom :=
      (hD.isoSpec.comp_inv_eq.1 hD.toSpecΓ_isoSpec_inv).trans (Category.id_comp _)
    rw [this]
    infer_instance
  have h1 : Scheme.Hom.resLE π' Dp D hDD =
      D.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ κ.hom := by
    rw [← cancel_mono Dp.ι, Scheme.Hom.resLE_comp_ι, h, ← hκ]
    simp only [Category.assoc]
  have h2 : Spec.map (Scheme.Hom.appLE π' Dp D hDD) =
      Spec.map (CommRingCat.ofHom ψ) ≫ (κ.hom ≫ Dp.toSpecΓ) := by
    rw [← cancel_epi D.toSpecΓ, e, h1]
    simp only [Category.assoc]
  let ν : Spec (.of A) ≅ Spec Γ(R, Dp) := κ ≪≫ asIso Dp.toSpecΓ
  let Φi : op (CommRingCat.of A) ≅ op Γ(R, Dp) := Spec.fullyFaithful.preimageIso ν
  have hΦi : Spec.map Φi.hom.unop = ν.hom := Spec.fullyFaithful.map_preimage ν.hom
  refine ⟨Φi.unop.commRingCatIsoToRingEquiv, fun z => ?_⟩
  have h3 : Scheme.Hom.appLE π' Dp D hDD = Φi.hom.unop ≫ CommRingCat.ofHom ψ := by
    apply Spec.map_injective
    rw [h2, Spec.map_comp, hΦi]
    rfl
  exact congr($h3 z)

private theorem res_res' {P : Scheme.{u}} {O₁ O₂ O₃ : P.Opens} (h₁₂ : O₁ ≤ O₂) (h₂₃ : O₂ ≤ O₃)
    (z : Γ(P, O₃)) :
    P.presheaf.map (homOfLE h₁₂).op (P.presheaf.map (homOfLE h₂₃).op z) =
      P.presheaf.map (homOfLE (h₁₂.trans h₂₃)).op z := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- An invariant section of a stable open has the same two pull-backs on the open. -/
private theorem appLE_eq_of_QH {P Q : Scheme.{u}} (a pr : P ⟶ Q) {O : Q.Opens}
    (hst : a ⁻¹ᵁ O = pr ⁻¹ᵁ O) (w : Γ(Q, O)) (hw : QH a pr 1 O w) :
    Scheme.Hom.appLE a O (a ⁻¹ᵁ O) le_rfl w = Scheme.Hom.appLE pr O (a ⁻¹ᵁ O) hst.le w := by
  have hle : a ⁻¹ᵁ O ≤ a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O := le_inf le_rfl hst.le
  unfold QH at hw
  have h := congrArg (P.presheaf.map (homOfLE hle).op) hw
  simp only [map_mul, map_one, one_mul] at h
  rw [res_res', res_res'] at h
  exact h

/-- The condition of being a good quotient over an open `B` of the target. -/
private def GoodAt {X' Y' P : Scheme.{u}} (π' : X' ⟶ Y') (a pr : P ⟶ X') (B : Y'.Opens) : Prop :=
  IsAffineOpen B ∧ IsAffineOpen (π' ⁻¹ᵁ B) ∧ a ⁻¹ᵁ (π' ⁻¹ᵁ B) = pr ⁻¹ᵁ (π' ⁻¹ᵁ B) ∧
    Function.Injective (π'.app B) ∧
    ∀ s : Γ(X', π' ⁻¹ᵁ B), s ∈ Set.range (π'.app B) ↔ QH a pr 1 (π' ⁻¹ᵁ B) s

private theorem comp_eq_of_goodAt {X' Y' P : Scheme.{u}} (π' : X' ⟶ Y') (a pr : P ⟶ X')
    (𝓑 : Set Y'.Opens) (h𝓑 : TopologicalSpace.Opens.IsBasis 𝓑)
    (hg : ∀ B ∈ 𝓑, GoodAt π' a pr B) : a ≫ π' = pr ≫ π' := by
  let D : {B // B ∈ 𝓑} → P.Opens := fun i ↦ a ⁻¹ᵁ (π' ⁻¹ᵁ i.1)
  let 𝒰 : P.OpenCover := Scheme.Cover.mkOfCovers {B // B ∈ 𝓑} (fun j => (D j).toScheme)
    (fun j => (D j).ι) (fun x => by
      obtain ⟨B, hB, hxB, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 h𝓑
        (show π' (a x) ∈ (⊤ : Y'.Opens) from trivial)
      exact ⟨⟨B, hB⟩, ⟨x, hxB⟩, rfl⟩)
  refine 𝒰.hom_ext _ _ (fun j => ?_)
  obtain ⟨hBaff, -, hst, -, hrange⟩ := hg j.1 j.2
  have hf : D j ≤ (a ≫ π') ⁻¹ᵁ j.1 := le_rfl
  have hg' : D j ≤ (pr ≫ π') ⁻¹ᵁ j.1 := hst.le
  refine opens_ι_comp_ext hBaff (D j) hf hg' ?_
  ext z
  have e1 := congr($(Scheme.Hom.appLE_comp_appLE a π' j.1 (π' ⁻¹ᵁ j.1) (D j) le_rfl le_rfl) z)
  have e2 := congr($(Scheme.Hom.appLE_comp_appLE pr π' j.1 (π' ⁻¹ᵁ j.1) (D j) le_rfl hst.le) z)
  simp only [CommRingCat.comp_apply] at e1 e2
  rw [← e1, ← e2]
  have hs := congr($(Scheme.Hom.app_eq_appLE (U := j.1) π') z)
  have hQ := (hrange _).1 ⟨z, rfl⟩
  rw [hs] at hQ
  exact appLE_eq_of_QH a pr hst _ hQ

/-- A morphism that is given on an affine open `D = π'⁻¹ B` by the inclusion `ψ` of the invariant
sections, followed by a chart `Spec A ≅ B`, is a good quotient over `B`. -/
private theorem goodAt_of_chart {X' Y' P : Scheme.{u}} {A : Type u} [CommRing A] (π' : X' ⟶ Y')
    (a pr : P ⟶ X') {B : Y'.Opens} (hB : IsAffineOpen B) {D : X'.Opens} (hD : IsAffineOpen D)
    (hpre : π' ⁻¹ᵁ B = D) (hst : a ⁻¹ᵁ D = pr ⁻¹ᵁ D) (ψ : A →+* Γ(X', D))
    (hinj : Function.Injective ψ) (hrange : ∀ z, z ∈ Set.range ψ ↔ QH a pr 1 D z)
    (j : Spec (.of A) ⟶ Y') [IsOpenImmersion j] (hj : j.opensRange = B)
    (h : D.ι ≫ π' = D.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ j) :
    GoodAt π' a pr B := by
  subst hpre
  obtain ⟨Φ, hΦ⟩ := exists_ringEquiv_appLE hB hD le_rfl ψ j hj h
  have happ : ∀ z, π'.app B z = ψ (Φ z) := fun z => by
    rw [← hΦ z]
    exact congr($(Scheme.Hom.app_eq_appLE (U := B) π') z)
  refine ⟨hB, hD, hst, fun z₁ z₂ hz => ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [happ, happ] at hz
    exact Φ.injective (hinj hz)
  · rintro ⟨z, rfl⟩
    rw [happ]
    exact (hrange _).1 ⟨Φ z, rfl⟩
  · intro hs
    obtain ⟨b, rfl⟩ := (hrange _).2 hs
    exact ⟨Φ.symm b, by rw [happ, Φ.apply_symm_apply]⟩

/-- A point of `Proj 𝒜` lies in the basic open of a homogeneous element of positive degree,
inside any given open neighbourhood. -/
private theorem exists_homogeneous_basicOpen {σ₁ : Type u} {A : Type u} [CommRing A] [SetLike σ₁ A]
    [AddSubgroupClass σ₁ A] (𝒜 : ℕ → σ₁) [GradedRing 𝒜] (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (x : AlgebraicGeometry.Proj 𝒜) (hx : x ∈ U) :
    ∃ (f : A) (m : ℕ), f ∈ 𝒜 m ∧ 0 < m ∧ x ∈ Proj.basicOpen 𝒜 f ∧ Proj.basicOpen 𝒜 f ≤ U := by
  classical
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    (Proj.isBasis_basicOpen 𝒜) hx
  rw [Proj.basicOpen_eq_iSup_proj, TopologicalSpace.Opens.mem_iSup] at hxf
  obtain ⟨i, hi⟩ := hxf
  obtain ⟨g, hg, hgx⟩ := SetLike.not_le_iff_exists.1 x.not_irrelevant_le
  have hgx' : ∃ n, (DirectSum.decompose 𝒜 g n : A) ∉ x.asHomogeneousIdeal := by
    by_contra hcon
    exact hgx ((Ideal.IsHomogeneous.mem_iff 𝒜 x.asHomogeneousIdeal.isHomogeneous).2
      (fun i => by_contra fun h => hcon ⟨i, h⟩))
  obtain ⟨n, hn⟩ := hgx'
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 g).1 hg
    rw [GradedRing.proj_apply] at this
    apply hn
    rw [show (DirectSum.decompose 𝒜 g 0 : A) = 0 from this]
    exact zero_mem _
  refine ⟨GradedRing.proj 𝒜 i f * GradedRing.proj 𝒜 n g, i + n,
    SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _), Nat.add_pos_right _
      (Nat.pos_of_ne_zero hn0), ?_, ?_⟩
  · rw [Proj.basicOpen_mul]
    exact ⟨hi, (Proj.mem_basicOpen 𝒜 _ x).2 (by rw [GradedRing.proj_apply]; exact hn)⟩
  · rw [Proj.basicOpen_mul]
    exact inf_le_left.trans ((le_iSup (fun i => Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 i f)) i).trans
      (by rw [← Proj.basicOpen_eq_iSup_proj]; exact hfU))

/-- Invariance of a section does not change when the pair `(a, pr)` is precomposed with an
isomorphism. -/
private theorem QH_one_comp_iso {P P₂ Q : Scheme.{u}} (r : P₂ ≅ P) (a pr : P ⟶ Q) (O : Q.Opens)
    (z : Γ(Q, O)) : QH a pr 1 O z ↔ QH (r.hom ≫ a) (r.hom ≫ pr) 1 O z := by
  constructor
  · intro h
    have := QH.comp a pr r.hom h
    rwa [map_one] at this
  · intro h
    have := QH.comp (r.hom ≫ a) (r.hom ≫ pr) r.inv h
    simpa only [Iso.inv_hom_id_assoc, map_one] using this

/-- Invariant sections for an action of `Spec k[M]` are those with `QH a pr 1`. -/
private theorem mem_homogeneousSections_zero_iff {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (Xo : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Xo]
    (D : Xo.left.Opens) (z : Γ(Xo.left, D)) :
    z ∈ homogeneousSections (0 : M) Xo D ↔
      QH (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := Xo)).left
        (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Xo).left 1 D z := by
  have hc : (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Xo).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M 0)) = 1 := by
    rw [AddMonoidAlgebra.of'_apply, ← AddMonoidAlgebra.one_def, map_one]
    exact map_one _
  unfold homogeneousSections
  show _ = _ ↔ _
  unfold QH
  rw [hc]
  rfl

/-- A section of the weighted ideal of weight `E` pulls back to a multiple of `s ^ E`. -/
private theorem exists_mul_pow_eq_pullback {k : Type u} [Field k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} (K : X.IdealSheafData) (d : ℕ) (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (hcob : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p)),
      IsCobordantBlowup p K d σ s)
    (U : X.affineOpens) (E : ℕ) (g : Γ(X, U))
    (hg : g ∈ (weightedSectionIdeal K d (E : ℤ)).ideal U) :
    ∃ y : Γ(X', σ ⁻¹ᵁ U.1),
      y * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app U.1 g := by
  obtain ⟨_, hc⟩ := hcob
  obtain ⟨j, hj, hrange, hcomm, ⟨xT, hxT, hs⟩, -⟩ := hc.exists_chart U
  haveI := hj
  have hmem : (C g * T (-(E : ℤ)) : Γ(X, U)[T;T⁻¹]) ∈
      Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) :=
    Algebra.subset_adjoin (rees_C_T_mem K d U E g hg)
  let xh : Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) :=
    ⟨C g * T (-(E : ℤ)), hmem⟩
  refine ⟨qsc_θ (σ ⁻¹ᵁ U.1) j xh, ?_⟩
  have hx : xh * xT ^ E = algebraMap Γ(X, U) _ g * xT ^ 0 := by
    apply Subtype.ext
    show (C g * T (-(E : ℤ)) : Γ(X, U)[T;T⁻¹]) * (xT : Γ(X, U)[T;T⁻¹]) ^ E =
      C g * (xT : Γ(X, U)[T;T⁻¹]) ^ 0
    rw [hxT, T_pow, pow_zero, mul_one, mul_assoc, ← T_add]
    have : (-(E : ℤ) + (E : ℤ)) = 0 := by ring
    rw [this, T_zero]
  have := qsc_relation σ U s j hcomm xT hs xh g E 0 hx
  rwa [pow_zero, mul_one] at this

open Stacks.RelativeProj in
/-- The charts `D_+(h)`, for `h` homogeneous of positive degree over an affine open, form a basis
of the relative `Proj`. -/
private theorem isBasis_dplus (𝒮 : Situation.{u}) :
    TopologicalSpace.Opens.IsBasis {B : 𝒮.relativeProj.Opens | ∃ (V : 𝒮.base.affineOpens) (E : ℕ)
      (h : 𝒮.sectionPieces V.1 E), 0 < E ∧ B = 𝒮.relativeProjChart V ''ᵁ
        Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)} := by
  refine TopologicalSpace.Opens.isBasis_iff_nbhd.2 (fun {U x} hxU => ?_)
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := 𝒮.relativeProjToBase x) (U := ⊤) trivial
  let V : 𝒮.base.affineOpens := ⟨W, hW⟩
  haveI := 𝒮.isOpenImmersion_relativeProjChart V
  have hx : x ∈ (𝒮.relativeProjChart V).opensRange :=
    (𝒮.mem_opensRange_relativeProjChart V x).2 hxW
  obtain ⟨x₀, rfl⟩ := hx
  obtain ⟨f, m, hf, hm, hx₀, hfU⟩ := exists_homogeneous_basicOpen (𝒮.sectionRingGrading V.1)
    ((𝒮.relativeProjChart V) ⁻¹ᵁ U) x₀ hxU
  obtain ⟨h, hh⟩ := AddMonoidHom.mem_range.1 hf
  subst hh
  refine ⟨_, ⟨V, m, h, hm, rfl⟩, ⟨x₀, hx₀, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hfU hz

end GoodAux

/-- **Good quotient of a cobordant blow-up.** Let `π : X ⟶ Y` be a good quotient of the last
member `X` of a cobordant sequence by `T_n`, let `σ : X' ⟶ X` be a cobordant blow-up along
`K^{1/d}` with exceptional coordinate `s`, let `act'` be an action of `T_{n+1}` on `X'` lifting
that of `T_n` on `X`, and let `𝒜` be a graded algebra on `Y` whose sections are identified by `ι`
with the `T_n`-invariant sections of the ideals `J_e = weightedSectionIdeal K d e` of sections of
weight `e` of `K^{1/d}`. Let `π' : X' ⟶ Proj_Y 𝒜` be a morphism to the relative `Proj` of `𝒜` whose
restriction to the open `D(y)` where `y` does not vanish, for every `h ∈ 𝒜_E(V)` with `E > 0` and
`y s^E = σ^*(ι h)`, is the morphism `π_h : D(y) ⟶ D_+(h)` to the basic open of `h` given by the
inclusion `(𝒜(V)_h)_0 = 𝒪(D(y))_0 ⊆ 𝒪(D(y))`. Then `π'` is a good quotient (in particular an
affine morphism) of `X'` by `T_{n+1}`, acting through any presentation `φ' : Spec k[M'] ≅ T_{n+1}`.
-/
@[mmp "lem_tzn1_qt_tower_quotient_step_good"]
public theorem IsGoodQuotient.isGoodQuotient_of_glue_localQuotientMaps {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    [LocallyOfFiniteType (f ≫ sB)] [QuasiCompact (f ≫ sB)] {n : ℕ} {X : Scheme.{u}}
    {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s₀)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul)
    {Y : Scheme.{u}} {π : X ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk (fX ≫ sB)) M π)
    (K : X.IdealSheafData) (d : ℕ)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
      (Over.mk (σ ≫ fX ≫ sB)))
    (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ fX ≫ sB)), IsCobordantBlowup (fX ≫ sB) K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ fX ≫ sB))).left.appTop s)
    (𝒜 : SheafOfModules.GradedAlgebra.{u, u, u, u} Y.ringCatSheaf)
    (h₁ : ∀ (i j : ℤ) (V : Y.Opensᵒᵖ) (a : (𝒜.piece i).val.obj V)
      (b : (𝒜.piece j).val.obj V), (𝒜.mul i j).app V a b ≍ (𝒜.mul j i).app V b a)
    (h₂ : ∀ n < 0, IsZero (𝒜.piece n))
    (h₃ : ∀ n, (𝒜.piece n).IsQuasicoherent)
    (ι : ∀ (V : Y.Opens) (e : ℤ), (𝒜.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V))
    (hι : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (hO : IsAffineOpen (π ⁻¹ᵁ V)),
      let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
      let J : ℤ → Ideal Γ(X, U) := fun e ↦ (weightedSectionIdeal K d e).ideal U
      let R : M → AddSubgroup Γ(X, U) := fun χ ↦ homogeneousSections χ (Over.mk (fX ≫ sB)) U.1
      (∀ e : ℤ, Function.Injective (ι V e)) ∧
      (∀ e : ℕ, Set.range (ι V e) = (J e : Set Γ(X, U)) ∩ (R 0 : Set Γ(X, U))) ∧
      (∀ (e : ℤ) (x y : (𝒜.piece e).val.obj (op V)), ι V e (x + y) = ι V e x + ι V e y) ∧
      (∀ (e : ℤ) (r : Y.ringCatSheaf.obj.obj (op V)) (x : (𝒜.piece e).val.obj (op V)),
        ι V e (r • x) = π.app V r * ι V e x) ∧
      (∀ (i j : ℤ) (x : (𝒜.piece i).val.obj (op V)) (y : (𝒜.piece j).val.obj (op V)),
        ι V (i + j) ((𝒜.mul i j).app (op V) x y) = ι V i x * ι V j y) ∧
      ι V 0 (𝒜.one.eval (op V)) = 1 ∧
      (∀ (V' : Y.Opens) (_ : IsAffineOpen V') (h : V' ≤ V) (e : ℤ)
        (x : (𝒜.piece e).val.obj (op V)),
        ι V' e ((𝒜.piece e).val.map (homOfLE h).op x) =
          X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x))) :
    let 𝒮 : Stacks.RelativeProj.Situation.{u} := ⟨Y, 𝒜, h₁, h₂, h₃⟩
    let s' : ∀ V : Y.Opens, Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V) := fun V ↦ X'.presheaf.map (homOfLE le_top).op s
    -- `ψ` is the inclusion `(𝒜(V)_h)_0 = 𝒪(D(y))_0 ⊆ 𝒪(D(y))`: `ψ(a/h^n) · y^n = w` whenever
    -- `w s^{nE} = σ^*(ι a)`
    let IsInclusion : ∀ (V : Y.affineOpens) (E : ℕ) (h : (𝒜.piece E).val.obj (op V.1))
        (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
        (HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y)) → Prop :=
      fun V E h y ψ ↦
        ∀ (n : ℕ) (a : 𝒮.sectionPieces V.1 (n • E)) (w : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
          w * s' V.1 ^ (n • E) = σ.app (π ⁻¹ᵁ V.1) (ι V.1 (n • E : ℕ) a) →
          ψ (HomogeneousLocalization.Away.mk (𝒮.sectionRingGrading V.1)
              (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) n
              (DirectSum.of (𝒮.sectionPieces V.1) (n • E) a)
              (AddMonoidHom.mem_range.2 ⟨a, rfl⟩)) *
            X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op y ^ n =
          X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op w
    -- the morphism `π_h : D(y) ⟶ D_+(h) ⊆ Proj_Y 𝒜` of `ψ`
    let πh : ∀ (V : Y.affineOpens) (E : ℕ), 0 < E → ∀ (h : (𝒜.piece E).val.obj (op V.1))
        (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
        (HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y)) →
        ((X'.basicOpen y).toScheme ⟶ 𝒮.relativeProj) := fun V E hE h y ψ ↦
      (X'.basicOpen y).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)
          (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) hE ≫ 𝒮.relativeProjChart V
    -- `π'` restricts to `π_h` on every `D(h)`
    let IsGlued : (X' ⟶ 𝒮.relativeProj) → Prop := fun π' ↦
      ∀ (V : Y.affineOpens) (E : ℕ) (hE : 0 < E) (h : (𝒜.piece E).val.obj (op V.1))
        (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
        y * s' V.1 ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h) →
        ∀ ψ : HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
            (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y),
          IsInclusion V E h y ψ → (X'.basicOpen y).ι ≫ π' = πh V E hE h y ψ
    ∀ π' : X' ⟶ 𝒮.relativeProj, IsGlued π' →
      -- `π'` is a good quotient by `T_{n+1}`, for every presentation `Spec k[M'] ≅ T_{n+1}`
      ∀ (M' : Type u) [AddCommMonoid M']
        (φ' : Mon.mk ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k))) ≅
          Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1))
        [actM' : ModObj ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k)))
          (Over.mk (σ ≫ fX ≫ sB))],
        actM'.smul = (φ'.hom.hom ▷ Over.mk (σ ≫ fX ≫ sB)) ≫ act'.smul →
        IsGoodQuotient (X := Over.mk (σ ≫ fX ≫ sB)) M' π' := by
  intro 𝒮 s' IsInclusion πh IsGlued π' hGl M' _ φ' actM' hact'
  haveI : IsAffineHom π := hπ.1
  have hOaff : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (π ⁻¹ᵁ W) :=
    fun W hW => IsAffineHom.isAffine_preimage W hW
  obtain ⟨π₀, -, huniq, -, hpre⟩ := IsGoodQuotient.exists_unique_glue_localQuotientMaps hB S M φ
    hφ hπ K d comap_weightedSectionIdeal σ s act' isCobordantBlowup smul_comp_σ smul_s 𝒜 h₁ h₂ h₃
    ι hι
  have hπ'eq : π' = π₀ := huniq π' hGl
  subst hπ'eq
  have hdat : ∀ (V : Y.affineOpens) (E : ℕ) (hE : 0 < E) (h : (𝒜.piece E).val.obj (op V.1)),
      GoodAt π' act'.smul.left (snd _ (Over.mk (σ ≫ fX ≫ sB))).left
        (𝒮.relativeProjChart V ''ᵁ Proj.basicOpen (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h)) := by
    intro V E hE h
    have hO := hOaff V.1 V.2
    obtain ⟨hinj, hrange, hadd, -, hmul, hone, -⟩ := hι V.1 V.2 hO
    have hgJ : ι V.1 E h ∈ (weightedSectionIdeal K d (E : ℤ)).ideal ⟨π ⁻¹ᵁ V.1, hO⟩ :=
      ((hrange E).subset ⟨h, rfl⟩).1
    obtain ⟨y, hy⟩ := exists_mul_pow_eq_pullback K d σ s isCobordantBlowup ⟨π ⁻¹ᵁ V.1, hO⟩ E _ hgJ
    obtain ⟨θ, -, haff, -, hstab, -, ψ, hψinj, hψrange, hψ⟩ :=
      IsGoodQuotient.exists_isLocalization_basicOpen_of_isCobordantBlowup M φ hφ hπ K d
        comap_weightedSectionIdeal σ s act' isCobordantBlowup smul_comp_σ smul_s 𝒜 h₁ h₂ h₃ V.1 hO
        (ι V.1) hinj hrange hadd hmul hone E hE h y hy
    have hπD := hGl V E hE h y hy ψ hψ
    have hpreD := hpre V E hE h y hy
    haveI := 𝒮.isOpenImmersion_relativeProjChart V
    have hfmem : DirectSum.of (𝒮.sectionPieces V.1) E h ∈ 𝒮.sectionRingGrading V.1 E :=
      AddMonoidHom.mem_range.2 ⟨h, rfl⟩
    refine goodAt_of_chart π' act'.smul.left (snd _ (Over.mk (σ ≫ fX ≫ sB))).left
      ((Proj.isAffineOpen_basicOpen _ _ hfmem hE).image_of_isOpenImmersion _) haff hpreD hstab ψ
      hψinj (fun z => ?_) (Proj.awayι (𝒮.sectionRingGrading V.1)
        (DirectSum.of (𝒮.sectionPieces V.1) E h) hfmem hE ≫ 𝒮.relativeProjChart V) ?_ ?_
    · refine (hψrange z).trans ?_
      show QH _ _ (qsc_c (p := fX ≫ sB) M φ σ 0 0) _ _ ↔ _
      rw [qsc_c_zero_zero (p := fX ≫ sB) M φ σ]
    · rw [Scheme.Hom.opensRange_comp, Proj.opensRange_awayι]
    · simpa only [Category.assoc] using hπD
  let 𝓑 : Set 𝒮.relativeProj.Opens := {B | ∃ (V : Y.affineOpens) (E : ℕ)
    (h : 𝒮.sectionPieces V.1 E), 0 < E ∧ B = 𝒮.relativeProjChart V ''ᵁ
      Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)}
  have hbasis : TopologicalSpace.Opens.IsBasis 𝓑 := isBasis_dplus 𝒮
  have hgood : ∀ B ∈ 𝓑, GoodAt π' act'.smul.left (snd _ (Over.mk (σ ≫ fX ≫ sB))).left B := by
    rintro B ⟨V, E, h, hE, rfl⟩
    exact hdat V E hE h
  have hinv := comp_eq_of_goodAt π' act'.smul.left (snd _ (Over.mk (σ ≫ fX ≫ sB))).left 𝓑 hbasis
    hgood
  haveI : IsIso φ'.hom.hom := inferInstance
  haveI : IsIso (φ'.hom.hom ▷ Over.mk (σ ≫ fX ≫ sB)).left := inferInstance
  let r := asIso (φ'.hom.hom ▷ Over.mk (σ ≫ fX ≫ sB)).left
  have hactl : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k)))
      (X := Over.mk (σ ≫ fX ≫ sB))).left = r.hom ≫ act'.smul.left := by
    rw [hact']
    rfl
  have hprl : (snd ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k)))
      (Over.mk (σ ≫ fX ≫ sB))).left = r.hom ≫ (snd _ (Over.mk (σ ≫ fX ≫ sB))).left := by
    show _ = (φ'.hom.hom ▷ Over.mk (σ ≫ fX ≫ sB)).left ≫ _
    rw [← Over.comp_left, whiskerRight_snd]
  refine isGoodQuotient_of_isBasis (X := Over.mk (σ ≫ fX ≫ sB)) M' π' ?_ 𝓑 hbasis
    (fun B hB => (hgood B hB).1) (fun B hB => (hgood B hB).2.1) (fun B hB => (hgood B hB).2.2.2.1)
    (fun B hB => ?_)
  · rw [hactl, hprl, Category.assoc, Category.assoc, hinv]
  · ext s
    refine ((hgood B hB).2.2.2.2 s).trans ?_
    refine (QH_one_comp_iso r _ _ _ s).trans ?_
    rw [SetLike.mem_coe, mem_homogeneousSections_zero_iff, hactl, hprl]

end MMP
