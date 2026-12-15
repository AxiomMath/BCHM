module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback

/-!
# The descended cobordant blow-up pulls back to the next stage

Let `p : W̃ → W` be a smooth (for instance étale) morphism, let a monoid `k`-scheme `G` (for
instance a split torus) act on `B`-schemes `X̃` and `V`, and let `π̃ : X̃ → W̃`, `π_V : V → W`,
`h : Z → V` and an isomorphism `φ : X̃ → Z` be such that `c = h ∘ φ` is `G`-equivariant,
`f_X̃ = f_V ∘ c`, `D_X̃ = c⁻¹(D_V)_red`, and `(c, π̃) : X̃ → V ×_W W̃` is an isomorphism. Let
`σ̃ : X̃' → X̃` be the cobordant blow-up along `K̃^{1/d}` with exceptional coordinate `s̃`, and
`σ_V : V' → V` that along `K^{1/d}` with exceptional coordinate `s_V`, both with the lifted
actions of `G × 𝔾ₘ`, where `J_e(K 𝒪_X̃, d) = J_e(K̃, d)` for all `e ∈ ℤ`. Let `σ' : Z' → Z` be the
cobordant blow-up along `(K 𝒪_Z)^{1/d}` with exceptional coordinate `s'` and `h' : Z' → V'` a
morphism with `σ_V ∘ h' = h ∘ σ'` and `h'^* s_V = s'`.

Then there is an isomorphism `φ' : X̃' → Z'` over `φ` with `φ'^* s' = s̃`, and `c' = h' ∘ φ'`
lies over `c`, pulls `s_V` back to `s̃`, is `G × 𝔾ₘ`-equivariant, satisfies
`f_X̃' = f_V' ∘ c'` and `D_X̃' = c'⁻¹(D_V')_red`, and `(c', π̃ σ̃) : X̃' → V' ×_W W̃` is an
isomorphism. Here `f_X̃' = f_X̃ ∘ σ̃` and `D_X̃' = (σ̃⁻¹(D_X̃) ∪ V(s̃))_red`, and likewise on `V'`.

## Main results

* `IsCobordantBlowup.exists_isIso_isPullback_of_weightedSectionIdeal_eq`: the descended cobordant
  blow-up of `V` pulls back to the cobordant blow-up of `X̃`, compatibly with the identification
  `φ` of `X̃` with the last stage `Z` of the reduced pullback.

## Implementation notes

* Actions are `CategoryTheory.ModObj` structures in `Over (Spec k)`, and equivariance of a
  morphism of `k`-schemes is `CategoryTheory.IsModHom`. The morphism `c` is given as a morphism
  `Over.mk (f_X̃ ≫ s_B) ⟶ Over.mk (f_V ≫ s_B)` together with `c.left = φ ≫ h`; the conclusion
  asserts the equivariance of `c' = φ' ≫ h'` viewed over `Spec k` in the same way.
* The lifted action of `G × 𝔾ₘ` on a cobordant blow-up `σ : X' → X` with exceptional coordinate `s`
  is recorded, as in `CobordantSequence.snoc`, by its two characterising properties: `σ` is
  equivariant for the projection `G × 𝔾ₘ → G`, and the coaction sends `s` to `λ⁻¹ · pr^* s`, `λ`
  the coordinate of `𝔾ₘ = Spec k[λ, λ⁻¹]`.
* The isomorphism `(c, π̃) : X̃ ≅ V ×_W W̃` is the pullback square `IsPullback c π̃ π_V p`, and
  likewise in the conclusion.
* The statement is usually made for `p` surjective étale, all schemes log smooth over `B`, the
  pairs `(K̃, d)`, `(K, d)` and `(K 𝒪_Z, d)` centres, and `K̃`, `K` and their ideals of sections
  stable under the torus. Here only `p` smooth (so that its base change `c` is smooth and
  cobordant blow-ups commute with base change along `c`) and `d ≥ 1` are assumed. The structure
  morphism of `Z` to `Spec k` is arbitrary.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private lemma weightedReesAlgebra_congr {X : Scheme.{u}} {K K' : X.IdealSheafData} {d : ℕ}
    (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d e) :
    weightedReesAlgebra K d = weightedReesAlgebra K' d := by
  funext U
  ext f
  change (∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K d e).ideal U) ↔
    (∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K' d e).ideal U)
  simp only [h]

private lemma weightedReesVertexIdeal_congr {X : Scheme.{u}} {K K' : X.IdealSheafData}
    {d : ℕ} (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d e) :
    weightedReesVertexIdeal K d = weightedReesVertexIdeal K' d := by
  funext U
  simp only [weightedReesVertexIdeal, weightedReesAlgebra_congr h]

private lemma isCobordantBlowup_congr_of_weightedSectionIdeal_eq {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K K' : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (h : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d e)
    (hσ : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d σ s := by
  refine ⟨hσ.smul_comp, fun U => ?_⟩
  have := hσ.exists_chart U
  rwa [weightedReesAlgebra_congr h, weightedReesVertexIdeal_congr h] at this

/-- Morphisms into a cobordant blow-up are determined by their composite with the projection and
the pullback of the exceptional coordinate, when the latter is a non-zero-divisor. -/
private theorem hom_ext_of_isCobordantBlowup {k : Type u} [Field k] {W W' X : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) {f₁ f₂ : X ⟶ W'} (h : f₁ ≫ σ = f₂ ≫ σ)
    (hs : f₁.appTop s = f₂.appTop s)
    (hreg : ∀ O : X.Opens, (f₁.appTop s |_ O) ∈ nonZeroDivisors Γ(X, O)) : f₁ = f₂ := by
  let O : W.affineOpens → X.Opens := fun U => f₁ ⁻¹ᵁ (σ ⁻¹ᵁ U.1)
  have hcov : TopologicalSpace.IsOpenCover O := by
    refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ (f₁ x))) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩
  refine (X.openCoverOfIsOpenCover O hcov).hom_ext f₁ f₂ fun (U : W.affineOpens) => ?_
  obtain ⟨j, hj, -, hcomp, ⟨x, hxT, hxs⟩, -⟩ := hσ.exists_chart U
  have hT : (T 1 : Γ(W, U)[T;T⁻¹]) ∈
      Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]) := hxT ▸ x.2
  obtain rfl : x = ⟨T 1, hT⟩ := Subtype.ext hxT
  have h₁ : O U ≤ f₁ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) := le_rfl
  have h₂ : O U ≤ f₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) := fun y hy => by
    change (f₂ ≫ σ) y ∈ U.1
    rw [← h]
    exact hy
  have hsU : ∀ (f : X ⟶ W') (hf : O U ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.1)),
      (f.resLE _ _ hf ≫ j).appTop ((Scheme.ΓSpecIso _).inv ⟨T 1, hT⟩) =
        (O U).ι.appTop (f.appTop s) := fun f hf => by
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hxs]
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using
      congrArg (fun F => F.appTop s) (Scheme.Hom.resLE_comp_ι f hf)
  suffices f₁.resLE _ _ h₁ = f₂.resLE _ _ h₂ by
    change (O U).ι ≫ f₁ = (O U).ι ≫ f₂
    rw [← Scheme.Hom.resLE_comp_ι f₁ h₁, ← Scheme.Hom.resLE_comp_ι f₂ h₂, this]
  rw [← cancel_mono j]
  refine spec_hom_ext_of_T_one_mem hT ?_ ?_ ?_
  · simp only [Category.assoc]
    rw [← hcomp]
    exact resLE_comp_eq_assoc f₁ f₂ σ h h₁ h₂ _
  · rw [hsU, hsU, hs]
  · rw [hsU, ι_appTop_eq]
    exact isSMulRegular_ringEquiv (O U).topIso.commRingCatIsoToRingEquiv.symm
      (Module.Flat.isSMulRegular_of_nonZeroDivisors (hreg (O U)))

private lemma topIso_hom_ι_appTop {Z : Scheme.{u}} (V : Z.Opens) (a : Γ(Z, ⊤)) :
    V.topIso.hom (V.ι.appTop a) = (a |_ V) := by
  rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
  exact (TopCat.Presheaf.restrict_restrict ..)

/-- A morphism between two cobordant blow-ups of the same scheme along the same centre, compatible
with the projections and the exceptional coordinates, is an isomorphism. The structure morphisms
to `Spec k` of the two blow-ups need not agree: only the charts are used. -/
private theorem isIso_of_comp_of_isCobordantBlowup {k : Type u} [Field k] {W W₁ W₂ : Scheme.{u}}
    {p₁ p₂ : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ₁ : W₁ ⟶ W} {σ₂ : W₂ ⟶ W}
    {s₁ : Γ(W₁, ⊤)} {s₂ : Γ(W₂, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₁ ≫ p₁))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₂ ≫ p₂))]
    (hσ₁ : IsCobordantBlowup p₁ K d σ₁ s₁) (hσ₂ : IsCobordantBlowup p₂ K d σ₂ s₂)
    {a : W₁ ⟶ W₂} (ha : a ≫ σ₂ = σ₁) (hs : a.appTop s₂ = s₁) : IsIso a := by
  have hcov : ⨆ U : W.affineOpens, σ₂ ⁻¹ᵁ U.1 = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ₂ x)) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) _ hcov).2 fun U => ?_
  obtain ⟨j₁, hj₁, hr₁, hc₁, ⟨x₁, hx₁T, hx₁s⟩, -⟩ := hσ₁.exists_chart U
  obtain ⟨j₂, hj₂, hr₂, hc₂, ⟨x₂, hx₂T, hx₂s⟩, -⟩ := hσ₂.exists_chart U
  have hT : (T 1 : Γ(W, U)[T;T⁻¹]) ∈
      Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]) := hx₁T ▸ x₁.2
  obtain rfl : x₁ = ⟨T 1, hT⟩ := Subtype.ext hx₁T
  obtain rfl : x₂ = ⟨T 1, hT⟩ := Subtype.ext hx₂T
  have heq : a ⁻¹ᵁ (σ₂ ⁻¹ᵁ U.1) = σ₁ ⁻¹ᵁ U.1 := by
    rw [← ha]
    rfl
  let b := a.resLE (σ₂ ⁻¹ᵁ U.1) (σ₁ ⁻¹ᵁ U.1) heq.ge
  have hb : b ≫ (σ₂ ⁻¹ᵁ U.1).ι = (σ₁ ⁻¹ᵁ U.1).ι ≫ a := Scheme.Hom.resLE_comp_ι a heq.ge
  generalize U.2.isoSpec.hom = e at hc₁ hc₂
  have key : j₁ = b ≫ j₂ := by
    refine spec_hom_ext_of_T_one_mem hT ?_ ?_ ?_
    · rw [← hc₁, Category.assoc, ← hc₂, ← Category.assoc]
      congr 1
      rw [← cancel_mono U.1.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
        ← Category.assoc, hb, Category.assoc, ha]
    · rw [hx₁s, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hx₂s, ← hs]
      simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using
        congrArg (fun F => F.appTop s₂) hb.symm
    · exact isSMulRegular_appTop_ΓSpecIso_inv_of_flat j₁ (isSMulRegular_T_one hT)
  have hrange : Set.range j₁ = Set.range j₂ := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hr₁, hr₂]
  have hb' : b = (IsOpenImmersion.isoOfRangeEq j₁ j₂ hrange).hom := by
    rw [← cancel_mono j₂, IsOpenImmersion.isoOfRangeEq_hom_fac]
    exact key.symm
  have : a ∣_ (σ₂ ⁻¹ᵁ U.1) = (W₁.isoOfEq heq).hom ≫ b := by
    rw [← cancel_mono (σ₂ ⁻¹ᵁ U.1).ι, morphismRestrict_ι, Category.assoc, hb,
      Scheme.isoOfEq_hom_ι_assoc]
  rw [this, hb']
  exact MorphismProperty.isomorphisms.infer_property _

/-- Two cobordant blow-ups of the same scheme along the same centre are related by a morphism
compatible with the projections and the exceptional coordinates. -/
private theorem exists_map_of_isCobordantBlowup {k : Type u} [Field k] {W W₁ W₂ : Scheme.{u}}
    {p₁ p₂ : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ₁ : W₁ ⟶ W} {σ₂ : W₂ ⟶ W}
    {s₁ : Γ(W₁, ⊤)} {s₂ : Γ(W₂, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₁ ≫ p₁))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₂ ≫ p₂))]
    (hσ₁ : IsCobordantBlowup p₁ K d σ₁ s₁) (hσ₂ : IsCobordantBlowup p₂ K d σ₂ s₂) :
    ∃ a : W₁ ⟶ W₂, a ≫ σ₂ = σ₁ ∧ a.appTop s₂ = s₁ := by
  have hloc : ∀ U : W.affineOpens, ∃ g : (σ₁ ⁻¹ᵁ U.1).toScheme ⟶ W₂,
      g ≫ σ₂ = (σ₁ ⁻¹ᵁ U.1).ι ≫ σ₁ ∧ g.appTop s₂ = (σ₁ ⁻¹ᵁ U.1).ι.appTop s₁ := by
    intro U
    obtain ⟨j₁, hj₁, hr₁, hc₁, ⟨x₁, hx₁T, hx₁s⟩, -⟩ := hσ₁.exists_chart U
    obtain ⟨j₂, hj₂, hr₂, hc₂, ⟨x₂, hx₂T, hx₂s⟩, -⟩ := hσ₂.exists_chart U
    haveI := hj₁
    haveI := hj₂
    have hrange : Set.range j₁ ⊆ Set.range j₂ := by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hr₁, hr₂]
    have hl : IsOpenImmersion.lift j₂ j₁ hrange ≫ j₂ = j₁ := IsOpenImmersion.lift_fac _ _ _
    generalize IsOpenImmersion.lift j₂ j₁ hrange = l at hl
    refine ⟨l ≫ (σ₂ ⁻¹ᵁ U.1).ι, ?_, ?_⟩
    · have h1 : l ≫ σ₂ ∣_ U.1 = σ₁ ∣_ U.1 := by
        rw [← cancel_mono U.2.isoSpec.hom, Category.assoc, hc₂, ← Category.assoc, hl, hc₁]
      rw [Category.assoc, ← morphismRestrict_ι σ₂ U.1, ← Category.assoc, h1]
      exact morphismRestrict_ι σ₁ U.1
    · have hx : x₁ = x₂ := Subtype.ext (hx₁T.trans hx₂T.symm)
      subst hx
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← hx₂s, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, hl, hx₁s]
  have uniq : ∀ {Y : Scheme.{u}} (a : Y ⟶ W₁) [Flat a] (f₁ f₂ : Y ⟶ W₂),
      f₁ ≫ σ₂ = f₂ ≫ σ₂ → f₁.appTop s₂ = a.appTop s₁ → f₂.appTop s₂ = a.appTop s₁ → f₁ = f₂ := by
    intro Y a _ f₁ f₂ hσf h1 h2
    refine hom_ext_of_isCobordantBlowup hσ₂ hσf (h1.trans h2.symm) fun O => ?_
    rw [h1]
    exact hσ₁.appLE_mem_nonZeroDivisors a O
  choose g0 hg1 hg2 using hloc
  let V : W.affineOpens → W₁.Opens := fun U => σ₁ ⁻¹ᵁ U.1
  have hV : TopologicalSpace.IsOpenCover V := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ₁ z)) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hzU⟩
  let 𝒰 : W₁.OpenCover := W₁.openCoverOfIsOpenCover V hV
  let g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ W₂ := g0
  have hg1' : ∀ i : 𝒰.I₀, g i ≫ σ₂ = 𝒰.f i ≫ σ₁ := fun i => hg1 i
  have hg2' : ∀ i : 𝒰.I₀, (g i).appTop s₂ = (𝒰.f i).appTop s₁ := fun i => hg2 i
  have hop : ∀ i : 𝒰.I₀, IsOpenImmersion (𝒰.f i) := fun i =>
    inferInstanceAs (IsOpenImmersion (V i).ι)
  have hglue : ∀ i j : 𝒰.I₀, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    intro i j
    have hc := pullback.condition (f := 𝒰.f i) (g := 𝒰.f j)
    haveI := hop i
    haveI := hop j
    haveI : Flat (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) := inferInstance
    refine uniq (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) _ _ ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, hg1' i, hg1' j, reassoc_of% hc]
    · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg2' i]
    · rw [hc]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg2' j]
  refine ⟨𝒰.glueMorphisms g hglue, ?_, ?_⟩
  · refine 𝒰.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, 𝒰.ι_glueMorphisms g hglue i, hg1' i]
  · refine TopCat.Presheaf.IsSheaf.section_ext W₁.sheaf.property ?_
    intro z _
    have hz : z ∈ ⨆ i, V i := by rw [show ⨆ i, V i = ⊤ from hV]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
    refine ⟨V i, le_top, hi, ?_⟩
    have hi2 : (V i).ι.appTop ((𝒰.glueMorphisms g hglue).appTop s₂) = (V i).ι.appTop s₁ := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      change (𝒰.f i ≫ 𝒰.glueMorphisms g hglue).appTop s₂ = (𝒰.f i).appTop s₁
      rw [𝒰.ι_glueMorphisms g hglue i]
      exact hg2' i
    have := congrArg (fun a => (V i).topIso.hom a) hi2
    simp only [topIso_hom_ι_appTop] at this
    exact this

/-- Two cobordant blow-ups of the same scheme along centres with the same ideals of sections are
isomorphic, by an isomorphism compatible with the projections and the exceptional coordinates. -/
private theorem exists_iso_of_weightedSectionIdeal_eq {k : Type u} [Field k] {W W₁ W₂ : Scheme.{u}}
    {p₁ p₂ : W ⟶ Spec (.of k)} {K₁ K₂ : W.IdealSheafData} {d : ℕ} {σ₁ : W₁ ⟶ W} {σ₂ : W₂ ⟶ W}
    {s₁ : Γ(W₁, ⊤)} {s₂ : Γ(W₂, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₁ ≫ p₁))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₂ ≫ p₂))]
    (hJ : ∀ e : ℤ, weightedSectionIdeal K₁ d e = weightedSectionIdeal K₂ d e)
    (hσ₁ : IsCobordantBlowup p₁ K₁ d σ₁ s₁) (hσ₂ : IsCobordantBlowup p₂ K₂ d σ₂ s₂) :
    ∃ a : W₁ ⟶ W₂, a ≫ σ₂ = σ₁ ∧ a.appTop s₂ = s₁ ∧ IsIso a := by
  have hσ₁' := isCobordantBlowup_congr_of_weightedSectionIdeal_eq hJ hσ₁
  obtain ⟨a, ha, hs⟩ := exists_map_of_isCobordantBlowup hσ₁' hσ₂
  exact ⟨a, ha, hs, isIso_of_comp_of_isCobordantBlowup hσ₁' hσ₂ ha hs⟩

/-- The morphism between cobordant blow-ups lifting an equivariant morphism is equivariant for the
lifted actions. -/
private theorem smul_comp_eq_of_isCobordantBlowup {k : Type u} [Field k]
    {X Z X' Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {G G' : Over (Spec (.of k))} [MonObj G] [MonObj G'] (κ : G' ⟶ G)
    (actX : ModObj G (Over.mk pX)) (actZ : ModObj G' (Over.mk pZ))
    (h : Over.mk pZ ⟶ Over.mk pX) (hh : actZ.smul ≫ h = (κ ⊗ₘ h) ≫ actX.smul)
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    (actX' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)))
    (hσX' : actX'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        actX.smul).left)
    (hsX' : actX'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ pX))).left.appTop s)
    {K' : Z.IdealSheafData} {d' : ℕ} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ' : IsCobordantBlowup pZ K' d' σ' s')
    (actZ' : ModObj (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)))
    (hσZ' : actZ'.smul.left ≫ σ' =
      ((fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
        actZ.smul).left)
    (hsZ' : actZ'.smul.left.appTop s' =
      (fst _ _ ≫ snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ' ≫ pZ))).left.appTop s')
    (h' : Over.mk (σ' ≫ pZ) ⟶ Over.mk (σ ≫ pX)) (hσh : h'.left ≫ σ = σ' ≫ h.left)
    (hs : h'.left.appTop s = s') :
    actZ'.smul ≫ h' =
      (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫ actX'.smul := by
  have hmor : Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp) ≫ h =
      h' ≫ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp) := by
    ext
    simp [hσh]
  have hsq : (fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp)) ≫ (κ ⊗ₘ h) =
      (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
        (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hmor]
    simp
  have hσeq : (actZ'.smul ≫ h').left ≫ σ =
      ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫ actX'.smul).left ≫ σ := by
    have e1 : actZ'.smul.left ≫ h'.left ≫ σ =
        ((fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp)) ≫
          (κ ⊗ₘ h) ≫ actX.smul).left := by
      rw [hσh, ← Category.assoc, hσZ', ← Over.comp_left, Category.assoc, hh]
    have e2 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫
        actX'.smul.left ≫ σ =
        ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
          (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
            Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp)) ≫
          actX.smul).left := by
      rw [hσX']
      simp only [Over.comp_left]
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, e1, e2, ← Category.assoc,
      hsq, Category.assoc]
  have e3 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
      fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
        snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) =
      fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) := by
    simp
  have e4 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
      snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) =
      snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫ h' := by
    simp
  have a3 : ∀ x, (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left.appTop
      ((fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
        snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop x) =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop x := by
    intro x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, e3]
  have a4 : ∀ x, (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left.appTop
      ((snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))).left.appTop x) =
      (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
        (h'.left.appTop x) := by
    intro x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, e4,
      Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hf1 : (actZ'.smul.left ≫ h'.left).appTop s =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
          s' := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, hsZ']
  have hf2 : ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫
      actX'.smul.left).appTop s =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
          s' := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsX', map_mul]
    refine congrArg₂ (· * ·) (a3 _) ?_
    rw [a4, hs]
  haveI : Flat (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ' ≫ pZ))).left := by
    rw [Over.snd_left]
    infer_instance
  have hreg : ∀ O : ((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
      Over.mk (σ' ≫ pZ)).left.Opens,
      ((actZ'.smul.left ≫ h'.left).appTop s |_ O) ∈ nonZeroDivisors _ := by
    intro O
    rw [hf1]
    have h1 := hσ'.appLE_mem_nonZeroDivisors
      (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left O
    have h2 : IsUnit ((fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) |_ O) := by
      refine IsUnit.map (((_ : Scheme).presheaf.map (homOfLE le_top).op).hom) ?_
      refine IsUnit.map _ (IsUnit.map _ (isUnit_T (-1)))
    have e : ∀ a b : Γ(((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ' ≫ pZ)).left, ⊤), ((a * b) |_ O) = (a |_ O) * (b |_ O) := fun a b =>
      map_mul (((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ' ≫ pZ)).left.presheaf.map (homOfLE le_top).op).hom a b
    rw [e]
    exact mul_mem (h2.mem_nonZeroDivisors) h1
  exact Over.OverMorphism.ext
    (hom_ext_of_isCobordantBlowup hσ (f₁ := actZ'.smul.left ≫ h'.left)
      (f₂ := (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫ actX'.smul.left)
      hσeq (hf1.trans hf2.symm) hreg)

/-- **The descended cobordant blow-up pulls back to the next stage.** Let `p : W̃ ⟶ W` be
smooth, `c : X̃ ⟶ V` a `G`-equivariant morphism of `k`-schemes with `c = φ ≫ h` for an
isomorphism `φ : X̃ ⟶ Z`, `c ≫ f_V = f_X̃`, `(c⁻¹ D_V)_red = D_X̃` and `X̃ = V ×_W W̃` through
`c` and `π̃`. Let `σ̃ : X̃' ⟶ X̃`, `σ_V : V' ⟶ V` and `σ' : Z' ⟶ Z` be cobordant blow-ups along
`K̃^{1/d}`, `K^{1/d}` and `(K.comap h)^{1/d}` (`d ≥ 1`) with exceptional coordinates `s̃`, `s_V`,
`s'`, where `J_e(K.comap c, d) = J_e(K̃, d)` for all `e`, the first two carrying lifted actions of
`G × 𝔾ₘ`, and let `h' : Z' ⟶ V'` lie over `h` with `h'^* s_V = s'`. Then there is an isomorphism
`φ' : X̃' ⟶ Z'` over `φ` with `φ'^* s' = s̃`, and `c' = φ' ≫ h'` lies over `c`, pulls `s_V` back
to `s̃`, is `G × 𝔾ₘ`-equivariant, respects the structure morphisms to `B` and the boundaries,
and makes `X̃'` the fibre product `V' ×_W W̃` through `c'` and `σ̃ ≫ π̃`. -/
@[mmp "lem_tzn1_al_descent_next_stage"]
public theorem IsCobordantBlowup.exists_isIso_isPullback_of_weightedSectionIdeal_eq
    {k : Type u} [Field k] {B W W' X V Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    (p : W' ⟶ W) [Smooth p]
    {fX : X ⟶ B} {DX : X.IdealSheafData} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {pZ : Z ⟶ Spec (.of k)}
    {G : Over (Spec (.of k))} [MonObj G]
    [ModObj G (Over.mk (fX ≫ sB))] [ModObj G (Over.mk (fV ≫ sB))]
    (π' : X ⟶ W') (πV : V ⟶ W) (h : Z ⟶ V) (φ : X ⟶ Z) [IsIso φ]
    (c : Over.mk (fX ≫ sB) ⟶ Over.mk (fV ≫ sB)) [IsModHom G c] (hc : c.left = φ ≫ h)
    (hf : c.left ≫ fV = fX) (hD : (DV.comap c.left).radical = DX)
    (hpb : IsPullback c.left π' πV p)
    {d : ℕ} (hd : 0 < d)
    -- the cobordant blow-up of `X̃` along `K̃^{1/d}`, with its lifted action
    {K' : X.IdealSheafData} {X' : Scheme.{u}} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ fX ≫ sB))]
    (hσ : IsCobordantBlowup (fX ≫ sB) K' d σ s)
    [ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ fX) ≫ sB))]
    (smul_comp_σ : (ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk ((σ ≫ fX) ≫ sB))).left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left)
    (smul_s : (ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s)
    -- the cobordant blow-up of `V` along `K^{1/d}`, with its lifted action
    {K : V.IdealSheafData} (hJ : ∀ e : ℤ, weightedSectionIdeal (K.comap c.left) d e =
      weightedSectionIdeal K' d e)
    {V' : Scheme.{u}} {σV : V' ⟶ V} {sV : Γ(V', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σV ≫ fV ≫ sB))]
    (hσV : IsCobordantBlowup (fV ≫ sB) K d σV sV)
    [ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σV ≫ fV) ≫ sB))]
    (smul_comp_σV : (ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk ((σV ≫ fV) ≫ sB))).left ≫ σV =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σV) ≫
        ModObj.smul (M := G) (X := Over.mk (fV ≫ sB))).left)
    (smul_sV : (ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk ((σV ≫ fV) ≫ sB))).left.appTop sV =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σV ≫ fV) ≫ sB))).left.appTop sV)
    -- the cobordant blow-up of `Z` along `(K 𝒪_Z)^{1/d}` and the morphism `h'`
    {Z' : Scheme.{u}} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ' : IsCobordantBlowup pZ (K.comap h) d σ' s')
    (h' : Z' ⟶ V') (comp_σ : h' ≫ σV = σ' ≫ h) (appTop_s : h'.appTop sV = s') :
    ∃ φ' : X' ⟶ Z', IsIso φ' ∧ φ' ≫ σ' = σ ≫ φ ∧ φ'.appTop s' = s ∧
      (φ' ≫ h') ≫ σV = σ ≫ c.left ∧ (φ' ≫ h').appTop sV = s ∧
      (∃ w : (φ' ≫ h') ≫ (σV ≫ fV) ≫ sB = (σ ≫ fX) ≫ sB,
        IsModHom (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.homMk (U := Over.mk ((σ ≫ fX) ≫ sB)) (V := Over.mk ((σV ≫ fV) ≫ sB))
            (φ' ≫ h') w)) ∧
      (φ' ≫ h') ≫ σV ≫ fV = σ ≫ fX ∧
      (((DV.comap σV ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sV})).radical).comap
          (φ' ≫ h')).radical =
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical ∧
      IsPullback (φ' ≫ h') (σ ≫ π') (σV ≫ πV) p := by
  haveI hsm : Smooth c.left :=
    MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
  have hpbP : IsPullback (pullback.fst σV c.left) (pullback.snd σV c.left) σV c.left :=
    IsPullback.of_hasPullback σV c.left
  obtain ⟨instP, -, hP, -⟩ :=
    IsCobordantBlowup.of_isPullback_of_smooth (DW := DV) hd hσV c.left hpbP
  obtain ⟨θ, hθσ, hθs, hθiso⟩ := exists_iso_of_weightedSectionIdeal_eq (fun e => (hJ e).symm) hσ hP
  have hpbR : IsPullback (pullback.fst σ' φ) (pullback.snd σ' φ) σ' φ :=
    IsPullback.of_hasPullback σ' φ
  letI instZ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ' ≫ pZ ≫ 𝟙 (Spec (.of k)))) :=
    inferInstanceAs (ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)))
  obtain ⟨instR, -, hR, -⟩ :=
    IsCobordantBlowup.of_isPullback_of_smooth (B := Spec (.of k)) (sB := 𝟙 (Spec (.of k)))
      (f := pZ) (DW := ⊥) hd hσ' φ hpbR
  have hKφ : (K.comap h).comap φ = K.comap c.left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← hc]
  obtain ⟨a, haσ, has, haiso⟩ := exists_iso_of_weightedSectionIdeal_eq
    (fun e => by rw [hKφ]; exact (hJ e).symm) hσ hR
  obtain ⟨φ', hφ'iso, hφ'σ', hφ's'⟩ : ∃ φ' : X' ⟶ Z', IsIso φ' ∧ φ' ≫ σ' = σ ≫ φ ∧
      φ'.appTop s' = s := by
    haveI : IsIso (pullback.fst σ' φ) := inferInstance
    refine ⟨a ≫ pullback.fst σ' φ, inferInstance, ?_, ?_⟩
    · rw [Category.assoc, pullback.condition, ← Category.assoc, haσ]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact has
  have hc1 : (φ' ≫ h') ≫ σV = σ ≫ c.left := by
    rw [Category.assoc, comp_σ, ← Category.assoc, hφ'σ', Category.assoc, ← hc]
  have hc2 : (φ' ≫ h').appTop sV = s := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, appTop_s, hφ's']
  have hceq : θ ≫ pullback.fst σV c.left = φ' ≫ h' := by
    refine hom_ext_of_isCobordantBlowup hσV (f₁ := θ ≫ pullback.fst σV c.left) (f₂ := φ' ≫ h') ?_ ?_ ?_
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hθσ, hc1]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hθs, hc2]
    · intro O
      have e : (θ ≫ pullback.fst σV c.left).appTop sV = Scheme.Hom.appTop (𝟙 X') s := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hθs]
        simp
      rw [e]
      exact hσ.appLE_mem_nonZeroDivisors (𝟙 X') O
  have hf' : (φ' ≫ h') ≫ σV ≫ fV = σ ≫ fX := by
    rw [← Category.assoc, hc1, Category.assoc, hf]
  have hbd : (((DV.comap σV ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sV})).radical).comap
        (φ' ≫ h')).radical =
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
    have := boundary_eq (σ := σV) (σ₁ := σ) (g := c.left) (g' := φ' ≫ h') DV hc1 sV
    rw [hc2, hD] at this
    exact this.symm
  have hsq : IsPullback (pullback.snd σV c.left ≫ π') (pullback.fst σV c.left) p (σV ≫ πV) :=
    IsPullback.paste_horiz hpbP.flip hpb.flip
  have hfin : IsPullback (φ' ≫ h') (σ ≫ π') (σV ≫ πV) p := by
    refine hsq.flip.of_iso (asIso θ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [← hceq]
    · simp [← hθσ]
    · simp
    · simp
  have w : (φ' ≫ h') ≫ (σV ≫ fV) ≫ sB = (σ ≫ fX) ≫ sB := by
    rw [← Category.assoc, hf']
  have hh : ModObj.smul (M := G) (X := Over.mk (fX ≫ sB)) ≫ c =
      (𝟙 G ⊗ₘ c) ≫ ModObj.smul (M := G) (X := Over.mk (fV ≫ sB)) := by
    rw [id_tensorHom]
    exact IsModHom.smul_hom (A := G) (f := c)
  have key := smul_comp_eq_of_isCobordantBlowup (pX := fV ≫ sB) (pZ := fX ≫ sB) (G := G) (G' := G) (𝟙 G)
    (inferInstanceAs (ModObj G (Over.mk (fV ≫ sB))))
    (inferInstanceAs (ModObj G (Over.mk (fX ≫ sB)))) c hh hσV
    (by assumption : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σV ≫ fV ≫ sB))) smul_comp_σV smul_sV hσ
    (by assumption : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ ≫ fX ≫ sB))) smul_comp_σ smul_s
    (Over.homMk (U := Over.mk (σ ≫ fX ≫ sB)) (V := Over.mk (σV ≫ fV ≫ sB)) (φ' ≫ h') w)
    hc1 hc2
  have hmod : IsModHom (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.homMk (U := Over.mk ((σ ≫ fX) ≫ sB)) (V := Over.mk ((σV ≫ fV) ≫ sB))
        (φ' ≫ h') w) := by
    refine ⟨?_⟩
    rwa [id_whiskerRight, id_tensorHom] at key
  exact ⟨φ', hφ'iso, hφ'σ', hφ's', hc1, hc2, ⟨w, hmod⟩, hf', hbd, hfin⟩

end MMP

end
