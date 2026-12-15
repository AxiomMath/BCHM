module
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField

/-!
# Fibres of a toroidal chart

Let `f : X → B` be a morphism and let a toroidal chart of `f` with respect to `(D_X, D_B)` be
given, with snc chart `(q : V → B, b', z, i)`, cone `(σ, φ)` and data `(W, p, w, c)`, over an
algebraically closed field `k`. Let `w₁ ∈ W` be a closed point, `x₁ = pr_X(p(w₁))` and
`y = pr_{X_σ}(c(w₁))`. Then the fibre `f⁻¹(f(x₁))` near `x₁` and the fibre `X_φ⁻¹(X_φ(y))` of the
toric morphism `X_φ` near `y` have a common étale neighbourhood: there are a scheme `Ω` of finite
type over `k`, a point `ω ∈ Ω` and étale morphisms `α : Ω → f⁻¹(f(x₁))`, `β : Ω → X_φ⁻¹(X_φ(y))`
with `α(ω) = x₁` and `β(ω) = y`.

One takes for `Ω` the fibre of `pr_V ∘ p : W → V` over `v₁ = pr_V(p(w₁))`; `β` is the base change
of `c`, and `α` is the restriction of the base change of `pr_X ∘ p` to the open subscheme `Ω` of
`W ×_V q⁻¹(f(x₁))`, the point `v₁` being open in the étale fibre `q⁻¹(f(x₁))`.

## Main results

* `ToroidalChart.exists_etale_fiber_toricMorphism_fiber`: the fibre of `f` through `x₁` and the
  fibre of `X_φ` through `y` have a common étale neighbourhood.

## Implementation notes

* The fibres are Mathlib's `AlgebraicGeometry.Scheme.Hom.fiber`, and the image of a point of a
  fibre in the ambient scheme is taken through `AlgebraicGeometry.Scheme.Hom.fiberι`.
* `X_φ` is the toric morphism `toricMorphism` of `φ` from `X_σ` to `X_{ℝ^k_{≥0}}`. In place of an
  isomorphism `X_{ℝ^k_{≥0}} ≅ 𝔸^k`, the proof uses that `X_{ℝ^k_{≥0}} → 𝔸^k` is a monomorphism,
  the characters `χ^{e_j^*}` generating `k[P_{ℝ^k_{≥0}}]`; this does not change the fibres.
* "Of finite type over `k`" is expressed through the structure morphism
  `Ω → f⁻¹(f(x₁)) → X → B → Spec k`, which is required to be locally of finite type and
  quasi-compact.
* Only the point `w₁` is assumed closed; then `x₁` and `y` are closed as well. The standing
  assumptions of [AbramovichKaru2000] — `(B, D_B)` an snc pair, `X` a normal variety, `D_X`
  reduced and the base point of the chart closed — are not needed and are omitted. The base field
  is an arbitrary algebraically closed field `k` in place of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AbramovichKaru2000]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori TensorProduct

/-! ### Residue fields of closed points -/

private lemma fibreEtale_bij_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (h : Function.Bijective (Scheme.Hom.residueFieldMap (f ≫ g) x)) :
    Function.Bijective (Scheme.Hom.residueFieldMap f x) := by
  rw [Scheme.residueFieldMap_comp] at h
  have h2 : Function.Surjective (Scheme.Hom.residueFieldMap f x) := by
    have := h.2
    exact Function.Surjective.of_comp
      (g := fun a => (Scheme.Hom.residueFieldMap g (f x)).hom a) this
  exact ⟨(Scheme.Hom.residueFieldMap f x).hom.injective, h2⟩

private lemma fibreEtale_isIso_fromSpecResidueField_comp {k : Type u} [Field k] {W : Scheme.{u}}
    (g : W ⟶ Spec (.of k)) (w : W) (h : Function.Bijective (g.residueFieldMap w)) :
    IsIso (W.fromSpecResidueField w ≫ g) := by
  have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g w).symm
  have he : IsIso ((Spec (.of k)).fromSpecResidueField (g w)) :=
    Flat.isIso_of_surjective_of_mono _
  have : IsIso (g.residueFieldMap w) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  rw [hcomp]
  infer_instance

/-! ### Fibres of étale morphisms -/

private lemma fibreEtale_isOpenImmersion_lift {B V S : Scheme.{u}} (q : V ⟶ B) [Etale q] (b : B)
    (ρ : S ⟶ V) (lam : S ⟶ Spec (B.residueField b)) [IsIso lam]
    (h : lam ≫ B.fromSpecResidueField b = ρ ≫ q) :
    IsOpenImmersion (pullback.lift ρ lam h.symm : S ⟶ pullback q (B.fromSpecResidueField b)) := by
  set σ : S ⟶ pullback q (B.fromSpecResidueField b) := pullback.lift ρ lam h.symm with hσ
  have h1 : σ ≫ pullback.snd q (B.fromSpecResidueField b) = lam := pullback.lift_snd _ _ _
  haveI : Etale (σ ≫ pullback.snd q (B.fromSpecResidueField b)) := by rw [h1]; infer_instance
  haveI : Etale σ := Etale.of_comp σ (pullback.snd q (B.fromSpecResidueField b))
  haveI : Mono σ := mono_of_mono_fac h1
  exact IsOpenImmersion.of_flat_of_mono σ

private lemma fibreEtale_isPullback_lift {X B V W S Y : Scheme.{u}} (f : X ⟶ B) (q : V ⟶ B)
    (φ : Y ⟶ B) (g : W ⟶ X) (π : W ⟶ V) (ρ : S ⟶ V) (lam : S ⟶ Y) (σ : S ⟶ pullback q φ)
    (hσ1 : σ ≫ pullback.fst q φ = ρ) (hσ2 : σ ≫ pullback.snd q φ = lam)
    (α₀ : pullback π ρ ⟶ pullback f φ)
    (hα₀1 : α₀ ≫ pullback.fst f φ = pullback.fst π ρ ≫ g)
    (hα₀2 : α₀ ≫ pullback.snd f φ = pullback.snd π ρ ≫ lam)
    (j : pullback π ρ ⟶ pullback g (pullback.fst f φ))
    (hj1 : j ≫ pullback.fst g (pullback.fst f φ) = pullback.fst π ρ)
    (hj2 : j ≫ pullback.snd g (pullback.fst f φ) = α₀)
    (r : pullback g (pullback.fst f φ) ⟶ pullback q φ)
    (hr1 : r ≫ pullback.fst q φ = pullback.fst g (pullback.fst f φ) ≫ π)
    (hr2 : r ≫ pullback.snd q φ = pullback.snd g (pullback.fst f φ) ≫ pullback.snd f φ) :
    IsPullback (pullback.snd π ρ) j σ r := by
  have hΩ : pullback.fst π ρ ≫ π = pullback.snd π ρ ≫ ρ := pullback.condition
  have hR : pullback.fst g (pullback.fst f φ) ≫ g =
      pullback.snd g (pullback.fst f φ) ≫ pullback.fst f φ := pullback.condition
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.isLimitAux' _ fun s => ?_)
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hσ1, hr1, ← Category.assoc, hj1, hΩ]
    · rw [Category.assoc, Category.assoc, hσ2, hr2, ← Category.assoc, hj2, hα₀2]
  · have hs := s.condition
    have hs1 : s.fst ≫ ρ = s.snd ≫ pullback.fst g (pullback.fst f φ) ≫ π := by
      have := congrArg (fun m => m ≫ pullback.fst q φ) hs
      simp only [Category.assoc, hσ1, hr1] at this
      exact this
    have hs2 : s.fst ≫ lam =
        s.snd ≫ pullback.snd g (pullback.fst f φ) ≫ pullback.snd f φ := by
      have := congrArg (fun m => m ≫ pullback.snd q φ) hs
      simp only [Category.assoc, hσ2, hr2] at this
      exact this
    refine ⟨pullback.lift
      (s.snd ≫ pullback.fst g (pullback.fst f φ)) s.fst
      (by rw [Category.assoc, ← hs1]), ?_, ?_, ?_⟩
    · exact pullback.lift_snd _ _ _
    · apply pullback.hom_ext
      · simp [hj1]
      · apply pullback.hom_ext
        · simp [hj2, hα₀1, hR]
        · simp [hj2, hα₀2, hs2]
    · intro m hm1 hm2
      have hm1' : m ≫ pullback.snd π ρ = s.fst := hm1
      have hm2' : m ≫ j = s.snd := hm2
      refine pullback.hom_ext (f := π) (g := ρ) ?_ ?_
      · have := congrArg
          (fun n => n ≫ pullback.fst g (pullback.fst f φ)) hm2'
        simp only [Category.assoc, hj1] at this
        simpa using this
      · simpa using hm1'

private lemma fibreEtale_exists_alpha {X B V W S : Scheme.{u}} (f : X ⟶ B) (q : V ⟶ B) [Etale q]
    (p : W ⟶ pullback f q) [Etale p] (b : B) (ρ : S ⟶ V)
    (lam : S ⟶ Spec (B.residueField b)) [IsIso lam]
    (h : lam ≫ B.fromSpecResidueField b = ρ ≫ q) :
    ∃ α : pullback (p ≫ pullback.snd f q) ρ ⟶ pullback f (B.fromSpecResidueField b), Etale α ∧
      α ≫ pullback.fst f (B.fromSpecResidueField b) =
        pullback.fst _ _ ≫ p ≫ pullback.fst f q := by
  have hσ := fibreEtale_isOpenImmersion_lift q b ρ lam h
  set σ : S ⟶ pullback q (B.fromSpecResidueField b) := pullback.lift ρ lam h.symm with hσdef
  have hσ1 : σ ≫ pullback.fst q (B.fromSpecResidueField b) = ρ := pullback.lift_fst _ _ _
  have hσ2 : σ ≫ pullback.snd q (B.fromSpecResidueField b) = lam := pullback.lift_snd _ _ _
  set π : W ⟶ V := p ≫ pullback.snd f q with hπ
  have hpc : (p ≫ pullback.fst f q) ≫ f = π ≫ q := by
    rw [hπ, Category.assoc, Category.assoc, pullback.condition]
  set g : W ⟶ X := p ≫ pullback.fst f q with hg
  haveI : Etale g := by
    rw [hg]
    infer_instance
  have hFb : pullback.fst f (B.fromSpecResidueField b) ≫ f =
      pullback.snd f (B.fromSpecResidueField b) ≫ B.fromSpecResidueField b := pullback.condition
  have hΩ : pullback.fst π ρ ≫ π = pullback.snd π ρ ≫ ρ := pullback.condition
  have hR : pullback.fst g (pullback.fst f (B.fromSpecResidueField b)) ≫ g =
      pullback.snd g (pullback.fst f (B.fromSpecResidueField b)) ≫
        pullback.fst f (B.fromSpecResidueField b) := pullback.condition
  let α₀ : pullback π ρ ⟶ pullback f (B.fromSpecResidueField b) :=
    pullback.lift (pullback.fst π ρ ≫ g) (pullback.snd π ρ ≫ lam) (by
    rw [Category.assoc, hpc, ← Category.assoc, hΩ, Category.assoc, Category.assoc, ← h])
  have hα₀1 : α₀ ≫ pullback.fst f (B.fromSpecResidueField b) = pullback.fst π ρ ≫ g :=
    pullback.lift_fst _ _ _
  have hα₀2 : α₀ ≫ pullback.snd f (B.fromSpecResidueField b) = pullback.snd π ρ ≫ lam :=
    pullback.lift_snd _ _ _
  let j : pullback π ρ ⟶ pullback g (pullback.fst f (B.fromSpecResidueField b)) :=
    pullback.lift (pullback.fst π ρ) α₀ hα₀1.symm
  have hj1 : j ≫ pullback.fst g (pullback.fst f (B.fromSpecResidueField b)) = pullback.fst π ρ :=
    pullback.lift_fst _ _ _
  have hj2 : j ≫ pullback.snd g (pullback.fst f (B.fromSpecResidueField b)) = α₀ :=
    pullback.lift_snd _ _ _
  let r : pullback g (pullback.fst f (B.fromSpecResidueField b)) ⟶
      pullback q (B.fromSpecResidueField b) :=
    pullback.lift (pullback.fst g (pullback.fst f (B.fromSpecResidueField b)) ≫ π)
      (pullback.snd g (pullback.fst f (B.fromSpecResidueField b)) ≫
        pullback.snd f (B.fromSpecResidueField b)) (by
        rw [Category.assoc, ← hpc, ← Category.assoc, hR, Category.assoc, hFb, Category.assoc])
  have hr1 : r ≫ pullback.fst q (B.fromSpecResidueField b) =
      pullback.fst g (pullback.fst f (B.fromSpecResidueField b)) ≫ π := pullback.lift_fst _ _ _
  have hr2 : r ≫ pullback.snd q (B.fromSpecResidueField b) =
      pullback.snd g (pullback.fst f (B.fromSpecResidueField b)) ≫
        pullback.snd f (B.fromSpecResidueField b) := pullback.lift_snd _ _ _
  have key := fibreEtale_isPullback_lift f q (B.fromSpecResidueField b) g π ρ lam σ hσ1 hσ2 α₀
    hα₀1 hα₀2 j hj1 hj2 r hr1 hr2
  refine ⟨α₀, ?_, hα₀1.trans (by rw [hg])⟩
  haveI : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) key hσ
  have : α₀ = j ≫ pullback.snd g (pullback.fst f (B.fromSpecResidueField b)) := hj2.symm
  rw [this]
  infer_instance

private lemma fibreEtale_exists_beta {A O D V W S : Scheme.{u}} (T : A ⟶ O) (ι : O ⟶ D) [Mono ι]
    (z : V ⟶ D) (c : W ⟶ pullback (T ≫ ι) z) [Etale c] (s₀ : S ⟶ O) (ρ : S ⟶ V)
    (h : ρ ≫ z = s₀ ≫ ι) (π : W ⟶ V) (hπ : c ≫ pullback.snd (T ≫ ι) z = π) :
    ∃ β : pullback π ρ ⟶ pullback T s₀, Etale β ∧
      β ≫ pullback.fst T s₀ = pullback.fst π ρ ≫ c ≫ pullback.fst (T ≫ ι) z := by
  have hF : pullback.fst T s₀ ≫ T = pullback.snd T s₀ ≫ s₀ := pullback.condition
  have hP : pullback.fst (T ≫ ι) z ≫ T ≫ ι = pullback.snd (T ≫ ι) z ≫ z := pullback.condition
  have hΩ : pullback.fst π ρ ≫ π = pullback.snd π ρ ≫ ρ := pullback.condition
  let e : pullback T s₀ ⟶ pullback (T ≫ ι) z :=
    pullback.lift (pullback.fst T s₀) (pullback.snd T s₀ ≫ ρ) (by
      rw [← Category.assoc, hF, Category.assoc, ← h, Category.assoc])
  have he1 : e ≫ pullback.fst (T ≫ ι) z = pullback.fst T s₀ := pullback.lift_fst _ _ _
  have he2 : e ≫ pullback.snd (T ≫ ι) z = pullback.snd T s₀ ≫ ρ := pullback.lift_snd _ _ _
  have hpull : IsPullback (pullback.snd T s₀) e ρ (pullback.snd (T ≫ ι) z) := by
    refine IsPullback.of_isLimit' ⟨he2.symm⟩ (PullbackCone.isLimitAux' _ fun s => ?_)
    have hs := s.condition
    have hmono : (s.snd ≫ pullback.fst (T ≫ ι) z) ≫ T = s.fst ≫ s₀ := by
      rw [← cancel_mono ι]
      simp only [Category.assoc]
      rw [hP, ← Category.assoc, ← hs, Category.assoc, h]
    refine ⟨pullback.lift (s.snd ≫ pullback.fst (T ≫ ι) z) s.fst hmono, ?_, ?_, ?_⟩
    · exact pullback.lift_snd _ _ _
    · apply pullback.hom_ext
      · simp [he1]
      · simp [he2, hs]
    · intro m hm1 hm2
      have hm1' : m ≫ pullback.snd T s₀ = s.fst := hm1
      have hm2' : m ≫ e = s.snd := hm2
      refine pullback.hom_ext (f := T) (g := s₀) ?_ ?_
      · have := congrArg (fun n => n ≫ pullback.fst (T ≫ ι) z) hm2'
        simp only [Category.assoc, he1] at this
        simpa using this
      · simpa using hm1'
  have hcond : (pullback.fst π ρ ≫ c ≫ pullback.fst (T ≫ ι) z) ≫ T = pullback.snd π ρ ≫ s₀ := by
    rw [← cancel_mono ι]
    simp only [Category.assoc]
    rw [hP, ← Category.assoc c, hπ, ← Category.assoc, hΩ, Category.assoc, h]
  let β : pullback π ρ ⟶ pullback T s₀ :=
    pullback.lift (pullback.fst π ρ ≫ c ≫ pullback.fst (T ≫ ι) z) (pullback.snd π ρ) hcond
  have hβ1 : β ≫ pullback.fst T s₀ = pullback.fst π ρ ≫ c ≫ pullback.fst (T ≫ ι) z :=
    pullback.lift_fst _ _ _
  have hβ2 : β ≫ pullback.snd T s₀ = pullback.snd π ρ := pullback.lift_snd _ _ _
  refine ⟨β, ?_, hβ1⟩
  have hcomm : β ≫ e = pullback.fst π ρ ≫ c := by
    apply pullback.hom_ext
    · rw [Category.assoc, he1, hβ1, Category.assoc]
    · rw [Category.assoc, he2, ← Category.assoc, hβ2, Category.assoc, hπ, hΩ]
  have houter : IsPullback (β ≫ pullback.snd T s₀) (pullback.fst π ρ) ρ
      (c ≫ pullback.snd (T ≫ ι) z) := by
    rw [hβ2, hπ]
    exact (IsPullback.of_hasPullback π ρ).flip
  have hβp : IsPullback β (pullback.fst π ρ) e c := IsPullback.of_right houter hcomm hpull
  exact MorphismProperty.of_isPullback (P := @Etale) hβp.flip ‹Etale c›

private lemma fibreEtale_lft_qc_of_isIso_comp {S V Y : Scheme.{u}} (ρ : S ⟶ V) (t : V ⟶ Y)
    [IsIso (ρ ≫ t)] [Subsingleton S] : LocallyOfFiniteType ρ ∧ QuasiCompact ρ := by
  haveI : IsOpenImmersion (ρ ≫ t) := IsOpenImmersion.of_isIso _
  haveI : LocallyOfFinitePresentation (ρ ≫ t) := locallyOfFinitePresentation_of_isOpenImmersion _
  haveI : LocallyOfFiniteType (ρ ≫ t) := instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _
  exact ⟨locallyOfFiniteType_of_comp ρ t,
    ⟨fun U _ _ => (Set.Subsingleton.anti (Set.subsingleton_univ) (Set.subset_univ _)).isCompact⟩⟩

/-- The common étale neighbourhood: the fibre of `W ⟶ V` over the point `v₁` of `V` below the
closed point `w₁`, with its two étale maps to the fibres of `f` and of the toric morphism. -/
private lemma fibreEtale_exists_glue {k : Type u} [Field k] {X B V W A O D : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} (f : X ⟶ B) (q : V ⟶ B) [Etale q] (p : W ⟶ pullback f q) [Etale p]
    (T : A ⟶ O) (ι : O ⟶ D) (hι : Mono ι) (z : V ⟶ D) (ϖ : D ⟶ Spec (.of k))
    (hz : z ≫ ϖ = q ≫ sB) (c : W ⟶ pullback (T ≫ ι) z) [Etale c]
    (hc : c ≫ pullback.snd (T ≫ ι) z = p ≫ pullback.snd f q)
    [LocallyOfFiniteType (p ≫ pullback.snd f q ≫ q ≫ sB)]
    [QuasiCompact (p ≫ pullback.snd f q ≫ q ≫ sB)] (w₁ : W)
    (hbij : Function.Bijective (Scheme.Hom.residueFieldMap (p ≫ pullback.snd f q ≫ q ≫ sB) w₁))
    (b : B) (hb : q.base ((p ≫ pullback.snd f q).base w₁) = b) (y : A)
    (hy : (c ≫ pullback.fst (T ≫ ι) z).base w₁ = y) :
    ∃ (Ω : Scheme.{u}) (r : Ω ⟶ W) (ω : Ω) (α : Ω ⟶ f.fiber b) (β : Ω ⟶ T.fiber (T.base y)),
      r.base ω = w₁ ∧ Etale α ∧ Etale β ∧ α ≫ f.fiberι b = r ≫ p ≫ pullback.fst f q ∧
      β ≫ T.fiberι (T.base y) = r ≫ c ≫ pullback.fst (T ≫ ι) z ∧
      LocallyOfFiniteType (r ≫ p ≫ pullback.snd f q ≫ q ≫ sB) ∧
      QuasiCompact (r ≫ p ≫ pullback.snd f q ≫ q ≫ sB) := by
  haveI := hι
  subst hb hy
  set π : W ⟶ V := p ≫ pullback.snd f q with hπ
  set g₁ : W ⟶ O := (c ≫ pullback.fst (T ≫ ι) z) ≫ T with hg₁
  have hP : pullback.fst (T ≫ ι) z ≫ (T ≫ ι) = pullback.snd (T ≫ ι) z ≫ z := pullback.condition
  have hgι : g₁ ≫ ι = π ≫ z := by
    calc g₁ ≫ ι = c ≫ (pullback.fst (T ≫ ι) z ≫ T ≫ ι) := by simp [hg₁]
      _ = c ≫ pullback.snd (T ≫ ι) z ≫ z := by rw [hP]
      _ = π ≫ z := by rw [← hc, Category.assoc]
  have hσ : g₁ ≫ (ι ≫ ϖ) = p ≫ pullback.snd f q ≫ q ≫ sB := by
    rw [← Category.assoc, hgι, Category.assoc, hz]; rfl
  have hb1 : Function.Bijective (g₁.residueFieldMap w₁) :=
    fibreEtale_bij_of_comp g₁ (ι ≫ ϖ) w₁ (by rw [hσ]; exact hbij)
  have hb2 : Function.Bijective ((π ≫ q).residueFieldMap w₁) :=
    fibreEtale_bij_of_comp (π ≫ q) sB w₁ (by rw [Category.assoc]; exact hbij)
  haveI i1 : IsIso (g₁.residueFieldMap w₁) := (ConcreteCategory.isIso_iff_bijective _).mpr hb1
  haveI i2 : IsIso ((π ≫ q).residueFieldMap w₁) := (ConcreteCategory.isIso_iff_bijective _).mpr hb2
  let ρ : Spec (O.residueField (g₁ w₁)) ⟶ V :=
    inv (Spec.map (g₁.residueFieldMap w₁)) ≫ W.fromSpecResidueField w₁ ≫ π
  let lam : Spec (O.residueField (g₁ w₁)) ⟶ Spec (B.residueField ((π ≫ q) w₁)) :=
    inv (Spec.map (g₁.residueFieldMap w₁)) ≫ Spec.map ((π ≫ q).residueFieldMap w₁)
  have hlam : lam ≫ B.fromSpecResidueField ((π ≫ q) w₁) = ρ ≫ q := by
    simp only [lam, ρ, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hfrom : O.fromSpecResidueField (g₁ w₁) =
      inv (Spec.map (g₁.residueFieldMap w₁)) ≫ W.fromSpecResidueField w₁ ≫ g₁ := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g₁ w₁, IsIso.inv_hom_id_assoc]
  have hρ : ρ ≫ z = O.fromSpecResidueField (g₁ w₁) ≫ ι := by
    rw [hfrom]; simp only [ρ, Category.assoc, hgι]
  haveI : IsIso lam := by simp only [lam]; infer_instance
  obtain ⟨α₀, hα, hα1⟩ := fibreEtale_exists_alpha f q p ((π ≫ q) w₁) ρ lam hlam
  obtain ⟨β₀, hβ, hβ1⟩ := fibreEtale_exists_beta T ι z c (O.fromSpecResidueField (g₁ w₁)) ρ hρ π hc
  haveI : Nonempty (Spec (O.residueField (g₁ w₁))) := inferInstance
  obtain ⟨pt⟩ := this
  have hpt : π.base w₁ = ρ.base pt := by
    simp [ρ, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  obtain ⟨ω, hω, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := ρ) w₁ pt hpt
  haveI hiso : IsIso (ρ ≫ q ≫ sB) := by
    have h0 := fibreEtale_isIso_fromSpecResidueField_comp
      (p ≫ pullback.snd f q ≫ q ≫ sB) w₁ hbij
    have h1 : IsIso (W.fromSpecResidueField w₁ ≫ π ≫ q ≫ sB) := h0
    have h2 : ρ ≫ q ≫ sB = inv (Spec.map (g₁.residueFieldMap w₁)) ≫
        (W.fromSpecResidueField w₁ ≫ π ≫ q ≫ sB) := by simp [ρ]
    rw [h2]; infer_instance
  obtain ⟨_, _⟩ := fibreEtale_lft_qc_of_isIso_comp ρ (q ≫ sB)
  exact ⟨pullback π ρ, pullback.fst π ρ, ω, α₀, β₀, hω, hα, hβ, hα1, hβ1, inferInstance,
    inferInstance⟩

/-! ### Morphisms into an affine scheme -/

private noncomputable def fibreEtale_ringOf {P : Scheme.{u}} {R : Type u} [CommRing R]
    (f : P ⟶ Spec (.of R)) : R →+* Γ(P, ⊤) :=
  (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop))

private lemma fibreEtale_hom_ext_spec {P : Scheme.{u}} {R : Type u} [CommRing R]
    {f g : P ⟶ Spec (.of R)} (h : fibreEtale_ringOf f = fibreEtale_ringOf g) : f = g := by
  apply ext_to_Spec
  ext x
  exact RingHom.congr_fun h x

private lemma fibreEtale_ringOf_comp_specMap {P : Scheme.{u}} {R R' : Type u} [CommRing R]
    [CommRing R'] (h : P ⟶ Spec (.of R')) (f : R →+* R') :
    fibreEtale_ringOf (h ≫ Spec.map (CommRingCat.ofHom f)) = (fibreEtale_ringOf h).comp f := by
  refine RingHom.ext fun x => ?_
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  have h2 : (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      (Scheme.ΓSpecIso (.of R')).inv (f x) :=
    (congrArg (fun g => g x) (congrArg CommRingCat.Hom.hom this)).symm
  change h.appTop ((Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv x)) = _
  rw [h2]
  rfl

/-- The morphism `Spec A ⟶ 𝔸^J` given by elements `a_j` generating the `k`-algebra `A` is a
monomorphism. -/
private lemma fibreEtale_mono_homOfVector {k : Type u} [CommRing k] {A : Type u} [CommRing A]
    [Algebra k A] {J : Type u} (a : J → A) (hadj : Algebra.adjoin k (Set.range a) = ⊤) :
    Mono (AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (fun j => (Scheme.ΓSpecIso (.of A)).inv (a j))) := by
  refine ⟨fun {Y} g h hgh => ?_⟩
  have hover := AffineSpace.homOfVector_over (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (fun j => (Scheme.ΓSpecIso (.of A)).inv (a j))
  have hk : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      h ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [← hover, ← Category.assoc, hgh, Category.assoc]
  have hkr : (fibreEtale_ringOf g).comp (algebraMap k A) =
      (fibreEtale_ringOf h).comp (algebraMap k A) := by
    rw [← fibreEtale_ringOf_comp_specMap, ← fibreEtale_ringOf_comp_specMap, hk]
  have hco : ∀ j, fibreEtale_ringOf g (a j) = fibreEtale_ringOf h (a j) := by
    intro j
    have := congrArg (fun m => m.appTop (AffineSpace.coord (Spec (.of k)) j)) hgh
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.homOfVector_appTop_coord] at this
    exact this
  apply fibreEtale_hom_ext_spec
  letI : Algebra k Γ(Y, ⊤) := ((fibreEtale_ringOf g).comp (algebraMap k A)).toAlgebra
  let g'' : A →ₐ[k] Γ(Y, ⊤) := { fibreEtale_ringOf g with commutes' := fun r => rfl }
  let h'' : A →ₐ[k] Γ(Y, ⊤) :=
    { fibreEtale_ringOf h with commutes' := fun r => (RingHom.congr_fun hkr r).symm }
  have : g'' = h'' := AlgHom.ext_of_adjoin_eq_top hadj (by rintro _ ⟨j, rfl⟩; exact hco j)
  exact RingHom.ext fun x => AlgHom.congr_fun this x

/-! ### The coordinate ring of the orthant -/

/-- The orthant `ℝ^n_{≥0}` in `ℝ ⊗[ℤ] ℤ^n`. -/
private abbrev fibreEtale_orthant (n : ℕ) : Set (ℝ ⊗[ℤ] (Fin n → ℤ)) :=
  {u | ∀ l : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj l)}

private theorem fibreEtale_mem_orthantMonoid_iff {n : ℕ} (m : Module.Dual ℤ (Fin n → ℤ)) :
    m ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (fibreEtale_orthant n) ↔ ∀ l, 0 ≤ m (Pi.single l 1) := by
  change (∀ u ∈ fibreEtale_orthant n, 0 ≤ pairingBaseChange ℝ _ u (1 ⊗ₜ m)) ↔ _
  refine ⟨fun H l => ?_, fun H u hu => ?_⟩
  · have := H (1 ⊗ₜ Pi.single l 1) (by
      intro l'
      by_cases h : l' = l <;> simp [Pi.single_apply, h])
    simpa using this
  · have hm : m = ∑ l, (m (Pi.single l 1)) • (LinearMap.proj l : Module.Dual ℤ (Fin n → ℤ)) := by
      apply (Pi.basisFun ℤ (Fin n)).ext
      intro i
      simp [Pi.single_apply]
    rw [hm, tmul_sum, map_sum]
    refine Finset.sum_nonneg fun l _ => ?_
    rw [TensorProduct.tmul_smul, map_zsmul]
    exact zsmul_nonneg (hu l) (H l)

private theorem fibreEtale_of'_mem_supportedSubalgebra {k : Type*} [CommSemiring k] {M : Type*}
    [AddCommMonoid M] (P : AddSubmonoid M) {q : M} (hq : q ∈ P) :
    AddMonoidAlgebra.of' k M q ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.coeff_single]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

/-- The monomial map `c ↦ ∑ c_l e_l^*`. -/
private noncomputable def fibreEtale_orthantGen (n : ℕ) :
    (Fin n →₀ ℕ) →+ Module.Dual ℤ (Fin n → ℤ) :=
  AddMonoidHom.mk' (fun c => ∑ l, ((c l : ℕ) : ℤ) • (LinearMap.proj l : Module.Dual ℤ (Fin n → ℤ)))
    (fun c c' => by simp [add_smul, Finset.sum_add_distrib])

private theorem fibreEtale_orthantGen_apply (n : ℕ) (c : Fin n →₀ ℕ) (l : Fin n) :
    fibreEtale_orthantGen n c (Pi.single l 1) = (c l : ℤ) := by
  simp [fibreEtale_orthantGen, Pi.single_apply]

private theorem fibreEtale_orthantGen_surj {n : ℕ} (m : Module.Dual ℤ (Fin n → ℤ))
    (hm : m ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (fibreEtale_orthant n)) :
    ∃ c, fibreEtale_orthantGen n c = m := by
  rw [fibreEtale_mem_orthantMonoid_iff] at hm
  refine ⟨Finsupp.equivFunOnFinite.symm fun l => (m (Pi.single l 1)).toNat, ?_⟩
  apply (Pi.basisFun ℤ (Fin n)).ext
  intro i
  simp only [Pi.basisFun_apply]
  rw [fibreEtale_orthantGen_apply]
  simp [Int.toNat_of_nonneg (hm i)]

private theorem fibreEtale_proj_mem_orthantMonoid {n : ℕ} (l : Fin n) :
    (LinearMap.proj l : Module.Dual ℤ (Fin n → ℤ)) ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (fibreEtale_orthant n) := by
  rw [fibreEtale_mem_orthantMonoid_iff]
  intro l'
  by_cases h : l = l' <;> simp [Pi.single_apply, h]

/-- `k[t_l] → k[P_{ℝ^n_{≥0}}]`, `t_l ↦ χ^{e_l^*}`. -/
private noncomputable def fibreEtale_orthantAlgHom (k : Type*) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (fibreEtale_orthant n)) :=
  MvPolynomial.aeval fun l =>
    ⟨AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (Fin n → ℤ)),
      fibreEtale_of'_mem_supportedSubalgebra _ (fibreEtale_proj_mem_orthantMonoid l)⟩

private theorem fibreEtale_orthantAlgHom_X (k : Type*) [CommRing k] (n : ℕ) (l : Fin n) :
    (fibreEtale_orthantAlgHom k n (MvPolynomial.X l) :
        AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ))) =
      AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (Fin n → ℤ)) := by
  simp [fibreEtale_orthantAlgHom]

private theorem fibreEtale_orthantAlgHom_val (k : Type*) [CommRing k] (n : ℕ)
    (x : MvPolynomial (Fin n) k) :
    (fibreEtale_orthantAlgHom k n x : AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ))) =
      AddMonoidAlgebra.mapDomain (fibreEtale_orthantGen n) x := by
  let g : MvPolynomial (Fin n) k →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ)) :=
    AddMonoidAlgebra.mapDomainAlgHom k k (fibreEtale_orthantGen n)
  have := MvPolynomial.algHom_ext
    (f := (Subalgebra.val _).comp (fibreEtale_orthantAlgHom k n)) (g := g)
    (fun l => by
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, fibreEtale_orthantAlgHom_X]
      change _ = AddMonoidAlgebra.mapDomain (fibreEtale_orthantGen n) (AddMonoidAlgebra.single _ _)
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.of'_apply]
      congr 1
      have : fibreEtale_orthantGen n (Finsupp.single l 1) = LinearMap.proj l := by
        apply (Pi.basisFun ℤ (Fin n)).ext
        intro i
        simp only [Pi.basisFun_apply]
        rw [fibreEtale_orthantGen_apply]
        by_cases h : l = i <;> simp [Pi.single_apply, h, Finsupp.single_apply]
      exact this.symm)
  exact AlgHom.congr_fun this x

private theorem fibreEtale_orthantAlgHom_surjective (k : Type*) [CommRing k] (n : ℕ) :
    Function.Surjective (fibreEtale_orthantAlgHom k n) := by
  classical
  rintro ⟨y, hy⟩
  have hy' : y ∈ AddMonoidAlgebra.supported k k
      ((toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (fibreEtale_orthant n) : AddSubmonoid _) : Set _) := hy
  let g : MvPolynomial (Fin n) k →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ)) :=
    AddMonoidAlgebra.mapDomainAlgHom k k (fibreEtale_orthantGen n)
  have hle : AddMonoidAlgebra.supported k k
      ((toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (fibreEtale_orthant n) : AddSubmonoid _) : Set _) ≤ LinearMap.range g.toLinearMap := by
    rw [AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, rfl⟩ := fibreEtale_orthantGen_surj t ht
    refine ⟨AddMonoidAlgebra.single c 1, ?_⟩
    change AddMonoidAlgebra.mapDomain (fibreEtale_orthantGen n) (AddMonoidAlgebra.single c 1) = _
    rw [AddMonoidAlgebra.mapDomain_single]
  obtain ⟨x, hx⟩ := hle hy'
  refine ⟨x, Subtype.ext ?_⟩
  rw [fibreEtale_orthantAlgHom_val]
  exact hx

/-- The characters `χ^{e_l^*}` generate the coordinate ring of the orthant as a `k`-algebra. -/
private theorem fibreEtale_adjoin_orthant (k : Type u) [CommRing k] (n : ℕ)
    (a : ULift.{u} (Fin n) → supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (fibreEtale_orthant n)))
    (ha : ∀ j, (a j : AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ))) =
      AddMonoidAlgebra.single (LinearMap.proj j.down) 1) :
    Algebra.adjoin k (Set.range a) = ⊤ := by
  have hrange : Set.range a = Set.range (fun l : Fin n =>
      (⟨AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (Fin n → ℤ)),
        fibreEtale_of'_mem_supportedSubalgebra _ (fibreEtale_proj_mem_orthantMonoid l)⟩ :
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
          (fibreEtale_orthant n)))) := by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.down, Subtype.ext (by simp [ha, AddMonoidAlgebra.of'_apply])⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨l⟩, Subtype.ext (by simp [ha, AddMonoidAlgebra.of'_apply])⟩
  rw [hrange, Algebra.adjoin_range_eq_range_aeval]
  exact (AlgHom.range_eq_top (fibreEtale_orthantAlgHom k n)).mpr
    (fibreEtale_orthantAlgHom_surjective k n)

/-- The statement of the fibre lemma, for the data of a toroidal chart with the toric morphism `T`
and the identification `ι` of its target with affine space as abstract variables. -/
private lemma fibreEtale_main {k : Type u} [Field k] {X B V W A O D : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} (f : X ⟶ B) (q : V ⟶ B) [Etale q] (p : W ⟶ pullback f q) [Etale p]
    (T : A ⟶ O) (ι : O ⟶ D) (hι : Mono ι) (z : V ⟶ D) (ϖ : D ⟶ Spec (.of k))
    (hz : z ≫ ϖ = q ≫ sB) (c : W ⟶ pullback (T ≫ ι) z) [Etale c]
    (hc : c ≫ pullback.snd (T ≫ ι) z = p ≫ pullback.snd f q)
    [LocallyOfFiniteType (p ≫ pullback.snd f q ≫ q ≫ sB)]
    [QuasiCompact (p ≫ pullback.snd f q ≫ q ≫ sB)] (w₁ : W)
    (hbij : Function.Bijective (Scheme.Hom.residueFieldMap (p ≫ pullback.snd f q ≫ q ≫ sB) w₁))
    (x₁ : X) (hx₁ : (p ≫ pullback.fst f q).base w₁ = x₁) (y : A)
    (hy : (c ≫ pullback.fst (T ≫ ι) z).base w₁ = y) :
    ∃ (Ω : Scheme.{u}) (ω : Ω) (α : Ω ⟶ f.fiber (f.base x₁)) (β : Ω ⟶ T.fiber (T.base y)),
      LocallyOfFiniteType (α ≫ f.fiberι (f.base x₁) ≫ f ≫ sB) ∧
      QuasiCompact (α ≫ f.fiberι (f.base x₁) ≫ f ≫ sB) ∧ Etale α ∧ Etale β ∧
      (α ≫ f.fiberι (f.base x₁)).base ω = x₁ ∧ (β ≫ T.fiberι (T.base y)).base ω = y := by
  subst hx₁ hy
  have hb : q.base ((p ≫ pullback.snd f q).base w₁) = f.base ((p ≫ pullback.fst f q).base w₁) :=
    (congrArg (fun m => m.base w₁) (show (p ≫ pullback.fst f q) ≫ f =
      (p ≫ pullback.snd f q) ≫ q by
        rw [Category.assoc, Category.assoc, pullback.condition])).symm
  obtain ⟨Ω, r, ω, α, β, hr, hα, hβ, hαf, hβf, hlft, hqc⟩ :=
    fibreEtale_exists_glue (sB := sB) f q p T ι hι z ϖ hz c hc w₁ hbij _ hb _ rfl
  have e : α ≫ f.fiberι (f.base ((p ≫ pullback.fst f q).base w₁)) ≫ f ≫ sB =
      r ≫ p ≫ pullback.snd f q ≫ q ≫ sB := by
    rw [← Category.assoc, hαf]
    simp only [Category.assoc]
    rw [← Category.assoc (pullback.fst f q) f sB, pullback.condition, Category.assoc]
  refine ⟨Ω, ω, α, β, ?_, ?_, hα, hβ, ?_, ?_⟩
  · rwa [e]
  · rwa [e]
  · rw [hαf]; exact congrArg (fun w => (p ≫ pullback.fst f q).base w) hr
  · rw [hβf]; exact congrArg (fun w => (c ≫ pullback.fst _ _).base w) hr

/-- **Fibres of a toroidal chart.** Let `c` be a toroidal chart of `f : X ⟶ B` with respect to
`(D_X, D_B)` over an algebraically closed field `k`, let `w₁` be a closed point of `c.W`, and let
`x₁ = pr_X(p(w₁))` and `y = pr_{X_σ}(c(w₁))`. Then there are a scheme `Ω` of finite type over `k`,
a point `ω ∈ Ω` and étale morphisms `α : Ω ⟶ f⁻¹(f(x₁))` and `β : Ω ⟶ X_φ⁻¹(X_φ(y))` with
`α(ω) = x₁` and `β(ω) = y`, where `X_φ` is the toric morphism of `c.φ`. -/
@[mmp "lem_tsr_wsc_fibre_etale"]
public theorem ToroidalChart.exists_etale_fiber_toricMorphism_fiber {k : Type u} [Field k]
    [IsAlgClosed k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    {DX : Divisor X} {x : X} (c : ToroidalChart sB DB f DX x)
    (w₁ : c.W) (hw₁ : IsClosed ({w₁} : Set c.W)) (x₁ : X)
    (hx₁ : (c.p ≫ pullback.fst f c.q).base w₁ = x₁) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    ∀ y, (c.c ≫ pullback.fst _ _).base w₁ = y →
      ∃ (Ω : Scheme.{u}) (ω : Ω) (α : Ω ⟶ f.fiber (f.base x₁))
        (β : Ω ⟶ (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
          (fun _ _ => rfl) c.mapsTo).fiber
            ((toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
              (fun _ _ => rfl) c.mapsTo).base y)),
        LocallyOfFiniteType (α ≫ f.fiberι (f.base x₁) ≫ f ≫ sB) ∧
        QuasiCompact (α ≫ f.fiberι (f.base x₁) ≫ f ≫ sB) ∧
        Etale α ∧ Etale β ∧
        (α ≫ f.fiberι (f.base x₁)).base ω = x₁ ∧
        (β ≫ Scheme.Hom.fiberι _ _).base ω = y := by
  intro y hy
  haveI : Etale c.q := c.isSNCChart.etale
  haveI : Etale c.p := c.etale_p
  haveI : Etale c.c := c.etale_c
  haveI : LocallyOfFiniteType (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) :=
    c.isVariety.toLocallyOfFiniteType
  haveI : QuasiCompact (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) := c.isVariety.toQuasiCompact
  have hbij := ((closedPoints_of_locallyOfFiniteType_field k).1
    (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) w₁).mp hw₁
  exact fibreEtale_main (sB := sB) f c.q c.p _ _
    (fibreEtale_mono_homOfVector _ (fibreEtale_adjoin_orthant k c.n _ fun j => rfl))
    _ (𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k)) (AffineSpace.homOfVector_over _ _)
    c.c c.c_snd w₁ hbij x₁ hx₁ y hy

end MMP
