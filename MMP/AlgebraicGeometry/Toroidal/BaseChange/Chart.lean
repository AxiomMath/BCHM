module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.Algebra.Monoid.ToricMonoid
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.Algebra.Monoid.SaturatedPushout
import all MMP.AlgebraicGeometry.Toroidal.BaseChange.BaseChartPullback
import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionAux
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.NormalizedModel
public import MMP.Algebra.Monoid.SaturatedPushoutToric
public import MMP.RingTheory.Etale.UnitCharacter
public import MMP.RingTheory.MonoidAlgebra.PushoutNormalizationAux
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseChartExistsAux
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen

/-!
# Toroidal charts of a base change

Let `(W, D_W, f)` be a log smooth `B`-scheme (`MMP.IsLogSmoothOver`), `β : (B'', D'') ⟶ (B, D_B)`
a base modification (`MMP.IsBaseModification`) and `(W'', D_W'', f'')`, with `g : W'' ⟶ W`, the
base change of `(W, D_W, f)` along `β` (`MMP.IsNormalizedBaseChange`). Let `w'' ∈ W''` and let
`(V, u, Q, θ, m, φ : U → W, ψ)` be a toroidal chart (`MMP.ToroidalChartOverBase`) of `W` at
`g(w'')`. Then there are

* a toroidal chart `(V'', v, Q'', θ'', m, φ'' : U'' → W'', ψ'')` of `(W'', D_W'', f'')` at `w''`
  with the same `m`, whose base chart `(V'', v_1, …, v_{r''})` satisfies `V'' ⊆ β⁻¹(V)`;
* a homomorphism `ϑ : ℕ^r → ℕ^{r''}`, `e_i ↦ (a_{ij})_j`, and units `ε_i` on `V''` with
  `β^* u_i = ε_i ∏_j v_j^{a_{ij}}`;
* a homomorphism `ι : Q → Q''` with `ι ∘ θ = θ'' ∘ ϑ`, such that `Q''` is the saturation of the
  image of the pushout `ℕ^{r''} ⊕_{ℕ^r} Q` in the quotient of its group by its torsion, `θ''`
  and `ι` being the two induced maps;
* an étale morphism `γ : U'' → U ×_W W''` with `φ'' = pr_{W''} ∘ γ`,

such that, for every `q ∈ Q`, `(pr_U ∘ γ)^* ψ^* χ^q = e_q · ψ''^* χ^{ι(q)}` for a unit `e_q` on
`U''` killed by every derivation of `𝒪_{U''}` relative to `B''`, and
`(pr_U ∘ γ)^* ψ^* z_j = ψ''^* z_j` for `j ≤ m`.

## Main results

* `MMP.ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange`: a toroidal chart of `W`
  at `g(w'')` induces a toroidal chart of the base change `W''` at `w''`, together with the maps
  `ϑ`, `ι`, `γ` and the units `ε_i`, `e_q`.

## Implementation notes

* `ℕ^r` is `ULift (Fin r) →₀ ℕ`, as in `MMP.IsBaseChart`, and `e_i` is `Finsupp.single i 1`.
  The exponent `a_{ij}` is the `j`-th coordinate of `ϑ(e_i)`, so the matrix `(a_{ij})` is
  recorded through `ϑ`. The pullback `β^* u_i` to `V''` is `β.app V` followed by the restriction
  from `β⁻¹(V)` to `V''`.
* The pushout `P = ℕ^{r''} ⊕_{ℕ^r} Q` is not formed. Its group is
  `Pᵍᵖ = (ℤ^{r''} ⊕ Qᵍᵖ) / {(ϑ(a), -θ(a)) : a ∈ ℤ^r}`, and the pair `(θ'', ι)` induces
  `P → Q''`. Since `Q''` is a toric monoid (torsion-free and saturated in `Q''ᵍᵖ`), `Q''` with the
  maps `θ''`, `ι` is the saturation of the image of `P` in `Pᵍᵖ / torsion` exactly when
  1. every element of `Q''` has a nonzero multiple of the form `θ''(b) + ι(q)`;
  2. every element `x` of `Q''` satisfies `x + θ''(b') + ι(q') = θ''(b) + ι(q)` for some
     `b, b', q, q'`, i.e. `Pᵍᵖ → Q''ᵍᵖ` is surjective;
  3. if `θ''(b) + ι(q) = θ''(b') + ι(q')`, then `(b - b', q - q')` is torsion in `Pᵍᵖ`, i.e. for
     some `n ≠ 0` and `a, a' ∈ ℕ^r`, `n b + ϑ(a) = n b' + ϑ(a')` and `n q + θ(a') = n q' + θ(a)`;
     so the kernel of `Pᵍᵖ → Q''ᵍᵖ` is the torsion subgroup.
  `MMP.ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange` states these three
  conditions.
* The monomial `χ^q` on the model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is the pullback of
  `AddMonoidAlgebra.of' k Q q ∈ k[Q] = Γ(𝔸_Q)` along the projection `M → 𝔸_Q`, and `z_j` is
  `AlgebraicGeometry.AffineSpace.coord`. The index `j : Fin m` of `z_j` on the model of the new
  chart is transported along `m'' = m`.
* The base field `k` is algebraically closed of characteristic zero, in place of `k = ℂ` in
  Abramovich–Karu. The `N`-th roots of the units `ε_i` are extracted by a finite étale cover, and
  `k[Γ_t]`, `Γ_t` the torsion of `Pᵍᵖ`, splits into copies of `k`.
* The new chart is built on an étale cover `S = Spec R'` of `V''` on which the units `ε_i` have a
  character `λ` of `Qᵍᵖ`. The scheme `E = U ×_V S` is étale over `W ×_B B''` and over the model
  `V̂ ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Normalization commutes with étale base change, so the normalization of
  `E` in the preimage of `B'' ∖ D''` is étale over `W''` and over the disjoint union of the toric
  models, and `U''` is the part of the latter indexed by a character `κ` of `Γ_t`.
* A derivation of `𝒪_{U''}` relative to `B''` is
  `(PresheafOfModulesOfCommRing.unit c''.U.presheaf).Derivation (c''.φ ≫ f'').c`, as in
  `MMP.IsLogDerivation`. The unit `e_q = λ(q) κ̃(q)` is the pullback of a unit of `R'` (the
  constant `κ̃(q) ∈ kˣ` is absorbed into `λ(q)`), and `S` is étale over `B''`, so these
  derivations kill it.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace BaseChangeChartAux

/-! ### Normalization and étale base change -/

private theorem exists_iso_normalization_of_iso {X₁ X₂ Y : Scheme.{u}} (i : X₁ ≅ X₂) (f : X₂ ⟶ Y)
    (f₁ : X₁ ⟶ Y) (hf : i.hom ≫ f = f₁)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f₁] [QuasiSeparated f₁] :
    ∃ e : f₁.normalization ≅ f.normalization,
      e.hom ≫ f.fromNormalization = f₁.fromNormalization := by
  subst hf
  have h1 : i.hom ≫ f = (i.hom ≫ f.toNormalization) ≫ f.fromNormalization := by simp
  have h2 : f = (i.inv ≫ (i.hom ≫ f).toNormalization) ≫ (i.hom ≫ f).fromNormalization := by simp
  let e₁ := Scheme.Hom.normalizationDesc (i.hom ≫ f) (i.hom ≫ f.toNormalization)
    f.fromNormalization h1
  let e₂ := Scheme.Hom.normalizationDesc f (i.inv ≫ (i.hom ≫ f).toNormalization)
    (i.hom ≫ f).fromNormalization h2
  have he₁ : e₁ ≫ f.fromNormalization = (i.hom ≫ f).fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have he₂ : e₂ ≫ (i.hom ≫ f).fromNormalization = f.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have te₁ : (i.hom ≫ f).toNormalization ≫ e₁ = i.hom ≫ f.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have te₂ : f.toNormalization ≫ e₂ = i.inv ≫ (i.hom ≫ f).toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  refine ⟨⟨e₁, e₂, ?_, ?_⟩, he₁⟩
  · refine Scheme.Hom.normalization.hom_ext (i.hom ≫ f) _ _ (i.hom ≫ f).fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, te₁, Category.assoc, te₂]; simp
    · rw [Category.assoc, he₂, he₁]
    · simp
  · refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, te₂, Category.assoc, te₁]; simp
    · rw [Category.assoc, he₁, he₂]
    · simp

/-- Normalization commutes with smooth base change, for a pullback square. -/
private theorem exists_isPullback_normalization {X P E X' : Scheme.{u}} (f : X ⟶ P) (a : E ⟶ P)
    [QuasiCompact f] [QuasiSeparated f] [Smooth a] (f' : X' ⟶ E) (fX : X' ⟶ X)
    (h : IsPullback fX f' f a) [QuasiCompact f'] [QuasiSeparated f'] :
    ∃ n : f'.normalization ⟶ f.normalization,
      IsPullback n f'.fromNormalization f.fromNormalization a := by
  let i : X' ≅ pullback f a := h.isoPullback
  have hi : i.hom ≫ pullback.snd f a = f' := h.isoPullback_hom_snd
  obtain ⟨e, he⟩ := exists_iso_normalization_of_iso i (pullback.snd f a) f' hi
  let N := f.normalizationPullback a
  have hN : N ≫ pullback.snd _ _ = (pullback.snd f a).fromNormalization :=
    Scheme.Hom.normalizationPullback_snd f a
  refine ⟨e.hom ≫ N ≫ pullback.fst _ _, ?_⟩
  refine IsPullback.of_iso_pullback ⟨?_⟩ (e ≪≫ asIso N) ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc N, hN,
      ← Category.assoc, he]
  · simp [N]
  · simp [N, hN, he]

private theorem exists_isPullback_normalization_opens {P E : Scheme.{u}} (P₀ : P.Opens)
    (a : E ⟶ P) [QuasiCompact P₀.ι] [QuasiSeparated P₀.ι] [Smooth a] (E₀ : E.Opens)
    (hE : E₀ = a ⁻¹ᵁ P₀) [QuasiCompact E₀.ι] [QuasiSeparated E₀.ι] :
    ∃ n : E₀.ι.normalization ⟶ P₀.ι.normalization,
      IsPullback n E₀.ι.fromNormalization P₀.ι.fromNormalization a := by
  subst hE
  exact exists_isPullback_normalization P₀.ι a _ _ (isPullback_morphismRestrict a P₀)

private theorem exists_point_of_isPullback {A B C D : Scheme.{u}} {fst : A ⟶ B} {snd : A ⟶ C}
    {f : B ⟶ D} {g : C ⟶ D} (h : IsPullback fst snd f g) (y : B) (x : C) (hxy : f y = g x) :
    ∃ z : A, fst z = y ∧ snd z = x := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) y x hxy
  refine ⟨h.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]; exact hz1
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd]; exact hz2

/-- Two étale charts of a scheme `E` over `P` and `Y`, which agree on the opens `P₀`, `Y₀`, give an
étale cover of the normalizations. -/
private theorem exists_etale_cover_of_normalization {P E Y W Z : Scheme.{u}} (a : E ⟶ P)
    (b : E ⟶ Y) [Etale a] [Etale b] (P₀ : P.Opens) (Y₀ : Y.Opens) (hopen : a ⁻¹ᵁ P₀ = b ⁻¹ᵁ Y₀)
    [QuasiCompact P₀.ι] [QuasiSeparated P₀.ι] [QuasiCompact Y₀.ι] [QuasiSeparated Y₀.ι]
    (pW : W ⟶ P) (eW : W ≅ P₀.ι.normalization) (hW : eW.hom ≫ P₀.ι.fromNormalization = pW)
    (pZ : Z ⟶ Y) (eZ : Z ≅ Y₀.ι.normalization) (hZ : eZ.hom ≫ Y₀.ι.fromNormalization = pZ) :
    ∃ (N : Scheme.{u}) (nW : N ⟶ W) (nZ : N ⟶ Z) (nE : N ⟶ E), Etale nW ∧ Etale nZ ∧
      nW ≫ pW = nE ≫ a ∧ nZ ≫ pZ = nE ≫ b ∧
      ∀ w : W, (∃ x : E, a x = pW w) → ∃ n : N, nW n = w := by
  have : QuasiCompact (a ⁻¹ᵁ P₀).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_morphismRestrict a P₀)
      ‹QuasiCompact P₀.ι›
  have : QuasiSeparated (a ⁻¹ᵁ P₀).ι :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) (isPullback_morphismRestrict a P₀)
      ‹QuasiSeparated P₀.ι›
  have : QuasiCompact (b ⁻¹ᵁ Y₀).ι := hopen ▸ ‹QuasiCompact (a ⁻¹ᵁ P₀).ι›
  have : QuasiSeparated (b ⁻¹ᵁ Y₀).ι := hopen ▸ ‹QuasiSeparated (a ⁻¹ᵁ P₀).ι›
  obtain ⟨nP, hP⟩ := exists_isPullback_normalization_opens P₀ a (a ⁻¹ᵁ P₀) rfl
  obtain ⟨nY, hY⟩ := exists_isPullback_normalization_opens Y₀ b (a ⁻¹ᵁ P₀) hopen
  have hnP : Etale nP := MorphismProperty.of_isPullback (P := @Etale) hP.flip ‹Etale a›
  have hnY : Etale nY := MorphismProperty.of_isPullback (P := @Etale) hY.flip ‹Etale b›
  refine ⟨(a ⁻¹ᵁ P₀).ι.normalization, nP ≫ eW.inv, nY ≫ eZ.inv, (a ⁻¹ᵁ P₀).ι.fromNormalization,
    inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [← hW]; simp [hP.w]
  · rw [← hZ]; simp [hY.w]
  · intro w ⟨x, hx⟩
    obtain ⟨n, hn, -⟩ := exists_point_of_isPullback hP (eW.hom w) x
      (by rw [← hW] at hx; exact hx.symm ▸ rfl)
    refine ⟨n, ?_⟩
    rw [Scheme.Hom.comp_apply, hn]
    simp

private theorem isPullback_of_comp_mono {C : Type*} [Category C] {A B X Y Z : C} {fst : A ⟶ X}
    {snd : A ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (m : Z ⟶ B) [Mono m]
    (h : IsPullback fst snd (f ≫ m) (g ≫ m)) : IsPullback fst snd f g := by
  have w : fst ≫ f = snd ≫ g := by
    rw [← cancel_mono m]; simpa using h.w
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w
    (fun s => h.lift s.fst s.snd (by simp [reassoc_of% s.condition]))
    (fun s => by simp) (fun s => by simp) (fun s l h1 h2 => ?_))
  exact h.hom_ext (by simpa using h1) (by simpa using h2)

/-- The auxiliary scheme `E = U ×_V S` over `P = W ×_B B''` and over the model. -/
private theorem exists_aux_scheme {W B B'' U M V₀ S Y : Scheme.{u}} (f : W ⟶ B) (β : B'' ⟶ B)
    (φ : U ⟶ W) [Etale φ] (ψ : U ⟶ M) (prV : M ⟶ V₀) (ιV : V₀ ⟶ B) [Mono ιV]
    (hψ : ψ ≫ prV ≫ ιV = φ ≫ f)
    (s : S ⟶ B'') [Etale s] (ρ : S ⟶ V₀) (hs : s ≫ β = ρ ≫ ιV) (h : Y ⟶ M) (pS : Y ⟶ S)
    (hY : IsPullback pS h ρ prV) [Etale ψ] :
    ∃ (E : Scheme.{u}) (a : E ⟶ pullback f β) (b : E ⟶ Y) (eU : E ⟶ U) (eS : E ⟶ S),
      Etale a ∧ Etale b ∧ a ≫ pullback.fst f β = eU ≫ φ ∧ a ≫ pullback.snd f β = eS ≫ s ∧
      b ≫ pS = eS ∧ b ≫ h = eU ≫ ψ ∧
      ∀ (p : ↥(pullback f β)) (u : U) (s₀ : S), pullback.fst f β p = φ u →
        pullback.snd f β p = s s₀ → ∃ e : E, a e = p := by
  let q : pullback (pullback.snd f β) s ⟶ pullback f β := pullback.fst _ _
  let qS : pullback (pullback.snd f β) s ⟶ S := pullback.snd _ _
  let g : pullback (pullback.snd f β) s ⟶ W := q ≫ pullback.fst f β
  have hq : Etale q := inferInstance
  let E := pullback φ g
  let eU : E ⟶ U := pullback.fst φ g
  let eP : E ⟶ pullback (pullback.snd f β) s := pullback.snd φ g
  have sqA : IsPullback q qS (pullback.snd f β) s := IsPullback.of_hasPullback _ _
  have sqB : IsPullback (pullback.fst f β) (pullback.snd f β) f β := IsPullback.of_hasPullback _ _
  have sqC : IsPullback g qS f (s ≫ β) := sqA.paste_horiz sqB
  have sqD : IsPullback eP eU g φ := (IsPullback.of_hasPullback φ g).flip
  have rect : IsPullback (eP ≫ qS) eU (s ≫ β) (φ ≫ f) := sqD.paste_horiz sqC.flip
  have rect' : IsPullback (eP ≫ qS) eU ρ (ψ ≫ prV) := by
    refine isPullback_of_comp_mono ιV ?_
    rw [← hs, Category.assoc, hψ]; exact rect
  let b : E ⟶ Y := hY.lift (eP ≫ qS) (eU ≫ ψ) (by simpa using rect'.w)
  have hb1 : b ≫ pS = eP ≫ qS := hY.lift_fst _ _ _
  have hb2 : b ≫ h = eU ≫ ψ := hY.lift_snd _ _ _
  have hbpb : IsPullback b eU h ψ :=
    IsPullback.of_right (h₁₁ := b) (h₁₂ := pS) (v₁₁ := eU) (v₁₂ := h) (v₁₃ := ρ) (h₂₁ := ψ)
      (h₂₂ := prV) (by rw [hb1]; exact rect') hb2 hY
  refine ⟨E, eP ≫ q, b, eU, eP ≫ qS, ?_, ?_, ?_, ?_, hb1, hb2, ?_⟩
  · have : Etale eP := inferInstance
    infer_instance
  · exact MorphismProperty.of_isPullback (P := @Etale) hbpb.flip ‹Etale ψ›
  · have := sqD.w
    simp only [Category.assoc, g] at *
    exact this
  · simp [q, qS, pullback.condition]
  · intro p u s₀ hp hp'
    obtain ⟨z, hz1, hz2⟩ := exists_point_of_isPullback sqA p s₀ hp'
    obtain ⟨e, he1, he2⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ) (g := g) u z
      (by rw [← hp, ← hz1]; rfl)
    exact ⟨e, by
      simp only [Scheme.Hom.comp_apply]; change q (pullback.snd φ g e) = p; rw [he2, hz1]⟩

/-! ### Base change of the toroidal model along a morphism of bases -/

private theorem exists_isPullback_model {σ : Type u} {S V₁ A T : Scheme.{u}} (ρ : S ⟶ V₁)
    (a : V₁ ⟶ A) (t : T ⟶ A) (s : S ⟶ A) (hs : ρ ≫ a = s) :
    ∃ h : 𝔸(σ; pullback s t) ⟶ 𝔸(σ; pullback a t),
      IsPullback ((𝔸(σ; _) ↘ _) ≫ pullback.fst s t) h ρ ((𝔸(σ; _) ↘ _) ≫ pullback.fst a t) ∧
      (h ≫ (𝔸(σ; _) ↘ _)) ≫ pullback.snd a t = (𝔸(σ; _) ↘ _) ≫ pullback.snd s t ∧
      ∀ j : σ, h.appTop (AffineSpace.coord _ j) = AffineSpace.coord _ j := by
  subst hs
  let h₀ : pullback (ρ ≫ a) t ⟶ pullback a t :=
    pullback.map (ρ ≫ a) t a t ρ (𝟙 T) (𝟙 A) (by simp) (by simp)
  have hsq : IsPullback (pullback.fst (ρ ≫ a) t) h₀ ρ (pullback.fst a t) := by
    have rect : IsPullback (pullback.snd (ρ ≫ a) t) (pullback.fst (ρ ≫ a) t) t (ρ ≫ a) :=
      (IsPullback.of_hasPullback (ρ ≫ a) t).flip
    have right : IsPullback (pullback.snd a t) (pullback.fst a t) t a :=
      (IsPullback.of_hasPullback a t).flip
    have comm : h₀ ≫ pullback.snd a t = pullback.snd (ρ ≫ a) t := by simp [h₀]
    have := IsPullback.of_right (h₁₁ := h₀) (h₁₂ := pullback.snd a t)
      (v₁₁ := pullback.fst (ρ ≫ a) t)
      (v₁₂ := pullback.fst a t) (v₁₃ := t) (h₂₁ := ρ) (h₂₂ := a) (by rw [comm]; exact rect)
      (by simp [h₀]) right
    exact this.flip
  refine ⟨AffineSpace.map σ h₀, ?_, ?_, fun j => AffineSpace.map_appTop_coord _ _⟩
  · exact (AffineSpace.isPullback_map (n := σ) h₀).flip.paste_horiz hsq
  · rw [AffineSpace.map_over, Category.assoc]; simp [h₀]

/-! ### Characters of a quotient group -/

private theorem exists_addChar_ext {k : Type*} [Field k] [IsAlgClosed k] {Γ : Type*}
    [AddCommGroup Γ] (T L : AddSubgroup Γ) (hTL : ∀ t ∈ T, t ∈ L → t = 0) (κ : AddChar T k) :
    ∃ ψ : AddChar Γ k, (∀ t : T, ψ t = κ t) ∧ ∀ l ∈ L, ψ l = 1 := by
  have hne : ∀ t : T, κ t ≠ 0 := by
    intro t h0
    have := AddChar.map_add_eq_mul κ t (-t)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
    exact one_ne_zero this
  let g : T →+ Additive kˣ :=
    { toFun := fun t => Additive.ofMul (Units.mk0 (κ t) (hne t))
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [AddChar.map_add_eq_mul] }
  let f : T →+ Γ ⧸ L := (QuotientAddGroup.mk' L).comp T.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have : (t : Γ) ∈ L := (QuotientAddGroup.eq_zero_iff _).1 ht
    exact Subtype.ext (hTL t t.2 this)
  letI : DivisibleBy (Additive kˣ) ℤ := by
    refine AddCommGroup.divisibleByIntOfSMulTopEqTop (A := Additive kˣ) ?_
    intro n hn
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ (n = m ∨ n = -m) := ⟨n.natAbs, by omega, by omega⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero hm.1
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : kˣ).val hm0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.1] at hc
      exact (a.toMul).ne_zero hc.symm
    let u : kˣ := Units.mk0 c hc0
    have hu : u ^ m = a.toMul := Units.ext (by simpa [u] using hc)
    rcases hm.2 with h | h
    · refine ⟨Additive.ofMul u, ?_, ?_⟩
      · trivial
      · rw [h]; simp [← ofMul_pow, hu]
    · refine ⟨Additive.ofMul u⁻¹, ?_, ?_⟩
      · trivial
      · rw [h]; simp [← ofMul_pow, hu]
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (A := Additive kˣ)).extension_property_addMonoidHom
    f hf g
  refine ⟨{ toFun := fun x => ((h (QuotientAddGroup.mk x)).toMul : kˣ).val
            map_zero_eq_one' := by simp
            map_add_eq_mul' := fun a b => by simp [← Units.val_mul] }, ?_, ?_⟩
  · intro t
    have := congrArg (fun φ => ((φ t).toMul : kˣ).val) hh
    simpa [g, f] using this
  · intro l hl
    have : (QuotientAddGroup.mk l : Γ ⧸ L) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hl
    simp [this]

/-! ### The saturated pushout -/

section SaturatedPushout

open Algebra (GrothendieckAddGroup)

variable {P Q R : Type u} [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid R] (θ : P →+ Q)
  (ϑ : P →+ R)

/-- The group `Γ = (Rᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}` of the pushout. -/
private abbrev Gam := (GrothendieckAddGroup R × GrothendieckAddGroup Q) ⧸
  ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
    (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range

private abbrev GamF := Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ)

private noncomputable def spπ : R × Q →+ GamF θ ϑ :=
  (QuotientAddGroup.mk' _).comp ((QuotientAddGroup.mk' _).comp
      (GrothendieckAddGroup.of.prodMap GrothendieckAddGroup.of))

private noncomputable def spVal (x : (saturatedPushout θ ϑ).pt) : GamF θ ϑ := Subtype.val x

private theorem spVal_inl (q : Q) :
    spVal θ ϑ ((saturatedPushout θ ϑ).inl.hom q) = spπ θ ϑ (0, q) := rfl
private theorem spVal_inr (b : R) :
    spVal θ ϑ ((saturatedPushout θ ϑ).inr.hom b) = spπ θ ϑ (b, 0) := rfl
private theorem spVal_add (x y : (saturatedPushout θ ϑ).pt) :
    spVal θ ϑ (x + y) = spVal θ ϑ x + spVal θ ϑ y := rfl
private theorem spVal_injective : Function.Injective (spVal θ ϑ) := fun x y h => Subtype.ext h
private theorem spVal_nsmul (n : ℕ) (x : (saturatedPushout θ ϑ).pt) :
    spVal θ ϑ (n • x) = n • spVal θ ϑ x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, spVal_add, ih, succ_nsmul]
private theorem exists_nsmul_mem (x : (saturatedPushout θ ϑ).pt) :
    ∃ n : ℕ, n ≠ 0 ∧ n • spVal θ ϑ x ∈ AddMonoidHom.mrange (spπ θ ϑ) := x.2

private theorem spπ_apply (b : R) (q : Q) :
    spπ θ ϑ (b, q) = QuotientAddGroup.mk (QuotientAddGroup.mk
      (GrothendieckAddGroup.of b, GrothendieckAddGroup.of q) : Gam θ ϑ) := rfl

private theorem sp_nsmul (x : (saturatedPushout θ ϑ).pt) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ (b : R) (q : Q),
      n • x = (saturatedPushout θ ϑ).inr.hom b + (saturatedPushout θ ϑ).inl.hom q := by
  obtain ⟨n, hn, ⟨b, q⟩, hbq⟩ := exists_nsmul_mem θ ϑ x
  refine ⟨n, hn, b, q, spVal_injective θ ϑ ?_⟩
  rw [spVal_nsmul, spVal_add, spVal_inl, spVal_inr, ← hbq, ← map_add]
  simp

private theorem sp_surj (x : (saturatedPushout θ ϑ).pt) :
    ∃ (b b' : R) (q q' : Q), x + (saturatedPushout θ ϑ).inr.hom b' +
      (saturatedPushout θ ϑ).inl.hom q' =
      (saturatedPushout θ ϑ).inr.hom b + (saturatedPushout θ ϑ).inl.hom q := by
  obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (spVal θ ϑ x)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨a₁, a₂, rfl⟩ := Helpers_lem_tzn1_base_change_chart_integral_closure.gg_exists y₁
  obtain ⟨c₁, c₂, rfl⟩ := Helpers_lem_tzn1_base_change_chart_integral_closure.gg_exists y₂
  refine ⟨a₁, a₂, c₁, c₂, spVal_injective θ ϑ ?_⟩
  rw [spVal_add, spVal_add, spVal_add, spVal_inl, spVal_inr, spVal_inl, spVal_inr, ← hg]
  have h1 : ∀ (a : R) (c : Q), spπ θ ϑ (a, 0) + spπ θ ϑ (0, c) = spπ θ ϑ (a, c) := fun a c => by
    rw [← map_add]; simp
  have h3 : (QuotientAddGroup.mk (QuotientAddGroup.mk
      (GrothendieckAddGroup.of a₁ - GrothendieckAddGroup.of a₂,
        GrothendieckAddGroup.of c₁ - GrothendieckAddGroup.of c₂) : Gam θ ϑ) : GamF θ ϑ) =
      spπ θ ϑ (a₁, c₁) - spπ θ ϑ (a₂, c₂) := by
    rw [spπ_apply, spπ_apply, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, Prod.mk_sub_mk]
  rw [h3, h1, add_assoc, h1, sub_add_cancel]

private theorem sp_eq [IsCancelAdd Q] [IsCancelAdd R] (b b' : R) (q q' : Q)
    (h : (saturatedPushout θ ϑ).inr.hom b + (saturatedPushout θ ϑ).inl.hom q =
      (saturatedPushout θ ϑ).inr.hom b' + (saturatedPushout θ ϑ).inl.hom q') :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a a' : P, n • b + ϑ a = n • b' + ϑ a' ∧ n • q + θ a' = n • q' + θ a := by
  have h1 := congrArg (spVal θ ϑ) h
  rw [spVal_add, spVal_add, spVal_inl, spVal_inr, spVal_inl, spVal_inr, ← map_add,
    ← map_add] at h1
  simp only [Prod.mk_add_mk, add_zero, zero_add] at h1
  rw [spπ_apply, spπ_apply, QuotientAddGroup.eq] at h1
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ((AddCommGroup.mem_torsion _).1 h1)
  have hz' : (QuotientAddGroup.mk (n • (-(GrothendieckAddGroup.of b, GrothendieckAddGroup.of q) +
      (GrothendieckAddGroup.of b', GrothendieckAddGroup.of q'))) : Gam θ ϑ) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]
    exact hz
  rw [QuotientAddGroup.eq_zero_iff] at hz'
  obtain ⟨c, hc⟩ := hz'
  obtain ⟨a₁, a₂, rfl⟩ := Helpers_lem_tzn1_base_change_chart_integral_closure.gg_exists c
  have hc1 := congrArg Prod.fst hc
  have hc2 := congrArg Prod.snd hc
  simp only [AddMonoidHom.prod_apply, AddMonoidHom.neg_apply, map_sub, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    Helpers_lem_tzn1_base_change_chart_integral_closure.lift_of_apply',
    AddMonoidHom.comp_apply] at hc1 hc2
  have key : ∀ {G : Type _} [AddCommGroup G] (A B C D : G), A - B = -C + D → C + A = D + B := by
    intro G _ A B C D h
    have : C + A - (D + B) = (A - B) - (-C + D) := by abel
    rw [h, sub_self] at this
    exact sub_eq_zero.1 this
  refine ⟨n, hn.ne', a₁, a₂, ?_, ?_⟩
  · apply GrothendieckAddGroup.of_injective
    simp only [map_add, map_nsmul]
    rw [Prod.fst_sub] at hc1
    rw [smul_add, smul_neg] at hc1
    exact key _ _ _ _ hc1
  · apply GrothendieckAddGroup.of_injective
    simp only [map_add, map_nsmul]
    rw [Prod.snd_sub, neg_sub_neg, smul_add, smul_neg] at hc2
    exact key _ _ _ _ hc2

/-- The classes `[(y, 0)]` meet the torsion trivially. -/
private theorem sp_torsion_inl
    (hθ : Function.Injective (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ)))
    (hR : ∀ (z : GrothendieckAddGroup R) (n : ℕ), n ≠ 0 → n • z = 0 → z = 0)
    (z : GrothendieckAddGroup R)
    (hz : (QuotientAddGroup.mk (z, 0) : Gam θ ϑ) ∈ AddCommGroup.torsion (Gam θ ϑ)) : z = 0 := by
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ((AddCommGroup.mem_torsion _).1 hz)
  have h2 : (QuotientAddGroup.mk (n • ((z, 0) : GrothendieckAddGroup R × GrothendieckAddGroup Q)) :
      Gam θ ϑ) = 0 := by
    rw [QuotientAddGroup.mk_nsmul]; exact hz
  rw [QuotientAddGroup.eq_zero_iff] at h2
  obtain ⟨c, hc⟩ := h2
  have hc1 := congrArg Prod.fst hc
  have hc2 := congrArg Prod.snd hc
  simp only [AddMonoidHom.prod_apply, AddMonoidHom.neg_apply, Prod.smul_fst, Prod.smul_snd,
    smul_zero, neg_eq_zero] at hc1 hc2
  have hc0 : c = 0 := hθ (by rw [hc2, map_zero])
  rw [hc0, map_zero] at hc1
  exact hR z n hn.ne' hc1.symm

/-- The additive map underlying `spVal`. -/
private noncomputable def spValHom : (saturatedPushout θ ϑ).pt →+ GamF θ ϑ where
  toFun := spVal θ ϑ
  map_zero' := rfl
  map_add' := spVal_add θ ϑ

/-- `θ''ᵍᵖ` is injective. -/
private theorem sp_injective_gp
    (hθ : Function.Injective (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ)))
    (hR : ∀ (z : GrothendieckAddGroup R) (n : ℕ), n ≠ 0 → n • z = 0 → z = 0) :
    Function.Injective (GrothendieckAddGroup.lift
      ((GrothendieckAddGroup.of (M := (saturatedPushout θ ϑ).pt)).comp
        (saturatedPushout θ ϑ).inr.hom)) := by
  let F : GrothendieckAddGroup R →+ GamF θ ϑ :=
    ((QuotientAddGroup.mk' _).comp (QuotientAddGroup.mk' _)).comp
      (AddMonoidHom.inl (GrothendieckAddGroup R) (GrothendieckAddGroup Q))
  have hcomp : (GrothendieckAddGroup.lift (spValHom θ ϑ)).comp (GrothendieckAddGroup.lift
      ((GrothendieckAddGroup.of (M := (saturatedPushout θ ϑ).pt)).comp
        (saturatedPushout θ ϑ).inr.hom)) = F := by
    apply GrothendieckAddGroup.lift.symm.injective
    ext a
    simp only [GrothendieckAddGroup.lift_symm_apply, AddMonoidHom.comp_apply]
    rw [Helpers_lem_tzn1_base_change_chart_integral_closure.lift_of_apply']
    simp only [AddMonoidHom.comp_apply]
    rw [Helpers_lem_tzn1_base_change_chart_integral_closure.lift_of_apply']
    show spπ θ ϑ (a, 0) = _
    simp [spπ, F]
    rfl
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have : (QuotientAddGroup.mk (y, 0) : Gam θ ϑ) ∈ AddCommGroup.torsion (Gam θ ϑ) :=
      (QuotientAddGroup.eq_zero_iff _).1 hy
    exact sp_torsion_inl θ ϑ hθ hR y this
  refine Function.Injective.of_comp (f := ⇑(GrothendieckAddGroup.lift (spValHom θ ϑ))) ?_
  rw [← AddMonoidHom.coe_comp, hcomp]
  exact hF

/-- Extensions `κ̃` of the characters `κ` of the torsion subgroup, trivial on `[(y, 0)]`. -/
private theorem exists_kappa {k : Type*} [Field k] [IsAlgClosed k]
    (hθ : Function.Injective (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ)))
    (hR : ∀ (z : GrothendieckAddGroup R) (n : ℕ), n ≠ 0 → n • z = 0 → z = 0) :
    ∃ κ' : AddChar (AddCommGroup.torsion (Gam θ ϑ)) k → AddChar (Gam θ ϑ) k,
      (∀ κ (t : AddCommGroup.torsion (Gam θ ϑ)), κ' κ t = κ t) ∧
      ∀ κ (y : GrothendieckAddGroup R), κ' κ (QuotientAddGroup.mk (y, 0)) = 1 := by
  let L : AddSubgroup (Gam θ ϑ) := AddSubgroup.map (QuotientAddGroup.mk' _)
    (AddMonoidHom.range (AddMonoidHom.inl (GrothendieckAddGroup R) (GrothendieckAddGroup Q)))
  have hTL : ∀ t ∈ AddCommGroup.torsion (Gam θ ϑ), t ∈ L → t = 0 := by
    intro t ht hL
    obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hL
    have : y = 0 := sp_torsion_inl θ ϑ hθ hR y ht
    rw [this, map_zero, map_zero]
  choose ψ hψ using fun κ : AddChar (AddCommGroup.torsion (Gam θ ϑ)) k =>
    exists_addChar_ext (k := k) (AddCommGroup.torsion (Gam θ ϑ)) L hTL κ
  exact ⟨ψ, fun κ t => (hψ κ).1 t, fun κ y => (hψ κ).2 _ ⟨_, ⟨y, rfl⟩, rfl⟩⟩

end SaturatedPushout

/-- The group completion of `ℕ^J` is torsion-free. -/
private theorem gg_finsupp_torsionFree {J : Type*}
    (z : Algebra.GrothendieckAddGroup (J →₀ ℕ)) (n : ℕ) (hn : n ≠ 0) (hz : n • z = 0) :
    z = 0 := by
  let ν : Algebra.GrothendieckAddGroup (J →₀ ℕ) →+ (J →₀ ℤ) :=
    Algebra.GrothendieckAddGroup.lift (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have hν : ∀ a, ν (Algebra.GrothendieckAddGroup.of a) =
      Finsupp.mapRange (Nat.castAddMonoidHom ℤ) (by simp) a := by
    intro a
    exact Helpers_lem_tzn1_base_change_chart_integral_closure.lift_of_apply' _ a
  have h1 : ν z = 0 := by
    have := congrArg ν hz
    rw [map_nsmul, map_zero] at this
    exact (smul_eq_zero_iff_right hn).1 this
  obtain ⟨a, b, rfl⟩ := Helpers_lem_tzn1_base_change_chart_integral_closure.gg_exists z
  rw [map_sub, hν, hν, sub_eq_zero] at h1
  have : a = b := Finsupp.mapRange_injective _ (by simp) Nat.cast_injective h1
  rw [this, sub_self]

/-! ### An étale cover on which the units of the base chart have a character -/

/-- The finite étale faithfully flat cover on which the units have the required character. -/
private theorem exists_ring_data {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {Q : Type u} [AddCommMonoid Q] [AddMonoid.FG Q]
    {r : ℕ} (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)))
    (ε : Fin r → Aˣ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra A R') (_ : Algebra k R'),
      IsScalarTower k A R' ∧ Algebra.FiniteType k R' ∧ Algebra.Etale A R' ∧
      Function.Surjective (PrimeSpectrum.comap (algebraMap A R')) ∧
      ∃ χ : Multiplicative (Algebra.GrothendieckAddGroup Q) →* R'ˣ, ∀ i : ULift.{u} (Fin r),
        χ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1)))) =
          Units.map (algebraMap A R').toMonoidHom (ε i.down) := by
  letI : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨R', hR', hAR', hfin, het, hff, χ, hχ⟩ :=
    exists_finite_etale_faithfullyFlat_character_eq θ hθ A (fun i : ULift.{u} (Fin r) => ε i.down)
  letI := hR'
  letI := hAR'
  letI : Algebra k R' := ((algebraMap A R').comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType A R' := Module.Finite.finiteType R'
  exact ⟨R', hR', hAR', inferInstance, inferInstance, Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k A) inferInstance, het,
    PrimeSpectrum.comap_surjective_of_faithfullyFlat, χ, hχ⟩

private theorem appTop_resLE_topIso_inv {B B'' : Scheme.{u}} (β : B'' ⟶ B) (V : B.Opens)
    (V'' : B''.Opens) (hV : V'' ≤ β ⁻¹ᵁ V) (x : Γ(B, V)) :
    (β.resLE V V'' hV).appTop (V.topIso.inv x) =
      V''.topIso.inv (B''.presheaf.map (homOfLE hV).op (β.app V x)) := by
  have h := congrArg (fun φ => φ.hom (V.topIso.inv x)) (Scheme.Hom.resLE_app_top β hV)
  refine h.trans ?_
  show (V.topIso.hom ≫ Scheme.Hom.appLE β V V'' hV ≫ V''.topIso.inv).hom (V.topIso.inv x) = _
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

private theorem uMap'_resLE {k : Type u} [Field k] {B B'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {β : B'' ⟶ B} (hcomp : β ≫ sB = sB'') (V : B.Opens)
    (V'' : B''.Opens) (hV : V'' ≤ β ⁻¹ᵁ V) {r : ℕ} (u : Fin r → Γ(B, V)) :
    β.resLE V V'' hV ≫ uMap' k sB V u =
      V''.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V''.ι ≫ sB'').appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V''.topIso.inv
            (B''.presheaf.map (homOfLE hV).op (β.app V (u i.down)))) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V''.toScheme, ⊤)) := by
  unfold uMap'
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc]
  erw [← Spec.map_comp]
  congr 2
  have h1 : Scheme.Hom.appTop (V.ι ≫ sB) ≫ Scheme.Hom.appTop (β.resLE V V'' hV) =
      Scheme.Hom.appTop (V''.ι ≫ sB'') := by
    rw [← Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hcomp]
  refine CommRingCat.hom_ext ?_
  show ((Scheme.Hom.appTop (β.resLE V V'' hV)).hom.comp (MvPolynomial.eval₂Hom _ _)) = _
  rw [MvPolynomial.comp_eval₂Hom]
  erw [CommRingCat.hom_ofHom]
  congr 1
  · rw [← h1]; rfl
  · funext i
    exact appTop_resLE_topIso_inv β V V'' hV (u i.down)

private theorem exists_etale_cover {k : Type u} [Field k] [CharZero k] {B B'' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {β : B'' ⟶ B}
    (hcomp : β ≫ sB = sB'') [LocallyOfFiniteType sB''] (V : B.Opens) {r : ℕ}
    (u : Fin r → Γ(B, V)) (V'' : B''.Opens) (hV : V'' ≤ β ⁻¹ᵁ V) (hVaff : IsAffineOpen V'')
    {r'' : ℕ} (v : Fin r'' → Γ(B'', V'')) (a : Fin r → Fin r'' → ℕ) (ε₀ : Fin r → Γ(B'', V'')ˣ)
    (heq : ∀ i, B''.presheaf.map (homOfLE hV).op (β.app V (u i)) = ↑(ε₀ i) * ∏ j, v j ^ a i j)
    (hsm : Smooth (uMap' k sB'' V'' v))
    {Q : Type u} [AddCommMonoid Q] [AddMonoid.FG Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)))
    (ϑ : (ULift.{u} (Fin r) →₀ ℕ) →+ (ULift.{u} (Fin r'') →₀ ℕ))
    (hϑ : ∀ (i : Fin r) (j : Fin r''), ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩ = a i j) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (_ : Algebra.FiniteType k R')
      (v' : ULift.{u} (Fin r'') → R') (ε' : ULift.{u} (Fin r) → R'ˣ)
      (χ : Multiplicative (Algebra.GrothendieckAddGroup Q) →* R'ˣ)
      (ρ : Spec (CommRingCat.of R') ⟶ V''.toScheme),
      Etale ρ ∧ Function.Surjective ρ.base ∧
      Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R') v') :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r'') →₀ ℕ)) ⟶ CommRingCat.of R')) ∧
      (∀ i : ULift.{u} (Fin r), χ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of
        (θ (Finsupp.single i 1)))) = ε' i) ∧
      ρ ≫ β.resLE V V'' hV ≫ uMap' k sB V u =
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R')
          fun i : ULift.{u} (Fin r) ↦ ↑(ε' i) * ∏ j, v' j ^ ϑ (Finsupp.single i 1) j) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ CommRingCat.of R') ∧
      ρ ≫ uMap' k sB'' V'' v = Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom (algebraMap k R') v') :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r'') →₀ ℕ)) ⟶ CommRingCat.of R') := by
  classical
  haveI : IsAffine V''.toScheme := hVaff
  letI : Algebra k Γ(V''.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (V''.ι ≫ sB'').appTop).hom.toAlgebra
  haveI : Algebra.FiniteType k Γ(V''.toScheme, ⊤) := by
    haveI : LocallyOfFiniteType (V''.ι ≫ sB'') := inferInstance
    have h2 := HasRingHomProperty.appTop @LocallyOfFiniteType (V''.ι ≫ sB'') ‹_›
    have h3 : RingHom.FiniteType ((Scheme.ΓSpecIso (.of k)).inv ≫ (V''.ι ≫ sB'').appTop).hom := by
      rw [CommRingCat.hom_comp]
      exact RingHom.FiniteType.comp h2 (RingHom.FiniteType.of_surjective _
        ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective))
    exact h3
  obtain ⟨R', hR', hAR', hkR', hsc, hft, het, hsurj, χ, hχ⟩ :=
    exists_ring_data (k := k) θ hθ (fun i => Units.map V''.topIso.inv.hom.toMonoidHom (ε₀ i))
  letI := hR'
  letI := hAR'
  letI := hkR'
  let ρ : Spec (CommRingCat.of R') ⟶ V''.toScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(V''.toScheme, ⊤) R')) ≫ V''.toScheme.isoSpec.inv
  have hρ : ρ ≫ V''.toScheme.toSpecΓ =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(V''.toScheme, ⊤) R')) := by
    simp only [ρ, Category.assoc, ← Scheme.isoSpec_hom, Iso.inv_hom_id, Category.comp_id]
  have hk : (algebraMap Γ(V''.toScheme, ⊤) R').comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (V''.ι ≫ sB'').appTop).hom = algebraMap k R' :=
    (IsScalarTower.algebraMap_eq k Γ(V''.toScheme, ⊤) R').symm
  have hgen : ∀ {m : ℕ} (f : ULift.{u} (Fin m) → Γ(V''.toScheme, ⊤)),
      ρ ≫ V''.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V''.ι ≫ sB'').appTop).hom f) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin m) →₀ ℕ)) ⟶ Γ(V''.toScheme, ⊤)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R')
        fun j => algebraMap Γ(V''.toScheme, ⊤) R' (f j)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin m) →₀ ℕ)) ⟶ CommRingCat.of R') := by
    intro m f
    rw [← Category.assoc, hρ]
    erw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext ?_
    show ((algebraMap Γ(V''.toScheme, ⊤) R').comp (MvPolynomial.eval₂Hom _ _)) = _
    rw [MvPolynomial.comp_eval₂Hom]
    erw [CommRingCat.hom_ofHom]
    congr 1
  have hEt : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(V''.toScheme, ⊤) R'))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 het
  haveI hρe : Etale ρ := inferInstanceAs (Etale (Spec.map _ ≫ V''.toScheme.isoSpec.inv))
  have hE2 : ρ ≫ uMap' k sB'' V'' v = Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      (algebraMap k R')
      fun j : ULift.{u} (Fin r'') =>
        algebraMap Γ(V''.toScheme, ⊤) R' (V''.topIso.inv.hom (v j.down))) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r'') →₀ ℕ)) ⟶ CommRingCat.of R') :=
    hgen (fun j => V''.topIso.inv.hom (v j.down))
  refine ⟨R', hR', hkR', hft,
    fun j => algebraMap Γ(V''.toScheme, ⊤) R' (V''.topIso.inv.hom (v j.down)),
    fun i => Units.map (algebraMap Γ(V''.toScheme, ⊤) R').toMonoidHom
      (Units.map V''.topIso.inv.hom.toMonoidHom (ε₀ i.down)), χ, ρ, hρe, ?_, ?_, hχ, ?_, hE2⟩
  · have h1 : Surjective (Spec.map (CommRingCat.ofHom (algebraMap Γ(V''.toScheme, ⊤) R'))) :=
      (surjective_iff _).2 hsurj
    exact (surjective_iff ρ).1 inferInstance
  · rw [← hE2]
    haveI : Smooth (uMap' k sB'' V'' v) := hsm
    infer_instance
  · rw [uMap'_resLE hcomp V V'' hV u]
    refine (hgen _).trans ?_
    congr 3
    funext i
    have h1 := heq i.down
    have h2 : ∀ j : ULift.{u} (Fin r''), ϑ (Finsupp.single i 1) j = a i.down j.down := fun j =>
      hϑ i.down j.down
    rw [h1, map_mul, map_mul]
    refine congrArg₂ (· * ·) rfl ?_
    rw [map_prod, map_prod]
    simp only [map_pow]
    exact Fintype.prod_equiv Equiv.ulift.symm _ _ (fun j => by rw [h2]; rfl)

private theorem chase {C : Type*} [Category C] {A B D D' E F G H : C} (η : A ⟶ B) (ι : B ⟶ D)
    (μN : A ⟶ G) (nZ : G ⟶ D) (hc : η ≫ ι = μN ≫ nZ) (a : D ⟶ D') (b : D' ⟶ E) (nE : G ⟶ H)
    (bE : H ⟶ E) (hn : nZ ≫ a ≫ b = nE ≫ bE) (pR : E ⟶ F) (eS : H ⟶ F) (hb : bE ≫ pR = eS) :
    η ≫ ι ≫ a ≫ b ≫ pR = μN ≫ nE ≫ eS := by
  rw [← Category.assoc, hc, Category.assoc, reassoc_of% hn, hb]

private theorem chase3 {C : Type*} [Category C] {A B Cc D E F G : C} (μN : A ⟶ B) (nW : B ⟶ Cc)
    (pW : Cc ⟶ D) (sn : D ⟶ E) (f'' : Cc ⟶ E) (hf : pW ≫ sn = f'') (nE : B ⟶ F) (aE : F ⟶ D)
    (hn1 : nW ≫ pW = nE ≫ aE) (eS : F ⟶ G) (s : G ⟶ E) (ha2 : aE ≫ sn = eS ≫ s) :
    (μN ≫ nW) ≫ f'' = (μN ≫ nE) ≫ eS ≫ s := by
  rw [← hf, Category.assoc, Category.assoc, reassoc_of% hn1, ha2]

private theorem chase4 {C : Type*} [Category C] {A Y M S V B : C} (η : A ⟶ Y) (h : Y ⟶ M)
    (pr : M ⟶ V) (pR : Y ⟶ S) (ρ : S ⟶ V) (hw : pR ≫ ρ = h ≫ pr) (ι : V ⟶ B) (μ' : A ⟶ S)
    (hηR : η ≫ pR = μ') : (η ≫ h) ≫ pr ≫ ι = μ' ≫ ρ ≫ ι := by
  rw [Category.assoc, ← reassoc_of% hw, ← Category.assoc, hηR]

private theorem chase5 {C : Type*} [Category C] {A U E M Y Z Y' : C} (γf : A ⟶ U) (μ : A ⟶ E)
    (eU : E ⟶ U) (hγ : γf = μ ≫ eU) (ψ : U ⟶ M) (bE : E ⟶ Y) (h : Y ⟶ M)
    (hb2 : bE ≫ h = eU ≫ ψ) (pa : M ⟶ Z) (pQ : Y ⟶ Z) (hQ : h ≫ pa = pQ) (η : A ⟶ Y')
    (ιχ : Y' ⟶ Y) (hμ : μ ≫ bE = η ≫ ιχ) : γf ≫ ψ ≫ pa = η ≫ ιχ ≫ pQ := by
  rw [hγ, Category.assoc, ← reassoc_of% hb2, hQ, ← reassoc_of% hμ]

private theorem chase7 {C : Type*} [Category C] {A U E M Y Y' : C} (γf : A ⟶ U) (μ : A ⟶ E)
    (eU : E ⟶ U) (hγ : γf = μ ≫ eU) (ψ : U ⟶ M) (bE : E ⟶ Y) (h : Y ⟶ M)
    (hb2 : bE ≫ h = eU ≫ ψ) (η : A ⟶ Y') (ιχ : Y' ⟶ Y) (hμ : μ ≫ bE = η ≫ ιχ) :
    γf ≫ ψ = η ≫ ιχ ≫ h := by
  rw [hγ, Category.assoc, ← hb2, ← Category.assoc, hμ, Category.assoc]

private theorem e2_abs {σ : Type u} {A U E Sm Sy Sy' Sm'' : Scheme.{u}} (γf : A ⟶ U)
    (μ : A ⟶ E) (eU : E ⟶ U) (hγ : γf = μ ≫ eU) (ψ : U ⟶ 𝔸(σ; Sm)) (bE : E ⟶ 𝔸(σ; Sy))
    (h : 𝔸(σ; Sy) ⟶ 𝔸(σ; Sm)) (hb2 : bE ≫ h = eU ≫ ψ) (η : A ⟶ 𝔸(σ; Sy'))
    (ιχ : 𝔸(σ; Sy') ⟶ 𝔸(σ; Sy)) (hμ : μ ≫ bE = η ≫ ιχ) (h'' : 𝔸(σ; Sy') ⟶ 𝔸(σ; Sm''))
    (hhz : ∀ j, h.appTop (AffineSpace.coord Sm j) = AffineSpace.coord Sy j)
    (hz2 : ∀ j, ιχ.appTop (AffineSpace.coord Sy j) = AffineSpace.coord Sy' j)
    (hhz'' : ∀ j, h''.appTop (AffineSpace.coord Sm'' j) = AffineSpace.coord Sy' j) (j : σ) :
    γf.appTop (ψ.appTop (AffineSpace.coord Sm j)) =
      (η ≫ h'').appTop (AffineSpace.coord Sm'' j) := by
  have hc7 := chase7 γf μ eU hγ ψ bE h hb2 η ιχ hμ
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hc7,
    Scheme.Hom.comp_appTop η (ιχ ≫ h), CommRingCat.comp_apply, Scheme.Hom.comp_appTop ιχ h,
    CommRingCat.comp_apply, hhz j, hz2 j, Scheme.Hom.comp_appTop η h'', CommRingCat.comp_apply,
    hhz'' j]

private theorem chase6 {C : Type*} [Category C] {A G E D Y' Y : C} (η : A ⟶ Y') (ι : Y' ⟶ D)
    (μN : A ⟶ G) (nZ : G ⟶ D) (hc : η ≫ ι = μN ≫ nZ) (pZ : D ⟶ Y) (nE : G ⟶ E) (bE : E ⟶ Y)
    (hn : nZ ≫ pZ = nE ≫ bE) : (μN ≫ nE) ≫ bE = η ≫ ι ≫ pZ := by
  rw [Category.assoc, ← hn, ← Category.assoc, ← hc, Category.assoc]

/-- If `Φ₁` and `Φ₂` agree on the constants, then `Φ₁(u) Φ₂(c₀ χ^x)` is `Φ₁(e) Φ₂(χ^x)` for the
unit `e = c₀ u` of `R'`. -/
private theorem e1_alg {k : Type*} [Field k] {Q'' : Type*} [AddCommMonoid Q''] {R' T : Type*}
    [CommRing R'] [Algebra k R'] [CommRing T] (Φ₁ : R' →+* T) (Φ₂ : AddMonoidAlgebra k Q'' →+* T)
    (hΦ : ∀ c : k, Φ₂ (AddMonoidAlgebra.single 0 c) = Φ₁ (algebraMap k R' c)) (u : R'ˣ)
    (c0 : k) (hc : c0 ≠ 0) (x : Q'') :
    ∃ e : R'ˣ, Φ₁ ↑u * Φ₂ (AddMonoidAlgebra.single x c0) =
      Φ₁ ↑e * Φ₂ (AddMonoidAlgebra.of' k Q'' x) := by
  refine ⟨u * Units.map (algebraMap k R').toMonoidHom (Units.mk0 c0 hc), ?_⟩
  rw [show AddMonoidAlgebra.single x c0 =
      AddMonoidAlgebra.single 0 c0 * AddMonoidAlgebra.of' k Q'' x by
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one],
    map_mul, hΦ, Units.val_mul, map_mul, mul_assoc]
  rfl

/-- Pulling back `φ(x)` along `p` is pulling back `x` along `p ≫ Spec φ`. -/
private theorem appTop_ΓSpecIso_inv_apply {Y : Scheme.{u}} {A B : CommRingCat.{u}}
    (p : Y ⟶ Spec B) (φ : A ⟶ B) (x : A) :
    p.appTop ((Scheme.ΓSpecIso B).inv (φ x)) =
      (p ≫ Spec.map φ).appTop ((Scheme.ΓSpecIso A).inv x) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply φ,
    Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

private theorem e1_abs {k : Type u} [Field k] {Q'' : Type u} [AddCommMonoid Q''] {R' : Type u}
    [CommRing R'] [Algebra k R'] {A Y' : Scheme.{u}} (η : A ⟶ Y') (pR'' : Y' ⟶ Spec (.of R'))
    (pQ'' : Y' ⟶ Spec (.of (AddMonoidAlgebra k Q'')))
    (hconst : ∀ c : k, pQ''.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q''))).inv
      (AddMonoidAlgebra.single 0 c)) = pR''.appTop ((Scheme.ΓSpecIso (.of R')).inv
        (algebraMap k R' c)))
    (u : R'ˣ) (x : Q'') (c0 : k) (hc : c0 ≠ 0) :
    ∃ e : R'ˣ,
      η.appTop (pR''.appTop ((Scheme.ΓSpecIso (.of R')).inv ↑u) *
        pQ''.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q''))).inv
          (AddMonoidAlgebra.single x c0))) =
      (η ≫ pR'').appTop ((Scheme.ΓSpecIso (.of R')).inv ↑e) *
        (η ≫ pQ'').appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q''))).inv
          (AddMonoidAlgebra.of' k Q'' x)) := by
  obtain ⟨e, he⟩ := e1_alg (k := k)
    ((Scheme.ΓSpecIso (.of R')).inv ≫ pR''.appTop ≫ η.appTop).hom
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q''))).inv ≫ pQ''.appTop ≫ η.appTop).hom
    (fun c => congrArg η.appTop (hconst c)) u c0 hc x
  refine ⟨e, ?_⟩
  rw [map_mul]
  exact he

/-- A derivation of `𝒪_X` relative to `h = π ≫ s`, with `s : S ⟶ T` étale from an affine scheme
into an affine open `V` of `T`, kills the sections pulled back along `π`: it kills the sections
pulled back from `Γ(T, V)`, and `Γ(S, ⊤)` is étale over `Γ(T, V)`. -/
private theorem derivation_d_appTop_eq_zero {X S T : Scheme.{u}} [IsAffine S] (π : X ⟶ S)
    (s : S ⟶ T) [Etale s] (V : T.affineOpens) (hV : ⊤ ≤ s ⁻¹ᵁ V.1) {h : X ⟶ T} (hh : π ≫ s = h)
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation h.c) (x : Γ(S, ⊤)) :
    D.d (X := Opposite.op ⊤) (π.appTop x) = 0 := by
  subst hh
  obtain ⟨d, hd⟩ : ∃ d : Γ(X, ⊤) →+ Γ(X, ⊤), ∀ y, d y = D.d (X := Opposite.op ⊤) y :=
    ⟨D.d, fun _ => rfl⟩
  have hle : (⊤ : X.Opens) ≤ (π ≫ s) ⁻¹ᵁ V.1 := fun y _ => hV (Set.mem_univ (π y))
  have key := Helpers_lem_tzn1_etale_derivations.eq_of_etale (s.appLE V ⊤ hV).hom π.appTop.hom
    (HasRingHomProperty.appLE @Etale s inferInstance V ⟨⊤, isAffineOpen_top S⟩ hV)
    (d.comp π.appTop.hom.toAddMonoidHom) 0
    (fun a b => by
      change d (π.appTop (a * b)) = π.appTop a * d (π.appTop b) + π.appTop b * d (π.appTop a)
      rw [map_mul, hd, hd, hd]
      exact D.d_mul (X := Opposite.op ⊤) (π.appTop a) (π.appTop b))
    (fun _ _ => by simp) fun a => by
      have h1 : π.appTop (s.appLE V ⊤ hV a) = (π ≫ s).appLE V ⊤ hle a := by
        have h := congrArg (fun f => f.hom a)
          (Scheme.Hom.appLE_comp_appLE π s V ⊤ (π ⁻¹ᵁ ⊤) hV le_rfl)
        rw [← Scheme.Hom.app_eq_appLE] at h
        exact h
      change d (π.appTop (s.appLE V ⊤ hV a)) = 0
      rw [h1, hd]
      erw [D.d_map, D.d_app (X := Opposite.op V.1) a]
      exact map_zero _
  have := DFunLike.congr_fun key x
  change d (π.appTop x) = 0 at this
  rwa [hd] at this

private theorem addChar_ne_zero' {k : Type*} [Field k] {A : Type*} [AddCommGroup A]
    (κ : AddChar A k) (x : A) : κ x ≠ 0 := by
  intro h0
  have := AddChar.map_add_eq_mul κ x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
  exact one_ne_zero this

/-! ### The toric boundary -/

private theorem mem_support_of_of'_mem (k : Type u) [Field k] (P : Type u) [AddCommMonoid P]
    (x : P) (y : Spec (.of (AddMonoidAlgebra k P)))
    (h : AddMonoidAlgebra.of' k P x ∈ y.asIdeal) :
    y ∈ ((monoidToricBoundary k P).support : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
  have hsupp : ((monoidToricBoundary k P).support : Set (Spec (.of (AddMonoidAlgebra k P)))) =
      closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := P))))).base)ᶜ := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [hsupp]
  by_contra hy
  have hyT : y ∈ Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := P))))).base := by
    by_contra hT
    exact hy (subset_closure hT)
  obtain ⟨℘, h℘⟩ := hyT
  have hmem : AddMonoidAlgebra.of' k P x ∈ (℘.asIdeal).comap
      (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of (M := P))) := by
    rw [← h℘] at h
    exact h
  rw [Ideal.mem_comap] at hmem
  have hunit : IsUnit (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := P)) (AddMonoidAlgebra.of' k P x)) := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k _
      (-(Algebra.GrothendieckAddGroup.of (M := P) x))) ?_
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.one_def]
    congr 1
    exact add_neg_cancel _
  exact ℘.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)

private theorem exists_mem_support_iff (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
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
  set T := Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))))).base with hT
  have hsupp : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      closure Tᶜ := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hopen : IsClosed Tᶜ := by
    rw [hrange]
    exact (PrimeSpectrum.basicOpen _).isOpen.isClosed_compl
  rw [hsupp, hopen.closure_eq, Set.mem_compl_iff, hrange]
  exact not_not

/-- A point of `𝔸_Q` lies on the toric boundary iff some monomial lies in its prime ideal. -/
private theorem mem_support_iff_exists (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (y : Spec (.of (AddMonoidAlgebra k Q))) :
    y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
      ∃ x : Q, AddMonoidAlgebra.of' k Q x ∈ y.asIdeal := by
  obtain ⟨q₀, hq₀⟩ := exists_mem_support_iff k Q
  exact ⟨fun h => ⟨q₀, (hq₀ y).1 h⟩, fun ⟨x, hx⟩ => mem_support_of_of'_mem k Q x y hx⟩

private theorem of'_add_aux {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (x y : Q) :
    AddMonoidAlgebra.of' k Q (x + y) = AddMonoidAlgebra.of' k Q x * AddMonoidAlgebra.of' k Q y := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

private theorem of'_nsmul_aux {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (n : ℕ)
    (x : Q) : AddMonoidAlgebra.of' k Q (n • x) = AddMonoidAlgebra.of' k Q x ^ n := by
  induction n with
  | zero => simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  | succ n ih => rw [succ_nsmul, of'_add_aux, ih, pow_succ]

/-- If every element of `Q''` has a multiple of the form `θ''(b) + ι(q)`, a prime ideal of
`k[Q'']` contains some monomial iff it contains one of the monomials `χ^{ι(q)}`, `χ^{θ''(e_j)}`. -/
private theorem tsc {k : Type u} [Field k] {J Q Q'' : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q''] (θ'' : (J →₀ ℕ) →+ Q'') (ι : Q →+ Q'')
    (hsat : ∀ x : Q'', ∃ n : ℕ, n ≠ 0 ∧ ∃ (b : J →₀ ℕ) (q : Q), n • x = θ'' b + ι q)
    (𝔭 : Ideal (AddMonoidAlgebra k Q'')) [h𝔭 : 𝔭.IsPrime] :
    (∃ x : Q'', AddMonoidAlgebra.of' k Q'' x ∈ 𝔭) ↔
      (∃ q : Q, AddMonoidAlgebra.of' k Q'' (ι q) ∈ 𝔭) ∨
        (∃ j : J, AddMonoidAlgebra.of' k Q'' (θ'' (Finsupp.single j 1)) ∈ 𝔭) := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra hcon
    rw [not_or, not_exists, not_exists] at hcon
    obtain ⟨hq, hj⟩ := hcon
    let A : AddSubmonoid Q'' :=
      { carrier := {y | AddMonoidAlgebra.of' k Q'' y ∉ 𝔭}
        zero_mem' := by
          show AddMonoidAlgebra.of' k Q'' 0 ∉ 𝔭
          have : AddMonoidAlgebra.of' k Q'' (0 : Q'') = 1 := by
            simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
          rw [this]; exact h𝔭.ne_top ∘ (Ideal.eq_top_iff_one _).2
        add_mem' := by
          intro p q hp hq h
          rw [Set.mem_setOf_eq, of'_add_aux] at *
          rcases h𝔭.mem_or_mem h with h | h
          exacts [hp h, hq h] }
    have hθb : ∀ b : J →₀ ℕ, θ'' b ∈ A := by
      intro b
      induction b using Finsupp.induction with
      | zero => rw [map_zero]; exact A.zero_mem
      | single_add j m b' _ _ ih =>
        rw [map_add]
        refine A.add_mem ?_ ih
        have : θ'' (Finsupp.single j m) = m • θ'' (Finsupp.single j 1) := by
          rw [← map_nsmul]; simp
        rw [this]
        exact A.nsmul_mem (hj j) m
    obtain ⟨n, hn, b, q, hnx⟩ := hsat x
    have h1 : n • x ∈ A := by
      rw [hnx]; exact A.add_mem (hθb b) (hq q)
    apply h1
    rw [of'_nsmul_aux]
    exact Ideal.pow_mem_of_mem 𝔭 hx n (Nat.pos_of_ne_zero hn)
  · rintro (⟨q, hq⟩ | ⟨j, hj⟩)
    exacts [⟨_, hq⟩, ⟨_, hj⟩]

private theorem ce_abs {k : Type u} [Field k] {Q'' : Type u} [AddCommMonoid Q'']
    [IsToricAddMonoid Q''] {W'' U'' : Scheme.{u}} (DW'' : W''.IdealSheafData)
    (C : TopologicalSpace.Closeds W'') (hDW : DW'' = Scheme.IdealSheafData.vanishingIdeal C)
    (φ'' : U'' ⟶ W'') [Smooth φ''] (F : U'' ⟶ Spec (.of (AddMonoidAlgebra k Q''))) [Smooth F]
    (h : ∀ u : U'', φ'' u ∈ C ↔ ∃ x : Q'', AddMonoidAlgebra.of' k Q'' x ∈ (F u).asIdeal) :
    DW''.comap φ'' = (monoidToricBoundary k Q'').comap F := by
  subst hDW
  rw [Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth φ'' C
    ⟨φ''.base ⁻¹' C, C.isClosed.preimage φ''.continuous⟩ rfl]
  have hb : monoidToricBoundary k Q'' = Scheme.IdealSheafData.vanishingIdeal
      ⟨closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q''))))).base)ᶜ, isClosed_closure⟩ := rfl
  rw [hb, Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth F _
    ⟨F.base ⁻¹' (closure (Set.range (Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k
          (Algebra.GrothendieckAddGroup.of (M := Q''))))).base)ᶜ),
      isClosed_closure.preimage F.continuous⟩ rfl]
  congr 1
  refine TopologicalSpace.Closeds.ext (Set.ext fun u => ?_)
  show φ'' u ∈ C ↔ F u ∈ closure (Set.range (Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of (M := Q''))))).base)ᶜ
  have hsupp : ((monoidToricBoundary k Q'').support : Set (Spec (.of (AddMonoidAlgebra k Q'')))) =
      closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q''))))).base)ᶜ := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [h u, ← hsupp, mem_support_iff_exists]

private theorem mem_comap_support_iff {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (x : X) : x ∈ ((I.comap f).support : Set X) ↔ f x ∈ (I.support : Set Y) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

private theorem basicOpen_unit_mul {X : Scheme.{u}} (e s : Γ(X, ⊤)) (he : IsUnit e) (x : X) :
    x ∈ X.basicOpen (e * s) ↔ x ∈ X.basicOpen s := by
  rw [Scheme.basicOpen_mul, X.basicOpen_of_isUnit he]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-! ### Points and basic opens -/

private theorem quasiCompact_ι_basicOpen {Y : Scheme.{u}} [IsAffine Y] (s : Γ(Y, ⊤)) :
    QuasiCompact (Y.basicOpen s).ι := by
  have h1 : IsAffineOpen (Y.basicOpen s) := (isAffineOpen_top Y).basicOpen s
  haveI : IsAffine (Y.basicOpen s) := h1
  exact quasiCompact_of_compactSpace (Y.basicOpen s).ι

private theorem mem_basicOpen_appTop_iff {X : Scheme.{u}} {T : Type u} [CommRing T]
    (F : X ⟶ Spec (.of T)) (t : T) (x : X) :
    x ∈ X.basicOpen (F.appTop ((Scheme.ΓSpecIso (.of T)).inv t)) ↔ t ∉ (F x).asIdeal := by
  have h := Scheme.preimage_basicOpen F ((Scheme.ΓSpecIso (.of T)).inv t)
  rw [basicOpen_eq_of_affine] at h
  change x ∈ X.basicOpen ((Scheme.Hom.app F ⊤) _) ↔ _
  rw [← h]
  exact PrimeSpectrum.mem_basicOpen _ _

/-- A point of `X` mapped by `ξ` into the base chart lies over `Supp D''` iff one of the base
functions vanishes at it. -/
private theorem comp_mem_supp_iff {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hc : IsBaseChart sB D b V u) {X : Scheme.{u}} (ξ : X ⟶ V.toScheme)
    (x : X) :
    V.ι (ξ x) ∈ (D.supp : Set B) ↔ ∃ j, x ∉ X.basicOpen (ξ.appTop (V.topIso.inv (u j))) := by
  have hx : V.ι (ξ x) ∈ V := (ξ x).2
  rw [hc.mem_supp_iff hx]
  refine exists_congr fun j => ?_
  have h1 := (Helpers_lem_tzn1_base_chart_exists.mem_zeroLocus_iff_of_mem V (u j) (ξ x))
  rw [Scheme.mem_zeroLocus_iff, Scheme.mem_zeroLocus_iff] at h1
  simp only [Set.mem_singleton_iff, forall_eq] at h1
  have h2 := Scheme.preimage_basicOpen ξ (V.topIso.inv (u j))
  change _ ↔ _ ∉ X.basicOpen ((Scheme.Hom.app ξ ⊤) _)
  rw [← h2]
  exact h1

/-- A base function does not vanish at the image of a point of `X` iff the corresponding
coordinate function of `𝔸^{r}` lies in the prime ideal of the image under `u`. -/
private theorem comp_not_mem_basicOpen_iff {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hc : IsBaseChart sB D b V u) {X : Scheme.{u}} (ξ : X ⟶ V.toScheme)
    (x : X) (j : Fin r) :
    V.ι (ξ x) ∉ B.basicOpen (u j) ↔
      (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k) ∈
        ((ξ ≫ uMap' k sB V u) x).asIdeal := by
  have h1 := (Helpers_lem_tzn1_base_chart_exists.mem_zeroLocus_iff_of_mem V (u j) (ξ x))
  rw [Scheme.mem_zeroLocus_iff, Scheme.mem_zeroLocus_iff] at h1
  simp only [Set.mem_singleton_iff, forall_eq] at h1
  have h2 := Scheme.preimage_basicOpen ξ (V.topIso.inv (u j))
  have key := mem_basicOpen_appTop_iff (T := AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))
    (ξ ≫ uMap' k sB V u) (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k) x
  have e : (ξ ≫ uMap' k sB V u).appTop ((Scheme.ΓSpecIso
      (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv
      (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k)) =
      ξ.appTop (V.topIso.inv (u j)) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, uMap'_appTop_coord]
  rw [e] at key
  refine h1.trans ?_
  have h3 : ξ x ∉ V.toScheme.basicOpen (V.topIso.inv (u j)) ↔
      x ∉ X.basicOpen (ξ.appTop (V.topIso.inv (u j))) := by
    change x ∉ ξ ⁻¹ᵁ V.toScheme.basicOpen (V.topIso.inv (u j)) ↔
      x ∉ X.basicOpen ((Scheme.Hom.app ξ ⊤) _)
    rw [h2]
  refine h3.trans ?_
  rw [key, not_not]

private theorem mapDomainRingHom_X {k : Type u} [Field k] {J Q : Type u} [AddCommMonoid Q]
    (θ : (J →₀ ℕ) →+ Q) (j : J) :
    (AddMonoidAlgebra.mapDomainRingHom k θ) (MvPolynomial.X j : MvPolynomial J k) =
      AddMonoidAlgebra.of' k Q (θ (Finsupp.single j 1)) := by
  rw [MvPolynomial.X, MvPolynomial.monomial]
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom_apply]

private theorem chase8 {C : Type*} [Category C] {A S' Y' V T Z : C} (η : A ⟶ Y') (pR'' : Y' ⟶ S')
    (μ : A ⟶ S') (hηR : η ≫ pR'' = μ) (pQ'' : Y' ⟶ Z) (ρ : S' ⟶ V) (u : V ⟶ T) (s : S' ⟶ T)
    (hrel : ρ ≫ u = s) (t : Z ⟶ T) (hpc : pR'' ≫ s = pQ'' ≫ t) :
    (μ ≫ ρ) ≫ u = (η ≫ pQ'') ≫ t := by
  rw [Category.assoc, hrel, ← hηR, Category.assoc, hpc, Category.assoc]

private theorem not_mem_of_isAddUnit {k : Type*} [Field k] {Q : Type*} [AddCommMonoid Q]
    (P : Ideal (AddMonoidAlgebra k Q)) [hP : P.IsPrime] {x : Q} (hx : IsAddUnit x) :
    AddMonoidAlgebra.of' k Q x ∉ P := by
  intro hmem
  obtain ⟨y, hy⟩ := hx.exists_neg
  have h1 : AddMonoidAlgebra.of' k Q x * AddMonoidAlgebra.of' k Q (y) = 1 := by
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
      hy, one_mul, AddMonoidAlgebra.one_def]
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ P.mul_mem_right _ hmem))

/-- A point of `X` mapped by `ξ` into the base chart lies over `Supp D''` iff one of the
coordinate functions `x_j` of `𝔸^{r}` lies in the prime ideal of its image under `u`. -/
private theorem comp_mem_supp_iff' {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hc : IsBaseChart sB D b V u) {X : Scheme.{u}} (ξ : X ⟶ V.toScheme)
    (x : X) :
    V.ι (ξ x) ∈ (D.supp : Set B) ↔ ∃ j : Fin r,
      (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k) ∈
        ((ξ ≫ uMap' k sB V u) x).asIdeal := by
  rw [comp_mem_supp_iff hc ξ x]
  refine exists_congr fun j => ?_
  have key := mem_basicOpen_appTop_iff (T := AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))
    (ξ ≫ uMap' k sB V u) (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k) x
  have e : (ξ ≫ uMap' k sB V u).appTop ((Scheme.ΓSpecIso
      (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv
      (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k)) =
      ξ.appTop (V.topIso.inv (u j)) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, uMap'_appTop_coord]
  rw [e] at key
  rw [key, not_not]

end BaseChangeChartAux

set_option maxHeartbeats 4000000 in
/-- **Charts of a base change.** Let `(W, D_W, f)` be log smooth over `(B, D_B)`, `β` a base
modification `(B'', D'') ⟶ (B, D_B)` and `(W'', D_W'', f'')`, `g : W'' ⟶ W`, the base change.
A toroidal chart `c = (V, u, Q, θ, m, φ, ψ)` of `W` at `g(w'')` yields a toroidal chart
`c'' = (V'', v, Q'', θ'', m, φ'', ψ'')` of `W''` at `w''` with `V'' ⊆ β⁻¹(V)`, a homomorphism
`ϑ : ℕ^r → ℕ^{r''}` and units `ε_i` on `V''` with `β^* u_i = ε_i ∏_j v_j^{ϑ(e_i)_j}`, a
homomorphism `ι : Q → Q''` with `ι ∘ θ = θ'' ∘ ϑ` exhibiting `Q''` as the saturation of the image
of `ℕ^{r''} ⊕_{ℕ^r} Q` in its group modulo torsion, and an étale `γ : U'' ⟶ U ×_W W''` with
`φ'' = pr_{W''} ∘ γ`, such that `(pr_U ∘ γ)^* ψ^* χ^q` is a unit `e_q` times `ψ''^* χ^{ι(q)}`,
with `e_q` killed by every derivation of `𝒪_{U''}` relative to `B''`, and
`(pr_U ∘ γ)^* ψ^* z_j = ψ''^* z_j`. -/
@[mmp "lem_tzn1_base_change_chart"]
public theorem ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hW'' : IsNormalizedBaseChange f DW β D'' g f'' DW'') (w'' : W'')
    (c : ToroidalChartOverBase sB DB f DW (g.base w'')) :
    ∃ (c'' : ToroidalChartOverBase sB'' D'' f'' DW'' w'') (hV : c''.V ≤ β ⁻¹ᵁ c.V)
      (hm : c''.m = c.m) (ϑ : (ULift.{u} (Fin c.r) →₀ ℕ) →+ (ULift.{u} (Fin c''.r) →₀ ℕ))
      (ε : Fin c.r → (Γ(B'', c''.V))ˣ) (ι : c.Q →+ c''.Q) (γ : c''.U ⟶ pullback c.φ g),
      (∀ i : Fin c.r, B''.presheaf.map (homOfLE hV).op (β.app c.V (c.u i)) =
        ↑(ε i) * ∏ j : Fin c''.r, c''.u j ^ ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩) ∧
      ι.comp c.θ = c''.θ.comp ϑ ∧
      (∀ x : c''.Q, ∃ n : ℕ, n ≠ 0 ∧
        ∃ (b : ULift.{u} (Fin c''.r) →₀ ℕ) (q : c.Q), n • x = c''.θ b + ι q) ∧
      (∀ x : c''.Q, ∃ (b b' : ULift.{u} (Fin c''.r) →₀ ℕ) (q q' : c.Q),
        x + c''.θ b' + ι q' = c''.θ b + ι q) ∧
      (∀ (b b' : ULift.{u} (Fin c''.r) →₀ ℕ) (q q' : c.Q),
        c''.θ b + ι q = c''.θ b' + ι q' → ∃ n : ℕ, n ≠ 0 ∧
          ∃ a a' : ULift.{u} (Fin c.r) →₀ ℕ,
            n • b + ϑ a = n • b' + ϑ a' ∧ n • q + c.θ a' = n • q' + c.θ a) ∧
      Etale γ ∧ γ ≫ pullback.snd c.φ g = c''.φ ∧
      (∀ q : c.Q, ∃ e : (Γ(c''.U, ⊤))ˣ,
        (γ ≫ pullback.fst c.φ g ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)) =
        ↑e * (c''.ψ ≫ (𝔸(ULift.{u} (Fin c''.m); _) ↘ _) ≫ pullback.snd
            (c''.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c''.V.ι ≫ sB'').appTop).hom
                fun i : ULift.{u} (Fin c''.r) ↦ c''.V.topIso.inv (c''.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c''.r) →₀ ℕ)) ⟶
                  Γ(c''.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c''.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c''.Q))).inv
            (AddMonoidAlgebra.of' k c''.Q (ι q))) ∧
        ∀ D : (PresheafOfModulesOfCommRing.unit c''.U.presheaf).Derivation (c''.φ ≫ f'').c,
          D.d (X := Opposite.op ⊤) (e : Γ(c''.U, ⊤)) = 0) ∧
      ∀ j : Fin c.m, (γ ≫ pullback.fst c.φ g).appTop (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) =
        c''.ψ.appTop (AffineSpace.coord _ ⟨Fin.cast hm.symm j⟩) := by
  classical
  obtain ⟨hqc, eN, hg, hf'', hDW⟩ := hW''
  haveI hvar : AlgebraicGeometry.IsVariety k sB'' := hβ.isSNCBase_source.isVariety
  haveI : LocallyOfFiniteType sB'' := inferInstance
  have hcond : g ≫ f = f'' ≫ β := by
    rw [← hg, ← hf'']; simp [pullback.condition]
  have hpt : f.base (g.base w'') = β.base (f''.base w'') := by
    have := congrArg (fun φ => φ.base w'') hcond
    exact this
  have hu : IsBaseChart sB DB (β.base (f''.base w'')) c.V c.u := by
    rw [← hpt]; exact c.isBaseChart
  haveI hperf : PerfectField k := PerfectField.ofCharZero
  obtain ⟨V'', r'', v, hV, a, ε₀, hcb, hVaff, hVirr, hvan, heq⟩ :=
    @IsBaseModification.exists_isBaseChart_map_eq_unit_mul_prod_pow k _ hperf B B'' sB sB''
      DB D'' β hβ (f''.base w'') c.V c.r c.u hu
  let ϑ : (ULift.{u} (Fin c.r) →₀ ℕ) →+ (ULift.{u} (Fin r'') →₀ ℕ) :=
    Finsupp.liftAddHom fun i => multiplesHom _
      (Finsupp.equivFunOnFinite.symm fun j : ULift.{u} (Fin r'') => a i.down j.down)
  have hϑ : ∀ (i : Fin c.r) (j : Fin r''), ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩ = a i j := by
    intro i j
    simp [ϑ]
  obtain ⟨R', hR', hkR', hft, v', ε', χ, ρ, hρe, hρs, hsm', hχ, hrel1, hrel2⟩ :=
    BaseChangeChartAux.exists_etale_cover hβ.comp_eq c.V c.u V'' hV hVaff v a ε₀ heq hcb.smooth
      c.θ c.injective_gp ϑ hϑ
  have hR : ∀ (z : Algebra.GrothendieckAddGroup (ULift.{u} (Fin r'') →₀ ℕ)) (n : ℕ), n ≠ 0 →
      n • z = 0 → z = 0 := fun z n hn hz => BaseChangeChartAux.gg_finsupp_torsionFree z n hn hz
  obtain ⟨κ', hκ', hκ'_inl⟩ := BaseChangeChartAux.exists_kappa (k := k) c.θ ϑ c.injective_gp hR
  have hmodel := exists_sigma_iso_normalization_of_saturatedPushout (k := k)
    (I := ULift.{u} (Fin c.r)) (J := ULift.{u} (Fin r'')) c.θ c.injective_gp ϑ κ' hκ' hκ'_inl R'
    v' hsm' ε' χ hχ (ULift.{u} (Fin c.m))
  obtain ⟨eY, hY⟩ := hmodel
  have hρV : (ρ ≫ β.resLE c.V V'' hV) ≫ uMap' k sB c.V c.u = _ :=
    (Category.assoc _ _ _).symm.trans hrel1
  obtain ⟨h, hpbY, hhQ, hhz⟩ := BaseChangeChartAux.exists_isPullback_model
    (σ := ULift.{u} (Fin c.m)) (ρ ≫ β.resLE c.V V'' hV) (uMap' k sB c.V c.u)
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) _ hρV
  obtain ⟨h'', hpbY'', hhQ'', hhz''⟩ := BaseChangeChartAux.exists_isPullback_model
    (σ := ULift.{u} (Fin c.m)) ρ (uMap' k sB'' V'' v)
    (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (saturatedPushout c.θ ϑ).inr.hom))) _ hrel2
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI : Etale (ρ ≫ V''.ι) := inferInstance
  have hs : (ρ ≫ V''.ι) ≫ β = (ρ ≫ β.resLE c.V V'' hV) ≫ c.V.ι := by
    rw [Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι]
  obtain ⟨E, aE, bE, eU, eS, haE, hbE, ha1, ha2, hb1, hb2, hpts⟩ :=
    BaseChangeChartAux.exists_aux_scheme f β c.φ c.ψ
      ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst _ _) c.V.ι
      (by simpa only [Category.assoc] using c.pr_comp_ψ) (ρ ≫ V''.ι)
      (ρ ≫ β.resLE c.V V'' hV) hs h _ hpbY
  let φu : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ CommRingCat.of R' :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R')
      fun i : ULift.{u} (Fin c.r) => ↑(ε' i) * ∏ j, v' j ^ ϑ (Finsupp.single i 1) j)
  let φθ : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
      CommRingCat.of (AddMonoidAlgebra k c.Q) :=
    CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)
  let Y := 𝔸(ULift.{u} (Fin c.m); pullback (Spec.map φu) (Spec.map φθ))
  let pR : Y ⟶ Spec (.of R') :=
    (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst (Spec.map φu) (Spec.map φθ)
  let Y₀ := Y.basicOpen (pR.appTop ((Scheme.ΓSpecIso (.of R')).inv (∏ j, v' j)))
  let P₀ := pullback.snd f β ⁻¹ᵁ D''.supp.compl
  have hopen : aE ⁻¹ᵁ P₀ = bE ⁻¹ᵁ Y₀ := by
    have hb_pt : ∀ e : E, e ∈ bE ⁻¹ᵁ Y₀ ↔ ∀ j, v' j ∉ (eS e).asIdeal := by
      intro e
      have hpt : pR (bE e) = eS e := by
        have := congrArg (fun φ => φ.base e) hb1
        exact this
      change bE e ∈ Y.basicOpen (pR.appTop ((Scheme.ΓSpecIso (.of R')).inv (∏ j, v' j))) ↔ _
      rw [BaseChangeChartAux.mem_basicOpen_appTop_iff pR (∏ j, v' j) (bE e), hpt]
      haveI := (eS e).isPrime
      rw [Ideal.IsPrime.prod_mem_iff]
      simp
    have ha_pt : ∀ e : E, e ∈ aE ⁻¹ᵁ P₀ ↔ ∀ j, v' j ∉ (eS e).asIdeal := by
      intro e
      have hpt : pullback.snd f β (aE e) = V''.ι (ρ (eS e)) := by
        have := congrArg (fun φ => φ.base e) ha2
        exact this
      have hsupp := BaseChangeChartAux.comp_mem_supp_iff' hcb ρ (eS e)
      rw [hrel2] at hsupp
      change pullback.snd f β (aE e) ∈ (D''.supp.compl : Set B'') ↔ _
      rw [hpt]
      have hX : ∀ j : ULift.{u} (Fin r''),
          (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin r'')) k) ∈
          ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R') v') :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r'') →₀ ℕ)) ⟶ CommRingCat.of R'))
            (eS e)).asIdeal ↔ v' j ∈ (eS e).asIdeal := fun j => by
        show _ ∈ Ideal.comap _ _ ↔ _
        rw [Ideal.mem_comap]
        simp
      show ¬ (V''.ι (ρ (eS e)) ∈ (D''.supp : Set B'')) ↔ _
      rw [hsupp]
      constructor
      · intro h j hj
        exact h ⟨j.down, (hX j).2 hj⟩
      · rintro h ⟨j, hj⟩
        exact h ⟨j⟩ ((hX ⟨j⟩).1 hj)
    exact TopologicalSpace.Opens.ext (Set.ext fun e => (ha_pt e).trans (hb_pt e).symm)
  let φv : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r'') →₀ ℕ)) ⟶ CommRingCat.of R' :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R') v')
  let φθ'' : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r'') →₀ ℕ)) ⟶
      CommRingCat.of (AddMonoidAlgebra k (saturatedPushout c.θ ϑ).pt) :=
    CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (saturatedPushout c.θ ϑ).inr.hom)
  let Y'' := 𝔸(ULift.{u} (Fin c.m); pullback (Spec.map φv) (Spec.map φθ''))
  haveI : QuasiCompact P₀.ι := hqc
  haveI : QuasiSeparated P₀.ι := instQuasiSeparatedOfMonoScheme _
  haveI : QuasiSeparated Y₀.ι := instQuasiSeparatedOfMonoScheme _
  haveI : IsAffine Y := inferInstance
  haveI : QuasiCompact Y₀.ι := BaseChangeChartAux.quasiCompact_ι_basicOpen _
  obtain ⟨N, nW, nZ, nE, hnW, hnZ, hn1, hn2, hnpt⟩ :=
    BaseChangeChartAux.exists_etale_cover_of_normalization aE bE P₀ Y₀ hopen
      (eN.hom ≫ P₀.ι.fromNormalization) eN rfl (eY.hom ≫ Y₀.ι.fromNormalization) eY rfl
  obtain ⟨u₀, hu₀⟩ := c.mem_range
  have hb'' : f''.base w'' ∈ V'' := hcb.mem
  obtain ⟨s₀, hs₀⟩ := hρs (⟨f''.base w'', hb''⟩ : V''.toScheme)
  obtain ⟨e₀, he₀⟩ := hpts ((eN.hom ≫ P₀.ι.fromNormalization) w'') u₀ s₀
    (by
      have := congrArg (fun φ => φ.base w'') hg
      exact this.trans hu₀.symm)
    (by
      have h1 := congrArg (fun φ => φ.base w'') hf''
      have h2 : (ρ ≫ V''.ι) s₀ = f''.base w'' := by
        show V''.ι (ρ s₀) = _
        rw [hs₀]; rfl
      exact h1.trans h2.symm)
  obtain ⟨n₀, hn₀⟩ := hnpt w'' ⟨e₀, he₀⟩
  obtain ⟨⟨κ, y₀⟩, hκy⟩ := (sigmaMk (fun _ => Y'')).surjective (nZ n₀)
  let ιY := Sigma.ι (fun _ => Y'') κ
  let U'' := pullback ιY nZ
  let η : U'' ⟶ Y'' := pullback.fst ιY nZ
  let μN : U'' ⟶ N := pullback.snd ιY nZ
  haveI : Etale η := inferInstance
  haveI : Etale μN := inferInstance
  let φ'' : U'' ⟶ W'' := μN ≫ nW
  haveI : Etale φ'' := inferInstance
  have hιy : ιY y₀ = nZ n₀ := by
    have := sigmaMk_mk (fun _ => Y'') κ y₀
    exact this.symm.trans hκy
  obtain ⟨z₀, -, hz₀⟩ := Scheme.Pullback.exists_preimage_pullback (f := ιY) (g := nZ) y₀ n₀ hιy
  have hφz₀ : φ''.base z₀ = w'' := by
    show nW (μN z₀) = _
    rw [hz₀, hn₀]
  let μ : U'' ⟶ E := μN ≫ nE
  have hcU : η ≫ ιY = μN ≫ nZ := pullback.condition
  have hg' : (eN.hom ≫ P₀.ι.fromNormalization) ≫ pullback.fst f β = g := by
    rw [Category.assoc]; exact hg
  have hf''' : (eN.hom ≫ P₀.ι.fromNormalization) ≫ pullback.snd f β = f'' := by
    rw [Category.assoc]; exact hf''
  have hcondγ : (μ ≫ eU) ≫ c.φ = φ'' ≫ g := by
    rw [Category.assoc, ← ha1, ← hg']
    simp only [φ'', μ, Category.assoc]
    rw [← reassoc_of% hn1]
  let γ : U'' ⟶ pullback c.φ g := pullback.lift (μ ≫ eU) φ'' hcondγ
  have hγ1 : γ ≫ pullback.fst c.φ g = μ ≫ eU := pullback.lift_fst _ _ _
  have hγ2 : γ ≫ pullback.snd c.φ g = φ'' := pullback.lift_snd _ _ _
  haveI hγe : Etale γ := by
    haveI : Etale (γ ≫ pullback.snd c.φ g) := by rw [hγ2]; infer_instance
    exact Etale.of_comp γ (pullback.snd c.φ g)
  haveI : Etale h'' := MorphismProperty.of_isPullback hpbY'' hρe
  let pR'' : Y'' ⟶ Spec (.of R') :=
    (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst (Spec.map φv) (Spec.map φθ'')
  have hY1 : Sigma.ι (fun _ => Y'') κ ≫ eY.hom ≫ Y₀.ι.fromNormalization ≫ pR = pR'' := (hY κ).1
  have hηR : η ≫ pR'' = μ ≫ eS := by
    rw [← hY1]
    have := BaseChangeChartAux.chase η ιY μN nZ hcU eY.hom Y₀.ι.fromNormalization nE bE hn2 pR eS
      hb1
    exact this
  have hφf : φ'' ≫ f'' = μ ≫ eS ≫ ρ ≫ V''.ι :=
    BaseChangeChartAux.chase3 μN nW (eN.hom ≫ P₀.ι.fromNormalization) (pullback.snd f β) f''
      hf''' nE aE hn1 eS (ρ ≫ V''.ι) ha2
  have hprc : (η ≫ h'') ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
      pullback.fst (uMap' k sB'' V'' v) (Spec.map φθ'')) ≫ V''.ι = φ'' ≫ f'' := by
    rw [BaseChangeChartAux.chase4 η h'' _ pR'' ρ hpbY''.w V''.ι (μ ≫ eS) hηR, hφf]
    simp only [Category.assoc]
  let ιχ : Y'' ⟶ Y := ιY ≫ eY.hom ≫ Y₀.ι.fromNormalization
  have hμbE : μ ≫ bE = η ≫ ιχ := by
    exact BaseChangeChartAux.chase6 η ιY μN nZ hcU (eY.hom ≫ Y₀.ι.fromNormalization) nE bE hn2
  let pQ'' : Y'' ⟶ Spec (.of (AddMonoidAlgebra k (saturatedPushout c.θ ϑ).pt)) :=
    (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (Spec.map φv) (Spec.map φθ'')
  have hpc : pR'' ≫ Spec.map φv = pQ'' ≫ Spec.map φθ'' := by
    simp only [pR'', pQ'', Category.assoc]
    rw [pullback.condition]
  have hξu : (μ ≫ eS ≫ ρ) ≫ uMap' k sB'' V'' v = (η ≫ pQ'') ≫ Spec.map φθ'' := by
    have := BaseChangeChartAux.chase8 η pR'' (μ ≫ eS) hηR pQ'' ρ (uMap' k sB'' V'' v)
      (Spec.map φv) hrel2 (Spec.map φθ'') hpc
    simpa only [Category.assoc] using this
  have hc1 : γ ≫ pullback.fst c.φ g ≫ c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
      pullback.snd (uMap' k sB c.V c.u) (Spec.map φθ)) =
      η ≫ ιχ ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (Spec.map φu) (Spec.map φθ)) := by
    have := BaseChangeChartAux.chase5 (γ ≫ pullback.fst c.φ g) μ eU hγ1 c.ψ bE h hb2
      ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uMap' k sB c.V c.u) (Spec.map φθ))
      ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (Spec.map φu) (Spec.map φθ))
      (by simpa only [Category.assoc] using hhQ) η ιχ hμbE
    simpa only [Category.assoc] using this
  have hc2 : (η ≫ h'') ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
      pullback.snd (uMap' k sB'' V'' v) (Spec.map φθ'')) = η ≫ pQ'' := by
    rw [Category.assoc]
    congr 1
  have hE1 : ∀ q : c.Q, ∃ e : (Γ(U'', ⊤))ˣ,
      (γ ≫ pullback.fst c.φ g ≫ c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
        pullback.snd (uMap' k sB c.V c.u) (Spec.map φθ))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)) =
        ↑e * ((η ≫ h'') ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
          pullback.snd (uMap' k sB'' V'' v) (Spec.map φθ''))).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (saturatedPushout c.θ ϑ).pt))).inv
              (AddMonoidAlgebra.of' k (saturatedPushout c.θ ϑ).pt
                ((saturatedPushout c.θ ϑ).inl.hom q))) ∧
      ∀ D : (PresheafOfModulesOfCommRing.unit U''.presheaf).Derivation (φ'' ≫ f'').c,
        D.d (X := Opposite.op ⊤) (e : Γ(U'', ⊤)) = 0 := by
    intro q
    have hconst : ∀ t : k, pQ''.appTop ((Scheme.ΓSpecIso
        (.of (AddMonoidAlgebra k (saturatedPushout c.θ ϑ).pt))).inv
          (AddMonoidAlgebra.single 0 t)) =
        pR''.appTop ((Scheme.ΓSpecIso (.of R')).inv (algebraMap k R' t)) := fun t => by
      have e1 : φθ'' (AddMonoidAlgebra.single 0 t) = AddMonoidAlgebra.single 0 t := by
        simp [φθ'', AddMonoidAlgebra.mapDomainRingHom_apply]
      have e2 : φv (AddMonoidAlgebra.single 0 t) = algebraMap k R' t :=
        MvPolynomial.eval₂Hom_C (algebraMap k R') v' t
      rw [← e1, ← e2, BaseChangeChartAux.appTop_ΓSpecIso_inv_apply,
        BaseChangeChartAux.appTop_ΓSpecIso_inv_apply, hpc]
    obtain ⟨e, he⟩ := BaseChangeChartAux.e1_abs (k := k) η pR'' pQ'' hconst
      (χ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q)))
      ((saturatedPushout c.θ ϑ).inl.hom q)
      (κ' κ (QuotientAddGroup.mk (0, Algebra.GrothendieckAddGroup.of q)))
      (BaseChangeChartAux.addChar_ne_zero' _ _)
    refine ⟨Units.map ((Scheme.ΓSpecIso (.of R')).inv ≫ (η ≫ pR'').appTop).hom.toMonoidHom e,
      ?_, fun D => ?_⟩
    · have hY2 := (hY κ).2.1 q
      rw [hc1, hc2, Scheme.Hom.comp_appTop η (ιχ ≫ _), CommRingCat.comp_apply,
        Scheme.Hom.comp_appTop ιχ _, CommRingCat.comp_apply, hY2]
      exact he
    · haveI : Etale (ρ ≫ V''.ι) := inferInstance
      exact BaseChangeChartAux.derivation_d_appTop_eq_zero (η ≫ pR'') (ρ ≫ V''.ι) ⟨V'', hVaff⟩
        (fun y _ => (ρ y).2) (by rw [hηR, hφf]; simp only [Category.assoc]) D _
  have hFc : ∀ (q : c.Q) (u : U''), AddMonoidAlgebra.of' k c.Q q ∈
      ((γ ≫ pullback.fst c.φ g ≫ c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
        pullback.snd (uMap' k sB c.V c.u) (Spec.map φθ))) u).asIdeal ↔
      AddMonoidAlgebra.of' k (saturatedPushout c.θ ϑ).pt ((saturatedPushout c.θ ϑ).inl.hom q) ∈
        ((η ≫ pQ'') u).asIdeal := by
    intro q u
    obtain ⟨e, he, -⟩ := hE1 q
    rw [hc2] at he
    have h1 := BaseChangeChartAux.mem_basicOpen_appTop_iff
      (γ ≫ pullback.fst c.φ g ≫ c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
        pullback.snd (uMap' k sB c.V c.u) (Spec.map φθ))) (AddMonoidAlgebra.of' k c.Q q) u
    have h2 := BaseChangeChartAux.mem_basicOpen_appTop_iff (η ≫ pQ'')
      (AddMonoidAlgebra.of' k (saturatedPushout c.θ ϑ).pt ((saturatedPushout c.θ ϑ).inl.hom q)) u
    rw [he, BaseChangeChartAux.basicOpen_unit_mul _ _ e.isUnit] at h1
    exact not_iff_not.1 (h1.symm.trans h2)
  have hA : ∀ y : c.U, c.φ y ∈ (DW.support : Set W) ↔ ∃ q : c.Q, AddMonoidAlgebra.of' k c.Q q ∈
      ((c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
        pullback.snd (uMap' k sB c.V c.u) (Spec.map φθ))) y).asIdeal := by
    intro y
    refine (BaseChangeChartAux.mem_comap_support_iff DW c.φ y).symm.trans ?_
    rw [c.comap_eq]
    exact (BaseChangeChartAux.mem_comap_support_iff _ c.ψ y).trans
      ((BaseChangeChartAux.mem_comap_support_iff _ _ _).trans
        (BaseChangeChartAux.mem_support_iff_exists k c.Q _))
  have hB : ∀ u : U'', f'' (φ'' u) ∈ (D''.supp : Set B'') ↔
      ∃ j : ULift.{u} (Fin r''), AddMonoidAlgebra.of' k (saturatedPushout c.θ ϑ).pt
        ((saturatedPushout c.θ ϑ).inr.hom (Finsupp.single j 1)) ∈ ((η ≫ pQ'') u).asIdeal := by
    intro u
    have hξι : (μ ≫ eS ≫ ρ) ≫ V''.ι = φ'' ≫ f'' := by rw [hφf]; simp only [Category.assoc]
    have hpt : V''.ι ((μ ≫ eS ≫ ρ) u) = f'' (φ'' u) := congrArg (fun m => m.base u) hξι
    rw [← hpt, BaseChangeChartAux.comp_mem_supp_iff' hcb (μ ≫ eS ≫ ρ) u]
    change (∃ j : Fin r'', _ ∈ ((((μ ≫ eS ≫ ρ) ≫ uMap' k sB'' V'' v)) u).asIdeal) ↔ _
    rw [hξu]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨⟨j⟩, ?_⟩
      have h2 : φθ''.hom (MvPolynomial.X ⟨j⟩) ∈ ((η ≫ pQ'') u).asIdeal := hj
      rwa [show φθ''.hom (MvPolynomial.X ⟨j⟩) = _ from
        BaseChangeChartAux.mapDomainRingHom_X (k := k) _ _] at h2
    · rintro ⟨⟨j⟩, hj⟩
      refine ⟨j, ?_⟩
      show φθ''.hom (MvPolynomial.X ⟨j⟩) ∈ ((η ≫ pQ'') u).asIdeal
      rwa [show φθ''.hom (MvPolynomial.X ⟨j⟩) = _ from
        BaseChangeChartAux.mapDomainRingHom_X (k := k) _ _]
  haveI hfgQ : AddMonoid.FG c.Q := inferInstance
  haveI hfgR : AddMonoid.FG (ULift.{u} (Fin r'') →₀ ℕ) := AddCommMonoid.fg_of_wellQuasiOrderedLE
  haveI hcancQ : IsCancelAdd c.Q := inferInstance
  haveI hToric : IsToricAddMonoid (saturatedPushout c.θ ϑ).pt :=
    isToricAddMonoid_saturatedPushout c.θ ϑ
  have hpts : ∀ u : U'', φ'' u ∈ (DW.support.preimage g.continuous ⊔
      D''.supp.preimage f''.continuous : TopologicalSpace.Closeds W'') ↔
      ∃ x : (saturatedPushout c.θ ϑ).pt, AddMonoidAlgebra.of' k (saturatedPushout c.θ ϑ).pt x ∈
        (((η ≫ h'') ≫ ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
          pullback.snd (uMap' k sB'' V'' v) (Spec.map φθ''))) u).asIdeal := by
    intro u
    rw [hc2]
    haveI := ((η ≫ pQ'') u).isPrime
    rw [BaseChangeChartAux.tsc (saturatedPushout c.θ ϑ).inr.hom (saturatedPushout c.θ ϑ).inl.hom
      (BaseChangeChartAux.sp_nsmul c.θ ϑ) ((η ≫ pQ'') u).asIdeal]
    have hmem : φ'' u ∈ (DW.support.preimage g.continuous ⊔
        D''.supp.preimage f''.continuous : TopologicalSpace.Closeds W'') ↔
        g (φ'' u) ∈ (DW.support : Set W) ∨ f'' (φ'' u) ∈ (D''.supp : Set B'') := by
      rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup]
      rfl
    have hgφ : g (φ'' u) = c.φ ((γ ≫ pullback.fst c.φ g) u) := by
      have h1 : c.φ ((γ ≫ pullback.fst c.φ g) u) = g ((γ ≫ pullback.snd c.φ g) u) :=
        congrArg (fun m => m.base u) (congrArg (γ ≫ ·) pullback.condition)
      rw [hγ2] at h1
      exact h1.symm
    rw [hmem, hgφ, hA]
    refine or_congr ?_ (hB u)
    exact exists_congr fun q => hFc q u
  have hCE : DW''.comap φ'' = ((monoidToricBoundary k (saturatedPushout c.θ ϑ).pt).comap
      ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
        pullback.snd (uMap' k sB'' V'' v) (Spec.map φθ''))).comap (η ≫ h'') := by
    rw [← Scheme.IdealSheafData.comap_comp]
    haveI : Smooth (uMap' k sB'' V'' v) := hcb.smooth
    haveI : Smooth (𝔸(ULift.{u} (Fin c.m);
        pullback (uMap' k sB'' V'' v) (Spec.map φθ'')) ↘
          pullback (uMap' k sB'' V'' v) (Spec.map φθ'')) := inferInstance
    haveI : Smooth (pullback.snd (uMap' k sB'' V'' v) (Spec.map φθ'')) := inferInstance
    haveI : Smooth ((𝔸(ULift.{u} (Fin c.m);
        pullback (uMap' k sB'' V'' v) (Spec.map φθ'')) ↘
          pullback (uMap' k sB'' V'' v) (Spec.map φθ'')) ≫
        pullback.snd (uMap' k sB'' V'' v) (Spec.map φθ'')) := inferInstance
    exact BaseChangeChartAux.ce_abs DW'' _ hDW φ'' _ hpts
  have hnu : ∀ i : ULift.{u} (Fin r''),
      ¬ IsAddUnit ((saturatedPushout c.θ ϑ).inr.hom (Finsupp.single i 1)) := by
    intro i hu
    let ξ : U'' ⟶ V''.toScheme := μ ≫ eS ≫ ρ
    have hξι : ξ ≫ V''.ι = φ'' ≫ f'' := by rw [hφf]; simp only [ξ, Category.assoc]
    have hpt : V''.ι (ξ z₀) = f''.base w'' := by
      have := congrArg (fun φ => φ.base z₀) hξι
      rw [← hφz₀]
      exact this
    have h1 := (BaseChangeChartAux.comp_not_mem_basicOpen_iff hcb ξ z₀ i.down).1
      (by rw [hpt]; exact hvan i.down)
    change _ ∈ (((μ ≫ eS ≫ ρ) ≫ uMap' k sB'' V'' v) z₀).asIdeal at h1
    rw [hξu] at h1
    haveI := ((η ≫ pQ'') z₀).isPrime
    refine BaseChangeChartAux.not_mem_of_isAddUnit (k := k) ((η ≫ pQ'') z₀).asIdeal hu ?_
    have h2 : φθ''.hom (MvPolynomial.X ⟨i.down⟩) ∈ ((η ≫ pQ'') z₀).asIdeal := h1
    rw [show φθ''.hom (MvPolynomial.X ⟨i.down⟩) = _ from
      BaseChangeChartAux.mapDomainRingHom_X (k := k) _ _] at h2
    exact h2
  let c'' : ToroidalChartOverBase sB'' D'' f'' DW'' w'' :=
    { V := V''
      r := r''
      u := v
      isBaseChart := hcb
      Q := (saturatedPushout c.θ ϑ).pt
      isToricAddMonoid := isToricAddMonoid_saturatedPushout c.θ ϑ
      θ := (saturatedPushout c.θ ϑ).inr.hom
      injective_gp := BaseChangeChartAux.sp_injective_gp c.θ ϑ c.injective_gp hR
      not_isAddUnit := hnu
      m := c.m
      U := U''
      φ := φ''
      etale_φ := inferInstance
      mem_range := ⟨z₀, hφz₀⟩
      range_subset := by
        rintro x ⟨u, rfl⟩
        have h1 : (φ'' ≫ f'').base u = V''.ι ((μ ≫ eS ≫ ρ) u) := by
          rw [hφf]; rfl
        rw [h1]
        exact ((μ ≫ eS ≫ ρ) u).2
      ψ := η ≫ h''
      etale_ψ := inferInstance
      pr_comp_ψ := by simpa only [Category.assoc] using hprc
      comap_eq := hCE }
  refine ⟨c'', hV, rfl, ϑ, ε₀, (saturatedPushout c.θ ϑ).inl.hom, γ, ?_, ?_, ?_, ?_, ?_, hγe, hγ2,
    ?_, ?_⟩
  · intro i
    rw [heq i]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [hϑ]
  · refine AddMonoidHom.ext fun x => ?_
    have := congrArg (fun φ => φ.hom x) (saturatedPushout c.θ ϑ).condition
    exact this
  · exact BaseChangeChartAux.sp_nsmul c.θ ϑ
  · exact BaseChangeChartAux.sp_surj c.θ ϑ
  · intro b b' q q' hbq
    exact BaseChangeChartAux.sp_eq c.θ ϑ b b' q q' hbq
  · exact hE1
  · intro j
    exact BaseChangeChartAux.e2_abs (γ ≫ pullback.fst c.φ g) μ eU hγ1 c.ψ bE h hb2 η ιχ hμbE h''
      hhz (fun j => (hY κ).2.2 j) hhz'' ⟨j⟩

end MMP
