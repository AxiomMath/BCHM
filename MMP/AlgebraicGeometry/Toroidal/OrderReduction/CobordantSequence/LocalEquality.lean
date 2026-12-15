module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.IdealSheafFlatSurjective
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.FullKeptIndex
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined

/-!
# Equality of labelled cobordant sequences is smooth local

Let `(W, D_W, f)` be a log smooth `B`-scheme, `g_j : Y_j → W` a jointly surjective family of
smooth morphisms, each `Y_j` with the boundary `g_j⁻¹(D_W)_red` and the morphism `f ∘ g_j`, and
let `σ = (S, λ)`, `σ' = (S', λ')` be labelled cobordant sequences on `W`
(`CobordantSequence.IsLabelling`). If for every `j` the reduced pullbacks `g_j^*σ` and `g_j^*σ'`
(`CobordantSequence.IsReducedPullback`) agree, then `σ = σ'`.

The proof is an induction on the steps. Suppose the first `i` steps agree. The labels agree at
step `i`: a centre `L_i ≠ 𝒪` has a point `w ∈ V(L_i)`, which lifts to some `P_{j,i} = Y_j ×_W W_i`,
so the step of label `λ_i` is kept in `g_j^*σ`; as the labels decrease strictly, `g_j^*σ = g_j^*σ'`
forces the same label in `σ'`. The centres agree: by the identification
`Y_j^{(i)} × 𝔾ₘ^{e_{j,i}} ≅ P_{j,i}` and smooth pullback of the ideals of sections, the ideals of
sections of the `i`-th centres of `σ` and `σ'` have the same pullbacks along the jointly
surjective smooth, hence faithfully flat, family `P_{j,i} → W_i`, so they are equal.

## Main results

* `CobordantSequence.IsLabelling.exists_isReducedPullback_id_of_cover`: if the labelled sequences
  `(S, l)` and `(S', l')` on `W` have a common reduced pullback along each member of a jointly
  surjective family of smooth morphisms `g j : Y j ⟶ W`, then `(S', l')` is the reduced pullback
  of `(S, l)` along `𝟙 W`, that is, `(S, l)` and `(S', l')` are equal.

## Implementation notes

* The reduced pullback `CobordantSequence.IsReducedPullback g S l S' l' h` relates two sequences
  with given centres: the centre of a kept step of `S'` is the extension `K.comap h` of the centre
  `K` of `S`, with the same root `d`, and the stages are related by the morphisms `h`. Accordingly
  the equality `g_j^*σ = g_j^*σ'` is stated as the existence of one labelled sequence on `Y_j`
  which is a reduced pullback of both `σ` and `σ'` along `g_j`, and the equality `σ = σ'` as
  `(S', l')` being the reduced pullback of `(S, l)` along `𝟙 W`: no index is deleted (no centre of
  a labelling is the unit ideal), the labels coincide, and the stages of `S'` map to those of `S`
  compatibly with the blow-ups and the exceptional coordinates, the centres of `S'` being the
  extensions of those of `S`. In particular the ideals of sections of the centres coincide on
  corresponding stages, which is Włodarczyk's notion of equality.
* Each `Y_j` is a `B`-scheme by `g j ≫ f` with boundary `(g j)⁻¹(D_W)_red`, written
  `(DW.comap (g j)).radical`, Włodarczyk's convention for smooth morphisms to `W`. Its log
  smoothness is part of the reduced pullback relation.
* Włodarczyk takes a finite family `g_1, …, g_m`; finiteness is not needed, and the family is
  indexed by an arbitrary type.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace LocalEqAux

/-- The torus `𝔾ₘⁿ` of a cobordant sequence. -/
private noncomputable abbrev Tor (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The multiplicative group `𝔾ₘ` over `Spec k`. -/
private noncomputable abbrev Gm (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The composite `X ⟶ W` of the blow-ups of a cobordant sequence. -/
private noncomputable abbrev cS {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

private theorem exists_label_of_isReducedPullback {k : Type u} [Field k]
    {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Tor k m).X (Over.mk (fZ ≫ sB'))} {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t} {l' : Fin m → Label}
    {h : Z ⟶ X} (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    ∀ a : Fin m, ∃ i : Fin n, l' a = l i := by
  induction H with
  | nil hW hY => intro a; exact a.elim0
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro a
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · exact ⟨Fin.last _, by simp⟩
    · obtain ⟨i, hi⟩ := ih a'
      exact ⟨i.castSucc, by simpa using hi⟩
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro a
    obtain ⟨i, hi⟩ := ih a
    exact ⟨i.castSucc, by simpa using hi⟩

open CategoryTheory.Limits in
/-- Ideal sheaves on `X` agreeing after pullback along a jointly surjective family of open
immersions are equal. -/
private lemma idealSheafData_ext_of_cover {X : Scheme.{u}} {𝓑 : Type u} {Y : 𝓑 → Scheme.{u}}
    (j : ∀ b, Y b ⟶ X) [∀ b, IsOpenImmersion (j b)] (hcov : ∀ x, ∃ b, x ∈ Set.range (j b))
    {I J : X.IdealSheafData} (h : ∀ b, I.comap (j b) = J.comap (j b)) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := Σ b, (Y b).affineOpens)
    (fun p => ⟨(j p.1) ''ᵁ p.2.1, p.2.2.image_of_isOpenImmersion _⟩) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨b, y, rfl⟩ := hcov x
    obtain ⟨V, hV, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨b, ⟨V, hV⟩⟩, y, hy, rfl⟩
  · rintro ⟨b, V⟩
    have := congrArg (fun K => K.ideal V) (h b)
    simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at this
    refine Ideal.comap_injective_of_surjective _ ?_ this
    exact ((ConcreteCategory.bijective_of_isIso (Scheme.Hom.appIso (j b) V.1).inv)).2

open CategoryTheory.Limits in
/-- The morphism out of a coproduct of flat morphisms is flat. -/
private lemma flat_sigmaDesc {X : Scheme.{u}} {ι : Type u} {G : ι → Scheme.{u}}
    (φ : ∀ i, G i ⟶ X) [∀ i, Flat (φ i)] : Flat (Sigma.desc φ) := by
  haveI : IsZariskiLocalAtSource @Flat := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (sigmaOpenCover G)]
  intro (b : ι)
  have h3 : Flat (Sigma.ι G b ≫ Sigma.desc φ) := by
    rw [Sigma.ι_desc]; infer_instance
  rw [sigmaOpenCover_f G b]
  exact h3

open CategoryTheory.Limits in
/-- Ideal sheaves with the same pullbacks along a jointly surjective family of flat morphisms
(indexed by a type in the universe of the schemes) are equal. -/
private lemma eq_of_comap_eq_of_cover_flat {X : Scheme.{u}} {ι : Type u} {G : ι → Scheme.{u}}
    (φ : ∀ i, G i ⟶ X) [∀ i, Flat (φ i)] (hcov : ∀ x : X, ∃ i, x ∈ Set.range (φ i))
    {I₁ I₂ : X.IdealSheafData} (h : ∀ i, I₁.comap (φ i) = I₂.comap (φ i)) : I₁ = I₂ := by
  haveI : Flat (Sigma.desc φ) := flat_sigmaDesc φ
  haveI : Surjective (Sigma.desc φ) := by
    rw [surjective_iff]
    intro x
    obtain ⟨i, hy⟩ := hcov x
    obtain ⟨y, hy⟩ := hy
    exact ⟨Sigma.ι G i y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]; exact hy⟩
  refine IdealSheafData.eq_of_comap_eq_of_flat_of_surjective (Sigma.desc φ) ?_
  haveI : ∀ b, IsOpenImmersion (Sigma.ι G b) := fun b => inferInstance
  refine idealSheafData_ext_of_cover (Sigma.ι G) (fun x => ?_) fun i => ?_
  · have := (sigmaOpenCover G).covers x
    generalize (sigmaOpenCover G).idx x = b at this
    have h2 := sigmaOpenCover_f G b
    rw [h2] at this
    exact ⟨b, this⟩
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Sigma.ι_desc]
    exact h i

/-- Ideal sheaves with the same pullbacks along a jointly surjective family of flat morphisms are
equal. -/
private lemma eq_of_comap_eq_of_jointly_surjective {X : Scheme.{u}} {ι : Type*}
    {G : ι → Scheme.{u}} (φ : ∀ i, G i ⟶ X) [∀ i, Flat (φ i)]
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (φ i))
    {I₁ I₂ : X.IdealSheafData} (h : ∀ i, I₁.comap (φ i) = I₂.comap (φ i)) : I₁ = I₂ := by
  choose i hi using hcov
  exact eq_of_comap_eq_of_cover_flat (ι := X) (G := fun x => G (i x)) (fun x => φ (i x))
    (fun x => ⟨x, hi x⟩) (fun x => h (i x))

open CategoryTheory.Limits in
/-- **Covering.** If `K ≠ ⊤` is a stable ideal on the last stage of `S` and `S` has reduced
pullbacks along a jointly surjective family of smooth morphisms, the extension of `K` along the
last morphism of one of them is not the unit ideal. -/
private theorem exists_comap_ne_top_of_cover {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {K : X.IdealSheafData} (hK : K ≠ ⊤)
    (hst : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left)
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    {m : ι → ℕ} {Z : ι → Scheme.{u}} {fZ : ∀ j, Z j ⟶ B} {DZ : ∀ j, (Z j).IdealSheafData}
    {actZ : ∀ j, ModObj (Tor k (m j)).X (Over.mk (fZ j ≫ sB))}
    {t : ∀ j, Fin (m j) → Γ(Z j, ⊤)}
    {τ : ∀ j, CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical (m j) (Z j) (fZ j)
      (DZ j) (actZ j) (t j)}
    {lτ : ∀ j, Fin (m j) → Label} {h : ∀ j, Z j ⟶ X}
    (H : ∀ j, CobordantSequence.IsReducedPullback (g j) S l (τ j) (lτ j) (h j)) :
    ∃ j, K.comap (h j) ≠ ⊤ := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  apply hK
  apply (Scheme.IdealSheafData.support_eq_bot_iff K).1
  rw [eq_bot_iff]
  intro x hx
  exfalso
  obtain ⟨j, y, hy⟩ := hg (cS S x)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback (f := cS S) (g := g j) x y hy.symm
  obtain ⟨hfZ, e, hme, κ, δ, α, -, -, -, -, -, -, -, -, hKα⟩ :=
    CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth (H j)
      (pullback.fst (cS S) (g j)) (pullback.snd (cS S) (g j))
      (IsPullback.of_hasPullback (cS S) (g j))
  have h1 := hKα K hst
  rw [hcon j, Scheme.IdealSheafData.comap_top] at h1
  have h2 : K.comap (pullback.fst (cS S) (g j)) = ⊤ := by
    calc K.comap (pullback.fst (cS S) (g j))
        = ((K.comap (pullback.fst (cS S) (g j))).comap α.hom).comap α.inv := by
          rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
      _ = ⊤ := by rw [h1, Scheme.IdealSheafData.comap_top]
  have h3 : p ∈ (K.comap (pullback.fst (cS S) (g j))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    show (pullback.fst (cS S) (g j)).base p ∈ K.support
    rw [hp1]; exact hx
  rw [h2, Scheme.IdealSheafData.support_top] at h3
  exact h3

/-- **Equivariance of the last morphism.** The last morphism `h` of a reduced pullback over the
same base `B` is equivariant for a homomorphism `κ` of the tori. -/
private theorem exists_equivariant {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {fY : Y ⟶ B} {DY : Y.IdealSheafData} {g : Y ⟶ W} (hgf : g ≫ f = fY)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Tor k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t} {l' : Fin m → Label}
    {h : Z ⟶ X} (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    ∃ (hfZ : h ≫ fX = fZ) (κ : (Tor k m).X ⟶ (Tor k n).X), IsMonHom κ ∧
      actZ.smul ≫ Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h
          (by simp [← hfZ]) =
        (κ ⊗ₘ Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h
          (by simp [← hfZ])) ≫ act.smul := by
  induction H with
  | nil hW hY =>
    exact ⟨hgf, 𝟙 _, inferInstance, nil_smul_comp _⟩
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    obtain ⟨hfZ, κ, hκ, hh⟩ := ih
    obtain ⟨instG, hinstG, hσ⟩ := id isCobordantBlowup
    obtain ⟨instG', hinstG', hσ'⟩ := id isCobordantBlowup'
    have hhX : h' ≫ σ ≫ fX = σ' ≫ fZ := by
      rw [← Category.assoc, comp_σ, Category.assoc, hfZ]
    refine ⟨hhX, κ ⊗ₘ 𝟙 (Gm k), inferInstance, ?_⟩
    have key := smul_comp_eq_keep κ act actZ
      (Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ]))
      hh hσ act' smul_comp_σ smul_s hσ' actZ' smul_comp_σ' smul_s'
      (Over.homMk (U := Over.mk ((σ' ≫ fZ) ≫ sB)) (V := Over.mk ((σ ≫ fX) ≫ sB)) h'
        (by simp [reassoc_of% hhX])) comp_σ appTop_s
    rw [MonoidalCategory.tensorHom_id]
    exact key
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    obtain ⟨hfZ, κ, hκ, hh⟩ := ih
    obtain ⟨instG, hinstG, hσ⟩ := id isCobordantBlowup
    have hhX : h' ≫ σ ≫ fX = fZ := by rw [← Category.assoc, comp_σ, hfZ]
    refine ⟨hhX, (lift κ (toUnit _ ≫ MonObj.one) : (Tor k m).X ⟶ (Tor k n).X ⊗ Gm k),
      inferInstance, ?_⟩
    have hcomp_σ : Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk ((σ ≫ fX) ≫ sB)) h'
        (by simp [reassoc_of% hhX]) ≫
          Over.homMk (U := Over.mk ((σ ≫ fX) ≫ sB)) (V := Over.mk (fX ≫ sB)) σ (by simp) =
        Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ]) :=
      Over.OverMorphism.ext (by simpa using comp_σ)
    exact smul_comp_h_aux (ps := fX ≫ sB) hσ smul_comp_σ smul_s κ _ hh _ hcomp_σ appTop_s

/-- An ideal stable under an action pulls back to a stable ideal along an equivariant
morphism. -/
private theorem comap_stable_of_equivariant {k : Type u} [Field k] {X Z : Scheme.{u}}
    {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {G G' : Over (Spec (.of k))} [MonObj G] [MonObj G'] (κ : G' ⟶ G)
    (actX : ModObj G (Over.mk pX)) (actZ : ModObj G' (Over.mk pZ))
    (hO : Over.mk pZ ⟶ Over.mk pX) (hh : actZ.smul ≫ hO = (κ ⊗ₘ hO) ≫ actX.smul)
    {K : X.IdealSheafData}
    (hK : K.comap actX.smul.left = K.comap (snd G (Over.mk pX)).left) :
    (K.comap hO.left).comap actZ.smul.left = (K.comap hO.left).comap (snd G' (Over.mk pZ)).left := by
  have e1 : actZ.smul.left ≫ hO.left = (κ ⊗ₘ hO).left ≫ actX.smul.left := by
    have := congrArg Over.Hom.left hh
    simpa only [Over.comp_left] using this
  have e2 : (κ ⊗ₘ hO) ≫ snd G (Over.mk pX) = snd G' (Over.mk pZ) ≫ hO := tensorHom_snd _ _
  have e3 : (κ ⊗ₘ hO).left ≫ (snd G (Over.mk pX)).left = (snd G' (Over.mk pZ)).left ≫ hO.left := by
    have := congrArg Over.Hom.left e2
    simpa only [Over.comp_left] using this
  calc (K.comap hO.left).comap actZ.smul.left
      = K.comap (actZ.smul.left ≫ hO.left) := by rw [Scheme.IdealSheafData.comap_comp]
    _ = K.comap ((κ ⊗ₘ hO).left ≫ actX.smul.left) := by rw [e1]
    _ = (K.comap actX.smul.left).comap (κ ⊗ₘ hO).left := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = (K.comap (snd G (Over.mk pX)).left).comap (κ ⊗ₘ hO).left := by rw [hK]
    _ = K.comap ((κ ⊗ₘ hO).left ≫ (snd G (Over.mk pX)).left) := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = K.comap ((snd G' (Over.mk pZ)).left ≫ hO.left) := by rw [e3]
    _ = (K.comap hO.left).comap (snd G' (Over.mk pZ)).left := by
        rw [Scheme.IdealSheafData.comap_comp]

/-- The last step of a reduced pullback: the inversion data of the last constructor. -/
private noncomputable def LastStep {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    (g : Y ⟶ W) :
    ∀ {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)},
    CobordantSequence sB DB f DW n X fX DX act s → (Fin n → Label) →
    ∀ {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
      {actZ : ModObj (Tor k m).X (Over.mk (fZ ≫ sB'))} {t : Fin m → Γ(Z, ⊤)},
    CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t → (Fin m → Label) → (Z ⟶ X) → Prop := by
  intro n X fX DX act s S
  cases S with
  | nil hW => intros; exact True
  | @snoc n₀ X₀ fX₀ DX₀ act₀ s₀ S₀ K d hK comap_K cws X₁ σ s₁ act₁ hCB smul_σ smul_s hX hact =>
    intro l m Z fZ DZ actZ t τ lτ h
    refine (∃ (h₀ : Z ⟶ X₀) (_ : CobordantSequence.IsReducedPullback g S₀ (Fin.init l) τ lτ h₀),
      K.comap h₀ = ⊤ ∧ h ≫ σ = h₀ ∧ h.appTop s₁ = 1) ∨ ?_
    cases τ with
    | nil hZ => exact False
    | @snoc m₀ Z₀ fZ₀ DZ₀ actZ₀ t₀ τ₀ K' d' hK' cK' cws' Z₁ σ' s' actZ₁ hCB' smul_σ' smul_s'
        hZ' hactZ' =>
      exact ∃ (h₀ : Z₀ ⟶ X₀) (_ : CobordantSequence.IsReducedPullback g S₀ (Fin.init l) τ₀
          (Fin.init lτ) h₀),
        K.comap h₀ ≠ ⊤ ∧ K' = K.comap h₀ ∧ d' = d ∧ lτ (Fin.last _) = l (Fin.last _) ∧
          h ≫ σ = σ' ≫ h₀ ∧ h.appTop s₁ = s'

private theorem lastStep_of_isReducedPullback {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Tor k m).X (Over.mk (fZ ≫ sB'))} {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t} {l' : Fin m → Label}
    {h : Z ⟶ X} (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    LastStep g S l S' l' h := by
  cases H with
  | nil hW hY => exact True.intro
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s =>
    exact Or.inr ⟨h, by simpa using H, comap_ne_top, rfl, rfl, by simp, comp_σ, appTop_s⟩
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s =>
    exact Or.inl ⟨h, by simpa using H, comap_eq_top, comp_σ, appTop_s⟩

/-- Uniqueness of morphisms into a cobordant blow-up, over the exceptional coordinate of another
cobordant blow-up. -/
private theorem hom_ext_of_blowup {k : Type u} [Field k] {X X' Z Z' : Scheme.{u}}
    {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)} {K : X.IdealSheafData} {d : ℕ}
    {σ : X' ⟶ X} {s : Γ(X', ⊤)} {K₁ : Z.IdealSheafData} {d₁ : ℕ} {σ₁ : Z' ⟶ Z}
    {s₁ : Γ(Z', ⊤)}
    [ModObj (Gm k) (Over.mk (σ ≫ pX))] [ModObj (Gm k) (Over.mk (σ₁ ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ₁ : IsCobordantBlowup pZ K₁ d₁ σ₁ s₁)
    {f₁ f₂ : Z' ⟶ X'} (hσf : f₁ ≫ σ = f₂ ≫ σ) (h1 : f₁.appTop s = s₁)
    (h2 : f₂.appTop s = s₁) : f₁ = f₂ := by
  refine hσ.hom_ext_of_isSMulRegular hσf (h1.trans h2.symm) fun O => ?_
  rw [h1]
  exact (isRegular_iff_mem_nonZeroDivisors.2 (hσ₁.appLE_mem_nonZeroDivisors (𝟙 Z') O)).left

/-- A reduced pullback `(τ, lτ)` of `(S, l)` along `g`, with the last morphism `h`. -/
private structure Pre {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (g : Y ⟶ W) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s₀ : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s₀) (l : Fin n → Label) :
    Type (u + 1) where
  m : ℕ
  Z : Scheme.{u}
  fZ : Z ⟶ B
  DZ : Z.IdealSheafData
  actZ : ModObj (Tor k m).X (Over.mk (fZ ≫ sB))
  t : Fin m → Γ(Z, ⊤)
  τ : CobordantSequence sB DB fY DY m Z fZ DZ actZ t
  lτ : Fin m → Label
  h : Z ⟶ X
  H : CobordantSequence.IsReducedPullback g S l τ lτ h

/-- A common reduced pullback `(τ, lτ)` of `(S, l)` and `(S', l')` along `g`, with the last
morphisms `h` and `h'`. -/
private structure Common {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (g : Y ⟶ W) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s₀ : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s₀) (l : Fin n → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Tor k n').X (Over.mk (fX' ≫ sB))} {s₀' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s₀') (l' : Fin n' → Label) :
    Type (u + 1) where
  m : ℕ
  Z : Scheme.{u}
  fZ : Z ⟶ B
  DZ : Z.IdealSheafData
  actZ : ModObj (Tor k m).X (Over.mk (fZ ≫ sB))
  t : Fin m → Γ(Z, ⊤)
  τ : CobordantSequence sB DB fY DY m Z fZ DZ actZ t
  lτ : Fin m → Label
  h : Z ⟶ X
  h' : Z ⟶ X'
  H : CobordantSequence.IsReducedPullback g S l τ lτ h
  H' : CobordantSequence.IsReducedPullback g S' l' τ lτ h'

/-- **Inversion of a pair of reduced pullbacks of the last step.** Two reduced pullbacks of the
extensions `S ⋆ (K, d)` and `S' ⋆ (K', d')` of labelled sequences along `g` with a common result
`τ` come from reduced pullbacks of `S` and `S'`; if the new labels agree, these may be chosen
with a common result, with the same centres and the same exponent at a kept index, and the next
morphisms are compatible with every compatible pair of morphisms of stages. -/
private theorem pairInv {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s₀ : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s₀} {l₀ : Fin n → Label}
    {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
    {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
    {cws : ∀ e : ℤ, (weightedSectionIdeal K d e).comap act.smul.left =
      (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
    {X₁ : Scheme.{u}} {σ : X₁ ⟶ X} {s : Γ(X₁, ⊤)}
    {act₁ : ModObj (Tor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))}
    {hCB : ∃ _ : ModObj (Gm k) (Over.mk (σ ≫ fX ≫ sB)),
      ModObj.smul (M := Gm k) (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act₁.smul ∧
      IsCobordantBlowup (fX ≫ sB) K d σ s}
    {smul_σ : act₁.smul.left ≫ σ = ((fst _ (Gm k) ⊗ₘ Over.homMk σ) ≫ act.smul).left}
    {smul_s : act₁.smul.left.appTop s =
      (fst _ _ ≫ snd _ (Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
    {hX : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {hact : IsLogAction (Tor k (n + 1)).X sB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {μ : Label} (hμ : ∀ i, μ < l₀ i)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Tor k n').X (Over.mk (fX' ≫ sB))} {s₀' : Fin n' → Γ(X', ⊤)}
    {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s₀'} {l₀' : Fin n' → Label}
    {K' : X'.IdealSheafData} {d' : ℕ} {hK' : IsToroidalCentre sB DB fX' DX' K' d'}
    {comap_K' : K'.comap act'.smul.left = K'.comap (snd _ (Over.mk (fX' ≫ sB))).left}
    {cws' : ∀ e : ℤ, (weightedSectionIdeal K' d' e).comap act'.smul.left =
      (weightedSectionIdeal K' d' e).comap (snd _ (Over.mk (fX' ≫ sB))).left}
    {X₁' : Scheme.{u}} {σ' : X₁' ⟶ X'} {s' : Γ(X₁', ⊤)}
    {act₁' : ModObj (Tor k (n' + 1)).X (Over.mk ((σ' ≫ fX') ≫ sB))}
    {hCB' : ∃ _ : ModObj (Gm k) (Over.mk (σ' ≫ fX' ≫ sB)),
      ModObj.smul (M := Gm k) (X := Over.mk (σ' ≫ fX' ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act₁'.smul ∧
      IsCobordantBlowup (fX' ≫ sB) K' d' σ' s'}
    {smul_σ' : act₁'.smul.left ≫ σ' = ((fst _ (Gm k) ⊗ₘ Over.homMk σ') ≫ act'.smul).left}
    {smul_s' : act₁'.smul.left.appTop s' =
      (fst _ _ ≫ snd _ (Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ' ≫ fX') ≫ sB))).left.appTop s'}
    {hX' : IsLogSmoothOver sB DB (σ' ≫ fX')
      (DX'.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    {hact' : IsLogAction (Tor k (n' + 1)).X sB (σ' ≫ fX')
      (DX'.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    {μ' : Label} (hμ' : ∀ i, μ' < l₀' i)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Tor k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {τ : CobordantSequence sB DB fY DY m Z fZ DZ actZ t} {lτ : Fin m → Label}
    {h : Z ⟶ X₁} {h' : Z ⟶ X₁'}
    (H₁ : CobordantSequence.IsReducedPullback g
      (CobordantSequence.snoc S K d hK comap_K cws σ s act₁ hCB smul_σ smul_s hX hact)
      (Fin.snoc (α := fun _ ↦ Label) l₀ μ) τ lτ h)
    (H₂ : CobordantSequence.IsReducedPullback g
      (CobordantSequence.snoc S' K' d' hK' comap_K' cws' σ' s' act₁' hCB' smul_σ' smul_s' hX'
        hact')
      (Fin.snoc (α := fun _ ↦ Label) l₀' μ') τ lτ h') :
    ∃ (P₁ : Pre g fY DY S l₀) (P₂ : Pre g fY DY S' l₀'),
      (K.comap P₁.h ≠ ⊤ → μ' ≤ μ) ∧ (K'.comap P₂.h ≠ ⊤ → μ ≤ μ') ∧
      (μ = μ' → ∃ C : Common g fY DY S l₀ S' l₀',
        K'.comap C.h' = K.comap C.h ∧ (K.comap C.h ≠ ⊤ → d' = d) ∧
        ∀ (φ₀ : X' ⟶ X) (φ₁ : X₁' ⟶ X₁), C.h' ≫ φ₀ = C.h → φ₁ ≫ σ = σ' ≫ φ₀ →
          φ₁.appTop s = s' → h' ≫ φ₁ = h) := by
  have L1 := lastStep_of_isReducedPullback H₁
  have L2 := lastStep_of_isReducedPullback H₂
  obtain ⟨instG, -, hσ⟩ := id hCB
  obtain ⟨instG', -, hσ'⟩ := id hCB'
  rcases L1 with D1 | K1 <;> rcases L2 with D2 | K2
  · -- both indices are deleted
    obtain ⟨h₁, H₁', hK1, hhσ1, hhs1⟩ := D1
    obtain ⟨h₂, H₂', hK2, hhσ2, hhs2⟩ := D2
    simp only [Fin.init_snoc] at H₁' H₂'
    refine ⟨⟨_, _, _, _, _, _, τ, lτ, h₁, H₁'⟩, ⟨_, _, _, _, _, _, τ, lτ, h₂, H₂'⟩, ?_, ?_, ?_⟩
    · intro hne; exact absurd hK1 hne
    · intro hne; exact absurd hK2 hne
    · intro _
      refine ⟨⟨_, _, _, _, _, _, τ, lτ, h₁, h₂, H₁', H₂'⟩, ?_, ?_, ?_⟩
      · show K'.comap h₂ = K.comap h₁
        rw [hK1, hK2]
      · intro hne; exact absurd hK1 hne
      · intro φ₀ φ₁ ha hφσ hφs
        have ha' : h₂ ≫ φ₀ = h₁ := ha
        have e1 : (h' ≫ φ₁).appTop s = 1 := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hφs, hhs2]
        refine hom_ext_of_isUnit hσ ?_ ?_ (by rw [e1]; exact isUnit_one)
        · rw [Category.assoc, hφσ, ← Category.assoc, hhσ2, ha', hhσ1]
        · rw [e1, hhs1]
  · -- `S` deleted, `S'` kept
    cases τ with
    | nil hZ => exact K2.elim
    | @snoc m₀ Z₀ fZ₀ DZ₀ actZ₀ t₀ τ₀ K₁ d₁ hK₁ cK₁ cws₁ Z₁ σ₁ s₁ actZ₁ hCB₁ smul_σ₁ smul_s₁
        hZ₁ hactZ₁ =>
      obtain ⟨h₁, H₁', hK1, hhσ1, hhs1⟩ := D1
      obtain ⟨h₂, H₂', hne2, hKK2, hdd2, hll2, hhσ2, hhs2⟩ := K2
      simp only [Fin.init_snoc] at H₁' H₂'
      have e2 : lτ (Fin.last _) = μ' := by simpa using hll2
      obtain ⟨i, hi⟩ := exists_label_of_isReducedPullback H₁' (Fin.last _)
      have hlt : μ < μ' := by rw [← e2, hi]; exact hμ i
      refine ⟨⟨_, _, _, _, _, _, _, lτ, h₁, H₁'⟩,
        ⟨_, _, _, _, _, _, τ₀, Fin.init lτ, h₂, H₂'⟩, ?_, ?_, ?_⟩
      · intro hne; exact absurd hK1 hne
      · intro _; exact hlt.le
      · intro hμμ; exact absurd hμμ hlt.ne
  · -- `S` kept, `S'` deleted
    cases τ with
    | nil hZ => exact K1.elim
    | @snoc m₀ Z₀ fZ₀ DZ₀ actZ₀ t₀ τ₀ K₁ d₁ hK₁ cK₁ cws₁ Z₁ σ₁ s₁ actZ₁ hCB₁ smul_σ₁ smul_s₁
        hZ₁ hactZ₁ =>
      obtain ⟨h₁, H₁', hne1, hKK1, hdd1, hll1, hhσ1, hhs1⟩ := K1
      obtain ⟨h₂, H₂', hK2, hhσ2, hhs2⟩ := D2
      simp only [Fin.init_snoc] at H₁' H₂'
      have e1 : lτ (Fin.last _) = μ := by simpa using hll1
      obtain ⟨i, hi⟩ := exists_label_of_isReducedPullback H₂' (Fin.last _)
      have hlt : μ' < μ := by rw [← e1, hi]; exact hμ' i
      refine ⟨⟨_, _, _, _, _, _, τ₀, Fin.init lτ, h₁, H₁'⟩,
        ⟨_, _, _, _, _, _, _, lτ, h₂, H₂'⟩, ?_, ?_, ?_⟩
      · intro _; exact hlt.le
      · intro hne; exact absurd hK2 hne
      · intro hμμ; exact absurd hμμ.symm hlt.ne
  · -- both kept
    cases τ with
    | nil hZ => exact K1.elim
    | @snoc m₀ Z₀ fZ₀ DZ₀ actZ₀ t₀ τ₀ K₁ d₁ hK₁ cK₁ cws₁ Z₁ σ₁ s₁ actZ₁ hCB₁ smul_σ₁ smul_s₁
        hZ₁ hactZ₁ =>
      obtain ⟨h₁, H₁', hne1, hKK1, hdd1, hll1, hhσ1, hhs1⟩ := K1
      obtain ⟨h₂, H₂', hne2, hKK2, hdd2, hll2, hhσ2, hhs2⟩ := K2
      simp only [Fin.init_snoc] at H₁' H₂'
      have e1 : lτ (Fin.last _) = μ := by simpa using hll1
      have e2 : lτ (Fin.last _) = μ' := by simpa using hll2
      have hμμ : μ = μ' := e1.symm.trans e2
      refine ⟨⟨_, _, _, _, _, _, τ₀, Fin.init lτ, h₁, H₁'⟩,
        ⟨_, _, _, _, _, _, τ₀, Fin.init lτ, h₂, H₂'⟩, ?_, ?_, ?_⟩
      · intro _; exact hμμ.ge
      · intro _; exact hμμ.le
      · intro _
        obtain ⟨instG₁, -, hσ₁⟩ := id hCB₁
        refine ⟨⟨_, _, _, _, _, _, τ₀, Fin.init lτ, h₁, h₂, H₁', H₂'⟩, ?_, ?_, ?_⟩
        · show K'.comap h₂ = K.comap h₁
          rw [← hKK1, hKK2]
        · intro _; exact hdd2.symm.trans hdd1
        · intro φ₀ φ₁ ha hφσ hφs
          have ha' : h₂ ≫ φ₀ = h₁ := ha
          refine hom_ext_of_blowup hσ hσ₁ ?_ ?_ ?_
          · rw [Category.assoc, hφσ, ← Category.assoc, hhσ2, Category.assoc, ha', hhσ1]
          · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hφs, hhs2]
          · exact hhs1

/-- **Covering, for a family of reduced pullbacks.** -/
private theorem exists_comap_ne_top_pre {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {K : X.IdealSheafData} (hK : K ≠ ⊤)
    (hst : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left)
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    (Q : ∀ j, Pre (g j) (g j ≫ f) (DW.comap (g j)).radical S l) :
    ∃ j, K.comap (Q j).h ≠ ⊤ :=
  exists_comap_ne_top_of_cover hK hst g hg (fun j => (Q j).H)

/-- If the last step of `S` is not the unit ideal and `S` has reduced pullbacks along a jointly
surjective family of smooth morphisms, then one of these reduced pullbacks is not empty. -/
private theorem exists_m_ne_zero_of_snoc {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s₀ : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s₀} {l₀ : Fin n → Label}
    {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
    {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
    {cws : ∀ e : ℤ, (weightedSectionIdeal K d e).comap act.smul.left =
      (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
    {X₁ : Scheme.{u}} {σ : X₁ ⟶ X} {s : Γ(X₁, ⊤)}
    {act₁ : ModObj (Tor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))}
    {hCB : ∃ _ : ModObj (Gm k) (Over.mk (σ ≫ fX ≫ sB)),
      ModObj.smul (M := Gm k) (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act₁.smul ∧
      IsCobordantBlowup (fX ≫ sB) K d σ s}
    {smul_σ : act₁.smul.left ≫ σ = ((fst _ (Gm k) ⊗ₘ Over.homMk σ) ≫ act.smul).left}
    {smul_s : act₁.smul.left.appTop s =
      (fst _ _ ≫ snd _ (Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
    {hX : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {hact : IsLogAction (Tor k (n + 1)).X sB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {μ : Label} (hKne : K ≠ ⊤)
    (Q : ∀ j, Pre (g j) (g j ≫ f) (DW.comap (g j)).radical
      (CobordantSequence.snoc S K d hK comap_K cws σ s act₁ hCB smul_σ smul_s hX hact)
      (Fin.snoc (α := fun _ ↦ Label) l₀ μ)) :
    ∃ j, (Q j).m ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have key : ∀ (j : ι) (q : Pre (g j) (g j ≫ f) (DW.comap (g j)).radical
      (CobordantSequence.snoc S K d hK comap_K cws σ s act₁ hCB smul_σ smul_s hX hact)
      (Fin.snoc (α := fun _ ↦ Label) l₀ μ)), q.m = 0 →
      ∃ (h₀ : q.Z ⟶ X) (_ : CobordantSequence.IsReducedPullback (g j) S l₀ q.τ q.lτ h₀),
        K.comap h₀ = ⊤ := by
    intro j q hm
    obtain ⟨m, Z, fZ, DZ, actZ, t, τ, lτ, h, H⟩ := q
    have L := lastStep_of_isReducedPullback H
    rcases L with ⟨h₀, H₀, hK0, -, -⟩ | L
    · exact ⟨h₀, by simpa using H₀, hK0⟩
    · exfalso
      change m = 0 at hm
      subst hm
      cases τ
      exact L
  choose h₀ H₀ hK₀ using fun j => key j (Q j) (hcon j)
  obtain ⟨j, hj⟩ := exists_comap_ne_top_pre (S := S) (l := l₀) hKne comap_K g hg
    (fun j => ⟨(Q j).m, (Q j).Z, (Q j).fZ, (Q j).DZ, (Q j).actZ, (Q j).t, (Q j).τ, (Q j).lτ,
      h₀ j, H₀ j⟩)
  exact hj (hK₀ j)

open CategoryTheory.Limits in
/-- **Equality of centres.** If the stable centres `K` on `X` and `K'` on `X'` have the same
extensions along the last morphisms of common reduced pullbacks along a jointly surjective family
of smooth morphisms, compatibly with a reduced pullback `φ : X' ⟶ X` along the identity, then
`K' = K.comap φ`. -/
private theorem centre_eq {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Tor k n').X (Over.mk (fX' ≫ sB))} {s' : Fin n' → Γ(X', ⊤)}
    {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'} {l' : Fin n' → Label}
    {φ : X' ⟶ X} (Hφ : CobordantSequence.IsReducedPullback (𝟙 W) S l S' l' φ)
    {K : X.IdealSheafData}
    (hK : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left)
    {K' : X'.IdealSheafData}
    (hK' : K'.comap act'.smul.left = K'.comap (snd _ (Over.mk (fX' ≫ sB))).left)
    (C : ∀ j, Common (g j) (g j ≫ f) (DW.comap (g j)).radical S l S' l')
    (ha : ∀ j, (C j).h' ≫ φ = (C j).h)
    (hKK : ∀ j, K'.comap (C j).h' = K.comap (C j).h) :
    K' = K.comap φ := by
  obtain ⟨hfZ, κ, hκ, hh⟩ := exists_equivariant (Category.id_comp f) Hφ
  have hK₂ : (K.comap φ).comap act'.smul.left =
      (K.comap φ).comap (snd _ (Over.mk (fX' ≫ sB))).left :=
    comap_stable_of_equivariant κ act act'
      (Over.homMk (U := Over.mk (fX' ≫ sB)) (V := Over.mk (fX ≫ sB)) φ (by simp [← hfZ])) hh hK
  have hflat : ∀ j, Flat (pullback.fst (cS S') (g j)) := fun j => inferInstance
  refine eq_of_comap_eq_of_jointly_surjective (fun j => pullback.fst (cS S') (g j)) ?_ ?_
  · intro x
    obtain ⟨j, y, hy⟩ := hg (cS S' x)
    obtain ⟨p, hp1, -⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := cS S') (g := g j) x y hy.symm
    exact ⟨j, p, hp1⟩
  · intro j
    obtain ⟨hfZ', e, hme, κ', δ, α, -, -, -, -, -, -, -, -, hKα⟩ :=
      CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth (C j).H'
        (pullback.fst (cS S') (g j)) (pullback.snd (cS S') (g j))
        (IsPullback.of_hasPullback (cS S') (g j))
    have e1 := hKα K' hK'
    have e2 := hKα (K.comap φ) hK₂
    have e3 : (K.comap φ).comap (C j).h' = K'.comap (C j).h' := by
      rw [← Scheme.IdealSheafData.comap_comp, ha j, hKK j]
    have e4 : (K'.comap (pullback.fst (cS S') (g j))).comap α.hom =
        ((K.comap φ).comap (pullback.fst (cS S') (g j))).comap α.hom := by
      rw [e1, e2, e3]
    calc K'.comap (pullback.fst (cS S') (g j))
        = ((K'.comap (pullback.fst (cS S') (g j))).comap α.hom).comap α.inv := by
          rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
            Scheme.IdealSheafData.comap_id]
      _ = (((K.comap φ).comap (pullback.fst (cS S') (g j))).comap α.hom).comap α.inv := by
          rw [e4]
      _ = (K.comap φ).comap (pullback.fst (cS S') (g j)) := by
          rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
            Scheme.IdealSheafData.comap_id]

/-- A common reduced pullback of the empty sequence is the empty sequence. -/
private theorem Common.m_eq_zero_of_left {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {hW : IsLogSmoothOver sB DB f DW}
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Tor k n').X (Over.mk (fX' ≫ sB))} {s₀' : Fin n' → Γ(X', ⊤)}
    {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s₀'} {l' : Fin n' → Label}
    (q : Common g fY DY (CobordantSequence.nil hW) Fin.elim0 S' l') : q.m = 0 := by
  obtain ⟨m, Z, fZ, DZ, actZ, t, τ, lτ, h, h', H, H'⟩ := q
  cases H
  rfl

/-- A common reduced pullback along `g` of a sequence and the empty sequence is the empty
sequence. -/
private theorem Common.m_eq_zero_of_right {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {hW : IsLogSmoothOver sB DB f DW}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s₀ : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s₀} {l : Fin n → Label}
    (q : Common g fY DY S l (CobordantSequence.nil hW) Fin.elim0) : q.m = 0 := by
  obtain ⟨m, Z, fZ, DZ, actZ, t, τ, lτ, h, h', H, H'⟩ := q
  cases H'
  rfl

/-- **Main induction.** -/
private theorem main_induction {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l) :
    ∀ {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
      {act' : ModObj (Tor k n').X (Over.mk (fX' ≫ sB))} {s' : Fin n' → Γ(X', ⊤)}
      {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'} {l' : Fin n' → Label},
      S'.IsLabelling l' →
      ∀ (P : ∀ j, Common (g j) (g j ≫ f) (DW.comap (g j)).radical S l S' l'),
      ∃ φ : X' ⟶ X, CobordantSequence.IsReducedPullback (𝟙 W) S l S' l' φ ∧
        ∀ j, (P j).h' ≫ φ = (P j).h := by
  induction hl with
  | nil hW =>
    intro n' X' fX' DX' act' s' S' l' hl' P
    cases hl' with
    | nil hW' =>
      refine ⟨𝟙 W, CobordantSequence.IsReducedPullback.nil hW hW', fun j => ?_⟩
      obtain ⟨m, Z, fZ, DZ, actZ, t, τ, lτ, h, h', H, H'⟩ := P j
      cases H
      cases H'
      simp
    | @snoc n₁ X₁ fX₁ DX₁ act₁ s₁ S₁ K d hK comap_K cws X₂ σ s₂ act₂ hCB smul_σ smul_s hX hact
        l₀ hS₀ hKne μ hμ =>
      exfalso
      obtain ⟨j, hj⟩ := exists_m_ne_zero_of_snoc g hg hKne
        (fun j => ⟨(P j).m, (P j).Z, (P j).fZ, (P j).DZ, (P j).actZ, (P j).t, (P j).τ,
          (P j).lτ, (P j).h', (P j).H'⟩)
      exact hj (Common.m_eq_zero_of_left (P j))
  | @snoc n X fX DX act s₀ S K d hK comap_K cws X₁ σ s act₁ hCB smul_σ smul_s hX hact l₀ hS₀ hKne
      μ hμ ih =>
    intro n' X' fX' DX' act' s₀' S' l' hl' P
    cases hl' with
    | nil hW' =>
      exfalso
      obtain ⟨j, hj⟩ := exists_m_ne_zero_of_snoc g hg hKne
        (fun j => ⟨(P j).m, (P j).Z, (P j).fZ, (P j).DZ, (P j).actZ, (P j).t, (P j).τ,
          (P j).lτ, (P j).h, (P j).H⟩)
      exact hj (Common.m_eq_zero_of_right (P j))
    | @snoc n₁ X₂ fX₂ DX₂ act₂ s₁ S₁ K' d' hK' comap_K' cws' X₃ σ' s' act₃ hCB' smul_σ' smul_s'
        hX' hact' l₀' hS₀' hKne' μ' hμ' =>
      have key := fun j => pairInv hμ hμ' (P j).H (P j).H'
      choose Q₁ Q₂ F1 F2 F3 using key
      obtain ⟨j₁, hj₁⟩ := exists_comap_ne_top_pre hKne comap_K g hg Q₁
      obtain ⟨j₂, hj₂⟩ := exists_comap_ne_top_pre hKne' comap_K' g hg Q₂
      have hμμ : μ = μ' := le_antisymm (F2 j₂ hj₂) (F1 j₁ hj₁)
      choose C hC1 hC2 hC3 using fun j => F3 j hμμ
      obtain ⟨φ₀, Hφ₀, ha₀⟩ := ih hS₀' C
      obtain ⟨j₃, hj₃⟩ := exists_comap_ne_top_pre hKne comap_K g hg
        (fun j => ⟨(C j).m, (C j).Z, (C j).fZ, (C j).DZ, (C j).actZ, (C j).t, (C j).τ,
          (C j).lτ, (C j).h, (C j).H⟩)
      have hdd : d' = d := hC2 j₃ hj₃
      have hKK : K' = K.comap φ₀ := centre_eq g hg Hφ₀ comap_K comap_K' C ha₀ hC1
      subst hμμ
      subst hdd
      subst hKK
      obtain ⟨instG, -, hσ⟩ := id hCB
      obtain ⟨instG', -, hσ'⟩ := id hCB'
      obtain ⟨φ₁, hφ₁σ, hφ₁s⟩ := exists_induced_map hK.pos hσ hσ'
      exact ⟨φ₁, CobordantSequence.IsReducedPullback.keep Hφ₀ hKne' _ φ₁ hφ₁σ hφ₁s,
        fun j => hC3 j φ₀ φ₁ (ha₀ j) hφ₁σ hφ₁s⟩

end LocalEqAux

/-- **Equality of labelled cobordant sequences is smooth local.** Let `(S, l)` and `(S', l')` be
labelled cobordant sequences on the log smooth `B`-scheme `(W, D_W, f)` and `g j : Y j ⟶ W` a
jointly surjective family of smooth morphisms, `Y j` having the boundary `(g j)⁻¹(D_W)_red` and
the morphism `g j ≫ f`. If for every `j` some labelled sequence on `Y j` is the reduced pullback of
both `(S, l)` and `(S', l')` along `g j`, then `(S, l)` and `(S', l')` are equal: `(S', l')` is the
reduced pullback of `(S, l)` along `𝟙 W`, with some `φ` from the last stage of `S'` to that of
`S`. -/
@[mmp "lem_tzn1_al_local_equality"]
public theorem CobordantSequence.IsLabelling.exists_isReducedPullback_id_of_cover
    {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {s' : Fin n' → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'}
    {l' : Fin n' → Label}
    (hl : S.IsLabelling l) (hl' : S'.IsLabelling l')
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    (hpb : ∀ j, ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB)))
      (t : Fin m → Γ(Z, ⊤))
      (τ : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m Z fZ DZ actZ t)
      (lτ : Fin m → Label) (h : Z ⟶ X) (h' : Z ⟶ X'),
      CobordantSequence.IsReducedPullback (g j) S l τ lτ h ∧
        CobordantSequence.IsReducedPullback (g j) S' l' τ lτ h') :
    ∃ φ : X' ⟶ X, CobordantSequence.IsReducedPullback (𝟙 W) S l S' l' φ := by
  choose m Z fZ DZ actZ t τ lτ h h' HH using hpb
  obtain ⟨φ, hφ, -⟩ := LocalEqAux.main_induction g hg hl hl'
    (fun j => ⟨m j, Z j, fZ j, DZ j, actZ j, t j, τ j, lτ j, h j, h' j, (HH j).1, (HH j).2⟩)
  exact ⟨φ, hφ⟩

end MMP

end
