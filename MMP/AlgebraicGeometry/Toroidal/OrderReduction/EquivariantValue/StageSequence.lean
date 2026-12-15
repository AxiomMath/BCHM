module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.Etale
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.LocalEquality
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Overlap
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Overlap
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.LocalEquality
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# Equivariant values on stages of cobordant sequences are sequences

Let `𝓕` be an order reduction functor on `𝒞 ∈ {𝒞_n, 𝒞_n^max}` (`IsLogOrderReductionFunctor`), let
`(W_i, T_i)` be the last stage of a cobordant sequence on a log smooth `B`-scheme `W_0`
(`CobordantSequence`), and let `(ℐ', b)` be a marked ideal on `W_i` with `ℐ'` stable under `T_i`.
Suppose that for every slice chart `ρ : T_i × S → W_i` (`SliceChart`), with `ι : S → T_i × S`,
`x ↦ (1, x)`, the triple `(S, ℐ'_ρ, b)`, `ℐ'_ρ = ι^* ρ^* ℐ'`, lies in `𝒞` and `𝓕(S, ℐ'_ρ, b)` is a
sequence. Then the equivariant value `𝓕^{T_i}(W_i, ℐ', b)` (`equivariantValue`) is a sequence.

By stability, `ρ^*ℐ' = pr_S^* ℐ'_ρ` for every slice chart. For two slice charts `ρ, ρ'` the fibre
product `(T × S) ×_{W_i} (T × S')` is `T × F_1` with étale `g : F_1 → S`, `g' : F_1 → S'`, and the
pullbacks of `pr_S^* τ_ρ` and `pr_{S'}^* τ_{ρ'}` to it agree, both being `pr_{F_1}^*` of the value
of `𝓕` on `F_1` (by (OR2) of `IsLogOrderReductionFunctor`). For a surjective slice chart `ρ` this
is the descent datum for `pr_S^* τ_ρ` along `ρ`; the descended `τ` satisfies
`ρ'^* τ = pr_{S'}^* τ_{ρ'}` for every slice chart, and it is unique, both by the smooth locality of
equality of labelled sequences.

## Main results

* `CobordantSequence.equivariantValue_ne_none`: on the last stage of a cobordant sequence, the
  equivariant value of an order reduction functor at a `T_i`-stable marked ideal whose slice
  restrictions all lie in the class and have sequences as values is a sequence.

## Implementation notes

* The `k`-th stage of a cobordant sequence is the last stage of its truncation to length `k`, so
  the statement is made for the last stage `(X, D_X, f_X)` of a sequence of length `i`, with the
  torus `T_i` and its action `act` given by the index of `CobordantSequence`.
* `T_i`-stability of `ℐ'` is `ℐ'.comap act = ℐ'.comap pr`, as in `IsLogAction`.
* The hypothesis on the slice charts is clause (i) of `equivariantValue`, written out: the
  defining conjunction of the class `𝒞` of `IsLogOrderReductionFunctor` for `(S, ι^* ρ^* ℐ', b)`,
  and that the value of `F` there is not `none`.
* The corresponding lemma of [Włodarczyk] (see References) also assumes `b ≥ 1` and that the
  toroidal charts of `W_0` have relative logarithmic dimension at most `n`. Neither is needed:
  `b ≥ 1` is part of membership of a slice restriction in `𝒞`, and slice charts exist, while the
  dimension bound on the slices is likewise part of that membership.
* [Włodarczyk] works over `ℂ`; here the base field is assumed of characteristic zero, which the
  existence of surjective slice charts and étale descent of labelled sequences use.

## References

* [Włodarczyk] J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

section Helpers

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace EqvVal

open EvIso

/-- Pullback of an ideal sheaf along the underlying morphism of a morphism of `Over` schemes. -/
private noncomputable abbrev cm {S : Scheme.{u}} {A A' : Over S} (I : A'.left.IdealSheafData)
    (m : A ⟶ A') : A.left.IdealSheafData := I.comap m.left

private lemma cm_comp {S : Scheme.{u}} {A A' A'' : Over S} (I : A''.left.IdealSheafData)
    (m : A ⟶ A') (n : A' ⟶ A'') : cm I (m ≫ n) = cm (cm I n) m := by
  simp only [cm, Over.comp_left, Scheme.IdealSheafData.comap_comp]

private lemma cm_congr {S : Scheme.{u}} {A A' : Over S} (I : A'.left.IdealSheafData)
    {m n : A ⟶ A'} (h : m = n) : cm I m = cm I n := by rw [h]

private lemma cm_id {S : Scheme.{u}} {A : Over S} (I : A.left.IdealSheafData) :
    cm I (𝟙 A) = I := by
  simp only [cm, Over.id_left, Scheme.IdealSheafData.comap_id]

section Stable

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {G : Over (Spec (.of k))} [GrpObj G]
  [ModObj G (Over.mk (f ≫ sB))]

/-- The unit section `ι : S → G × S`. -/
private noncomputable abbrev sec' (ρ : SliceChart G sB DB f DW) :
    Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ Over.mk (ρ.fS ≫ sB) :=
  lift (toUnit _ ≫ MonObj.one) (𝟙 _)

private lemma comap_chart_aux (ρ : SliceChart G sB DB f DW) {I : W.IdealSheafData}
    (hJ : I.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      I.comap (snd G (Over.mk (f ≫ sB))).left) :
    cm (cm I ρ.ρ) ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB))) =
      cm (cm I ρ.ρ) (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))) := by
  have hJ' : cm I (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))) =
      cm I (snd G (Over.mk (f ≫ sB))) := hJ
  calc cm (cm I ρ.ρ) ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)))
      = cm I (((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB))) ≫ ρ.ρ) :=
        (cm_comp _ _ _).symm
    _ = cm I (G ◁ ρ.ρ ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB))) := by
        rw [Category.assoc, ρ.smul_comp]
    _ = cm (cm I (ModObj.smul (M := G) (X := Over.mk (f ≫ sB)))) (G ◁ ρ.ρ) := cm_comp _ _ _
    _ = cm (cm I (snd G (Over.mk (f ≫ sB)))) (G ◁ ρ.ρ) := by rw [hJ']
    _ = cm I (G ◁ ρ.ρ ≫ snd G (Over.mk (f ≫ sB))) := (cm_comp _ _ _).symm
    _ = cm I (snd G (G ⊗ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ) := by rw [whiskerLeft_snd]
    _ = cm (cm I ρ.ρ) (snd G (G ⊗ Over.mk (ρ.fS ≫ sB))) := cm_comp _ _ _

/-- A stable ideal on `X` pulls back along a chart to an ideal pulled back from the slice. -/
private lemma comap_chart_eq (ρ : SliceChart G sB DB f DW) {I : W.IdealSheafData}
    (hJ : I.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      I.comap (snd G (Over.mk (f ≫ sB))).left) :
    cm I ρ.ρ = cm (cm (cm I ρ.ρ) (sec' ρ)) (snd G (Over.mk (ρ.fS ≫ sB))) := by
  have h1 : lift (fst G (Over.mk (ρ.fS ≫ sB))) (snd G (Over.mk (ρ.fS ≫ sB)) ≫ sec' ρ) ≫
      ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB))) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  have h2 : lift (fst G (Over.mk (ρ.fS ≫ sB))) (snd G (Over.mk (ρ.fS ≫ sB)) ≫ sec' ρ) ≫
      snd G (G ⊗ Over.mk (ρ.fS ≫ sB)) = snd G (Over.mk (ρ.fS ≫ sB)) ≫ sec' ρ := by simp
  calc cm I ρ.ρ = cm (cm I ρ.ρ) (𝟙 _) := (cm_id _).symm
    _ = cm (cm I ρ.ρ) (lift (fst G (Over.mk (ρ.fS ≫ sB))) (snd G (Over.mk (ρ.fS ≫ sB)) ≫ sec' ρ) ≫
      ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)))) := by rw [h1]
    _ = _ := by
      rw [cm_comp, comap_chart_aux ρ hJ, ← cm_comp, h2, cm_comp]

end Stable

section Uniq

variable {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem EqPay_symm {f₀ : W ⟶ B} {D₀ : W.IdealSheafData} {n₁ : ℕ} {X₁ : Scheme.{u}}
    {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ {l₁ : Fin n₁ → Label}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂} {l₂ : Fin n₂ → Label}
    {φ : X₂ ⟶ X₁} [IsIso φ], EqPay S₁ l₁ S₂ l₂ φ → EqPay S₂ l₂ S₁ l₁ (inv φ) := by
  induction S₁ with
  | nil hW =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ _ h
    cases S₂ with
    | nil hW' =>
      have e : φ = 𝟙 _ := h
      subst e
      show _ = _
      simp
    | snoc => exact h.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ _ h
    cases S₂ with
    | nil hW' => exact h.elim
    | snoc S₀' K' d' hK' cK' cJ' σ' s' act'' hCB' hσ' hs' hX'' hact'' =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hiso, hσφ, hsφ⟩ := h
      haveI : IsIso φ₀ := EqPay.isIso S₀ S₀' hφ₀
      refine ⟨hl.symm, inv φ₀, ih hφ₀, fun e => ?_, inferInstance, ?_, ?_⟩
      · rw [← hJ e, ← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
          Scheme.IdealSheafData.comap_id]
      · rw [IsIso.inv_comp_eq, ← Category.assoc, hσφ]
        simp
      · rw [← hsφ, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
        simp

/-- If `g` is smooth and surjective, the extension of a nontrivial stable centre along the last
morphism of a reduced pullback along `g` is nontrivial. -/
private theorem comap_ne_top_of_rp {g : Y ⟶ W} [Smooth g] [Surjective g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) {K : X.IdealSheafData}
    (hK : K ≠ ⊤)
    (hst : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    K.comap h ≠ ⊤ := by
  obtain ⟨j, hj⟩ := LocalEqAux.exists_comap_ne_top_of_cover (S := S) (l := l) hK hst
    (ι := PUnit.{1}) (Y := fun (_ : PUnit.{1}) => Y) (fun (_ : PUnit.{1}) => g)
    (fun w => by
      obtain ⟨y, hy⟩ := (Surjective.surj (f := g)) w
      exact ⟨PUnit.unit, y, hy⟩)
    (τ := fun (_ : PUnit.{1}) => S') (lτ := fun (_ : PUnit.{1}) => l')
    (h := fun (_ : PUnit.{1}) => h) (fun _ => H)
  exact hj

/-- **Equality of labelled sequences is local, for the equality of the ideals of sections.**
Let `g` be smooth and surjective. If the reduced pullbacks along `g` of the labelled sequences
`(S₁, l₁)` and `(S₂, l₂)` are equal through `ψ`, then `(S₁, l₁)` and `(S₂, l₂)` are equal through
some `φ`, compatibly with the last morphisms of the reduced pullbacks. -/
private theorem uniq_cover {fY : Y ⟶ B} {DY : Y.IdealSheafData} (g : Y ⟶ W) [Smooth g]
    [Surjective g] (hf : g ≫ f = fY) (hD : (DW.comap g).radical = DY)
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    {S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁} {l₁ : Fin n₁ → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB))} {tZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A₁ : CobordantSequence sB DB fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ tZ₁} {lA₁ : Fin m₁ → Label}
    {h₁ : Z₁ ⟶ X₁}
    (H₁ : CobordantSequence.IsReducedPullback g S₁ l₁ A₁ lA₁ h₁) :
    LabelOK S₁ l₁ →
    ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂} {l₂ : Fin n₂ → Label}
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (TorK k m₂).X (Over.mk (fZ₂ ≫ sB))} {tZ₂ : Fin m₂ → Γ(Z₂, ⊤)}
    {A₂ : CobordantSequence sB DB fY DY m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂} {lA₂ : Fin m₂ → Label}
    {h₂ : Z₂ ⟶ X₂} {ψ : Z₂ ⟶ Z₁},
    CobordantSequence.IsReducedPullback g S₂ l₂ A₂ lA₂ h₂ → LabelOK S₂ l₂ →
    EqPay A₁ lA₁ A₂ lA₂ ψ → ∃ φ : X₂ ⟶ X₁, EqPay S₁ l₁ S₂ l₂ φ ∧ ψ ≫ h₁ = h₂ ≫ φ := by
  subst hf hD
  induction H₁ with
  | nil hW hY =>
    intro _ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂ ψ H₂ hOK₂ hE
    cases H₂ with
    | nil hW' hY' =>
      have e : ψ = 𝟙 _ := hE
      subst e
      exact ⟨𝟙 _, rfl, by simp⟩
    | keep => exact hE.elim
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨l₂', μ₂', he₂, hok₂, hne₂, hlt₂⟩ := hOK₂
      exact absurd htop₂ (comap_ne_top_of_rp H₂ hne₂ cK₂)
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro hOK₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' ψ H₂ hOK₂ hE
    cases H₂ with
    | nil => exact hE.elim
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨ψl, ψ₀, hψ₀, hJ, hψiso, hψσ, hψs⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hψ₀
      obtain ⟨l₁', μ₁', he₁, hok₁, hne₁', hlt₁⟩ := hOK₁
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 he₁
      obtain ⟨l₂', μ₂', he₂, hok₂, hne₂', hlt₂⟩ := hOK₂
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 he₂
      obtain ⟨φ₀, hφ₀, hcφ₀⟩ := ih hok₁ H₂ hok₂ hψ₀
      haveI := hψiso
      haveI : IsIso φ₀ := EqPay.isIso S₁ S₂ hφ₀
      have hd₁ := hK₁.pos
      have hd₂ := hK₂.pos
      obtain ⟨-, -, hpb₁⟩ :=
        CobordantSequence.IsReducedPullback.length_eq_and_isPullback_of_surjective
          (isLabelling_of_labelOK S₁ hok₁) H₁
      obtain ⟨-, -, hpb₂⟩ :=
        CobordantSequence.IsReducedPullback.length_eq_and_isPullback_of_surjective
          (isLabelling_of_labelOK S₂ hok₂) H₂
      haveI : Smooth h₁ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @Smooth) hpb₁.flip inferInstance
      haveI : Smooth h₂ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @Smooth) hpb₂.flip inferInstance
      haveI : Surjective h₂ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @Surjective) hpb₂.flip inferInstance
      have hJ' : ∀ e : ℤ, (weightedSectionIdeal K₁ d₁ e).comap φ₀ =
          weightedSectionIdeal K₂ d₂ e := by
        intro e
        refine IdealSheafData.eq_of_comap_eq_of_flat_of_surjective h₂ ?_
        calc ((weightedSectionIdeal K₁ d₁ e).comap φ₀).comap h₂
            = (weightedSectionIdeal K₁ d₁ e).comap (h₂ ≫ φ₀) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (weightedSectionIdeal K₁ d₁ e).comap (ψ₀ ≫ h₁) := by rw [hcφ₀]
          _ = ((weightedSectionIdeal K₁ d₁ e).comap h₁).comap ψ₀ := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (weightedSectionIdeal (K₁.comap h₁) d₁ e).comap ψ₀ := by
              rw [weightedSectionIdeal_comap_of_smooth h₁ K₁ hd₁ e]
          _ = weightedSectionIdeal (K₂.comap h₂) d₂ e := hJ e
          _ = (weightedSectionIdeal K₂ d₂ e).comap h₂ :=
              weightedSectionIdeal_comap_of_smooth h₂ K₂ hd₂ e
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      obtain ⟨i₂, -, hb₂⟩ := hCB₂
      obtain ⟨j₁, -, hbA₁⟩ := hCB₁'
      obtain ⟨j₂, -, hbA₂⟩ := hCB₂'
      have hJ'' : ∀ e : ℤ, weightedSectionIdeal K₂ d₂ e =
          weightedSectionIdeal (K₁.comap φ₀) d₁ e := by
        intro e
        rw [weightedSectionIdeal_comap_of_smooth φ₀ K₁ hd₁ e, hJ' e]
      obtain ⟨φ, hφσ, hφs⟩ := blowup_map_exists hd₁ hb₁ hb₂ hJ''
      obtain ⟨φ', hφ'σ, hφ's⟩ := blowup_map_exists hd₂ hb₂ hb₁ (sec_inv hd₁ hd₂ φ₀ hJ'')
      have hφiso : IsIso φ := blowup_isIso_of_maps hb₁ hb₂ φ₀ φ φ' hφσ hφ'σ hφs hφ's
      refine ⟨φ, ⟨?_, φ₀, ?_, hJ', hφiso, hφσ, hφs⟩, ?_⟩
      · simp only [Fin.snoc_last] at ψl ⊢
        exact ψl
      · rw [Fin.init_snoc, Fin.init_snoc]; exact hφ₀
      · refine blowup_map_unique hb₁ hbA₂ (u := ψ ≫ h₁') (v := h₂' ≫ φ) ?_ ?_ ?_
        · calc (ψ ≫ h₁') ≫ σ₁ = ψ ≫ σ₁' ≫ h₁ := by rw [Category.assoc, comp₁]
            _ = σ₂' ≫ ψ₀ ≫ h₁ := by rw [← Category.assoc, hψσ, Category.assoc]
            _ = σ₂' ≫ h₂ ≫ φ₀ := by rw [hcφ₀]
            _ = (σ₂' ≫ h₂) ≫ φ₀ := (Category.assoc _ _ _).symm
            _ = (h₂' ≫ σ₂) ≫ φ₀ := by rw [comp₂]
            _ = h₂' ≫ φ ≫ σ₁ := by rw [Category.assoc, hφσ]
            _ = (h₂' ≫ φ) ≫ σ₁ := (Category.assoc _ _ _).symm
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, hψs]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hφs, app₂]
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨l₂', μ₂', he₂, hok₂, hne₂, hlt₂⟩ := hOK₂
      exact absurd htop₂ (comap_ne_top_of_rp H₂ hne₂ cK₂)
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro hOK₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' ψ H₂ hOK₂ hE
    obtain ⟨l₁', μ₁', he₁, hok₁, hne₁, hlt₁⟩ := hOK₁
    exact absurd htop₁ (comap_ne_top_of_rp H₁ hne₁ cK₁)

end Uniq

section OR2

variable {k : Type u} [Field k] {n : ℤ} {maxOrder : Bool} {F : FT k}

/-- (OR2) for a smooth test morphism, with the base data of the source given up to equality. -/
private theorem or2_cast (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W} (hC : CCl n maxOrder sB DB f DW 𝔞)
    (g : Y ⟶ W) [Smooth g] {fY : Y ⟶ B} {DY : Y.IdealSheafData} (hf : g ≫ f = fY)
    (hD : (DW.comap g).radical = DY) {𝔟 : MarkedIdeal Y}
    (h𝔟 : (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y) = 𝔟) (hC' : CCl n maxOrder sB DB fY DY 𝔟)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {s : Fin m → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW m X fX DX act s} {l : Fin m → Label}
    {hl : S.IsLabelling l}
    (hv : F sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩) :
    ∃ (mT : ℕ) (ZT : Scheme.{u}) (fZT : ZT ⟶ B) (DZT : ZT.IdealSheafData)
      (actT : ModObj (TorK k mT).X (Over.mk (fZT ≫ sB))) (tT : Fin mT → Γ(ZT, ⊤))
      (T : CobordantSequence sB DB fY DY mT ZT fZT DZT actT tT) (lT : Fin mT → Label)
      (h : ZT ⟶ X),
      CobordantSequence.IsReducedPullback g S l T lT h ∧
      ∃ (m' : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
        (actZ : ModObj (TorK k m').X (Over.mk (fZ ≫ sB))) (t : Fin m' → Γ(Z, ⊤))
        (S' : CobordantSequence sB DB fY DY m' Z fZ DZ actZ t) (l' : Fin m' → Label)
        (hl' : S'.IsLabelling l') (ψ : Z ⟶ ZT),
        F sB DB fY DY 𝔟 = some ⟨m', Z, fZ, DZ, actZ, t, ⟨(S', l'), hl'⟩⟩ ∧
          EqPay T lT S' l' ψ := by
  subst hf hD h𝔟
  exact hF.2.2.1 sB DB f DW 𝔞 hC sB DB (g ≫ f) (DW.comap g).radical g
    (IsTestMorphism.of_smooth g) hC' S l hl hv

end OR2

section Overlap

variable {k : Type u} [Field k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {fX : X ⟶ B} {DX : X.IdealSheafData} {G : Over (Spec (.of k))} [GrpObj G]
  [ModObj G (Over.mk (fX ≫ sB))]

/-- The second projection `(t, x) ↦ (t c(x), g'(x))` of the overlap of two charts. -/
private noncomputable abbrev Q2 {F₁ S' : Over (Spec (.of k))} (c : F₁ ⟶ G) (g' : F₁ ⟶ S') :
    G ⊗ F₁ ⟶ G ⊗ S' :=
  lift (lift (fst G F₁) (snd G F₁ ≫ c) ≫ MonObj.mul) (snd G F₁ ≫ g')

private lemma sec_comp_whisker {S S' : Over (Spec (.of k))} (g : S ⟶ S') :
    lift (toUnit S ≫ MonObj.one) (𝟙 S) ≫ G ◁ g =
      g ≫ (lift (toUnit S' ≫ MonObj.one) (𝟙 S') : S' ⟶ G ⊗ S') := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma sec_comp_Q2 {S' F₁ : Over (Spec (.of k))} (c : F₁ ⟶ G) (g' : F₁ ⟶ S') :
    (lift (toUnit F₁ ≫ MonObj.one) (𝟙 F₁) : F₁ ⟶ G ⊗ F₁) ≫ Q2 c g' = lift c g' := by
  apply CartesianMonoidalCategory.hom_ext
  · have h : (MonObj.one : 𝟙_ _ ⟶ G) ▷ G ≫ MonObj.mul = (λ_ G).hom := MonObj.one_mul G
    have h2 : lift (toUnit F₁ ≫ (MonObj.one : 𝟙_ _ ⟶ G)) c = c ≫ (λ_ G).inv ≫ MonObj.one ▷ G := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h3 : lift (toUnit F₁ ≫ (MonObj.one : 𝟙_ _ ⟶ G)) (𝟙 F₁) ≫ lift (fst G F₁) (snd G F₁ ≫ c) =
        lift (toUnit F₁ ≫ MonObj.one) c := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simp only [Q2, Category.assoc, lift_fst, lift_snd]
    rw [← Category.assoc _ _ (MonObj.mul), h3, h2]
    simp [h]
  · simp [Q2]

private lemma IRho_left (ρ₁ ρF : SliceChart G sB DB fX DX)
    (g : Over.mk (ρF.fS ≫ sB) ⟶ Over.mk (ρ₁.fS ≫ sB))
    (hρF : ρF.ρ = G ◁ g ≫ ρ₁.ρ) (𝔞 : MarkedIdeal X) :
    IRho ρF 𝔞 = ⟨(IRho ρ₁ 𝔞).I.comap g.left, 𝔞.m⟩ := by
  show (⟨cm (cm 𝔞.I ρF.ρ) (sec' ρF), 𝔞.m⟩ : MarkedIdeal _) =
    ⟨cm (cm (cm 𝔞.I ρ₁.ρ) (sec' ρ₁)) g, 𝔞.m⟩
  congr 1
  rw [hρF, cm_comp 𝔞.I (G ◁ g) ρ₁.ρ, ← cm_comp, sec_comp_whisker, cm_comp]

private lemma IRho_right (ρ₂ ρF : SliceChart G sB DB fX DX)
    (g' : Over.mk (ρF.fS ≫ sB) ⟶ Over.mk (ρ₂.fS ≫ sB)) (c : Over.mk (ρF.fS ≫ sB) ⟶ G)
    (hρF : ρF.ρ = Q2 c g' ≫ ρ₂.ρ) (𝔞 : MarkedIdeal X)
    (hJ : 𝔞.I.comap (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left =
      𝔞.I.comap (snd G (Over.mk (fX ≫ sB))).left) :
    IRho ρF 𝔞 = ⟨(IRho ρ₂ 𝔞).I.comap g'.left, 𝔞.m⟩ := by
  show (⟨cm (cm 𝔞.I ρF.ρ) (sec' ρF), 𝔞.m⟩ : MarkedIdeal _) =
    ⟨cm (cm (cm 𝔞.I ρ₂.ρ) (sec' ρ₂)) g', 𝔞.m⟩
  congr 1
  have h1 : lift c g' ≫ snd G (Over.mk (ρ₂.fS ≫ sB)) = g' := by simp
  calc cm (cm 𝔞.I ρF.ρ) (sec' ρF) = cm (cm 𝔞.I ρ₂.ρ) (sec' ρF ≫ Q2 c g') := by
        rw [hρF, cm_comp 𝔞.I (Q2 c g') ρ₂.ρ, ← cm_comp]
    _ = cm (cm 𝔞.I ρ₂.ρ) (lift c g') := by rw [sec_comp_Q2]
    _ = cm (cm (cm (cm 𝔞.I ρ₂.ρ) (sec' ρ₂)) (snd G (Over.mk (ρ₂.fS ≫ sB)))) (lift c g') := by
        rw [← comap_chart_eq ρ₂ hJ]
    _ = cm (cm (cm 𝔞.I ρ₂.ρ) (sec' ρ₂)) g' := by rw [← cm_comp, h1]

/-- **Pullbacks to an overlap of two slice charts.** If `g` and `g'` are smooth maps from the
slice `ρF.S` to the slices `ρ₁.S`, `ρ₂.S` of two charts, compatible as in an overlap of the
charts, and the values `τ₁`, `τ₂` of `F` on the two slices are sequences, then some reduced
pullbacks `T₁` of `τ₁` along `g` and `T₂` of `τ₂` along `g'` are equal: both are equal to the
value of `F` on `ρF.S`. -/
private theorem overlap_value {n : ℤ} {maxOrder : Bool} {F : FT k}
    (hF : IsLogOrderReductionFunctor k n maxOrder F) {𝔞 : MarkedIdeal X}
    (hJ : 𝔞.I.comap (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left =
      𝔞.I.comap (snd G (Over.mk (fX ≫ sB))).left)
    (hρ : ClauseI n maxOrder F sB DB fX DX G 𝔞)
    (ρ₁ ρ₂ ρF : SliceChart G sB DB fX DX)
    (g : Over.mk (ρF.fS ≫ sB) ⟶ Over.mk (ρ₁.fS ≫ sB))
    (g' : Over.mk (ρF.fS ≫ sB) ⟶ Over.mk (ρ₂.fS ≫ sB)) (c : Over.mk (ρF.fS ≫ sB) ⟶ G)
    [Smooth g.left] [Smooth g'.left]
    (hgf : g.left ≫ ρ₁.fS = ρF.fS) (hg'f : g'.left ≫ ρ₂.fS = ρF.fS)
    (hρF1 : ρF.ρ = G ◁ g ≫ ρ₁.ρ) (hρF2 : ρF.ρ = Q2 c g' ≫ ρ₂.ρ)
    (hD1 : ρF.DS = (ρ₁.DS.comap g.left).radical) (hD2 : ρF.DS = (ρ₂.DS.comap g'.left).radical)
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB))} {t₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {τ₁ : CobordantSequence sB DB ρ₁.fS ρ₁.DS m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁} {l₁ : Fin m₁ → Label}
    {hl₁ : τ₁.IsLabelling l₁}
    (h₁ : F sB DB ρ₁.fS ρ₁.DS (IRho ρ₁ 𝔞) = some ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, ⟨(τ₁, l₁), hl₁⟩⟩)
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (TorK k m₂).X (Over.mk (fZ₂ ≫ sB))} {t₂ : Fin m₂ → Γ(Z₂, ⊤)}
    {τ₂ : CobordantSequence sB DB ρ₂.fS ρ₂.DS m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂} {l₂ : Fin m₂ → Label}
    {hl₂ : τ₂.IsLabelling l₂}
    (h₂ : F sB DB ρ₂.fS ρ₂.DS (IRho ρ₂ 𝔞) = some ⟨m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, ⟨(τ₂, l₂), hl₂⟩⟩) :
    ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))) (t : Fin m → Γ(Z, ⊤))
      (T : CobordantSequence sB DB ρF.fS ρF.DS m Z fZ DZ actZ t) (lT : Fin m → Label)
      (h : Z ⟶ Z₁)
      (m' : ℕ) (Z' : Scheme.{u}) (fZ' : Z' ⟶ B) (DZ' : Z'.IdealSheafData)
      (actZ' : ModObj (TorK k m').X (Over.mk (fZ' ≫ sB))) (t' : Fin m' → Γ(Z', ⊤))
      (T' : CobordantSequence sB DB ρF.fS ρF.DS m' Z' fZ' DZ' actZ' t') (lT' : Fin m' → Label)
      (h' : Z' ⟶ Z₂),
      CobordantSequence.IsReducedPullback g.left τ₁ l₁ T lT h ∧
        CobordantSequence.IsReducedPullback g'.left τ₂ l₂ T' lT' h' ∧
        ∃ ψ : Z' ⟶ Z, EqPay T lT T' lT' ψ := by
  obtain ⟨m₃, Z₃, fZ₃, DZ₃, actZ₃, t₃, T₃, lT₃, h₃, hrp₃, mV, ZV, fZV, DZV, actZV, tV, V, lV,
    hlV, ψ₃, hv₃, hE₃⟩ :=
    or2_cast hF (hρ ρ₁).1 g.left hgf hD1.symm (IRho_left ρ₁ ρF g hρF1 𝔞).symm (hρ ρF).1 h₁
  obtain ⟨m₄, Z₄, fZ₄, DZ₄, actZ₄, t₄, T₄, lT₄, h₄, hrp₄, mV', ZV', fZV', DZV', actZV', tV', V',
    lV', hlV', ψ₄, hv₄, hE₄⟩ :=
    or2_cast hF (hρ ρ₂).1 g'.left hg'f hD2.symm (IRho_right ρ₂ ρF g' c hρF2 𝔞 hJ).symm
      (hρ ρF).1 h₂
  have := Option.some.inj (hv₃.symm.trans hv₄)
  cases this
  haveI : IsIso ψ₄ := EqPay.isIso T₄ V hE₄
  exact ⟨_, _, _, _, _, _, T₃, lT₃, h₃, _, _, _, _, _, _, T₄, lT₄, h₄, hrp₃, hrp₄, _,
    EqPay.trans T₃ hE₃ (EqPay_symm T₄ hE₄)⟩

end Overlap

section Routes

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- Reduced pullbacks along equal composites are equal: two routes of pulling back a labelled
sequence along a commutative square give equal results. -/
private theorem two_routes {Y₁ Y₁' Y₂ : Scheme.{u}} {g₂ : Y₁ ⟶ W} {g₁ : Y₂ ⟶ Y₁}
    {h₂ : Y₁' ⟶ W} {h₁ : Y₂ ⟶ Y₁'} (hcomm : g₁ ≫ g₂ = h₁ ≫ h₂)
    {fA : Y₁ ⟶ B} {DA : Y₁.IdealSheafData} {fA' : Y₁' ⟶ B} {DA' : Y₁'.IdealSheafData}
    {fT : Y₂ ⟶ B} {DT : Y₂.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB))} {t₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A : CobordantSequence sB DB fA DA m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁} {lA : Fin m₁ → Label} {a : Z₁ ⟶ X}
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (TorK k m₂).X (Over.mk (fZ₂ ≫ sB))} {t₂ : Fin m₂ → Γ(Z₂, ⊤)}
    {A' : CobordantSequence sB DB fA' DA' m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂} {lA' : Fin m₂ → Label}
    {a' : Z₂ ⟶ X}
    {m₃ : ℕ} {Z₃ : Scheme.{u}} {fZ₃ : Z₃ ⟶ B} {DZ₃ : Z₃.IdealSheafData}
    {actZ₃ : ModObj (TorK k m₃).X (Over.mk (fZ₃ ≫ sB))} {t₃ : Fin m₃ → Γ(Z₃, ⊤)}
    {T : CobordantSequence sB DB fT DT m₃ Z₃ fZ₃ DZ₃ actZ₃ t₃} {lT : Fin m₃ → Label}
    {τ : Z₃ ⟶ Z₁}
    {m₄ : ℕ} {Z₄ : Scheme.{u}} {fZ₄ : Z₄ ⟶ B} {DZ₄ : Z₄.IdealSheafData}
    {actZ₄ : ModObj (TorK k m₄).X (Over.mk (fZ₄ ≫ sB))} {t₄ : Fin m₄ → Γ(Z₄, ⊤)}
    {T' : CobordantSequence sB DB fT DT m₄ Z₄ fZ₄ DZ₄ actZ₄ t₄} {lT' : Fin m₄ → Label}
    {τ' : Z₄ ⟶ Z₂}
    (H₁ : CobordantSequence.IsReducedPullback g₂ S l A lA a)
    (H₁' : CobordantSequence.IsReducedPullback g₁ A lA T lT τ)
    (H₂ : CobordantSequence.IsReducedPullback h₂ S l A' lA' a')
    (H₂' : CobordantSequence.IsReducedPullback h₁ A' lA' T' lT' τ') :
    ∃ ψ : Z₄ ⟶ Z₃, EqPay T lT T' lT' ψ := by
  have c1 := CobordantSequence.IsReducedPullback.comp H₁ H₁'
  have c2 := CobordantSequence.IsReducedPullback.comp H₂ H₂'
  rw [hcomm] at c1
  obtain ⟨ψ, -, hψ, -⟩ := rp_aux _ c1 (EqPay.refl S l) c2
  exact ⟨ψ, hψ⟩

end Routes

section Charts

variable {k : Type u} [Field k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {fX : X ⟶ B} {DX : X.IdealSheafData} {G : Over (Spec (.of k))} [GrpObj G]
  [ModObj G (Over.mk (fX ≫ sB))]

/-- The projection `G × S → S` of the product of a slice chart. -/
private noncomputable abbrev prl (ρ : SliceChart G sB DB fX DX) : (G ⊗ Over.mk (ρ.fS ≫ sB)).left ⟶ ρ.S :=
  (snd G (Over.mk (ρ.fS ≫ sB))).left

private theorem smooth_prl [Smooth G.hom] (ρ : SliceChart G sB DB fX DX) : Smooth (prl ρ) :=
  Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _

/-- The boundary of a slice is reduced, so its extension along a smooth morphism is radical. -/
private theorem rad_comap_chart (ρ : SliceChart G sB DB fX DX) {Y : Scheme.{u}} (h : Y ⟶ ρ.S)
    [Smooth h] : (ρ.DS.comap h).radical = ρ.DS.comap h := by
  haveI := ρ.isLogSmoothOver.isReduced
  exact SliceOverlap.radical_comap_eq_comap_of_smooth_aux ρ.DS h

/-- The boundary of the product of a slice chart `ρF` with a compatible smooth map to the slice of
another chart `ρ'`. -/
private theorem bD_comap_radical [Smooth G.hom] (ρ' ρF : SliceChart G sB DB fX DX)
    (a : (G ⊗ Over.mk (ρF.fS ≫ sB)).left ⟶ (G ⊗ Over.mk (ρ'.fS ≫ sB)).left) (b : ρF.S ⟶ ρ'.S)
    [Smooth b] (ha : a ≫ prl ρ' = prl ρF ≫ b) (hD : ρF.DS = (ρ'.DS.comap b).radical) :
    ((ρ'.DS.comap (prl ρ')).comap a).radical = ρF.DS.comap (prl ρF) := by
  haveI := smooth_prl (G := G) ρF
  have h1 : ρF.DS = ρ'.DS.comap b := by rw [hD, rad_comap_chart ρ' b]
  rw [← Scheme.IdealSheafData.comap_comp, ha, Scheme.IdealSheafData.comap_comp, ← h1,
    rad_comap_chart ρF (prl ρF)]

/-- The data of an overlap of two slice charts. -/
private structure OvData (ρ₁ ρ₂ : SliceChart G sB DB fX DX) where
  ρF : SliceChart G sB DB fX DX
  g : Over.mk (ρF.fS ≫ sB) ⟶ Over.mk (ρ₁.fS ≫ sB)
  g' : Over.mk (ρF.fS ≫ sB) ⟶ Over.mk (ρ₂.fS ≫ sB)
  c : Over.mk (ρF.fS ≫ sB) ⟶ G
  etale_g : Etale g.left
  etale_g' : Etale g'.left
  hgf : g.left ≫ ρ₁.fS = ρF.fS
  hg'f : g'.left ≫ ρ₂.fS = ρF.fS
  hρF1 : ρF.ρ = G ◁ g ≫ ρ₁.ρ
  hpb : IsPullback (G ◁ g) (Q2 c g') ρ₁.ρ ρ₂.ρ
  hD1 : ρF.DS = (ρ₁.DS.comap g.left).radical
  hD2 : ρF.DS = (ρ₂.DS.comap g'.left).radical
  hsurj : Surjective ρ₁.ρ.left → Surjective g'.left

private theorem exists_ovData (ρ₁ ρ₂ : SliceChart G sB DB fX DX) : Nonempty (OvData ρ₁ ρ₂) := by
  obtain ⟨ρF, g, g', c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := SliceChart.exists_overlap ρ₁ ρ₂
  exact ⟨⟨ρF, g, g', c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- The slice condition `ρ^*τ = pr_S^*τ_ρ` at a single slice chart `ρ`. -/
private noncomputable def PPredAt {k : Type u} [Field k] (F : FT k) {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (G : Over (Spec (.of k))) [MonObj G] [ModObj G (Over.mk (f ≫ sB))] (𝔞 : MarkedIdeal W)
    (ρ : SliceChart G sB DB f DW)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {s : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act s) (l : Fin m → Label) : Prop :=
  ∀ {m' : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (TorK k m').X (Over.mk (fXτ ≫ sB))}
    {sτ : Fin m' → Γ(Xτ, ⊤)}
    (τ : CobordantSequence sB DB ρ.fS ρ.DS m' Xτ fXτ DXτ actτ sτ)
    (lτ : Fin m' → Label) (hτ : τ.IsLabelling lτ),
    F sB DB ρ.fS ρ.DS (IRho ρ 𝔞) = some ⟨m', Xτ, fXτ, DXτ, actτ, sτ, ⟨(τ, lτ), hτ⟩⟩ →
      ∃ (m₁ : ℕ) (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B) (DZ₁ : Z₁.IdealSheafData)
        (actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB)))
        (t₁ : Fin m₁ → Γ(Z₁, ⊤))
        (S₁ : CobordantSequence sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
          (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁)
        (l₁ : Fin m₁ → Label) (h₁ : Z₁ ⟶ X)
        (m₂ : ℕ) (Z₂ : Scheme.{u}) (fZ₂ : Z₂ ⟶ B) (DZ₂ : Z₂.IdealSheafData)
        (actZ₂ : ModObj (TorK k m₂).X (Over.mk (fZ₂ ≫ sB)))
        (t₂ : Fin m₂ → Γ(Z₂, ⊤))
        (S₂ : CobordantSequence sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
          (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂)
        (l₂ : Fin m₂ → Label) (h₂ : Z₂ ⟶ Xτ),
        S.IsReducedPullback ρ.ρ.left l S₁ l₁ h₁ ∧
        τ.IsReducedPullback (snd G (Over.mk (ρ.fS ≫ sB))).left lτ S₂ l₂ h₂ ∧
          ∃ φ : Z₂ ⟶ Z₁, EqPay S₁ l₁ S₂ l₂ φ

private theorem PPred_iff {k : Type u} [Field k] (F : FT k) {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (G : Over (Spec (.of k))) [MonObj G] [ModObj G (Over.mk (f ≫ sB))] (𝔞 : MarkedIdeal W)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {s : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act s) (l : Fin m → Label) :
    PPred F sB DB f DW G 𝔞 S l ↔ ∀ ρ : SliceChart G sB DB f DW, PPredAt F sB DB f DW G 𝔞 ρ S l :=
  Iff.rfl

end Charts

section Transfer

variable {k : Type u} [Field k] [CharZero k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {fX : X ⟶ B} {DX : X.IdealSheafData} {G : Over (Spec (.of k))}
  [GrpObj G] [Smooth G.hom] [ModObj G (Over.mk (fX ≫ sB))]

private theorem left_eq_of {S : Scheme.{u}} {A A' A'' C : Over S} {m : A ⟶ A'} {n : A' ⟶ A''}
    {m' : A ⟶ C} {n' : C ⟶ A''} (h : m ≫ n = m' ≫ n') : m.left ≫ n.left = m'.left ≫ n'.left := by
  simpa only [Over.comp_left] using congrArg Over.Hom.left h

private theorem smooth_of_etale' {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] : Smooth f :=
  inferInstance

/-- **Transfer of the slice condition between charts.** If a labelled sequence `(S, l)` on `X`
satisfies the slice condition at a surjective chart, it satisfies it at every chart. -/
private theorem chart_transfer {n : ℤ} {maxOrder : Bool} {F : FT k}
    (hF : IsLogOrderReductionFunctor k n maxOrder F) {𝔞 : MarkedIdeal X}
    (hJ : 𝔞.I.comap (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left =
      𝔞.I.comap (snd G (Over.mk (fX ≫ sB))).left)
    (hρ : ClauseI n maxOrder F sB DB fX DX G 𝔞)
    {ρ₁ : SliceChart G sB DB fX DX} (hs : Surjective ρ₁.ρ.left) (ρ₂ : SliceChart G sB DB fX DX)
    {m : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX' ≫ sB))} {s : Fin m → Γ(X', ⊤)}
    {S : CobordantSequence sB DB fX DX m X' fX' DX' act s} {l : Fin m → Label}
    (hl : S.IsLabelling l) (hP : PPredAt F sB DB fX DX G 𝔞 ρ₁ S l) :
    PPredAt F sB DB fX DX G 𝔞 ρ₂ S l := by
  intro m' Xτ fXτ DXτ actτ sτ τ₂ lτ₂ hτ₂ hv₂
  obtain ⟨x₁, hv₁⟩ := Option.ne_none_iff_exists'.mp (hρ ρ₁).2
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, ⟨⟨τ₁, l₁⟩, hl₁⟩⟩ := x₁
  obtain ⟨ma, Za, fZa, DZa, actZa, ta, Sa, la, ha, mb, Zb, fZb, DZb, actZb, tb,
    Sb, lb, hb, Ha, Hb, φ, hφ⟩ := hP τ₁ l₁ hl₁ hv₁
  obtain ⟨⟨ρF, g, g', c, etg, etg', hgf, hg'f, hρF1, hpb, hD1, hD2, hsurj⟩⟩ :=
    exists_ovData ρ₁ ρ₂
  haveI : Etale g.left := etg
  haveI : Etale g'.left := etg'
  haveI : Smooth g.left := inferInstance
  haveI : Smooth g'.left := inferInstance
  haveI : Smooth (prl ρF) := smooth_prl ρF
  haveI : Smooth (prl ρ₁) := smooth_prl ρ₁
  haveI : Smooth (prl ρ₂) := smooth_prl ρ₂
  have hρF2 : ρF.ρ = Q2 c g' ≫ ρ₂.ρ := hρF1.trans hpb.w
  obtain ⟨mT, ZT, fZT, DZT, actZT, tT, T, lT, hh, mT', ZT', fZT', DZT', actZT', tT', T', lT', hh',
    hrp1, hrp2, ψT, hψT⟩ :=
    overlap_value hF hJ hρ ρ₁ ρ₂ ρF g g' c hgf hg'f hρF1 hρF2 hD1 hD2 hv₁ hv₂
  -- the pullbacks of `T`, `T'` along the projection `G × F₁ → F₁`
  obtain ⟨mF, ZF, fZF, DZF, actZF, tF, SF, lSF, hSFm, hSF⟩ :=
    exists_rp_cast (prl ρF) rfl (rad_comap_chart ρF (prl ρF)) T lT
  obtain ⟨mF', ZF', fZF', DZF', actZF', tF', SF', lSF', hSFm', hSF'⟩ :=
    exists_rp_cast (prl ρF) rfl (rad_comap_chart ρF (prl ρF)) T' lT'
  obtain ⟨ψF, -, hψF, -⟩ := rp_aux _ hSF hψT hSF'
  -- the reduced pullbacks of `S` and of `τ₂` to the slice chart `ρ₂`
  haveI : Smooth ρ₂.ρ.left := inferInstance
  have hDρ₂ : (DX.comap ρ₂.ρ.left).radical = ρ₂.DS.comap (prl ρ₂) := by
    rw [ρ₂.comap_eq]; exact rad_comap_chart ρ₂ (prl ρ₂)
  obtain ⟨mc, Zc, fZc, DZc, actZc, tc, Sc, lc, hcm, hc⟩ :=
    exists_rp_cast ρ₂.ρ.left ρ₂.comp_eq hDρ₂ S l
  obtain ⟨md, Zd, fZd, DZd, actZd, td, Sd, ld, hdm, hd⟩ :=
    exists_rp_cast (prl ρ₂) rfl (rad_comap_chart ρ₂ (prl ρ₂)) τ₂ lτ₂
  -- the covering `Q2 : G × F₁ → G × S₂`
  have hQa : (Q2 c g').left ≫ prl ρ₂ = prl ρF ≫ g'.left :=
    left_eq_of (by simp [Q2])
  have hQf : (Q2 c g').left ≫ (prl ρ₂ ≫ ρ₂.fS) = prl ρF ≫ ρF.fS := by
    rw [← Category.assoc, hQa, Category.assoc, hg'f]
  have hQD := bD_comap_radical ρ₂ ρF (Q2 c g').left g'.left hQa hD2
  haveI : Etale (Q2 c g').left := SliceOverlap.etale_snd hpb ρ₁.etale
  haveI : Smooth (Q2 c g').left := smooth_of_etale' _
  haveI : Etale (G ◁ g).left := SliceOverlap.etale_fst hpb ρ₂.etale
  haveI : Smooth (G ◁ g).left := smooth_of_etale' _
  haveI : Surjective (Q2 c g').left := SliceOverlap.surjective_snd hpb hs
  obtain ⟨me, Ze, fZe, DZe, actZe, te, T₁, lT₁, hem, he⟩ :=
    exists_rp_cast (Q2 c g').left hQf hQD Sc lc
  obtain ⟨mf, Zf, fZf, DZf, actZf, tf, T₂, lT₂, hfm, hf⟩ :=
    exists_rp_cast (Q2 c g').left hQf hQD Sd ld
  -- the pullbacks to `G × F₁` of the reduced pullbacks at the chart `ρ₁`
  have hGa : (G ◁ g).left ≫ prl ρ₁ = prl ρF ≫ g.left :=
    left_eq_of (by simp)
  have hGf : (G ◁ g).left ≫ (prl ρ₁ ≫ ρ₁.fS) = prl ρF ≫ ρF.fS := by
    rw [← Category.assoc, hGa, Category.assoc, hgf]
  have hGD := bD_comap_radical ρ₁ ρF (G ◁ g).left g.left hGa hD1
  obtain ⟨mg, Zg, fZg, DZg, actZg, tg, Ta, lTa, hgm, hg⟩ :=
    exists_rp_cast (G ◁ g).left hGf hGD Sa la
  obtain ⟨mh, Zh, fZh, DZh, actZh, th, Tb, lTb, hhm, hh2⟩ :=
    exists_rp_cast (G ◁ g).left hGf hGD Sb lb
  have hw : (Q2 c g').left ≫ ρ₂.ρ.left = (G ◁ g).left ≫ ρ₁.ρ.left := by
    have := congrArg (fun m => m.left) hpb.w
    simp only [Over.comp_left] at this
    exact this.symm
  obtain ⟨ψ₁, hψ₁⟩ := two_routes hw hc he Ha hg
  obtain ⟨ψ₂, -, hψ₂, -⟩ := rp_aux _ hg hφ hh2
  obtain ⟨ψ₃, hψ₃⟩ := two_routes hGa Hb hh2 hrp1 hSF
  obtain ⟨ψ₄, hψ₄⟩ := two_routes hQa.symm hrp2 hSF' hd hf
  have hEq := EqPay.trans _ (EqPay.trans _ (EqPay.trans _ (EqPay.trans _ hψ₁ hψ₂) hψ₃) hψF) hψ₄
  have hOKS := labelOK_of_isLabelling hl
  have hOKτ := labelOK_of_isLabelling hτ₂
  obtain ⟨φ', hφ', -⟩ := uniq_cover (Q2 c g').left hQf hQD he (rp_labelOK hc hOKS).1 hf
    (rp_labelOK hd hOKτ).1 hEq
  exact ⟨mc, Zc, fZc, DZc, actZc, tc, Sc, lc, hcm, md, Zd, fZd, DZd, actZd, td, Sd, ld, hdm, hc, hd,
    φ', hφ'⟩

/-- **Existence of a labelled sequence satisfying the slice condition at a surjective chart.**
The reduced pullback along `pr_S` of the value on the slice of a surjective chart descends
along the chart. -/
private theorem exists_descended {n : ℤ} {maxOrder : Bool} {F : FT k}
    (hF : IsLogOrderReductionFunctor k n maxOrder F) {𝔞 : MarkedIdeal X}
    (hJ : 𝔞.I.comap (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left =
      𝔞.I.comap (snd G (Over.mk (fX ≫ sB))).left)
    (hρ : ClauseI n maxOrder F sB DB fX DX G 𝔞) (hX : IsLogSmoothOver sB DB fX DX)
    {ρ₀ : SliceChart G sB DB fX DX} (hs : Surjective ρ₀.ρ.left) :
    ∃ (m : ℕ) (V : Scheme.{u}) (fV : V ⟶ B) (DV : V.IdealSheafData)
      (actV : ModObj (TorK k m).X (Over.mk (fV ≫ sB))) (tV : Fin m → Γ(V, ⊤))
      (S₀ : CobordantSequence sB DB fX DX m V fV DV actV tV) (l₀ : Fin m → Label),
      S₀.IsLabelling l₀ ∧ PPredAt F sB DB fX DX G 𝔞 ρ₀ S₀ l₀ := by
  obtain ⟨x₀, hv₀⟩ := Option.ne_none_iff_exists'.mp (hρ ρ₀).2
  obtain ⟨m₀, Z₀, fZ₀, DZ₀, actZ₀, t₀, ⟨⟨τ₀, l₀⟩, hl₀⟩⟩ := x₀
  obtain ⟨⟨ρF, g, g', c, etg, etg', hgf, hg'f, hρF1, hpb, hD1, hD2, hsurj⟩⟩ :=
    exists_ovData ρ₀ ρ₀
  haveI : Etale g.left := etg
  haveI : Etale g'.left := etg'
  haveI : Smooth g.left := smooth_of_etale' _
  haveI : Smooth g'.left := smooth_of_etale' _
  haveI : Smooth (prl ρF) := smooth_prl ρF
  haveI : Smooth (prl ρ₀) := smooth_prl ρ₀
  haveI : Smooth ρ₀.ρ.left := smooth_of_etale' _
  have hρF2 : ρF.ρ = Q2 c g' ≫ ρ₀.ρ := hρF1.trans hpb.w
  obtain ⟨mT, ZT, fZT, DZT, actZT, tT, T, lT, hh, mT', ZT', fZT', DZT', actZT', tT', T', lT', hh',
    hrp1, hrp2, ψT, hψT⟩ :=
    overlap_value hF hJ hρ ρ₀ ρ₀ ρF g g' c hgf hg'f hρF1 hρF2 hD1 hD2 hv₀ hv₀
  obtain ⟨mF, ZF, fZF, DZF, actZF, tF, SF, lSF, hSFm, hSF⟩ :=
    exists_rp_cast (prl ρF) rfl (rad_comap_chart ρF (prl ρF)) T lT
  obtain ⟨mF', ZF', fZF', DZF', actZF', tF', SF', lSF', hSFm', hSF'⟩ :=
    exists_rp_cast (prl ρF) rfl (rad_comap_chart ρF (prl ρF)) T' lT'
  obtain ⟨ψF, -, hψF, -⟩ := rp_aux _ hSF hψT hSF'
  obtain ⟨mt, Zt, fZt, DZt, actZt, tt, St, lSt, hSt_m, hSt⟩ :=
    exists_rp_cast (prl ρ₀) rfl (rad_comap_chart ρ₀ (prl ρ₀)) τ₀ l₀
  have hlSt : St.IsLabelling lSt :=
    isLabelling_of_labelOK St (rp_labelOK hSt (labelOK_of_isLabelling hl₀)).1
  -- the two pullbacks of `St` to `G × F₁`
  have hQa : (Q2 c g').left ≫ prl ρ₀ = prl ρF ≫ g'.left :=
    left_eq_of (by simp [Q2])
  have hQf : (Q2 c g').left ≫ (prl ρ₀ ≫ ρ₀.fS) = prl ρF ≫ ρF.fS := by
    rw [← Category.assoc, hQa, Category.assoc, hg'f]
  have hQD := bD_comap_radical ρ₀ ρF (Q2 c g').left g'.left hQa hD2
  haveI : Etale (Q2 c g').left := SliceOverlap.etale_snd hpb ρ₀.etale
  haveI : Smooth (Q2 c g').left := smooth_of_etale' _
  haveI : Etale (G ◁ g).left := SliceOverlap.etale_fst hpb ρ₀.etale
  haveI : Smooth (G ◁ g).left := smooth_of_etale' _
  have hGa : (G ◁ g).left ≫ prl ρ₀ = prl ρF ≫ g.left :=
    left_eq_of (by simp)
  have hGf : (G ◁ g).left ≫ (prl ρ₀ ≫ ρ₀.fS) = prl ρF ≫ ρF.fS := by
    rw [← Category.assoc, hGa, Category.assoc, hgf]
  have hGD := bD_comap_radical ρ₀ ρF (G ◁ g).left g.left hGa hD1
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, T₁, lT₁, h₁, H₁⟩ :=
    exists_rp_cast (G ◁ g).left hGf hGD St lSt
  obtain ⟨m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, T₂, lT₂, h₂, H₂⟩ :=
    exists_rp_cast (Q2 c g').left hQf hQD St lSt
  obtain ⟨ψ₁, hψ₁⟩ := two_routes hGa hSt H₁ hrp1 hSF
  obtain ⟨ψ₂, hψ₂⟩ := two_routes hQa hSt H₂ hrp2 hSF'
  haveI : IsIso ψ₂ := EqPay.isIso T₂ SF' hψ₂
  have hψ₂' := EqPay_symm T₂ hψ₂
  have hEq := EqPay.trans _ (EqPay.trans _ hψ₁ hψF) hψ₂'
  obtain ⟨m, V, fV, DV, actV, tV, S₀, l₀', hS₀, m', Z, fZ, DZ, actZ, tZ, S', l', h, φ, hRP, hEq'⟩ :=
    CobordantSequence.IsLabelling.exists_isReducedPullback_of_etale hX ρ₀.ρ.left ρ₀.comp_eq
      (by rw [ρ₀.comap_eq]; exact rad_comap_chart ρ₀ (prl ρ₀))
      (SliceOverlap.isPullback_left hpb) hGf hGD hlSt
      ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, T₁, lT₁, h₁, m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, T₂, lT₂, h₂,
        _, H₁, H₂, hEq⟩
  refine ⟨m, V, fV, DV, actV, tV, S₀, l₀', hS₀, ?_⟩
  intro m'' Xτ fXτ DXτ actτ sτ τ lτ hτ hv
  have := Option.some.inj (hv.symm.trans hv₀)
  cases this
  exact ⟨m', Z, fZ, DZ, actZ, tZ, S', l', h, mt, Zt, fZt, DZt, actZt, tt, St, lSt, _, hRP, hSt,
    φ, hEq'⟩

/-- **Uniqueness of the labelled sequence satisfying the slice condition at a surjective
chart.** -/
private theorem uniq_of_slice {n : ℤ} {maxOrder : Bool} {F : FT k} {𝔞 : MarkedIdeal X}
    (hρ : ClauseI n maxOrder F sB DB fX DX G 𝔞)
    {ρ₀ : SliceChart G sB DB fX DX} (hs : Surjective ρ₀.ρ.left)
    {m : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX' ≫ sB))} {s : Fin m → Γ(X', ⊤)}
    {S : CobordantSequence sB DB fX DX m X' fX' DX' act s} {l : Fin m → Label}
    (hl : S.IsLabelling l) (hP : PPredAt F sB DB fX DX G 𝔞 ρ₀ S l)
    {m'' : ℕ} {X'' : Scheme.{u}} {fX'' : X'' ⟶ B} {DX'' : X''.IdealSheafData}
    {act'' : ModObj (TorK k m'').X (Over.mk (fX'' ≫ sB))} {s'' : Fin m'' → Γ(X'', ⊤)}
    {S'' : CobordantSequence sB DB fX DX m'' X'' fX'' DX'' act'' s''} {l'' : Fin m'' → Label}
    (hl'' : S''.IsLabelling l'') (hP'' : PPredAt F sB DB fX DX G 𝔞 ρ₀ S'' l'') :
    ∃ φ : X'' ⟶ X', EqPay S l S'' l'' φ := by
  haveI : Smooth (prl ρ₀) := smooth_prl ρ₀
  haveI : Smooth ρ₀.ρ.left := smooth_of_etale' _
  obtain ⟨x₀, hv₀⟩ := Option.ne_none_iff_exists'.mp (hρ ρ₀).2
  obtain ⟨m₀, Z₀, fZ₀, DZ₀, actZ₀, t₀, ⟨⟨τ₀, l₀⟩, hl₀⟩⟩ := x₀
  obtain ⟨ma, Za, fZa, DZa, actZa, ta, Sa, la, ha, mb, Zb, fZb, DZb, actZb, tb,
    Sb, lb, hb, Ha, Hb, φ, hφ⟩ := hP τ₀ l₀ hl₀ hv₀
  obtain ⟨ma', Za', fZa', DZa', actZa', ta', Sa', la', ha', mb', Zb', fZb', DZb', actZb', tb',
    Sb', lb', hb', Ha', Hb', φ', hφ'⟩ := hP'' τ₀ l₀ hl₀ hv₀
  obtain ⟨ψ, -, hψ, -⟩ := rp_aux _ Hb (EqPay.refl τ₀ l₀) Hb'
  haveI : IsIso φ' := EqPay.isIso Sa' Sb' hφ'
  have hφ'' := EqPay_symm Sa' hφ'
  have hEq := EqPay.trans _ (EqPay.trans _ hφ hψ) hφ''
  obtain ⟨φ₁, hφ₁, -⟩ := uniq_cover ρ₀.ρ.left ρ₀.comp_eq
    (by rw [ρ₀.comap_eq]; exact rad_comap_chart ρ₀ (prl ρ₀)) Ha (labelOK_of_isLabelling hl) Ha'
    (labelOK_of_isLabelling hl'') hEq
  exact ⟨φ₁, hφ₁⟩

end Transfer

end EqvVal

end MMP

end Helpers

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Equivariant values on stages of cobordant sequences are sequences.** Let `F` be an order
reduction functor on `𝒞_n` (`maxOrder = false`) or `𝒞_n^max` (`maxOrder = true`), let `S` be a
cobordant sequence of length `i` on `(W, D_W, f)` ending at `(X, D_X, f_X)` with the action `act`
of `T_i = 𝔾ₘ^i`, and let `𝔞 = (ℐ', b)` be a marked ideal on `X` with `ℐ'` `T_i`-stable. If for
every slice chart `ρ : T_i × S' → X`, with `ι : x ↦ (1, x)`, the triple `(S', ι^* ρ^* ℐ', b)`
lies in `𝒞` and the value of `F` there is a sequence, then the equivariant value
`F^{T_i}(X, ℐ', b)` is a sequence. -/
@[mmp "lem_tzn1_al_equivariant_value"]
public theorem CobordantSequence.equivariantValue_ne_none {k : Type u} [Field k] [CharZero k]
    {n : ℤ} {maxOrder : Bool}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX ≫ sB))}
    {s : Fin i → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW i X fX DX act s)
    (𝔞 : MarkedIdeal X)
    (hJ : 𝔞.I.comap act.smul.left = 𝔞.I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hρ : ∀ ρ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB fX
        act DX,
      (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB ρ.fS ρ.DS ∧
        (∀ (x : ρ.S) (c : ToroidalChartOverBase sB DB ρ.fS ρ.DS x),
          (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ 𝔞.m ∧
        (maxOrder = true → MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
          ⟨(𝔞.I.comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩)) ∧
      F sB DB ρ.fS ρ.DS
        ⟨(𝔞.I.comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ ≠ none) :
    @equivariantValue k _ n maxOrder F B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ act 𝔞 ≠
      none := by
  letI : GrpObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X := torusGrp k i
  haveI : Smooth (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X.hom :=
    smooth_torusMon k i
  letI := act
  obtain ⟨ρ₀, hs⟩ := CobordantSequence.exists_sliceChart_surjective S
  have hX := seq_isLogSmoothOver' S
  have hC : EvIso.ClauseI n maxOrder F sB DB fX DX _ 𝔞 := hρ
  obtain ⟨m, V, fV, DV, actV, tV, S₀, l₀, hS₀, hP⟩ := EqvVal.exists_descended hF hJ hC hX hs
  obtain ⟨Xv, hXv⟩ := EvIso.value_ex (F := F) hC (S := S₀) (l := l₀) (hl := hS₀)
    ((EqvVal.PPred_iff F sB DB fX DX _ 𝔞 S₀ l₀).mpr
      (fun ρ => EqvVal.chart_transfer hF hJ hC hs ρ hS₀ hP))
    (fun S' l' hl' hP' => EqvVal.uniq_of_slice hC hs hS₀ hP hl'
      ((EqvVal.PPred_iff F sB DB fX DX _ 𝔞 S' l').mp hP' ρ₀))
  rw [hXv]
  exact Option.some_ne_none _

end MMP

end
