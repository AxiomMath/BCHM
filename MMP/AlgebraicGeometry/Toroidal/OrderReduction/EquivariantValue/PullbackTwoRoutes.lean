module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.ReducedPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
# Two routes around a pulled-back slice chart

Let `k` be an algebraically closed field of characteristic `0`, let `B` and `B'` be `k`-schemes
with divisors, and let a smooth monoid `k`-scheme `T` act on a log smooth `B`-scheme `(W, D_W, f)`.
For a morphism `h`, write `h^*` for the reduced pullback along `h`
(`CobordantSequence.IsReducedPullback`), and `pr_S : T × S → S`, `pr_{P_1} : T × P_1 → P_1` for the
projections. Let `σ` be a labelled cobordant sequence on `W` (`CobordantSequence`,
`CobordantSequence.IsLabelling`), `ρ : T × S → W` a slice chart (`SliceChart`) with slice
`(S, D_S, f_S)`, and `σ_S` a labelled cobordant sequence on `S` with `ρ^*σ = pr_S^*σ_S`. Let
`g : (Y, D_Y, f_Y) → W` and `g_1 : (P_1, D_{P_1}, f_{P_1}) → S` be test morphisms
(`IsTestMorphism`) from log `B'`-schemes, and `ρ_P : T × P_1 → Y` a smooth morphism with
`g ∘ ρ_P = ρ ∘ (id_T × g_1)`, where `T × P_1` carries the boundary `T × D_{P_1}` and the morphism
`f_{P_1} ∘ pr_{P_1}`, and `id_T × g_1` is a test morphism to `(T × S, T × D_S, f_S ∘ pr_S)`. Then
the reduced pullbacks `g^*σ`, `ρ_P^*(g^*σ)`, `g_1^*σ_S` and `pr_{P_1}^*(g_1^*σ_S)` are defined, and
`ρ_P^*(g^*σ) = pr_{P_1}^*(g_1^*σ_S)`: the two routes from `σ` to `T × P_1`, through `g` and the
pulled-back slice chart `ρ_P`, or through the slice `σ_S`, `g_1` and `pr_{P_1}`, give the same
labelled sequence.

The proof composes reduced pullbacks: `ρ_P^*(g^*σ) = (id_T × g_1)^*(ρ^*σ)` and
`pr_{P_1}^*(g_1^*σ_S) = (id_T × g_1)^*(pr_S^*σ_S)`, and reduced pullbacks of equal labelled
sequences are equal.

## Main results

* `CobordantSequence.IsLabelling.reducedPullback_comm_of_sliceChart`: the reduced pullbacks `g^*σ`
  and `g_1^*σ_S` exist, and for every choice of them the reduced pullbacks `ρ_P^*(g^*σ)` and
  `pr_{P_1}^*(g_1^*σ_S)` exist and are equal labelled sequences on
  `(T × P_1, T × D_{P_1}, f_{P_1} ∘ pr_{P_1})`.

## Implementation notes

* The monoid `T` is an arbitrary monoid object `G` of `Over (Spec k)` with smooth structure
  morphism, acting on `W` as in `SliceChart`; the products `T × S` and `T × P_1` are the tensor
  products `G ⊗ S`, `G ⊗ P_1` in `Over (Spec k)`, with `pr = CartesianMonoidalCategory.snd`, and
  `id_T × g_1` is `G ◁ g_1`, for `g_1` viewed as a morphism of `k`-schemes.
* Equality of labelled sequences is the relation of `equivariantValue`, written out by the recursor
  of `CobordantSequence`: equal labels, and isomorphisms of the corresponding stages compatible
  with the blow-ups and the exceptional coordinates, under which the ideals of sections
  `weightedSectionIdeal` of the centres agree. The hypothesis `ρ^*σ = pr_S^*σ_S` is, as in
  `equivariantValue`, a reduced pullback of `σ` along `ρ` equal to a reduced pullback of `σ_S`
  along `pr_S`, both on `(T × S, T × D_S, f_S ∘ pr_S)`.
* Reduced pullbacks are determined up to this equality, so the conclusion is stated for every
  choice of `g^*σ` and of `g_1^*σ_S`, together with their existence.
* That `ρ_P` is a morphism of log `B'`-schemes, `f_Y ∘ ρ_P = f_{P_1} ∘ pr_{P_1}` and
  `ρ_P^{-1}(D_Y) = T × D_{P_1}`, is a hypothesis: it is what makes `ρ_P^*(g^*σ)` a sequence on
  `(T × P_1, T × D_{P_1}, f_{P_1} ∘ pr_{P_1})`. That `g_1` is a morphism of `k`-schemes is a
  hypothesis needed to form `id_T × g_1`.
* Log smoothness of `Y` and `P_1` is not assumed: it follows from that of `W` and `S` along the
  test morphisms. The hypotheses on `k` are those of the existence of reduced pullbacks along base
  changes (`CobordantSequence.IsLabelling.exists_isReducedPullback_of_isNormalizedBaseChange`).

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section TwoRoutesAux

open EvIso CobordantSequence

variable {k : Type u} [Field k] {B B' W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {f : W ⟶ B} {DW : W.IdealSheafData} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}

/-- Reduced pullbacks respect the equality of labelled sequences, over a changed base. -/
private theorem rpEq (g : Y ⟶ W)
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    {S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁} {l₁ : Fin n₁ → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B'} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB'))} {tZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A₁ : CobordantSequence sB' DB' fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ tZ₁} {lA₁ : Fin m₁ → Label}
    {h₁ : Z₁ ⟶ X₁}
    (H₁ : IsReducedPullback g S₁ l₁ A₁ lA₁ h₁) :
    ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂} {l₂ : Fin n₂ → Label}
    {φ : X₂ ⟶ X₁}
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B'} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (TorK k m₂).X (Over.mk (fZ₂ ≫ sB'))} {tZ₂ : Fin m₂ → Γ(Z₂, ⊤)}
    {A₂ : CobordantSequence sB' DB' fY DY m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂} {lA₂ : Fin m₂ → Label}
    {h₂ : Z₂ ⟶ X₂},
    EqPay S₁ l₁ S₂ l₂ φ → IsReducedPullback g S₂ l₂ A₂ lA₂ h₂ →
    ∃ ψ : Z₂ ⟶ Z₁, IsIso ψ ∧ EqPay A₁ lA₁ A₂ lA₂ ψ ∧ ψ ≫ h₁ = h₂ ≫ φ := by
  induction H₁ with
  | nil hW hY =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil hW' hY' =>
      have e : φ = 𝟙 W := hE
      subst e
      refine ⟨𝟙 _, inferInstance, ?_, by simp⟩
      exact rfl
    | keep => exact hE.elim
    | delete => exact hE.elim
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil => exact hE.elim
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqPay.isIso S₁ S₂ hφ₀
      have hd₁ := hK₁.pos
      have hd₂ := hK₂.pos
      obtain ⟨hJ', -⟩ := sec_aux hd₁ hd₂ φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      obtain ⟨i₂, -, hb₂⟩ := hCB₂
      obtain ⟨j₁, -, hbA₁⟩ := hCB₁'
      obtain ⟨j₂, -, hbA₂⟩ := hCB₂'
      obtain ⟨ψ, hψσ, hψs⟩ := blowup_map_exists hd₁ hbA₁ hbA₂ hJ'
      obtain ⟨ψ', hψ'σ, hψ's⟩ := blowup_map_exists hd₂ hbA₂ hbA₁ (sec_inv hd₁ hd₂ ψ₀ hJ')
      have hψiso : IsIso ψ := blowup_isIso_of_maps hbA₁ hbA₂ ψ₀ ψ ψ' hψσ hψ'σ hψs hψ's
      refine ⟨ψ, hψiso, ⟨?_, ψ₀, ?_, fun e => ?_, hψiso, hψσ, hψs⟩, ?_⟩
      · simp only [Fin.snoc_last] at hl ⊢
        exact hl
      · rw [Fin.init_snoc, Fin.init_snoc]; exact hEψ₀
      · rw [← weightedSectionIdeal_comap_of_smooth ψ₀ _ hd₁ e]
        exact (hJ' e).symm
      · refine blowup_map_unique hb₁ hbA₂ (u := ψ ≫ h₁') (v := h₂' ≫ φ) ?_ ?_ ?_
        · calc (ψ ≫ h₁') ≫ σ₁ = ψ ≫ σ₁' ≫ h₁ := by rw [Category.assoc, comp₁]
            _ = σ₂' ≫ ψ₀ ≫ h₁ := by rw [← Category.assoc, hψσ, Category.assoc]
            _ = σ₂' ≫ h₂ ≫ φ₀ := by rw [hcψ₀]
            _ = (σ₂' ≫ h₂) ≫ φ₀ := (Category.assoc _ _ _).symm
            _ = (h₂' ≫ σ₂) ≫ φ₀ := by rw [comp₂]
            _ = h₂' ≫ φ ≫ σ₁ := by rw [Category.assoc, hσφ]
            _ = (h₂' ≫ φ) ≫ σ₁ := (Category.assoc _ _ _).symm
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, hψs]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsφ, app₂]
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqPay.isIso S₁ S₂ hφ₀
      obtain ⟨-, htop⟩ := sec_aux hK₁.pos hK₂.pos φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      exact absurd (htop.1 htop₂) hne₁
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil => exact hE.elim
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqPay.isIso S₁ S₂ hφ₀
      obtain ⟨-, htop⟩ := sec_aux hK₁.pos hK₂.pos φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      exact absurd (htop.2 htop₁) hne₂
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      refine ⟨ψ₀, hψ₀, hEψ₀, ?_⟩
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      refine blowup_map_unique_one hb₁ (u := ψ₀ ≫ h₁') (v := h₂' ≫ φ) ?_ ?_ ?_
      · calc (ψ₀ ≫ h₁') ≫ σ₁ = ψ₀ ≫ h₁ := by rw [Category.assoc, comp₁]
          _ = h₂ ≫ φ₀ := hcψ₀
          _ = (h₂' ≫ σ₂) ≫ φ₀ := by rw [comp₂]
          _ = h₂' ≫ φ ≫ σ₁ := by rw [Category.assoc, hσφ]
          _ = (h₂' ≫ φ) ≫ σ₁ := (Category.assoc _ _ _).symm
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, map_one]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsφ, app₂]

/-- The reduced pullback of a labelled sequence is labelled, over a changed base. -/
private theorem rpLabelOK {g : Y ⟶ W}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    {S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁} {l₁ : Fin n₁ → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B'} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB'))} {tZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A₁ : CobordantSequence sB' DB' fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ tZ₁} {lA₁ : Fin m₁ → Label}
    {h₁ : Z₁ ⟶ X₁}
    (H₁ : IsReducedPullback g S₁ l₁ A₁ lA₁ h₁) :
    LabelOK S₁ l₁ → LabelOK A₁ lA₁ ∧ ∀ i, ∃ j, lA₁ i = l₁ j := by
  induction H₁ with
  | nil hW hY => intro _; exact ⟨trivial, fun i => i.elim0⟩
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro hOK
    obtain ⟨l₁', μ', he, hok, hne, hlt⟩ := hOK
    obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 he
    obtain ⟨hA, hv⟩ := ih hok
    refine ⟨⟨lA₁, μ₁, rfl, hA, hne₁, fun i => ?_⟩, fun i => ?_⟩
    · obtain ⟨j, hj⟩ := hv i
      rw [hj]; exact hlt j
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · exact ⟨Fin.last _, by simp⟩
      · obtain ⟨j, hj⟩ := hv i
        exact ⟨j.castSucc, by simp [hj]⟩
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro hOK
    obtain ⟨l₁', μ', he, hok, hne, hlt⟩ := hOK
    obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 he
    obtain ⟨hA, hv⟩ := ih hok
    refine ⟨hA, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hv i
    exact ⟨j.castSucc, by simp [hj]⟩

/-- A labelled cobordant sequence has a reduced pullback along every test morphism. -/
private theorem exists_rp_of_test [IsAlgClosed k] [CharZero k] {W' : Scheme.{u}}
    {f' : W' ⟶ B'} {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l) :
    ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
      (actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB'))) (t : Fin m → Γ(Z, ⊤))
      (A : CobordantSequence sB' DB' f' DW' m Z fZ DZ actZ t) (lA : Fin m → Label)
      (h : Z ⟶ X), IsReducedPullback g S l A lA h := by
  cases hg with
  | of_smooth g =>
    exact CobordantSequence.exists_isReducedPullback_of_smooth S l g
  | of_isNormalizedBaseChange hβ h =>
    obtain ⟨X'', gX, fX'', DX'', act'', S'', rp, -, -⟩ :=
      hl.exists_isReducedPullback_of_isNormalizedBaseChange hβ h
    exact ⟨n, X'', fX'', DX'', act'', _, S'', l, gX, rp⟩

end TwoRoutesAux

/-- **Two routes around a pulled-back slice chart.** Let `(S, l)` be a labelled cobordant
sequence on the log smooth `B`-scheme `(W, D_W, f)` with an action of the smooth monoid
`k`-scheme `G`, `ρ : G × S_ρ → W` a slice chart, and `(SS, lS)` a labelled cobordant sequence on
the slice `S_ρ` such that a reduced pullback `(S₁, l₁)` of `(S, l)` along `ρ` equals a reduced
pullback `(S₂, l₂)` of `(SS, lS)` along `pr`. Let `g : Y ⟶ W` and `g₁ : P ⟶ S_ρ` be test
morphisms, and `ρP : G × P ⟶ Y` a smooth morphism of log `B'`-schemes with
`ρP ≫ g = (G ◁ g₁) ≫ ρ`, where `G ◁ g₁ = id × g₁` is a test morphism. Then the reduced pullbacks
of `(S, l)` along `g` and of `(SS, lS)` along `g₁` exist, and for any such reduced pullbacks
`(σY, lY)` and `(σP, lP)` there are reduced pullbacks of `(σY, lY)` along `ρP` and of `(σP, lP)`
along `pr` which are equal labelled sequences on `G × P`: equal labels, and isomorphisms `φ` of
corresponding stages compatible with the blow-ups and exceptional coordinates under which the
ideals of sections of the centres agree. -/
@[mmp "lem_tzn1_al_equivariant_pullback_two_routes"]
public theorem CobordantSequence.IsLabelling.reducedPullback_comm_of_sliceChart
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    {G : Over (Spec (.of k))} [MonObj G] [Smooth G.hom] [ModObj G (Over.mk (f ≫ sB))]
    -- the labelled cobordant sequence `σ = (S, l)` on `W`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    -- the slice chart `ρ : G × S_ρ ⟶ W`
    (ρ : SliceChart G sB DB f DW)
    -- the labelled cobordant sequence `σ_S = (SS, lS)` on the slice
    {nS : ℕ} {XS : Scheme.{u}} {fXS : XS ⟶ B} {DXS : XS.IdealSheafData}
    {actS : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) nS).X
      (Over.mk (fXS ≫ sB))}
    {sS : Fin nS → Γ(XS, ⊤)} {SS : CobordantSequence sB DB ρ.fS ρ.DS nS XS fXS DXS actS sS}
    {lS : Fin nS → Label} (hlS : SS.IsLabelling lS)
    -- `ρ^*σ = pr^*σ_S`: a reduced pullback `(S₁, l₁)` of `σ` along `ρ` ...
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fZ₁ ≫ sB))}
    {t₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {S₁ : CobordantSequence sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
      (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁}
    {l₁ : Fin m₁ → Label} {h₁ : Z₁ ⟶ X} (H₁ : S.IsReducedPullback ρ.ρ.left l S₁ l₁ h₁)
    -- ... a reduced pullback `(S₂, l₂)` of `σ_S` along `pr` ...
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
      (Over.mk (fZ₂ ≫ sB))}
    {t₂ : Fin m₂ → Γ(Z₂, ⊤)}
    {S₂ : CobordantSequence sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
      (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂}
    {l₂ : Fin m₂ → Label} {h₂ : Z₂ ⟶ XS}
    (H₂ : SS.IsReducedPullback (snd G (Over.mk (ρ.fS ≫ sB))).left lS S₂ l₂ h₂)
    -- ... and `(S₁, l₁)`, `(S₂, l₂)` are equal labelled sequences on `G × S_ρ`
    (hS₁₂ : ∃ φ : Z₂ ⟶ Z₁,
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB)))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
                (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) n₂ X₂ fX₂ DX₂ act₂ t₂ →
              (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec
            (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ (G ⊗ Over.mk (ρ.fS ≫ sB)).left) → Prop)
            (fun _ φ ↦ φ = 𝟙 _)
            (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
        (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
          CobordantSequence.rec
            (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
            (fun _ _ _ ↦ False)
            (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
              l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
              ∃ φ₀ : X₂₀ ⟶ X₁₀,
                ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
                (∀ e : ℤ,
                  (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
            S₂ l₂ φ)
        S₁ l₁ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂ S₂ l₂ φ)
    -- the log `B'`-schemes `(Y, D_Y, f_Y)`, `(P, D_P, f_P)` and the test morphisms `g`, `g₁`
    {B' Y P : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {fY : Y ⟶ B'} {DY : Y.IdealSheafData} {fP : P ⟶ B'} {DP : P.IdealSheafData}
    {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    {g₁ : P ⟶ ρ.S} (hg₁ : IsTestMorphism sB DB ρ.fS ρ.DS sB' DB' fP DP g₁)
    (hg₁k : g₁ ≫ ρ.fS ≫ sB = fP ≫ sB')
    -- `id × g₁ : G × P ⟶ G × S_ρ` is a test morphism
    (hq : IsTestMorphism sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
      (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) sB' DB'
      ((snd G (Over.mk (fP ≫ sB'))).left ≫ fP) (DP.comap (snd G (Over.mk (fP ≫ sB'))).left)
      (G ◁ Over.homMk (U := Over.mk (fP ≫ sB')) (V := Over.mk (ρ.fS ≫ sB)) g₁ hg₁k).left)
    -- the smooth morphism `ρP : G × P ⟶ Y` of log `B'`-schemes over `ρ`
    (ρP : (G ⊗ Over.mk (fP ≫ sB')).left ⟶ Y) [Smooth ρP]
    (hρP : ρP ≫ g =
      (G ◁ Over.homMk (U := Over.mk (fP ≫ sB')) (V := Over.mk (ρ.fS ≫ sB)) g₁ hg₁k).left ≫
        ρ.ρ.left)
    (hρPf : ρP ≫ fY = (snd G (Over.mk (fP ≫ sB'))).left ≫ fP)
    (hρPD : DY.comap ρP = DP.comap (snd G (Over.mk (fP ≫ sB'))).left) :
    -- `g^*σ` is defined
    (∃ (mY : ℕ) (VY : Scheme.{u}) (fVY : VY ⟶ B') (DVY : VY.IdealSheafData)
      (actVY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X
        (Over.mk (fVY ≫ sB')))
      (tVY : Fin mY → Γ(VY, ⊤))
      (σY : CobordantSequence sB' DB' fY DY mY VY fVY DVY actVY tVY)
      (lY : Fin mY → Label) (hY : VY ⟶ X), S.IsReducedPullback g l σY lY hY) ∧
    -- `g₁^*σ_S` is defined
    (∃ (mP : ℕ) (VP : Scheme.{u}) (fVP : VP ⟶ B') (DVP : VP.IdealSheafData)
      (actVP : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mP).X
        (Over.mk (fVP ≫ sB')))
      (tVP : Fin mP → Γ(VP, ⊤))
      (σP : CobordantSequence sB' DB' fP DP mP VP fVP DVP actVP tVP)
      (lP : Fin mP → Label) (hP : VP ⟶ XS), SS.IsReducedPullback g₁ lS σP lP hP) ∧
    -- for all `g^*σ = (σY, lY)` and `g₁^*σ_S = (σP, lP)`: `ρP^*(g^*σ) = pr^*(g₁^*σ_S)`
    ∀ {mY : ℕ} {VY : Scheme.{u}} {fVY : VY ⟶ B'} {DVY : VY.IdealSheafData}
      {actVY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X
        (Over.mk (fVY ≫ sB'))}
      {tVY : Fin mY → Γ(VY, ⊤)}
      {σY : CobordantSequence sB' DB' fY DY mY VY fVY DVY actVY tVY}
      {lY : Fin mY → Label} {hY : VY ⟶ X}, S.IsReducedPullback g l σY lY hY →
    ∀ {mP : ℕ} {VP : Scheme.{u}} {fVP : VP ⟶ B'} {DVP : VP.IdealSheafData}
      {actVP : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mP).X
        (Over.mk (fVP ≫ sB'))}
      {tVP : Fin mP → Γ(VP, ⊤)}
      {σP : CobordantSequence sB' DB' fP DP mP VP fVP DVP actVP tVP}
      {lP : Fin mP → Label} {hP : VP ⟶ XS}, SS.IsReducedPullback g₁ lS σP lP hP →
    ∃ (m₁' : ℕ) (Z₁' : Scheme.{u}) (fZ₁' : Z₁' ⟶ B') (DZ₁' : Z₁'.IdealSheafData)
      (actZ₁' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁').X
        (Over.mk (fZ₁' ≫ sB')))
      (t₁' : Fin m₁' → Γ(Z₁', ⊤))
      (S₁' : CobordantSequence sB' DB' ((snd G (Over.mk (fP ≫ sB'))).left ≫ fP)
        (DP.comap (snd G (Over.mk (fP ≫ sB'))).left) m₁' Z₁' fZ₁' DZ₁' actZ₁' t₁')
      (l₁' : Fin m₁' → Label) (h₁' : Z₁' ⟶ VY)
      (m₂' : ℕ) (Z₂' : Scheme.{u}) (fZ₂' : Z₂' ⟶ B') (DZ₂' : Z₂'.IdealSheafData)
      (actZ₂' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂').X
        (Over.mk (fZ₂' ≫ sB')))
      (t₂' : Fin m₂' → Γ(Z₂', ⊤))
      (S₂' : CobordantSequence sB' DB' ((snd G (Over.mk (fP ≫ sB'))).left ≫ fP)
        (DP.comap (snd G (Over.mk (fP ≫ sB'))).left) m₂' Z₂' fZ₂' DZ₂' actZ₂' t₂')
      (l₂' : Fin m₂' → Label) (h₂' : Z₂' ⟶ VP),
      σY.IsReducedPullback ρP lY S₁' l₁' h₁' ∧
      σP.IsReducedPullback (snd G (Over.mk (fP ≫ sB'))).left lP S₂' l₂' h₂' ∧
      ∃ φ : Z₂' ⟶ Z₁',
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B') (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB')))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB' DB' ((snd G (Over.mk (fP ≫ sB'))).left ≫ fP)
                  (DP.comap (snd G (Over.mk (fP ≫ sB'))).left) n₂ X₂ fX₂ DX₂ act₂ t₂ →
                (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec
              (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ (G ⊗ Over.mk (fP ≫ sB')).left) → Prop)
              (fun _ φ ↦ φ = 𝟙 _)
              (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
          (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
            CobordantSequence.rec
              (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
              (fun _ _ _ ↦ False)
              (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
                l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
                ∃ φ₀ : X₂₀ ⟶ X₁₀,
                  ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
                  (∀ e : ℤ,
                    (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                  IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
              S₂ l₂ φ)
          S₁' l₁' m₂' Z₂' fZ₂' DZ₂' actZ₂' t₂' S₂' l₂' φ := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, Z, fZ, DZ, actZ, t, A, lA, h, H⟩ := exists_rp_of_test hg hl
    exact ⟨m, Z, fZ, DZ, actZ, t, A, lA, h, H⟩
  · obtain ⟨m, Z, fZ, DZ, actZ, t, A, lA, h, H⟩ := exists_rp_of_test hg₁ hlS
    exact ⟨m, Z, fZ, DZ, actZ, t, A, lA, h, H⟩
  intro mY VY fVY DVY actVY tVY σY lY hY hA mP VP fVP DVP actVP tVP σP lP hP hB
  have hl₁ : S₁.IsLabelling l₁ :=
    EvIso.isLabelling_of_labelOK S₁ (rpLabelOK H₁ (EvIso.labelOK_of_isLabelling hl)).1
  have hl₂ : S₂.IsLabelling l₂ :=
    EvIso.isLabelling_of_labelOK S₂ (rpLabelOK H₂ (EvIso.labelOK_of_isLabelling hlS)).1
  have hDY : IsReduced DY.subscheme := (EvIso.seq_base_isLogSmoothOver σY).isReduced
  have hDP : IsReduced DP.subscheme := (EvIso.seq_base_isLogSmoothOver σP).isReduced
  haveI : Smooth (snd G (Over.mk (fP ≫ sB'))).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
  obtain ⟨m₁', Z₁', fZ₁', DZ₁', actZ₁', t₁', S₁', l₁', h₁', rB1⟩ :=
    EvIso.exists_rp_cast ρP hρPf
      (by rw [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
        hDY ρP, hρPD]) σY lY
  obtain ⟨m₂', Z₂', fZ₂', DZ₂', actZ₂', t₂', S₂', l₂', h₂', rB2⟩ :=
    EvIso.exists_rp_cast (snd G (Over.mk (fP ≫ sB'))).left rfl
      (Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
        hDP _) σP lP
  obtain ⟨m₃, Z₃, fZ₃, DZ₃, act₃, t₃, S₃, l₃, h₃, Hq1⟩ := exists_rp_of_test hq hl₁
  obtain ⟨m₄, Z₄, fZ₄, DZ₄, act₄, t₄, S₄, l₄, h₄, Hq2⟩ := exists_rp_of_test hq hl₂
  have c1 := CobordantSequence.IsReducedPullback.comp hA rB1
  rw [hρP] at c1
  have c2 := CobordantSequence.IsReducedPullback.comp H₁ Hq1
  obtain ⟨ψ₁, -, hψ₁, -⟩ := rpEq _ c1 (EvIso.EqPay.refl S l) c2
  have d1 := CobordantSequence.IsReducedPullback.comp hB rB2
  have d2 := CobordantSequence.IsReducedPullback.comp H₂ Hq2
  have e : (G ◁ Over.homMk (U := Over.mk (fP ≫ sB')) (V := Over.mk (ρ.fS ≫ sB)) g₁ hg₁k).left ≫
      (snd G (Over.mk (ρ.fS ≫ sB))).left = (snd G (Over.mk (fP ≫ sB'))).left ≫ g₁ := by
    have := congrArg Over.Hom.left (whiskerLeft_snd G
      (Over.homMk (U := Over.mk (fP ≫ sB')) (V := Over.mk (ρ.fS ≫ sB)) g₁ hg₁k))
    rw [Over.comp_left, Over.comp_left] at this
    exact this
  rw [e] at d2
  obtain ⟨ψ₂, -, hψ₂, -⟩ := rpEq _ d2 (EvIso.EqPay.refl SS lS) d1
  obtain ⟨ψ₃, -, hψ₃, -⟩ := rpEq _ Hq1 (show EvIso.EqPay S₁ l₁ S₂ l₂ _ from hS₁₂.choose_spec) Hq2
  exact ⟨m₁', Z₁', fZ₁', DZ₁', actZ₁', t₁', S₁', l₁', h₁', m₂', Z₂', fZ₂', DZ₂', actZ₂', t₂',
    S₂', l₂', h₂', rB1, rB2, _,
    EvIso.EqPay.trans S₁' (EvIso.EqPay.trans S₁' hψ₁ hψ₃) hψ₂⟩

end MMP

end
