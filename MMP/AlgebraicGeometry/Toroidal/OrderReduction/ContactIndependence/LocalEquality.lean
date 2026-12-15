module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.StageIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.LocalLabels
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.LocalNextStage
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.LocalSections
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.StageSections
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.LocalEquality
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.LocalEquality
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.LocalLabels

/-!
# Equality of labelled sequences up to sections is smooth local

Let `(S, l)` and `(S', l')` be labelled cobordant sequences (`CobordantSequence.IsLabelling`) on a
log smooth `B`-scheme `(W, D_W, f)`, and let `g j : Y j ⟶ W` be a jointly surjective family of
smooth morphisms, each `Y j` with the boundary `(g j)⁻¹(D_W)_red` and the morphism `g j ≫ f`.
Suppose that for every `j` there are reduced pullbacks `(τ, lτ)` of `(S, l)` and `(τ', lτ')` of
`(S', l')` along `g j` (`CobordantSequence.IsReducedPullback`) such that `(τ', lτ')` is equal to
`(τ, lτ)` through some morphism: the lengths and labels agree, and there are isomorphisms of the
stages, starting with the identity, compatible with the blow-down maps and the exceptional
coordinates and identifying the ideals of sections `weightedSectionIdeal` of the centres. Then
`(S', l')` is equal to `(S, l)` through some morphism.

## Main results

* `CobordantSequence.IsLabelling.exists_equalThrough_of_cover`: if two labelled sequences on `W`
  have, along every member of a jointly surjective family of smooth morphisms, reduced pullbacks
  which are equal through some morphism, then they are equal through some morphism.

## Implementation notes

* The relation "`(S', l')` is equal to `(S, l)` through `φ`" is defined by recursion on
  `CobordantSequence`: two empty sequences are equal through `φ = 𝟙`, a sequence of length `0` is
  not equal to one of positive length, and two extended sequences are equal through `φ` if their
  last labels agree, their truncations are equal through some `φ₀` pulling
  `weightedSectionIdeal K d e` back to `weightedSectionIdeal K' d' e` for all `e`, `φ` is an
  isomorphism, `φ ≫ σ = σ' ≫ φ₀` and `φ^* s = s'`.
* Each `Y j` is a `B`-scheme by `g j ≫ f` with boundary `(g j)⁻¹(D_W)_red`, written
  `(DW.comap (g j)).radical`.
* The family is indexed by an arbitrary type.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace LocalEqualityAux

/-- The ideals of sections of the unit ideal are the unit ideal. -/
private theorem weightedSectionIdeal_top {X : Scheme.{u}} (d : ℕ) (e : ℤ) :
    weightedSectionIdeal (⊤ : X.IdealSheafData) d e = ⊤ := by
  refine top_unique ?_
  unfold weightedSectionIdeal
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U g _
  refine Ideal.subset_span ⟨Polynomial.X - Polynomial.C (g ^ d), Polynomial.monic_X_sub_C _,
    by simp, fun i => ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  simp [Ideal.top_pow]

/-- Equal labelled sequences have the same length. -/
private theorem length_eq_of_eqRel {k : Type u} [Field k] {B W₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (LocalEqAux.Tor k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ (l₁ : Fin n₁ → Label) {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B}
      {DX₂ : X₂.IdealSheafData} {act₂ : ModObj (LocalEqAux.Tor k n₂).X (Over.mk (fX₂ ≫ sB))}
      {t₂ : Fin n₂ → Γ(X₂, ⊤)}
      (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
      (φ : X₂ ⟶ X₁), LocalLabelsAux.EqRel S₁ l₁ S₂ l₂ φ → n₁ = n₂ := by
  induction S₁ with
  | nil hW =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ hE
    cases S₂ with
    | nil hW' => rfl
    | snoc => exact hE.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX hact ih =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ hE
    cases S₂ with
    | nil hW' => exact hE.elim
    | snoc S₂₀ =>
      obtain ⟨-, φ₀, h₀, -⟩ := hE
      rw [ih (Fin.init l₁) S₂₀ (Fin.init l₂) φ₀ h₀]

/-- A reduced pullback of the empty sequence is the empty sequence. -/
private theorem pre_m_eq_zero_of_nil {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} {fY : Y ⟶ B} {DY : Y.IdealSheafData} {hW : IsLogSmoothOver sB DB f DW}
    (q : LocalEqAux.Pre g fY DY (CobordantSequence.nil hW) Fin.elim0) : q.m = 0 := by
  obtain ⟨m, Z, fZ, DZ, actZ, t, τ, lτ, h, H⟩ := q
  cases H
  rfl

open CategoryTheory.Limits in
/-- **Kept indices do not depend on the reduced pullback.** For a reduced pullback of `S` along a
smooth `g` with last morphism `h`, a stable ideal `K` on the last stage of `S` extends to the unit
ideal along `h` if and only if it does so along the projection `Y ×_W X ⟶ X`. -/
private theorem comap_eq_top_iff {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} [Smooth g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (LocalEqAux.Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (LocalEqAux.Tor k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {τ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {lτ : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l τ lτ h) (K : X.IdealSheafData)
    (hK : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    K.comap h = ⊤ ↔ K.comap (pullback.fst (LocalEqAux.cS S) g) = ⊤ := by
  obtain ⟨-, e, -, -, -, α, -, -, -, -, -, -, hsec, -, hst⟩ :=
    H.exists_iso_pullback_of_smooth (pullback.fst (LocalEqAux.cS S) g)
      (pullback.snd (LocalEqAux.cS S) g) (IsPullback.of_hasPullback (LocalEqAux.cS S) g)
  have h1 := hst K hK
  constructor
  · intro htop
    rw [htop, Scheme.IdealSheafData.comap_top] at h1
    calc K.comap (pullback.fst (LocalEqAux.cS S) g)
        = ((K.comap (pullback.fst (LocalEqAux.cS S) g)).comap α.hom).comap α.inv := by
          rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
            Scheme.IdealSheafData.comap_id]
      _ = ⊤ := by rw [h1, Scheme.IdealSheafData.comap_top]
  · intro htop
    rw [← hsec, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, htop,
      Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]

/-- **Inversion of a pair of equal reduced pullbacks of the last steps.** Let `τ`, `τ'` be reduced
pullbacks along `g` of the extensions `S ⋆ (K, d)` and `S' ⋆ (K', d')` of sequences with strictly
decreasing labels, the new labels being `μ` and `μ'`, and let `τ'` be equal to `τ` through `ψ`.
They come from reduced pullbacks of `S` and `S'`; if the index is kept for the first, then
`μ' ≤ μ`, and if it is kept for the second, then `μ ≤ μ'`. If `μ = μ'`, these reduced pullbacks of
`S` and `S'` are equal through some `ψ₀`, the index is kept for both or for neither, and `ψ₀` pulls
the ideals of sections of the extension of `K` back to those of the extension of `K'`. -/
private theorem pairInv {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (LocalEqAux.Tor k n).X (Over.mk (fX ≫ sB))} {s₀ : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s₀} {l₀ : Fin n → Label}
    {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
    {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
    {cws : ∀ e : ℤ, (weightedSectionIdeal K d e).comap act.smul.left =
      (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
    {X₁ : Scheme.{u}} {σ : X₁ ⟶ X} {s : Γ(X₁, ⊤)}
    {act₁ : ModObj (LocalEqAux.Tor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))}
    {hCB : ∃ _ : ModObj (LocalEqAux.Gm k) (Over.mk (σ ≫ fX ≫ sB)),
      ModObj.smul (M := LocalEqAux.Gm k) (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act₁.smul ∧
      IsCobordantBlowup (fX ≫ sB) K d σ s}
    {smul_σ : act₁.smul.left ≫ σ =
      ((fst _ (LocalEqAux.Gm k) ⊗ₘ Over.homMk σ) ≫ act.smul).left}
    {smul_s : act₁.smul.left.appTop s =
      (fst _ _ ≫ snd _ (LocalEqAux.Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
    {hX : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {hact : IsLogAction (LocalEqAux.Tor k (n + 1)).X sB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {μ : Label} (hμ : ∀ i, μ < l₀ i)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (LocalEqAux.Tor k n').X (Over.mk (fX' ≫ sB))} {s₀' : Fin n' → Γ(X', ⊤)}
    {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s₀'} {l₀' : Fin n' → Label}
    {K' : X'.IdealSheafData} {d' : ℕ} {hK' : IsToroidalCentre sB DB fX' DX' K' d'}
    {comap_K' : K'.comap act'.smul.left = K'.comap (snd _ (Over.mk (fX' ≫ sB))).left}
    {cws' : ∀ e : ℤ, (weightedSectionIdeal K' d' e).comap act'.smul.left =
      (weightedSectionIdeal K' d' e).comap (snd _ (Over.mk (fX' ≫ sB))).left}
    {X₁' : Scheme.{u}} {σ' : X₁' ⟶ X'} {s' : Γ(X₁', ⊤)}
    {act₁' : ModObj (LocalEqAux.Tor k (n' + 1)).X (Over.mk ((σ' ≫ fX') ≫ sB))}
    {hCB' : ∃ _ : ModObj (LocalEqAux.Gm k) (Over.mk (σ' ≫ fX' ≫ sB)),
      ModObj.smul (M := LocalEqAux.Gm k) (X := Over.mk (σ' ≫ fX' ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act₁'.smul ∧
      IsCobordantBlowup (fX' ≫ sB) K' d' σ' s'}
    {smul_σ' : act₁'.smul.left ≫ σ' =
      ((fst _ (LocalEqAux.Gm k) ⊗ₘ Over.homMk σ') ≫ act'.smul).left}
    {smul_s' : act₁'.smul.left.appTop s' =
      (fst _ _ ≫ snd _ (LocalEqAux.Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ' ≫ fX') ≫ sB))).left.appTop s'}
    {hX' : IsLogSmoothOver sB DB (σ' ≫ fX')
      (DX'.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    {hact' : IsLogAction (LocalEqAux.Tor k (n' + 1)).X sB (σ' ≫ fX')
      (DX'.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    {μ' : Label} (hμ' : ∀ i, μ' < l₀' i)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (LocalEqAux.Tor k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {τ : CobordantSequence sB DB fY DY m Z fZ DZ actZ t} {lτ : Fin m → Label} {h : Z ⟶ X₁}
    {m' : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B} {DZ' : Z'.IdealSheafData}
    {actZ' : ModObj (LocalEqAux.Tor k m').X (Over.mk (fZ' ≫ sB))} {t' : Fin m' → Γ(Z', ⊤)}
    {τ' : CobordantSequence sB DB fY DY m' Z' fZ' DZ' actZ' t'} {lτ' : Fin m' → Label}
    {h' : Z' ⟶ X₁'} {ψ : Z' ⟶ Z}
    (H₁ : CobordantSequence.IsReducedPullback g
      (CobordantSequence.snoc S K d hK comap_K cws σ s act₁ hCB smul_σ smul_s hX hact)
      (Fin.snoc (α := fun _ ↦ Label) l₀ μ) τ lτ h)
    (H₂ : CobordantSequence.IsReducedPullback g
      (CobordantSequence.snoc S' K' d' hK' comap_K' cws' σ' s' act₁' hCB' smul_σ' smul_s' hX'
        hact')
      (Fin.snoc (α := fun _ ↦ Label) l₀' μ') τ' lτ' h')
    (hψ : LocalLabelsAux.EqRel τ lτ τ' lτ' ψ) :
    ∃ (P₁ : LocalEqAux.Pre g fY DY S l₀) (P₂ : LocalEqAux.Pre g fY DY S' l₀'),
      (K.comap P₁.h ≠ ⊤ → μ' ≤ μ) ∧ (K'.comap P₂.h ≠ ⊤ → μ ≤ μ') ∧
      (μ = μ' → ∃ ψ₀ : P₂.Z ⟶ P₁.Z, LocalLabelsAux.EqRel P₁.τ P₁.lτ P₂.τ P₂.lτ ψ₀ ∧
        (K.comap P₁.h = ⊤ ↔ K'.comap P₂.h = ⊤) ∧
        ∀ e : ℤ, (weightedSectionIdeal (K.comap P₁.h) d e).comap ψ₀ =
          weightedSectionIdeal (K'.comap P₂.h) d' e) := by
  have L1 := LocalEqAux.lastStep_of_isReducedPullback H₁
  have L2 := LocalEqAux.lastStep_of_isReducedPullback H₂
  clear H₁ H₂
  rcases L1 with ⟨h₁, H₁', hK1, -, -⟩ | K1 <;> rcases L2 with ⟨h₂, H₂', hK2, -, -⟩ | K2
  · -- both indices are deleted
    simp only [Fin.init_snoc] at H₁' H₂'
    refine ⟨⟨_, _, _, _, _, _, τ, lτ, h₁, H₁'⟩, ⟨_, _, _, _, _, _, τ', lτ', h₂, H₂'⟩,
      fun hne => absurd hK1 hne, fun hne => absurd hK2 hne, fun _ => ⟨ψ, hψ, ?_, ?_⟩⟩
    · exact ⟨fun _ => hK2, fun _ => hK1⟩
    · intro e
      show (weightedSectionIdeal (K.comap h₁) d e).comap ψ =
        weightedSectionIdeal (K'.comap h₂) d' e
      rw [hK1, hK2, weightedSectionIdeal_top, weightedSectionIdeal_top,
        Scheme.IdealSheafData.comap_top]
  · -- the index is deleted for `S` and kept for `S'`
    cases τ' with
    | nil hZ => exact K2.elim
    | snoc τ₀' =>
      obtain ⟨h₂, H₂', -, -, -, hll2, -, -⟩ := K2
      simp only [Fin.init_snoc] at H₁' H₂'
      cases τ with
      | nil hZ => exact hψ.elim
      | snoc τ₀ =>
        obtain ⟨hlast, -⟩ := hψ
        obtain ⟨i, hi⟩ := LocalEqAux.exists_label_of_isReducedPullback H₁' (Fin.last _)
        have e2 : lτ' (Fin.last _) = μ' := by simpa using hll2
        have hlt : μ < μ' := by rw [← e2, ← hlast, hi]; exact hμ i
        exact ⟨⟨_, _, _, _, _, _, _, lτ, h₁, H₁'⟩,
          ⟨_, _, _, _, _, _, τ₀', Fin.init lτ', h₂, H₂'⟩,
          fun hne => absurd hK1 hne, fun _ => hlt.le, fun hμμ => absurd hμμ hlt.ne⟩
  · -- the index is kept for `S` and deleted for `S'`
    cases τ with
    | nil hZ => exact K1.elim
    | snoc τ₀ =>
      obtain ⟨h₁, H₁', -, -, -, hll1, -, -⟩ := K1
      simp only [Fin.init_snoc] at H₁' H₂'
      cases τ' with
      | nil hZ => exact hψ.elim
      | snoc τ₀' =>
        obtain ⟨hlast, -⟩ := hψ
        obtain ⟨i, hi⟩ := LocalEqAux.exists_label_of_isReducedPullback H₂' (Fin.last _)
        have e1 : lτ (Fin.last _) = μ := by simpa using hll1
        have hlt : μ' < μ := by rw [← e1, hlast, hi]; exact hμ' i
        exact ⟨⟨_, _, _, _, _, _, τ₀, Fin.init lτ, h₁, H₁'⟩,
          ⟨_, _, _, _, _, _, _, lτ', h₂, H₂'⟩,
          fun _ => hlt.le, fun hne => absurd hK2 hne, fun hμμ => absurd hμμ.symm hlt.ne⟩
  · -- both indices are kept
    cases τ with
    | nil hZ => exact K1.elim
    | snoc τ₀ =>
      cases τ' with
      | nil hZ => exact K2.elim
      | snoc τ₀' =>
        obtain ⟨h₁, H₁', hne1, hKK1, hdd1, hll1, -, -⟩ := K1
        obtain ⟨h₂, H₂', hne2, hKK2, hdd2, hll2, -, -⟩ := K2
        simp only [Fin.init_snoc] at H₁' H₂'
        obtain ⟨hlast, ψ₀, hψ₀, hJ, -, -, -⟩ := hψ
        have e1 : lτ (Fin.last _) = μ := by simpa using hll1
        have e2 : lτ' (Fin.last _) = μ' := by simpa using hll2
        have hμμ : μ = μ' := by rw [← e1, ← e2, hlast]
        refine ⟨⟨_, _, _, _, _, _, τ₀, Fin.init lτ, h₁, H₁'⟩,
          ⟨_, _, _, _, _, _, τ₀', Fin.init lτ', h₂, H₂'⟩,
          fun _ => hμμ.ge, fun _ => hμμ.le,
          fun _ => ⟨ψ₀, hψ₀, ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩, fun e => ?_⟩⟩
        have := hJ e
        rw [hKK1, hdd1, hKK2, hdd2] at this
        exact this

/-- **Main induction.** If `(S, l)` and `(S', l')` are labelled sequences with reduced pullbacks
along every `g j` which are equal through some morphism, then `(S', l')` is equal to `(S, l)`
through some `φ`, and `φ` is compatible with the last morphisms of all reduced pullbacks along the
`g j` and all identifications of them. -/
private theorem main {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (LocalEqAux.Tor k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l) :
    ∀ {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
      {act' : ModObj (LocalEqAux.Tor k n').X (Over.mk (fX' ≫ sB))} {s' : Fin n' → Γ(X', ⊤)}
      {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'} {l' : Fin n' → Label},
      S'.IsLabelling l' →
      (∀ j, ∃ (P : LocalEqAux.Pre (g j) (g j ≫ f) (DW.comap (g j)).radical S l)
        (P' : LocalEqAux.Pre (g j) (g j ≫ f) (DW.comap (g j)).radical S' l')
        (ψ : P'.Z ⟶ P.Z), LocalLabelsAux.EqRel P.τ P.lτ P'.τ P'.lτ ψ) →
      ∃ φ : X' ⟶ X, LocalLabelsAux.EqRel S l S' l' φ ∧
        ∀ j {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
          {actZ : ModObj (LocalEqAux.Tor k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
          (τ : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m Z fZ DZ actZ t)
          (lτ : Fin m → Label) (h : Z ⟶ X)
          {m' : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B} {DZ' : Z'.IdealSheafData}
          {actZ' : ModObj (LocalEqAux.Tor k m').X (Over.mk (fZ' ≫ sB))}
          {t' : Fin m' → Γ(Z', ⊤)}
          (τ' : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m' Z' fZ' DZ'
            actZ' t')
          (lτ' : Fin m' → Label) (h' : Z' ⟶ X') (ψ : Z' ⟶ Z),
          S.IsReducedPullback (g j) l τ lτ h → S'.IsReducedPullback (g j) l' τ' lτ' h' →
          LocalLabelsAux.EqRel τ lτ τ' lτ' ψ → ψ ≫ h = h' ≫ φ := by
  induction hl with
  | nil hW =>
    intro n' X' fX' DX' act' s' S' l' hl' hP
    choose P P' ψ hψ using hP
    cases hl' with
    | nil hW' =>
      refine ⟨𝟙 W, rfl, fun j m Z fZ DZ actZ t τ lτ h m' Z' fZ' DZ' actZ' t' τ' lτ' h' ψ H H'
        hψ => ?_⟩
      cases H
      cases H'
      have e : ψ = 𝟙 _ := hψ
      subst e
      simp
    | @snoc n₁ X₁ fX₁ DX₁ act₁ s₁ S₁ K d hK comap_K cws X₂ σ s₂ act₂ hCB smul_σ smul_s hX hact
        l₀ hS₀ hKne μ hμ =>
      exfalso
      obtain ⟨j, hj⟩ := LocalEqAux.exists_m_ne_zero_of_snoc g hg hKne P'
      exact hj ((length_eq_of_eqRel _ _ _ _ _ (hψ j)).symm.trans (pre_m_eq_zero_of_nil (P j)))
  | @snoc n X fX DX act s₀ S K d hK comap_K cws X₁ σ s act₁ hCB smul_σ smul_s hX hact l₀ hS₀ hKne
      μ hμ ih =>
    intro n' X' fX' DX' act' s₀' S' l' hl' hP
    choose P P' ψ hψ using hP
    cases hl' with
    | nil hW' =>
      exfalso
      obtain ⟨j, hj⟩ := LocalEqAux.exists_m_ne_zero_of_snoc g hg hKne P
      exact hj ((length_eq_of_eqRel _ _ _ _ _ (hψ j)).trans (pre_m_eq_zero_of_nil (P' j)))
    | @snoc n₁ X₂ fX₂ DX₂ act₂ s₁ S₁ K' d' hK' comap_K' cws' X₃ σ' s' act₃ hCB' smul_σ' smul_s'
        hX' hact' l₀' hS₀' hKne' μ' hμ' =>
      choose Q₁ Q₂ F1 F2 F3 using fun j => pairInv hμ hμ' (P j).H (P' j).H (hψ j)
      obtain ⟨j₁, hj₁⟩ := LocalEqAux.exists_comap_ne_top_pre hKne comap_K g hg Q₁
      obtain ⟨j₂, hj₂⟩ := LocalEqAux.exists_comap_ne_top_pre hKne' comap_K' g hg Q₂
      have hμμ : μ = μ' := le_antisymm (F2 j₂ hj₂) (F1 j₁ hj₁)
      subst hμμ
      choose ψ₀ hψ₀ hkept₀ hsec₀ using fun j => F3 j rfl
      obtain ⟨φ₀, hφ₀, hcomp₀⟩ := ih hS₀' (fun j => ⟨Q₁ j, Q₂ j, ψ₀ j, hψ₀ j⟩)
      have hnn := length_eq_of_eqRel _ _ _ _ _ hφ₀
      subst hnn
      -- `φ₀` is an equivariant morphism over `B`
      obtain ⟨-, hf₀, -, -, α, hα, hmod⟩ :=
        CobordantSequence.exists_isModHom_of_equalThrough S l₀ S₁ l₀' φ₀ hφ₀
      have hφB : φ₀ ≫ fX ≫ sB = fX₂ ≫ sB := by rw [← Category.assoc, hf₀]
      have hequiv : act₂.smul ≫ Over.homMk (U := Over.mk (fX₂ ≫ sB)) (V := Over.mk (fX ≫ sB))
          φ₀ hφB = (_ ◁ Over.homMk (U := Over.mk (fX₂ ≫ sB)) (V := Over.mk (fX ≫ sB))
          φ₀ hφB) ≫ act.smul := by
        have hαe : Over.homMk (U := Over.mk (fX₂ ≫ sB)) (V := Over.mk (fX ≫ sB)) φ₀ hφB = α :=
          Over.OverMorphism.ext hα.symm
        rw [hαe]
        exact hmod.smul_hom
      -- the ideals of sections of the centres agree
      have hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e := by
        intro e
        refine CobordantSequence.comap_eq_of_isReducedPullback_of_cover (S := S) (l := l₀)
          (S' := S₁) (l' := l₀') φ₀ hφB hequiv _ _ (cws e) (cws' e) g hg fun j =>
          ⟨(Q₁ j).m, (Q₁ j).Z, (Q₁ j).fZ, (Q₁ j).DZ, (Q₁ j).actZ, (Q₁ j).t, (Q₁ j).τ, (Q₁ j).lτ,
            (Q₁ j).h, (Q₂ j).m, (Q₂ j).Z, (Q₂ j).fZ, (Q₂ j).DZ, (Q₂ j).actZ, (Q₂ j).t,
            (Q₂ j).τ, (Q₂ j).lτ, (Q₂ j).h, ψ₀ j, (Q₁ j).H, (Q₂ j).H,
            hcomp₀ j _ _ _ _ _ _ _ (Q₁ j).H (Q₂ j).H (hψ₀ j), ?_⟩
        rw [← ((Q₁ j).H.weightedSectionIdeal_comap K hK.pos comap_K cws).1 e,
          ← ((Q₂ j).H.weightedSectionIdeal_comap K' hK'.pos comap_K' cws').1 e]
        exact hsec₀ j e
      -- the next stage
      obtain ⟨φ₁, -, -, -, hEq, hcomp₁⟩ :=
        CobordantSequence.exists_equalThrough_snoc_of_comp_eq (hK := hK) (comap_K := comap_K)
          (comap_J := cws) (hCB := hCB) (smul_σ := smul_σ) (smul_s := smul_s) (hX₁ := hX)
          (hact₁ := hact) (hK' := hK') (comap_K' := comap_K') (comap_J' := cws')
          (hCB' := hCB') (smul_σ' := smul_σ') (smul_s' := smul_s') (hX₁' := hX')
          (hact₁' := hact') μ φ₀ hφ₀ hJ g
          (fun j _ _ _ _ _ _ τ lτ h _ _ _ _ _ _ τ' lτ' h' H H' => by
            rw [comap_eq_top_iff H K comap_K, ← comap_eq_top_iff (Q₁ j).H K comap_K, hkept₀ j,
              comap_eq_top_iff (Q₂ j).H K' comap_K', ← comap_eq_top_iff H' K' comap_K'])
          hcomp₀
      exact ⟨φ₁, hEq, hcomp₁⟩

end LocalEqualityAux

/-- **Equality of labelled sequences up to sections is smooth local.** Let `(S, l)` and `(S', l')`
be labelled cobordant sequences on the log smooth `B`-scheme `(W, D_W, f)`, with last stages `X`,
`X'`, and let `g j : Y j ⟶ W` be a jointly surjective family of smooth morphisms, `Y j` having the
boundary `(g j)⁻¹(D_W)_red` and the morphism `g j ≫ f`. If for every `j` there are reduced
pullbacks `(τ, lτ)` of `(S, l)` and `(τ', lτ')` of `(S', l')` along `g j` such that `(τ', lτ')` is
equal to `(τ, lτ)` through some `ψ`, then `(S', l')` is equal to `(S, l)` through some
`φ : X' ⟶ X`. -/
@[mmp "lem_tzn1_al_contact_independence_local_equality"]
public theorem CobordantSequence.IsLabelling.exists_equalThrough_of_cover
    {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    -- the labelled sequence `(S, l)` on `W`, with last stage `X`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    -- the labelled sequence `(S', l')` on `W`, with last stage `X'`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {s' : Fin n' → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'}
    {l' : Fin n' → Label}
    (hl : S.IsLabelling l) (hl' : S'.IsLabelling l')
    -- the jointly surjective family of smooth morphisms
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    -- along every `g j`, reduced pullbacks `(τ, lτ)` of `(S, l)` and `(τ', lτ')` of `(S', l')`,
    -- with `(τ', lτ')` equal to `(τ, lτ)` through some `ψ`
    (hpb : ∀ j, ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB)))
      (t : Fin m → Γ(Z, ⊤))
      (τ : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m Z fZ DZ actZ t)
      (lτ : Fin m → Label) (h : Z ⟶ X)
      (m' : ℕ) (Z' : Scheme.{u}) (fZ' : Z' ⟶ B) (DZ' : Z'.IdealSheafData)
      (actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fZ' ≫ sB)))
      (t' : Fin m' → Γ(Z', ⊤))
      (τ' : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m' Z' fZ' DZ' actZ' t')
      (lτ' : Fin m' → Label) (h' : Z' ⟶ X') (ψ : Z' ⟶ Z),
      CobordantSequence.IsReducedPullback (g j) S l τ lτ h ∧
      CobordantSequence.IsReducedPullback (g j) S' l' τ' lτ' h' ∧
      -- `(τ', lτ')` is equal to `(τ, lτ)` through `ψ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB)))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical n₂ X₂ fX₂ DX₂ act₂ t₂ →
              (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ Y j) → Prop)
            (fun _ φ ↦ φ = 𝟙 (Y j))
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
        τ lτ m' Z' fZ' DZ' actZ' t' τ' lτ' ψ) :
    ∃ φ : X' ⟶ X,
      -- `(S', l')` is equal to `(S, l)` through `φ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB)))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
              (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W) → Prop)
            (fun _ φ ↦ φ = 𝟙 W)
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
        S l n' X' fX' DX' act' s' S' l' φ := by
  choose m Z fZ DZ actZ t τ lτ h m' Z' fZ' DZ' actZ' t' τ' lτ' h' ψ HH using hpb
  obtain ⟨φ, hφ, -⟩ := LocalEqualityAux.main g hg hl hl' fun j =>
    ⟨⟨m j, Z j, fZ j, DZ j, actZ j, t j, τ j, lτ j, h j, (HH j).1⟩,
      ⟨m' j, Z' j, fZ' j, DZ' j, actZ' j, t' j, τ' j, lτ' j, h' j, (HH j).2.1⟩, ψ j, (HH j).2.2⟩
  exact ⟨φ, hφ⟩

end MMP

end
