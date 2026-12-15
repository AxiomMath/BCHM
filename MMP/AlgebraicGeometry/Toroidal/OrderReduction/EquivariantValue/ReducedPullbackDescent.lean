module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothSurjective
public import MMP.AlgebraicGeometry.IdealSheafFlatSurjective
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique

/-!
# Equality of labelled sequences descends along smooth surjections

Let `σ` and `σ'` be labelled cobordant sequences on a log smooth `B`-scheme `(W, D_W, f)`, and let
`g : Y → W` be a smooth surjective morphism, `Y` lying over `B` through `f ∘ g` with boundary
`g⁻¹(D_W)_red`. Let `τ`, `τ'` be reduced pullbacks of `σ`, `σ'` along `g`, with last morphisms
`h : Y^{(n)} → W_n` and `h' : Y'^{(n')} → W'_{n'}`. If `τ'` is equal to `τ` through some
`ψ : Y'^{(n')} → Y^{(n)}`, then `σ'` is equal to `σ` through some `φ : W'_{n'} → W_n` with
`h ∘ ψ = φ ∘ h'`. This is the converse of `CobordantSequence.IsReducedPullback.exists_equalThrough`
for smooth surjective `g`.

The proof first shows that no index is deleted: a deleted index would give `K_i 𝒪_{Y ×_W W_i} = 𝒪`,
hence `K_i = 𝒪` as the projection is surjective, which a labelling excludes. It then builds the
identifications `φ_i` by induction, descending the equalities of the ideals of sections
`J_e(K_i, d_i)` along the faithfully flat projections `Y ×_W W'_i → W'_i`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_equalThrough_of_smooth_of_surjective`: if the reduced
  pullbacks along a smooth surjection `g` of two labelled cobordant sequences are equal through
  `ψ`, then the sequences are equal through some `φ` with `ψ ≫ h = h' ≫ φ`.

## Implementation notes

* The relation "equal through `φ`" is written out by the recursor of `CobordantSequence`, verbatim
  as in `CobordantSequence.IsReducedPullback.exists_equalThrough`, once on `W` (for `σ`, `σ'`) and
  once on `Y` (for `τ`, `τ'`).
* The structure of `Y` is the one induced by the smooth morphism `g`: `Y` lies over the same base
  `(B, D_B)`, and its structure morphism and boundary are given as `f_Y` and `D_Y` together with
  the equations `g ≫ f = f_Y` and `(D_W.comap g).radical = D_Y`, so that the statement applies to
  schemes whose structure agrees with the induced one only up to equality.
* Unlike `CobordantSequence.IsReducedPullback.exists_equalThrough`, the labelling hypotheses
  `CobordantSequence.IsLabelling` are needed: without them a step with unit centre would be deleted
  by the reduced pullback, and the two sequences could differ in length.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace ReducedPullbackDescent

open ReducedPullbackUnique

/-- Inversion of a labelling of an extended sequence: the truncation is labelled by the truncated
family, and the last centre is not the unit ideal. -/
private theorem isLabelling_inv {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l) :
    CobordantSequence.rec (motive := fun n _ _ _ _ _ _ ↦ (Fin n → Label) → Prop)
      (fun _ _ ↦ True)
      (fun {_ _ _ _ _ _} S₀ K _ _ _ _ {_} _ _ _ _ _ _ _ _ _ l ↦
        S₀.IsLabelling (Fin.init l) ∧ K ≠ ⊤) S l := by
  induction hl with
  | nil hW => trivial
  | snoc h hK μ hμ ih =>
    exact ⟨by rwa [Fin.init_snoc], hK⟩

/-- Along a smooth surjection, the last morphism of the reduced pullback of a labelled sequence is
smooth and surjective. -/
private theorem smooth_surjective {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (g : Y ⟶ W) [Smooth g] [Surjective g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (torK k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {A : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {lA : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l A lA h) : Smooth h ∧ Surjective h := by
  obtain ⟨-, -, hpb⟩ := H.length_eq_and_isPullback_of_surjective hl
  exact ⟨MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance⟩

/-- Along a smooth surjection, the reduced pullback of a labelled sequence deletes no index. -/
private theorem comap_ne_top {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (g : Y ⟶ W) [Smooth g] [Surjective g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (torK k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {A : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {lA : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l A lA h) {K : X.IdealSheafData}
    (hK : K ≠ ⊤) : K.comap h ≠ ⊤ := by
  obtain ⟨hsm, hsu⟩ := smooth_surjective g hl H
  intro htop
  apply hK
  apply MMP.IdealSheafData.eq_of_comap_eq_of_flat_of_surjective h
  rw [htop, Scheme.IdealSheafData.comap_top]

open CobordantSequence in
/-- Reduced pullbacks along a smooth surjection `g` of two labelled sequences that are equal
through `ψ` come from sequences equal through some `φ` with `ψ ≫ h₁ = h₂ ≫ φ`. -/
private theorem desc_aux {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (g : Y ⟶ W) [Smooth g]
    [Surjective g]
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    {S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁} {l₁ : Fin n₁ → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (torK k m₁).X (Over.mk (fZ₁ ≫ sB))} {tZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A₁ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m₁ Z₁ fZ₁ DZ₁ actZ₁ tZ₁}
    {lA₁ : Fin m₁ → Label} {h₁ : Z₁ ⟶ X₁}
    (H₁ : IsReducedPullback g S₁ l₁ A₁ lA₁ h₁) :
    S₁.IsLabelling l₁ →
    ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (torK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂} {l₂ : Fin n₂ → Label}
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (torK k m₂).X (Over.mk (fZ₂ ≫ sB))} {tZ₂ : Fin m₂ → Γ(Z₂, ⊤)}
    {A₂ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂}
    {lA₂ : Fin m₂ → Label} {h₂ : Z₂ ⟶ X₂} {ψ : Z₂ ⟶ Z₁},
    S₂.IsLabelling l₂ → IsReducedPullback g S₂ l₂ A₂ lA₂ h₂ → EqRel A₁ lA₁ A₂ lA₂ ψ →
    ∃ φ : X₂ ⟶ X₁, EqRel S₁ l₁ S₂ l₂ φ ∧ ψ ≫ h₁ = h₂ ≫ φ := by
  induction H₁ with
  | nil hW hY =>
    intro _ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' ψ hl₂ H₂ hE
    cases H₂ with
    | nil hW' hY' =>
      have e : ψ = 𝟙 Y := hE
      subst e
      exact ⟨𝟙 W, rfl, by simp⟩
    | keep => exact hE.elim
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl₂₀, hK₂ne⟩ := isLabelling_inv hl₂
      rw [Fin.init_snoc] at hl₂₀
      exact absurd htop₂ (comap_ne_top g hl₂₀ H₂ hK₂ne)
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro hl₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' ψ hl₂ H₂ hE
    obtain ⟨hl₁₀, hK₁ne⟩ := isLabelling_inv hl₁
    rw [Fin.init_snoc] at hl₁₀
    cases H₂ with
    | nil => exact hE.elim
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl₂₀, hK₂ne⟩ := isLabelling_inv hl₂
      rw [Fin.init_snoc] at hl₂₀
      obtain ⟨hlast, ψ₀, hψ₀, hJψ, hψiso, hψσ, hψs⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hψ₀
      obtain ⟨φ₀, hφ₀, hc₀⟩ := ih hl₁₀ hl₂₀ H₂ hψ₀
      haveI : IsIso φ₀ := EqRel.isIso S₁ S₂ hφ₀
      obtain ⟨hsm₁, -⟩ := smooth_surjective g hl₁₀ H₁
      obtain ⟨hsm₂, hsu₂⟩ := smooth_surjective g hl₂₀ H₂
      have hd₁ := hK₁.pos
      have hd₂ := hK₂.pos
      have hJ : ∀ e : ℤ,
          (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e := by
        intro e
        apply MMP.IdealSheafData.eq_of_comap_eq_of_flat_of_surjective h₂
        rw [← Scheme.IdealSheafData.comap_comp, ← hc₀, Scheme.IdealSheafData.comap_comp,
          ← weightedSectionIdeal_comap_of_smooth h₁ K₁ hd₁ e, hJψ e,
          weightedSectionIdeal_comap_of_smooth h₂ K₂ hd₂ e]
      have hJ' : ∀ e : ℤ,
          weightedSectionIdeal K₂ d₂ e = weightedSectionIdeal (K₁.comap φ₀) d₁ e := by
        intro e
        rw [weightedSectionIdeal_comap_of_smooth φ₀ K₁ hd₁ e, hJ e]
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      obtain ⟨i₂, -, hb₂⟩ := hCB₂
      obtain ⟨j₂, -, hbA₂⟩ := hCB₂'
      obtain ⟨φ, hφσ, hφs⟩ := blowup_map_exists hd₁ hb₁ hb₂ hJ'
      obtain ⟨φ', hφ'σ, hφ's⟩ := blowup_map_exists hd₂ hb₂ hb₁ (sec_inv hd₁ hd₂ φ₀ hJ')
      have hφiso : IsIso φ := blowup_isIso_of_maps hb₁ hb₂ φ₀ φ φ' hφσ hφ'σ hφs hφ's
      refine ⟨φ, ⟨?_, φ₀, ?_, hJ, hφiso, hφσ, hφs⟩, ?_⟩
      · simpa only [Fin.snoc_last] using hlast
      · rw [Fin.init_snoc, Fin.init_snoc]
        exact hφ₀
      · refine blowup_map_unique hb₁ hbA₂ (u := ψ ≫ h₁') (v := h₂' ≫ φ) ?_ ?_ ?_
        · calc (ψ ≫ h₁') ≫ σ₁ = ψ ≫ σ₁' ≫ h₁ := by rw [Category.assoc, comp₁]
            _ = σ₂' ≫ ψ₀ ≫ h₁ := by rw [← Category.assoc, hψσ, Category.assoc]
            _ = σ₂' ≫ h₂ ≫ φ₀ := by rw [hc₀]
            _ = h₂' ≫ σ₂ ≫ φ₀ := by rw [← Category.assoc, ← comp₂, Category.assoc]
            _ = h₂' ≫ φ ≫ σ₁ := by rw [hφσ]
            _ = (h₂' ≫ φ) ≫ σ₁ := (Category.assoc _ _ _).symm
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, hψs]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hφs, app₂]
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl₂₀, hK₂ne⟩ := isLabelling_inv hl₂
      rw [Fin.init_snoc] at hl₂₀
      exact absurd htop₂ (comap_ne_top g hl₂₀ H₂ hK₂ne)
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro hl₁
    obtain ⟨hl₁₀, hK₁ne⟩ := isLabelling_inv hl₁
    rw [Fin.init_snoc] at hl₁₀
    exact absurd htop₁ (comap_ne_top g hl₁₀ H₁ hK₁ne)

end ReducedPullbackDescent

/-- **Equality of labelled sequences descends along smooth surjections.** Let `(S, l)` and
`(S', l')` be labelled cobordant sequences on the log smooth `B`-scheme `(W, D_W, f)`, with last
stages `X`, `X'`. Let `g : Y ⟶ W` be a smooth surjective morphism, `Y` lying over `B` through
`f_Y = g ≫ f` with boundary `D_Y = g⁻¹(D_W)_red`, and let `(T, lT)`, `(T', lT')` be reduced
pullbacks of `(S, l)`, `(S', l')` along `g`, with last stages `Z`, `Z'` and last morphisms
`h : Z ⟶ X`, `h' : Z' ⟶ X'`. If `(T', lT')` is equal to `(T, lT)` through `ψ : Z' ⟶ Z`, then
`(S', l')` is equal to `(S, l)` through some `φ : X' ⟶ X` with `ψ ≫ h = h' ≫ φ`. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant_descent"]
public theorem CobordantSequence.IsReducedPullback.exists_equalThrough_of_smooth_of_surjective
    {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    -- the smooth surjection `g`, `Y` with the structure induced by `g`
    (g : Y ⟶ W) [Smooth g] [Surjective g] (hfY : g ≫ f = fY) (hDY : (DW.comap g).radical = DY)
    -- the labelled sequence `(S, l)` on `W`, with last stage `X`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    -- the labelled sequence `(S', l')` on `W`, with last stage `X'`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {s' : Fin n' → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'}
    {l' : Fin n' → Label} (hl' : S'.IsLabelling l')
    -- the reduced pullback `(T, lT)` of `(S, l)` along `g`, with last morphism `h`
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)} {T : CobordantSequence sB DB fY DY m Z fZ DZ actZ t}
    {lT : Fin m → Label} {h : Z ⟶ X} (hT : S.IsReducedPullback g l T lT h)
    -- the reduced pullback `(T', lT')` of `(S', l')` along `g`, with last morphism `h'`
    {m' : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B} {DZ' : Z'.IdealSheafData}
    {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
      (Over.mk (fZ' ≫ sB))}
    {t' : Fin m' → Γ(Z', ⊤)} {T' : CobordantSequence sB DB fY DY m' Z' fZ' DZ' actZ' t'}
    {lT' : Fin m' → Label} {h' : Z' ⟶ X'} (hT' : S'.IsReducedPullback g l' T' lT' h')
    -- `(T', lT')` is equal to `(T, lT)` through `ψ`
    {ψ : Z' ⟶ Z}
    (hψ : CobordantSequence.rec
      (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
        ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
          (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB)))
          (t₂ : Fin n₂ → Γ(X₂, ⊤)),
          CobordantSequence sB DB fY DY n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
            (X₂ ⟶ X₁) → Prop)
      (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
        CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ Y) → Prop)
          (fun _ φ ↦ φ = 𝟙 Y)
          (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
      (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
        CobordantSequence.rec
          (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ ↦ False)
          (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
            l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
            ∃ φ₀ : X₂₀ ⟶ X₁₀,
              ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
              (∀ e : ℤ, (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
              IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
          S₂ l₂ φ)
      T lT m' Z' fZ' DZ' actZ' t' T' lT' ψ) :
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
        S l n' X' fX' DX' act' s' S' l' φ ∧
      ψ ≫ h = h' ≫ φ := by
  subst hfY hDY
  exact ReducedPullbackDescent.desc_aux g hT hl hl' hT' hψ

end MMP

end
