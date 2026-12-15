module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.ReducedPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.StageIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Pullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.MarkedIdealRestriction
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Resolution.BlowupChartClosedImmersion
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
# Equivariant values along reduced pullbacks: the base change case

Let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor`), `W` a log
smooth `B`-scheme over an SNC base all of whose toroidal charts have relative logarithmic dimension
`≤ n`, `σ` a labelled cobordant sequence on `W` with last stage `(W_m, T_m)`, and `(J, b)` a marked
ideal of maximal order on `W_m` with `b ≥ 1` and `J` `T_m`-stable, whose equivariant value
`τ = 𝓜'^{T_m}(W_m, J, b)` (`equivariantValue`) is a sequence. Let `β : (B', D') → (B, D_B)` be a
base modification (`IsBaseModification`) and `g : Y → W` the projection of the base change of `W`
along `β` (`IsNormalizedBaseChange`), all toroidal charts of `Y` having relative logarithmic
dimension `≤ n`. Let `Y^{(m)}`, `T^Y_m`, `h_m` be the last stage of a reduced pullback `g^*σ`
(`CobordantSequence.IsReducedPullback`) and `τ_Y` a reduced pullback of `τ` along `h_m`. Then
`𝓜'^{T^Y_m}(Y^{(m)}, h_m^*J, b)` is a sequence, equal to `τ_Y`.

The proof identifies `g^*σ` with the base change of `σ` along `β`, whose last morphism is the
equivariant projection `g_m`: the two sequences are equal through an equivariant isomorphism `ψ`
with `h_m = g_m ∘ ψ`, so `h_m` is itself the projection of a base change of `W_m` along `β`, an
equivariant test morphism, and the pullback of equivariant values along it gives the claim.

## Main results

* `IsReducedPullback.exists_equivariantValue_comap_eq_some_of_isNormalizedBaseChange` (in the
  namespace `CobordantSequence`): the equivariant value at `(h_m^*J, b)` on the last stage of
  `g^*σ` is a labelled sequence, equal to the reduced pullback `τ_Y` of `τ` along `h_m`.

## Implementation notes

* The hypotheses are those of
  `CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some`, with the test
  morphism `g` specialised to the base change case: a base modification `β` together with
  `IsNormalizedBaseChange f DW β DB' g fY DY`.
* `T_m`-stability of `J` is the equation `J.comap act = J.comap pr`, as in `IsLogAction`.
* The equivariant value is determined only up to equality of labelled sequences in the sense of
  Włodarczyk (see References): same length and labels and, recursively, the same ideals of sections
  `J_e(K_i, d_i)` of the centres on identified stages. The conclusion is that the value at
  `(h_m^*J, b)` is some labelled sequence equal in this sense to `τ_Y`; the equality is written out
  by the recursor of `CobordantSequence`, verbatim as in `equivariantValue`.
* Włodarczyk's *Functorial resolution except for toroidal locus* works over `ℂ`; here the base
  field is algebraically closed of characteristic zero, the setting of the base changes of
  cobordant sequences
  (`CobordantSequence.IsLabelling.exists_isReducedPullback_of_isNormalizedBaseChange`).

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace ReducedPullbackBaseChangeAux

private noncomputable abbrev TorK (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The relation "`(S₂, l₂)` is equal to `(S₁, l₁)` through `φ`", written by the recursor. -/
private abbrev EqRel {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) : Prop :=
  CobordantSequence.rec
    (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
      ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
        (act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB)))
        (t₂ : Fin n₂ → Γ(X₂, ⊤)),
        CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop)
    (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
      CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W₀) → Prop)
        (fun _ φ ↦ φ = 𝟙 W₀)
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
    S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ

section

variable {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}

/-- Every labelled cobordant sequence is equal to itself through the identity. -/
private theorem EqRel.refl {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f₀ D₀ n X fX DX act t) :
    ∀ l : Fin n → Label, EqRel S l S l (𝟙 X) := by
  induction S with
  | nil hW => intro l; exact rfl
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l
    refine ⟨rfl, 𝟙 _, ih _, fun e => ?_, inferInstance, by simp, by simp⟩
    rw [Scheme.IdealSheafData.comap_id]

/-- Two equal labelled cobordant sequences have the same length. -/
private theorem EqRel.length_eq {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B}
    {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ {l₁ : Fin n₁ → Label}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) {l₂ : Fin n₂ → Label}
    {φ : X₂ ⟶ X₁}, EqRel S₁ l₁ S₂ l₂ φ → n₁ = n₂ := by
  induction S₁ with
  | nil hW =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ h
    cases S₂ with
    | nil hW' => rfl
    | snoc => exact h.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ h
    cases S₂ with
    | nil hW' => exact h.elim
    | snoc S₀' K' d' hK' cK' cJ' σ' s' act'' hCB' hσ' hs' hX'' hact'' =>
      obtain ⟨-, φ₀, h0, -⟩ := h
      rw [ih S₀' h0]

end

/-- A normalized base change stays one after precomposing with an isomorphism. -/
private theorem isNormalizedBaseChange_comp_of_isIso {B W B'' W'' Z : Scheme.{u}} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {D'' : Mori.Divisor B''} {g : W'' ⟶ W}
    {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') (ψ : Z ⟶ W'') [IsIso ψ] :
    IsNormalizedBaseChange f DW β D'' (ψ ≫ g) (ψ ≫ f'') (DW''.comap ψ) := by
  obtain ⟨hqc, e, hg, hf, hD⟩ := hbc
  refine ⟨hqc, asIso ψ ≪≫ e, ?_, ?_, ?_⟩
  · rw [Iso.trans_hom, asIso_hom, Category.assoc, hg]
  · rw [Iso.trans_hom, asIso_hom, Category.assoc, hf]
  · subst hD
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth ψ _ _ rfl

end ReducedPullbackBaseChangeAux

/-- **Equivariant values along reduced pullbacks, base change case.** Let `F` be an order
reduction functor on `𝒞_n^max` (`n ≥ 0`) over an algebraically closed field of characteristic
zero, `(W, D_W, f)` a log smooth `B`-scheme over the SNC base `(B, D_B)` all of whose toroidal
charts have relative logarithmic dimension `≤ n`, and `(σ, l)` a labelled cobordant sequence on
`W` with last stage `(X, D_X, f_X)` and torus action `act`. Let `β : (B', D_{B'}) ⟶ (B, D_B)` be a
base modification and `(Y, D_Y, f_Y)`, `g : Y ⟶ W`, the base change of `W` along `β`, all toroidal
charts of `Y` having relative logarithmic dimension `≤ n`. Let `(σY, lY)` be a reduced pullback
`g^*σ`, with last stage `Z` (action `actZ`) and last morphism `h : Z ⟶ X`. Let `𝔞 = (J, b)` be a
marked ideal of maximal order on `X` with `b ≥ 1` and `J` stable under `act`, whose equivariant
value `F^{T}(X, 𝔞)` is a labelled sequence `(τ, lτ)` with reduced pullback `(τY, lτY)` along `h`.
Then the equivariant value `F^{T^Y}(Z, h^*J, b)` is a labelled sequence `(S₁, l₁)` equal to
`(τY, lτY)`: there is a morphism `φ` from the last stage of `τY` to that of `S₁` identifying the
two sequences step by step, with the same labels and the same ideals of sections of the
centres. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant_base_change"]
public theorem CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some_of_isNormalizedBaseChange
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n true F)
    -- the log smooth `B`-scheme `W` and the labelled sequence `(σ, l)` on it
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} {σ : CobordantSequence sB DB f DW m X fX DX act s}
    {l : Fin m → Label} (hl : σ.IsLabelling l)
    -- the base modification `β` and the base change `g : Y ⟶ W` of `W` along it
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {β : B' ⟶ B}
    (hβ : IsBaseModification sB sB' DB DB' β)
    {fY : Y ⟶ B'} {DY : Y.IdealSheafData} {g : Y ⟶ W}
    (hbc : IsNormalizedBaseChange f DW β DB' g fY DY)
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n)
    -- the reduced pullback `g^*σ`, with last stage `Z` and last morphism `h : Z ⟶ X`
    {mY : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin mY → Γ(Z, ⊤)} {σY : CobordantSequence sB' DB' fY DY mY Z fZ DZ actZ t}
    {lY : Fin mY → Label} {h : Z ⟶ X} (hσY : σ.IsReducedPullback g l σY lY h)
    -- the marked ideal `𝔞 = (J, b)` on `X`
    (𝔞 : MarkedIdeal X) (h𝔞 : 1 ≤ 𝔞.m) (hmax : 𝔞.HasMaximalLogOrder fX DX)
    (hstable : 𝔞.I.comap act.smul.left =
      𝔞.I.comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB))).left)
    -- the equivariant value `τ = F^{T_m}(X, 𝔞)`
    {mτ : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτ).X
      (Over.mk (fV ≫ sB))}
    {tV : Fin mτ → Γ(V, ⊤)} {τ : CobordantSequence sB DB fX DX mτ V fV DV actV tV}
    {lτ : Fin mτ → Label} {hτ : τ.IsLabelling lτ}
    (heq : @equivariantValue k _ n true F B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _ act 𝔞 =
      some ⟨mτ, V, fV, DV, actV, tV, ⟨(τ, lτ), hτ⟩⟩)
    -- a reduced pullback `τ_Y = h^*τ`
    {mτY : ℕ} {VY : Scheme.{u}} {fVY : VY ⟶ B'} {DVY : VY.IdealSheafData}
    {actVY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτY).X
      (Over.mk (fVY ≫ sB'))}
    {tVY : Fin mτY → Γ(VY, ⊤)} {τY : CobordantSequence sB' DB' fZ DZ mτY VY fVY DVY actVY tVY}
    {lτY : Fin mτY → Label} {hτY' : VY ⟶ V} (hτY : τ.IsReducedPullback h lτ τY lτY hτY') :
    ∃ (m₁ : ℕ) (X₁ : Scheme.{u}) (fX₁ : X₁ ⟶ B') (DX₁ : X₁.IdealSheafData)
      (act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
        (Over.mk (fX₁ ≫ sB')))
      (t₁ : Fin m₁ → Γ(X₁, ⊤)) (S₁ : CobordantSequence sB' DB' fZ DZ m₁ X₁ fX₁ DX₁ act₁ t₁)
      (l₁ : Fin m₁ → Label) (hl₁ : S₁.IsLabelling l₁),
      @equivariantValue k _ n true F B' Z sB' DB' fZ DZ
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X _ actZ
          ⟨𝔞.I.comap h, 𝔞.m⟩ =
        some ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨(S₁, l₁), hl₁⟩⟩ ∧
      -- `(S₁, l₁)` and `(τY, lτY)` are equal labelled sequences on `Z`
      ∃ φ : VY ⟶ X₁,
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B') (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB')))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB' DB' fZ DZ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
                (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ Z) → Prop)
              (fun _ φ ↦ φ = 𝟙 Z)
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
          S₁ l₁ mτY VY fVY DVY actVY tVY τY lτY φ := by
  obtain ⟨X'', gX, fX'', DX'', act'', S'', hrp, hbcX, γ, hγl, hγ⟩ :=
    hl.exists_isReducedPullback_of_isNormalizedBaseChange hβ hbc
  obtain ⟨ψ, hE, hψ⟩ := hrp.exists_equalThrough (ReducedPullbackBaseChangeAux.EqRel.refl σ l) hσY
  have hm : m = mY := ReducedPullbackBaseChangeAux.EqRel.length_eq S'' σY hE
  subst hm
  obtain ⟨-, hfZ, hDZ, hiso, α, hαl, hmod⟩ :=
    CobordantSequence.exists_isModHom_of_equalThrough S'' l σY lY ψ hE
  rw [Category.comp_id] at hψ
  have hbcZ : IsNormalizedBaseChange fX DX β DB' h fZ DZ := by
    have := ReducedPullbackBaseChangeAux.isNormalizedBaseChange_comp_of_isIso hbcX ψ
    rwa [hψ, hfZ, hDZ] at this
  have hγZ : ∃ γ' : Over.mk (fZ ≫ sB') ⟶ Over.mk (fX ≫ sB),
      γ'.left = h ∧ actZ.smul ≫ γ' = (_ ◁ γ') ≫ act.smul := by
    refine ⟨α ≫ γ, by rw [Over.comp_left, hαl, hγl, hψ], ?_⟩
    rw [← Category.assoc, hmod.smul_hom, Category.assoc, hγ, ← Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    rfl
  obtain ⟨γ', hγ'l, hγ'⟩ := hγZ
  have hX : IsLogSmoothOver sB DB fX DX := by
    cases σ with
    | nil hW => exact hW
    | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'
  have hmaxZ : MarkedIdeal.HasMaximalLogOrder fZ DZ ⟨𝔞.I.comap h, 𝔞.m⟩ := by
    rw [MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top]
    have h0 := (MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top fX DX 𝔞).1 hmax
    show logDerivativeIdeal fZ DZ 𝔞.m (𝔞.I.comap h) = ⊤
    rw [hbcZ.logDerivativeIdeal_comap hX hβ 𝔞.I 𝔞.m, h0]
    exact Scheme.IdealSheafData.comap_top _
  have h1 : (𝔞.I.comap h).comap actZ.smul.left =
      (𝔞.I.comap h).comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB'))).left := by
    have e1 : actZ.smul.left ≫ h = (_ ◁ γ').left ≫ act.smul.left := by
      have := congrArg Over.Hom.left hγ'
      rw [Over.comp_left, hγ'l, Over.comp_left] at this
      exact this
    have e2 : ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X ◁ γ').left ≫
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))).left =
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fZ ≫ sB'))).left ≫ h := by
      rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left, hγ'l]
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1,
      Scheme.IdealSheafData.comap_comp, hstable, ← Scheme.IdealSheafData.comap_comp, e2]
  have h2 := fun ρ => CobordantSequence.mem_maxOrderClass_of_sliceChart
    (𝔞 := ⟨𝔞.I.comap h, 𝔞.m⟩) σY hβ.isSNCBase_source hYn hmaxZ h𝔞 h1 ρ
  exact CobordantSequence.exists_equivariantValue_comap_eq_some_of_isTestMorphism hF σ 𝔞 hstable
    heq σY (IsTestMorphism.of_isNormalizedBaseChange hβ hbcZ) ⟨γ', hγ'l, hγ'⟩
    (fun ρ => let h := h2 ρ; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2⟩) hτY

end MMP

end
