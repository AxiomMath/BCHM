module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.StableCentre
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.EqualThrough
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.KeptStep
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.NextStage
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothSurjective
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# Étale descent of a labelled cobordant sequence together with its overlaps

Let `p : W̃ → W` be a surjective étale morphism of log smooth `B`-schemes, `W̃` carrying the
structure morphism `p ≫ f` and the boundary `p⁻¹(D_W)_red`, and let `q₁, q₂ : Y → W̃` be the two
projections of `Y = W̃ ×_W W̃`. Let `(S̃, λ)` be a labelled cobordant sequence of length `n` on
`W̃` with last stage `X̃`, torus `T_n` and composite of blow-ups `π̃ : X̃ → W̃`, whose reduced
pullbacks along `q₁` and `q₂` are defined, with last stages `Z₁`, `Z₂` and last morphisms
`h_k : Z_k → X̃`, and equal through a morphism `φ₁₂ : Z₂ → Z₁`. Then `(S̃, λ)` descends to a
labelled cobordant sequence `(S₀, λ)` on `W` of length `n` with last stage `V` and composite
`π_V : V → W`: the reduced pullback `p^*S₀` is defined, with last stage `Z` and last morphism
`h : Z → V`, it is equal to `S̃` through a morphism `φ : X̃ → Z`, and `c = h ∘ φ : X̃ → V`
identifies `X̃` with `V ×_W W̃`, is `T_n`-equivariant, matches the structure morphisms and
boundaries, and satisfies `c ∘ h₁ ∘ φ₁₂ = c ∘ h₂`.

Two labelled cobordant sequences `(S₁, λ₁)`, `(S₂, λ₂)` on the same log smooth `B`-scheme are
*equal through* a morphism `φ : W_n^{(2)} ⟶ W_n^{(1)}` of their last stages if, recursively, both
are empty and `φ = 𝟙`, or both are nonempty with equal last labels, their truncations are equal
through some `φ₀`, `φ₀^* J_e(K₁, d₁) = J_e(K₂, d₂)` for all `e ∈ ℤ` (`weightedSectionIdeal`) for
their last centres, and `φ` is an isomorphism lying over `φ₀` which pulls the last exceptional
coordinate back to the last exceptional coordinate.

## Main results

* `CobordantSequence.IsLabelling.exists_isReducedPullback_isPullback_of_etale`: the descent of a
  labelled cobordant sequence with its overlaps, the form of étale descent that is proved by
  induction on the length.

## Implementation notes

* The relation "equal through `φ`" is written by the recursor of `CobordantSequence`, as in
  `CobordantSequence.IsLabelling.exists_isReducedPullback_of_etale`; it is used twice, for the
  pullbacks along `q₁`, `q₂` on `Y` and for `p^*S₀` and `S̃` on `W̃`.
* The fibre product `W̃ ×_W W̃` is any pullback square `q₁, q₂` of `p` along itself, with structure
  morphism `q₁ ≫ p ≫ f` and boundary `q₁⁻¹(D_{W̃})_red`. The structure data of `W̃` and of `Y` are
  variables with equations.
* The composites of the blow-ups `π̃ : X̃ ⟶ W̃` and `π_V : V ⟶ W` are written by the recursor of
  `CobordantSequence`, as in `CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth`.
  The condition that `(c, π̃) : X̃ ⟶ V ×_W W̃` is an isomorphism with `π_V c = p π̃` is the
  pullback square `CategoryTheory.IsPullback c π̃ π_V p`.
* The `T_n`-equivariance of `c` is stated for the morphism `c` over `Spec k`, which exists because
  `c ≫ f_V = f_{X̃}`: `act ≫ c = (T_n ◁ c) ≫ act_V`.
* The induction is on the labelling of `S̃`. The two reduced pullbacks are inverted along the last
  step of `S̃` by an auxiliary predicate defined by recursion on the two sequences (whose indices
  are variables), since the indices of `CobordantSequence.snoc` cannot be unified by `cases`.
* The length of `p^*S₀` is left free, as in the conclusion of
  `CobordantSequence.IsLabelling.exists_isReducedPullback_of_etale`; equality through `φ` forces it
  to be `n`, with labels `λ`.
* Włodarczyk works over `ℂ`; here the field is assumed of characteristic zero.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section Inversion

/-- The inversion data of a reduced pullback `IsReducedPullback g S l S' l' h` of a sequence `S`
which is an extension: either the last index is deleted, or both `S` and `S'` are extensions and
the last index is kept. Stated by recursion on `S` and `S'`, whose indices are variables, so that
it can be applied to a sequence given by `CobordantSequence.snoc`. -/
private def RPInv {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} (g : Y ⟶ W)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (l : Fin n → Label)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)} (S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t)
    (l' : Fin m → Label) (h : Z ⟶ X) : Prop :=
  match S with
  | .nil _ => True
  | .snoc S₀ K d _ _ _ σ s _ _ _ _ _ _ =>
    (∃ (l₀ : Fin _ → Label) (μ : Label) (h₀ : Z ⟶ _),
        l = Fin.snoc (α := fun _ ↦ Label) l₀ μ ∧
        CobordantSequence.IsReducedPullback g S₀ l₀ S' l' h₀ ∧ K.comap h₀ = ⊤ ∧ h ≫ σ = h₀ ∧
        h.appTop s = 1) ∨
      (match S' with
        | .nil _ => False
        | .snoc S₀' K' d' _ _ _ σ' s' _ _ _ _ _ _ =>
          ∃ (l₀ : Fin _ → Label) (μ : Label) (l₀' : Fin _ → Label) (h₀ : _ ⟶ _),
            l = Fin.snoc (α := fun _ ↦ Label) l₀ μ ∧ l' = Fin.snoc (α := fun _ ↦ Label) l₀' μ ∧
            CobordantSequence.IsReducedPullback g S₀ l₀ S₀' l₀' h₀ ∧ K.comap h₀ ≠ ⊤ ∧
            K' = K.comap h₀ ∧ d' = d ∧ h ≫ σ = σ' ≫ h₀ ∧ h.appTop s = s')

private theorem rpInv_of_isReducedPullback {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} {g : Y ⟶ W}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) : RPInv g S l S' l' h := by
  induction H with
  | nil hW hY => exact trivial
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    exact Or.inr ⟨l, μ, l', h, rfl, rfl, H, comap_ne_top, rfl, rfl, comp_σ, appTop_s⟩
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    exact Or.inl ⟨l, μ, h, rfl, H, comap_eq_top, comp_σ, appTop_s⟩

private theorem radical_comap_radical' {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y) :
    (J.radical.comap f).radical = (J.comap f).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := J.comap f), Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_radical]

/-- `CobordantSequence.IsReducedPullback.length_eq_and_isPullback_of_surjective` for a sequence
whose base data are given by equations. -/
private theorem noDelete_gen {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
    [Surjective g] {fY : Y ⟶ B} {DY : Y.IdealSheafData} (e₁ : g ≫ f = fY)
    (e₂ : (DW.comap g).radical = DY)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    ∃ hmn : m = n, (∀ i : Fin m, l' i = l (Fin.cast hmn i)) ∧
      IsPullback h
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Y)
          (fun _ ↦ 𝟙 Y) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S')
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S)
        g := by
  subst e₁ e₂
  exact CobordantSequence.IsReducedPullback.length_eq_and_isPullback_of_surjective hl H

private theorem seq_isLogSmoothOver'' {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- The torus `T_n = 𝔾ₘⁿ`, as an object over `Spec k`. -/
private noncomputable abbrev Tor (k : Type u) [Field k] (n : ℕ) : Over (Spec (.of k)) :=
  (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X

end Inversion

set_option maxHeartbeats 1000000 in
/-- **Descent of a labelled cobordant sequence together with its overlaps.** Let `p : W̃ ⟶ W` be
a surjective étale morphism of log smooth `B`-schemes, `W̃` having the structure morphism `p ≫ f`
and the boundary `p⁻¹(D_W)_red`, and let `q₁, q₂ : Y ⟶ W̃` be the projections of a fibre product
`Y = W̃ ×_W W̃`. Let `(S̃, λ)` be a labelled cobordant sequence of length `n` on `W̃` with last
stage `X̃`, torus action `act` of `T_n` and composite of blow-ups `π̃ : X̃ ⟶ W̃`, whose reduced
pullbacks along `q₁`, `q₂` are `(S₁, λ₁)`, `(S₂, λ₂)` with last morphisms `h₁`, `h₂`, equal
through `φ₁₂ : Z₂ ⟶ Z₁`. Then there are a labelled cobordant sequence `(S₀, λ)` of length `n` on
`W` with last stage `V` and composite `π_V : V ⟶ W`, its reduced pullback `(S', λ')` along `p`
with last morphism `h : Z ⟶ V`, and `φ : X̃ ⟶ Z` through which `S'` and `S̃` are equal, such that
`c = φ ≫ h` satisfies: `(c, π̃)` identifies `X̃` with `V ×_W W̃`; `c` lies over `B`, is
`T_n`-equivariant and `c⁻¹(D_V)_red = D_{X̃}`; and `φ₁₂ ≫ h₁ ≫ c = h₂ ≫ c`. -/
@[mmp "lem_tzn1_al_descent_induction"]
public theorem CobordantSequence.IsLabelling.exists_isReducedPullback_isPullback_of_etale
    {k : Type u} [Field k] [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B}
    {DW' : W'.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (p : W' ⟶ W) [Etale p] [Surjective p]
    (hf : p ≫ f = f') (hD : (DW.comap p).radical = DW')
    {Y : Scheme.{u}} {q₁ q₂ : Y ⟶ W'} (hq : IsPullback q₁ q₂ p p) {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} (hfY : q₁ ≫ f' = fY) (hDY : (DW'.comap q₁).radical = DY)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f' DW' n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fZ₁ ≫ sB))}
    {t₁ : Fin m₁ → Γ(Z₁, ⊤)} {S₁ : CobordantSequence sB DB fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁}
    {l₁ : Fin m₁ → Label} {h₁ : Z₁ ⟶ X}
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
      (Over.mk (fZ₂ ≫ sB))}
    {t₂ : Fin m₂ → Γ(Z₂, ⊤)} {S₂ : CobordantSequence sB DB fY DY m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂}
    {l₂ : Fin m₂ → Label} {h₂ : Z₂ ⟶ X}
    (H₁ : S.IsReducedPullback q₁ l S₁ l₁ h₁) (H₂ : S.IsReducedPullback q₂ l S₂ l₂ h₂)
    (φ₁₂ : Z₂ ⟶ Z₁)
    (hφ₁₂ : CobordantSequence.rec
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
      S₁ l₁ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂ S₂ l₂ φ₁₂) :
    let πX : X ⟶ W' := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W')
      (fun _ ↦ 𝟙 W') (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    ∃ (V : Scheme.{u}) (fV : V ⟶ B) (DV : V.IdealSheafData)
      (actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fV ≫ sB)))
      (tV : Fin n → Γ(V, ⊤)) (S₀ : CobordantSequence sB DB f DW n V fV DV actV tV),
      S₀.IsLabelling l ∧
      ∃ (m' : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
        (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
          (Over.mk (fZ ≫ sB)))
        (tZ : Fin m' → Γ(Z, ⊤)) (S' : CobordantSequence sB DB f' DW' m' Z fZ DZ actZ tZ)
        (l' : Fin m' → Label) (h : Z ⟶ V) (φ : X ⟶ Z),
        S₀.IsReducedPullback p l S' l' h ∧
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB f' DW' n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
                (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W') → Prop)
              (fun _ φ ↦ φ = 𝟙 W')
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
          S' l' n X fX DX act s S l φ ∧
        -- `(c, π̃) : X̃ ⟶ V ×_W W̃` is an isomorphism, with `π_V ∘ c = p ∘ π̃`
        IsPullback (φ ≫ h) πX
          (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
            (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S₀) p ∧
        -- `f_{X̃} = f_V ∘ c`, and `c` is `T_n`-equivariant
        ∃ hc : (φ ≫ h) ≫ fV = fX,
          act.smul ≫ Over.homMk (φ ≫ h) (by simp [← hc]) =
            (_ ◁ (Over.homMk (φ ≫ h) (by simp [← hc]) :
              Over.mk (fX ≫ sB) ⟶ Over.mk (fV ≫ sB))) ≫ actV.smul ∧
          -- `D_{X̃} = c⁻¹(D_V)_red`
          (DV.comap (φ ≫ h)).radical = DX ∧
          -- the link `c ∘ h₁ ∘ φ₁₂ = c ∘ h₂`
          φ₁₂ ≫ h₁ ≫ φ ≫ h = h₂ ≫ φ ≫ h := by
  subst hf hD
  induction hl generalizing m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁ S₁ l₁ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂ S₂ l₂ φ₁₂ with
  | nil hW₀ =>
    intro πX
    cases H₁ with
    | nil hW₁ hY₁ =>
    cases H₂ with
    | nil hW₂ hY₂ =>
    have hφ : φ₁₂ = 𝟙 Y := hφ₁₂
    subst hφ
    refine ⟨_, _, _, _, _, CobordantSequence.nil hW, CobordantSequence.IsLabelling.nil hW, _, _, _,
      _, _, _, CobordantSequence.nil hW₀, Fin.elim0, p, 𝟙 W',
      CobordantSequence.IsReducedPullback.nil hW hW₀, rfl, ?_, ?_⟩
    · show IsPullback (𝟙 W' ≫ p) (𝟙 W') (𝟙 W) p
      rw [Category.id_comp]
      exact IsPullback.of_id_snd
    · refine ⟨by simp, ?_, by simp, ?_⟩
      · exact (leftUnitor_naturality _).symm
      · simpa using hq.w
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsI X' σ s act' hcb smul_comp_σ smul_s hX'
      hact' l hl hKtop μ hμ ih =>
    intro πX
    haveI hq₁e : Etale q₁ := MorphismProperty.of_isPullback (P := @Etale) hq.flip inferInstance
    haveI hq₂e : Etale q₂ := MorphismProperty.of_isPullback (P := @Etale) hq inferInstance
    haveI hq₁s : Surjective q₁ :=
      MorphismProperty.of_isPullback (P := @Surjective) hq.flip inferInstance
    haveI hq₂s : Surjective q₂ := MorphismProperty.of_isPullback (P := @Surjective) hq inferInstance
    have hfY₂ : q₂ ≫ p ≫ f = fY := by
      rw [← hfY, ← Category.assoc, ← Category.assoc, hq.w]
    have hDY₂ : ((DW.comap p).radical.comap q₂).radical = DY := by
      rw [← hDY, radical_comap_radical', radical_comap_radical',
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hq.w]
    have hlabS : (CobordantSequence.snoc S K d hK comap_K comap_wsI σ s act' hcb smul_comp_σ
        smul_s hX' hact').IsLabelling (Fin.snoc (α := fun _ ↦ Label) l μ) :=
      CobordantSequence.IsLabelling.snoc hl hKtop μ hμ
    obtain ⟨hm₁, -, -⟩ := noDelete_gen hfY hDY hlabS H₁
    obtain ⟨hm₂, -, -⟩ := noDelete_gen hfY₂ hDY₂ hlabS H₂
    have I₁ := rpInv_of_isReducedPullback H₁
    have I₂ := rpInv_of_isReducedPullback H₂
    clear H₁ H₂
    cases S₁ with
    | nil hY₁ => exact absurd hm₁ (by omega)
    | @snoc a₁ W₁ fW₁ DW₁ actW₁ tW₁ S₁ K₁ d₁ hK₁ ck₁ cw₁ Y₁ σ₁ s₁ act₁ hcb₁ sc₁ ss₁ hX₁ hact₁ =>
    cases S₂ with
    | nil hY₂ => exact absurd hm₂ (by omega)
    | @snoc a₂ W₂ fW₂ DW₂ actW₂ tW₂ S₂ K₂ d₂ hK₂ ck₂ cw₂ Y₂ σ₂ s₂ act₂ hcb₂ sc₂ ss₂ hX₂ hact₂ =>
    rcases I₁ with ⟨l₀, μ', h₀, hle, H₀, -, -, -⟩ |
      ⟨l₀, μ', l₀', h₀, hle, hle', H₁', hne₁, hK₁e, hd₁e, hcomp₁, happ₁⟩
    · exfalso
      obtain ⟨hl₀, hμ₀⟩ := Fin.snoc_injective2 hle
      subst l₀ μ'
      obtain ⟨hmn, -, -⟩ := noDelete_gen hfY hDY hl H₀
      omega
    rcases I₂ with ⟨l₀₂, μ₂, h₀₂, hle₂, H₀₂, -, -, -⟩ |
      ⟨l₀₂, μ₂, l₀'₂, h₀₂, hle₂, hle'₂, H₂', hne₂, hK₂e, hd₂e, hcomp₂, happ₂⟩
    · exfalso
      obtain ⟨hl₀, hμ₀⟩ := Fin.snoc_injective2 hle₂
      subst l₀₂ μ₂
      obtain ⟨hmn, -, -⟩ := noDelete_gen hfY₂ hDY₂ hl H₀₂
      omega
    obtain ⟨hl₀, hμ₀⟩ := Fin.snoc_injective2 hle
    obtain ⟨hl₀₂, hμ₀₂⟩ := Fin.snoc_injective2 hle₂
    subst l₀ μ' l₀₂ μ₂ K₁ d₁ l₁ K₂ d₂ l₂
    obtain ⟨-, φ₀, h0, hwsI, hφiso, hφσ, hφs⟩ := hφ₁₂
    rw [Fin.init_snoc, Fin.init_snoc] at h0
    obtain ⟨V₀, fV₀, DV₀, actV₀, tV₀, T₀, hT₀, m₀, Z₀, fZ₀, DZ₀, actZ₀, tZ₀, S₀', l₀'', h₀',
      ψ, hRP₀, hEq₀, hPB₀, hc₀, hmod₀, hD₀, hlink₀⟩ :=
      ih (H₁ := H₁') (H₂ := H₂') (φ₁₂ := φ₀) (hφ₁₂ := h0)
    have keyψ := CobordantSequence.comp_eq_of_equalThrough S₀' l₀'' S l ψ hEq₀
    haveI hψiso : IsIso ψ := keyψ.choose_spec.2.1
    have hψπ := keyψ.choose_spec.2.2
    have keyZ₁ := noDelete_gen hfY hDY hl H₁'
    have hZ₁ := keyZ₁.choose_spec.2
    have keyZ₂ := noDelete_gen hfY₂ hDY₂ hl H₂'
    have hZ₂ := keyZ₂.choose_spec.2
    have keyφ := CobordantSequence.comp_eq_of_equalThrough S₁ _ S₂ _ φ₀ h0
    have hφπ := keyφ.choose_spec.2.2
    have hV₀ := seq_isLogSmoothOver'' T₀
    -- the centre
    letI instAct : ModObj (Tor k n) (Over.mk (fX ≫ sB)) := act
    letI instActV : ModObj (Tor k n) (Over.mk (fV₀ ≫ sB)) := actV₀
    have hcw : (ψ ≫ h₀') ≫ (Over.mk (fV₀ ≫ sB)).hom = (Over.mk (fX ≫ sB)).hom := by
      simp [← hc₀]
    let c : Over.mk (fX ≫ sB) ⟶ Over.mk (fV₀ ≫ sB) := Over.homMk (ψ ≫ h₀') hcw
    haveI hcmod : IsModHom (Tor k n) c := ⟨hmod₀⟩
    have keyC :=
      IsToroidalCentre.exists_comap_eq_weightedSectionIdeal_of_etale p hq hV₀ (Tor k n) c hc₀ hD₀
        hPB₀ hK hKtop comap_wsI hZ₁ hZ₂ φ₀ hφπ hlink₀ hwsI
    obtain ⟨KV, hKV⟩ := keyC
    have hKV1 := hKV.1
    have hKV2 := hKV.2.1
    have hKV3 := hKV.2.2.1
    have hKV4 := hKV.2.2.2.1
    have hKV5 := hKV.2.2.2.2.1
    have hKV6 := hKV.2.2.2.2.2.1
    have hKV7 := hKV.2.2.2.2.2.2
    clear hKV
    -- the new step
    have hne : KV.comap h₀' ≠ ⊤ := by
      intro htop
      apply hKV2
      change KV.comap (ψ ≫ h₀') = ⊤
      rw [Scheme.IdealSheafData.comap_comp, htop, Scheme.IdealSheafData.comap_top]
    have keyE :=
      CobordantSequence.IsReducedPullback.exists_snoc_of_comap_ne_top (g := p) hT₀ hRP₀ hKV4 hKV6
        hKV7 hne μ hμ
    obtain ⟨V', σV, sV, actV', hcbV, smul_comp_σV, smul_sV, hV', hactV', hlabV, hKZ, comap_KZ,
      cw_Z, Z', σ', s', actZ', hcbZ, smul_comp_σ', smul_s', hZ', hactZ', h', hcompσ', happ',
      hRPnew⟩ := keyE
    obtain ⟨instV, hresV, hσV⟩ := hcbV
    obtain ⟨instZ, hresZ, hσZ⟩ := hcbZ
    obtain ⟨instσ, hresσ, hσ⟩ := hcb
    letI instAct' : ModObj (Tor k n ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk ((σ ≫ fX) ≫ sB)) := act'
    letI instActV' : ModObj (Tor k n ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk ((σV ≫ fV₀) ≫ sB)) := actV'
    have keyN := IsCobordantBlowup.exists_isIso_isPullback_of_weightedSectionIdeal_eq
      (G := Tor k n) (pZ := fZ₀ ≫ sB) p _ _ h₀' ψ c rfl hc₀ hD₀ hPB₀ hK.pos hσ smul_comp_σ smul_s
      hKV3 hσV smul_comp_σV smul_sV hσZ h' hcompσ' happ'
    obtain ⟨φ', hφ'iso, hφ'σ', hφ's', hc1, hc2, ⟨w, hmodφ'⟩, hf', hbd, hfin⟩ := keyN
    obtain ⟨inst₂, -, hσ₂⟩ := hcb₂
    refine ⟨V', σV ≫ fV₀, _, actV', _, CobordantSequence.snoc T₀ KV d hKV4 hKV6 hKV7 σV sV actV'
      ⟨instV, hresV, hσV⟩ smul_comp_σV smul_sV hV' hactV', hlabV, ?_⟩
    refine ⟨m₀ + 1, Z', σ' ≫ fZ₀, _, actZ', _, CobordantSequence.snoc S₀' (KV.comap h₀') d hKZ
      comap_KZ cw_Z σ' s' actZ' ⟨instZ, hresZ, hσZ⟩ smul_comp_σ' smul_s' hZ' hactZ',
      Fin.snoc l₀'' μ, h', φ', hRPnew, ?_, hfin, hf', hmodφ'.smul_hom, hbd, ?_⟩
    · refine ⟨by simp, ψ, ?_, ?_, hφ'iso, hφ'σ', hφ's'⟩
      · rw [Fin.init_snoc, Fin.init_snoc]
        exact hEq₀
      · intro e
        rw [← weightedSectionIdeal_comap_of_smooth ψ (KV.comap h₀') hK.pos e,
          ← Scheme.IdealSheafData.comap_comp]
        exact hKV3 e
    · have hc1' : φ' ≫ h' ≫ σV = σ ≫ ψ ≫ h₀' := by
        rw [← Category.assoc]
        exact hc1
      have e1 : (φ₁₂ ≫ h₁ ≫ φ' ≫ h').appTop sV = s₂ := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, hc2, happ₁, hφs]
      have e2 : (h₂ ≫ φ' ≫ h').appTop sV = s₂ := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hc2, happ₂]
      refine hσV.hom_ext (f₁ := φ₁₂ ≫ h₁ ≫ φ' ≫ h') (f₂ := h₂ ≫ φ' ≫ h') ?_ (e1.trans e2.symm) ?_
      · simp only [Category.assoc]
        rw [hc1', reassoc_of% hcomp₁, reassoc_of% hφσ, hlink₀, reassoc_of% hcomp₂]
      · intro O
        have e : (φ₁₂ ≫ h₁ ≫ φ' ≫ h').appTop sV = Scheme.Hom.appTop (𝟙 _) s₂ := by
          rw [e1]
          simp
        rw [e]
        exact hσ₂.appLE_mem_nonZeroDivisors (𝟙 _) O

end MMP

end
