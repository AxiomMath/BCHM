module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Identity
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackDescent

/-!
# Uniqueness of the descended sequence

Let `(W, D_W, f)` be a log smooth `B`-scheme and `p : W̃ → W` a smooth surjective morphism, with
`W̃` given the structure morphism `f ∘ p` and the boundary `p⁻¹(D_W)_red`. Let `H ⊆ W̃` be a
`B`-submanifold of codimension `1`, `(τ, λ)` a labelled cobordant sequence on `H`, and `S₂`, `S₂'`
two pushforwards of `τ` along `H`. Let `σ`, `σ'` be labelled cobordant sequences on `W` and `A`,
`A'` reduced pullbacks of `σ`, `σ'` along `p`, such that `(S₂, λ)` is equal to `A` and `(S₂', λ)`
is equal to `A'`. Then `σ'` is equal to `σ` through some morphism of last stages.

## Main results

* `CobordantSequence.IsReducedPullback.exists_equalThrough_of_isPushforward`: two labelled
  sequences on `W` whose reduced pullbacks along a smooth surjection `p` are equal to pushforwards
  of the same labelled sequence along a codimension-one submanifold are equal.

## Implementation notes

* "Equal through `φ`" is the relation of
  `CobordantSequence.IsReducedPullback.exists_equalThrough`, written out by the recursor of
  `CobordantSequence`: once on `W̃` (for `A`, `S₂` and for `A'`, `S₂'`) and once on `W` (for `σ`,
  `σ'`). "`S₂` is equal to `A` through `φ`" has `A` in the first and `S₂` in the second position,
  with `φ` from the last stage of `S₂` to that of `A`.
* The statement is for smooth surjective `p`; this covers étale surjective `p`, since an étale
  morphism is smooth.
* The structure of `W̃` is the one induced by `p`, given by a structure morphism `f_{W̃}` and a
  boundary `D_{W̃}` together with the equations `p ≫ f = f_{W̃}` and
  `(D_W.comap p).radical = D_{W̃}`.
* Log smoothness of `W` and `W̃` is not assumed separately: it is not used beyond what the
  hypotheses on the sequences already contain.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Uniqueness of the descended sequence.** Let `p : Y ⟶ W` be a smooth surjective morphism,
`Y` carrying the structure `f_Y = p ≫ f`, `D_Y = p⁻¹(D_W)_red` induced from `(W, D_W, f)`, let `H`
be a `B`-submanifold of codimension `1` of `Y`, `(τ, l)` a labelled cobordant sequence on `H`, and
`S₂`, `S₂'` pushforwards of `τ` along `H`. Let `(σ, lσ)`, `(σ', lσ')` be labelled cobordant
sequences on `W` with reduced pullbacks `(A, lA)`, `(A', lA')` along `p`, such that `(S₂, l)` is
equal to `(A, lA)` through some `φ₂` and `(S₂', l)` is equal to `(A', lA')` through some `φ₂'`.
Then `(σ', lσ')` is equal to `(σ, lσ)` through some morphism of last stages. -/
@[mmp "lem_tzn1_al_maximal_order_value_unique"]
public theorem CobordantSequence.IsReducedPullback.exists_equalThrough_of_isPushforward
    {k : Type u} [Field k] [CharZero k]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    -- the smooth surjection `p`, `Y` with the structure induced by `p`
    (p : Y ⟶ W) [Smooth p] [Surjective p] (hfY : p ≫ f = fY) (hDY : (DW.comap p).radical = DY)
    -- the codimension-one submanifold `H` of `Y`
    {H : Y.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB fY DY H 1)
    -- the labelled sequence `(τ, l)` on `H`, with last stage `X`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ fY) (DY.comap H.subschemeι).radical n X fX DX
      actX sX}
    {l : Fin n → Label} (hl : τ.IsLabelling l)
    -- the pushforward `S₂` of `τ`, with last stage `Z₂`
    {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fZ₂ ≫ sB))}
    {sZ₂ : Fin n → Γ(Z₂, ⊤)} {S₂ : CobordantSequence sB DB fY DY n Z₂ fZ₂ DZ₂ actZ₂ sZ₂}
    {H₂ : Z₂.IdealSheafData} {e₂ : H₂.subscheme ≅ X} (hS₂ : IsPushforward H τ S₂ H₂ e₂)
    -- the pushforward `S₂'` of `τ`, with last stage `Z₂'`
    {Z₂' : Scheme.{u}} {fZ₂' : Z₂' ⟶ B} {DZ₂' : Z₂'.IdealSheafData}
    {actZ₂' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fZ₂' ≫ sB))}
    {sZ₂' : Fin n → Γ(Z₂', ⊤)} {S₂' : CobordantSequence sB DB fY DY n Z₂' fZ₂' DZ₂' actZ₂' sZ₂'}
    {H₂' : Z₂'.IdealSheafData} {e₂' : H₂'.subscheme ≅ X} (hS₂' : IsPushforward H τ S₂' H₂' e₂')
    -- the labelled sequence `(σ, lσ)` on `W`, with last stage `V`
    {m : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fV ≫ sB))}
    {sV : Fin m → Γ(V, ⊤)} {σ : CobordantSequence sB DB f DW m V fV DV actV sV}
    {lσ : Fin m → Label} (hσ : σ.IsLabelling lσ)
    -- the labelled sequence `(σ', lσ')` on `W`, with last stage `V'`
    {m' : ℕ} {V' : Scheme.{u}} {fV' : V' ⟶ B} {DV' : V'.IdealSheafData}
    {actV' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
      (Over.mk (fV' ≫ sB))}
    {sV' : Fin m' → Γ(V', ⊤)} {σ' : CobordantSequence sB DB f DW m' V' fV' DV' actV' sV'}
    {lσ' : Fin m' → Label} (hσ' : σ'.IsLabelling lσ')
    -- the reduced pullback `(A, lA)` of `(σ, lσ)` along `p`, with last morphism `hA`
    {a : ℕ} {ZA : Scheme.{u}} {fZA : ZA ⟶ B} {DZA : ZA.IdealSheafData}
    {actZA : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) a).X
      (Over.mk (fZA ≫ sB))}
    {tA : Fin a → Γ(ZA, ⊤)} {A : CobordantSequence sB DB fY DY a ZA fZA DZA actZA tA}
    {lA : Fin a → Label} {hA : ZA ⟶ V} (hσA : σ.IsReducedPullback p lσ A lA hA)
    -- the reduced pullback `(A', lA')` of `(σ', lσ')` along `p`, with last morphism `hA'`
    {a' : ℕ} {ZA' : Scheme.{u}} {fZA' : ZA' ⟶ B} {DZA' : ZA'.IdealSheafData}
    {actZA' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) a').X
      (Over.mk (fZA' ≫ sB))}
    {tA' : Fin a' → Γ(ZA', ⊤)} {A' : CobordantSequence sB DB fY DY a' ZA' fZA' DZA' actZA' tA'}
    {lA' : Fin a' → Label} {hA' : ZA' ⟶ V'} (hσA' : σ'.IsReducedPullback p lσ' A' lA' hA')
    -- `(S₂, l)` is equal to `(A, lA)` through `φ₂`
    {φ₂ : Z₂ ⟶ ZA}
    (hφ₂ : CobordantSequence.rec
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
      A lA n Z₂ fZ₂ DZ₂ actZ₂ sZ₂ S₂ l φ₂)
    -- `(S₂', l)` is equal to `(A', lA')` through `φ₂'`
    {φ₂' : Z₂' ⟶ ZA'}
    (hφ₂' : CobordantSequence.rec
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
      A' lA' n Z₂' fZ₂' DZ₂' actZ₂' sZ₂' S₂' l φ₂') :
    ∃ φ : V' ⟶ V,
      -- `(σ', lσ')` is equal to `(σ, lσ)` through `φ`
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
        σ lσ m' V' fV' DV' actV' sV' σ' lσ' φ := by
  obtain ⟨-, hsymm, htrans⟩ :=
    CobordantSequence.equalThrough_refl_symm_trans (sB := sB) (DB := DB) (f := fY) (DW := DY)
  obtain ⟨φ, -, hRP⟩ := hS₂.exists_isIso_isReducedPullback_id hH hl hS₂'
  have hE := hRP.equalThrough_of_id (hS₂.isLabelling hl)
  obtain ⟨_, hφ₂'s⟩ := hsymm A' lA' S₂' l φ₂' hφ₂'
  have hAA' := htrans A lA S₂' l A' lA' (φ ≫ φ₂) (inv φ₂')
    (htrans A lA S₂ l S₂' l φ₂ φ hφ₂ hE) hφ₂'s
  obtain ⟨ψ, hψ, -⟩ :=
    IsReducedPullback.exists_equalThrough_of_smooth_of_surjective p hfY hDY hσ hσ' hσA hσA' hAA'
  exact ⟨ψ, hψ⟩

end MMP

end
