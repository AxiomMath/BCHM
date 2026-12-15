module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.Induction

/-!
# Étale descent of labelled cobordant sequences

Let `W` be a log smooth scheme over a base `B`, with structure morphism `f : W → B` and boundary
`D_W`, and let `p : W̃ → W` be a surjective étale morphism, `W̃` carrying the structure morphism
`p ≫ f` and the boundary `D_{W̃} = p⁻¹(D_W)_red`. Let `q₁, q₂ : W̃ ×_W W̃ → W̃` be the two
projections. If `σ̃` is a labelled cobordant sequence on `W̃` whose reduced pullbacks along `q₁`
and `q₂` (`CobordantSequence.IsReducedPullback`) are equal, then `σ̃` descends: there is a labelled
cobordant sequence `σ` on `W` whose reduced pullback along `p` is `σ̃`.

A cobordant sequence on `W` is a chain `W_n ⟶ ⋯ ⟶ W_1 ⟶ W_0 = W` in which each `W_{i+1} ⟶ W_i` is
the cobordant blow-up of `W_i` along a centre `K_i^{1/d_i}`, with ideals of sections
`J_e(K_i, d_i)` for `e ∈ ℤ` (`weightedSectionIdeal`). Two labelled cobordant sequences on the same
log smooth `B`-scheme are *equal* if they have the same length and the same labels and,
recursively, the same ideals of sections `J_e(K_i, d_i)` on the same stage `W_i`, so that the
cobordant blow-ups `W_{i+1}` of `W_i` coincide.

## Main results

* `CobordantSequence.IsLabelling.exists_isReducedPullback_of_etale`: étale descent of labelled
  cobordant sequences.

## Implementation notes

* The stages of a cobordant sequence are characterised up to isomorphism (`IsCobordantBlowup`), so
  the equality of two labelled sequences `(S₁, λ₁)`, `(S₂, λ₂)` is recorded together with the
  identification `φ : W_n^{(2)} ⟶ W_n^{(1)}` of their last stages. It is defined by recursion on
  both sequences: two empty sequences are equal through `φ = 𝟙`; a sequence of length `0` is not
  equal to one of positive length; and two extended sequences, with last blow-ups
  `σ₁ : W^{(1)}_{n+1} ⟶ W^{(1)}_n` along `K₁^{1/d₁}` and `σ₂ : W^{(2)}_{n+1} ⟶ W^{(2)}_n` along
  `K₂^{1/d₂}` with exceptional coordinates `s₁`, `s₂`, are equal through `φ` if their last labels
  agree, their truncations are equal through some `φ₀`, `φ₀^* J_e(K₁, d₁) = J_e(K₂, d₂)` for all
  `e ∈ ℤ`, and `φ` is an isomorphism over `φ₀` with `φ^* s₁ = s₂`. A morphism over `φ₀` pulling
  `s₁` back to `s₂` is unique, `s₂` being a non-zero-divisor; it exists and is an isomorphism
  because cobordant blow-ups along centres with the same ideals of sections coincide. The relation
  is written out by the recursor of `CobordantSequence`.
* The fibre product `W̃ ×_W W̃` is any pullback square `q₁, q₂` of `p` along itself, with the
  structure morphism `q₁ ≫ p ≫ f` and the boundary `q₁⁻¹(D_{W̃})_red`, as for the pullback of a log
  smooth scheme along a smooth morphism; the structure data of `W̃` and of `W̃ ×_W W̃` are
  variables with equations, so that the theorem applies to any presentation of them.
* The hypothesis `q₁^* σ̃ = q₂^* σ̃` is that the reduced pullbacks along `q₁` and `q₂` are defined
  and equal, and the conclusion `p^* σ = σ̃` that the reduced pullback along `p` is defined and
  equal to `σ̃`, both for the recursive equality of labelled sequences through an identification of
  their last stages.
* The descent statement of [wlodarczyk2020] is over `ℂ`;
  `CobordantSequence.IsLabelling.exists_isReducedPullback_of_etale` only assumes a base field `k`
  of characteristic zero.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][wlodarczyk2020]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Étale descent of labelled cobordant sequences.** Let `p : W̃ ⟶ W` be a surjective étale
morphism of log smooth `B`-schemes, `W̃` having the structure morphism `p ≫ f` and the boundary
`p⁻¹(D_W)_red`, and let `q₁, q₂ : W̃ ×_W W̃ ⟶ W̃` be the projections of a fibre product. Let
`(S̃, λ)` be a labelled cobordant sequence on `W̃` whose reduced pullbacks along `q₁` and `q₂` are
defined and equal. Then there is a labelled cobordant sequence `(S, λ₀)` on `W` whose reduced
pullback along `p` is defined and equal to `(S̃, λ)`. Equality of labelled sequences is equality
of lengths, labels and ideals of sections of the centres on identified stages. -/
@[mmp "lem_tzn1_al_descent"]
public theorem CobordantSequence.IsLabelling.exists_isReducedPullback_of_etale {k : Type u}
    [Field k] [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B} {DW' : W'.IdealSheafData}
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
    (hpb : ∃ (m₁ : ℕ) (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B) (DZ₁ : Z₁.IdealSheafData)
      (actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
        (Over.mk (fZ₁ ≫ sB)))
      (t₁ : Fin m₁ → Γ(Z₁, ⊤)) (S₁ : CobordantSequence sB DB fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁)
      (l₁ : Fin m₁ → Label) (h₁ : Z₁ ⟶ X)
      (m₂ : ℕ) (Z₂ : Scheme.{u}) (fZ₂ : Z₂ ⟶ B) (DZ₂ : Z₂.IdealSheafData)
      (actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
        (Over.mk (fZ₂ ≫ sB)))
      (t₂ : Fin m₂ → Γ(Z₂, ⊤)) (S₂ : CobordantSequence sB DB fY DY m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂)
      (l₂ : Fin m₂ → Label) (h₂ : Z₂ ⟶ X) (φ : Z₂ ⟶ Z₁),
      S.IsReducedPullback q₁ l S₁ l₁ h₁ ∧ S.IsReducedPullback q₂ l S₂ l₂ h₂ ∧
      CobordantSequence.rec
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
        S₁ l₁ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂ S₂ l₂ φ) :
    ∃ (m : ℕ) (V : Scheme.{u}) (fV : V ⟶ B) (DV : V.IdealSheafData)
      (actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fV ≫ sB)))
      (tV : Fin m → Γ(V, ⊤)) (S₀ : CobordantSequence sB DB f DW m V fV DV actV tV)
      (l₀ : Fin m → Label), S₀.IsLabelling l₀ ∧
      ∃ (m' : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
        (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
          (Over.mk (fZ ≫ sB)))
        (tZ : Fin m' → Γ(Z, ⊤)) (S' : CobordantSequence sB DB f' DW' m' Z fZ DZ actZ tZ)
        (l' : Fin m' → Label) (h : Z ⟶ V) (φ : X ⟶ Z),
        S₀.IsReducedPullback p l₀ S' l' h ∧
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
          S' l' n X fX DX act s S l φ := by
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂, φ₁₂,
    H₁, H₂, hφ₁₂⟩ := hpb
  obtain ⟨V, fV, DV, actV, tV, S₀, hS₀, m', Z, fZ, DZ, actZ, tZ, S', l', h, φ, hRP, hEq, -⟩ :=
    CobordantSequence.IsLabelling.exists_isReducedPullback_isPullback_of_etale hW p hf hD hq hfY
      hDY hl H₁ H₂ φ₁₂ hφ₁₂
  exact ⟨n, V, fV, DV, actV, tV, S₀, l, hS₀, m', Z, fZ, DZ, actZ, tZ, S', l', h, φ, hRP, hEq⟩

end MMP

end
