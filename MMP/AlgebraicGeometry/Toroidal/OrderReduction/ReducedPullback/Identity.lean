module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.IdealSheafComap

/-!
# A reduced pullback along the identity is an equal sequence

Let `(S, l)` be a labelled cobordant sequence on a log smooth `B`-scheme `(W, D_W, f)`, with last
stage `X`, and let `(S', l')`, a cobordant sequence on the same `(W, D_W, f)` with last stage
`X'`, be a reduced pullback of `(S, l)` along `𝟙 W` with last morphism `h : X' ⟶ X`. Since no
centre of `S` is the unit ideal and, inductively, each comparison morphism is an isomorphism, no
index is deleted, and the next comparison morphism is an isomorphism by the uniqueness of maps
into cobordant blow-ups. Hence `(S', l')` is equal to `(S, l)` through `h`.

## Main results

* `CobordantSequence.IsReducedPullback.equalThrough_of_id`: a reduced pullback along the identity
  of a labelled cobordant sequence is equal to it through its last morphism.

## Implementation notes

* The relation "equal through `φ`" is written out by the recursor of `CobordantSequence`, exactly
  as in `CobordantSequence.IsReducedPullback.exists_equalThrough`. It records that the lengths
  and the labels agree, so no index is deleted, and at each step that the comparison morphism is
  an isomorphism; applied to the truncations of the reduced pullback, which are reduced pullbacks
  of the truncations of `S`, it gives that every comparison morphism is an isomorphism.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace IdentityPullback

open ReducedPullbackUnique

/-- No centre of the cobordant sequence `S` is the unit ideal. -/
private def NoUnitCentre {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f₀ D₀ n X fX DX act t) : Prop :=
  CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop) (fun _ ↦ True)
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦ ih ∧ K ≠ ⊤) S

private theorem noUnitCentre_of_isLabelling {k : Type u} [Field k] {B W₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f₀ D₀ n X fX DX act t} {l : Fin n → Label}
    (hl : S.IsLabelling l) : NoUnitCentre S := by
  induction hl with
  | nil => exact trivial
  | snoc _ hne _ _ ih => exact ⟨ih, hne⟩

private theorem equalThrough_of_noUnitCentre {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (torK k n').X (Over.mk (fX' ≫ sB))} {s' : Fin n' → Γ(X', ⊤)}
    {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'} {l' : Fin n' → Label}
    {h : X' ⟶ X} (H : S.IsReducedPullback (𝟙 W) l S' l' h) :
    NoUnitCentre S → EqRel S l S' l' h := by
  induction H with
  | nil hW hY => intro _; exact rfl
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK cK cJ X' σ s act' hCB hσ hs
      hX' hact' hK' cK' cJ' Z' σ' s' actZ' hCB' hσ' hs' hZ' hactZ' H hne μ h' comp app ih =>
    rintro ⟨hS, -⟩
    have hE := ih hS
    haveI : IsIso h := EqRel.isIso S S' hE
    have hd := hK.pos
    obtain ⟨i₁, -, hb⟩ := hCB
    obtain ⟨j₁, -, hb'⟩ := hCB'
    obtain ⟨ψ', hψ'σ, hψ's⟩ :=
      blowup_map_exists hd hb' hb (sec_inv (L := K.comap h) hd hd h fun _ => rfl)
    have hiso : IsIso h' := blowup_isIso_of_maps hb hb' h h' ψ' comp hψ'σ app hψ's
    refine ⟨by simp only [Fin.snoc_last], h, ?_,
      fun e => (weightedSectionIdeal_comap_of_smooth h K hd e).symm, hiso, comp, app⟩
    rw [Fin.init_snoc, Fin.init_snoc]
    exact hE
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK cK cJ X' σ s act' hCB hσ hs
      hX' hact' H htop μ h' comp app ih =>
    rintro ⟨hS, hne⟩
    have hE := ih hS
    haveI : IsIso h := EqRel.isIso S S' hE
    exact absurd ((comap_eq_top_iff_of_isIso h K).1 htop) hne

end IdentityPullback

/-- **A reduced pullback along the identity is an equal sequence.** Let `(S, l)` be a labelled
cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)`, with last stage `X`, and let
`(S', l')`, a cobordant sequence on the same `(W, D_W, f)` with last stage `X'`, be a reduced
pullback of `(S, l)` along `𝟙 W` with last morphism `h : X' ⟶ X`. Then `(S', l')` is equal to
`(S, l)` through `h`: the lengths and labels agree (no index is deleted), and at every step the
comparison morphism is an isomorphism compatible with the blow-down maps, the exceptional
coordinates and the ideals of sections of the centres. -/
@[mmp "lem_tzn1_al_maximal_order_value_identity_pullback"]
public theorem CobordantSequence.IsReducedPullback.equalThrough_of_id {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    -- the labelled sequence `(S, l)` on `W`, with last stage `X`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    -- the reduced pullback `(S', l')` of `(S, l)` along `𝟙 W`, with last morphism `h`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {s' : Fin n' → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'}
    {l' : Fin n' → Label} {h : X' ⟶ X} (H : S.IsReducedPullback (𝟙 W) l S' l' h) :
    -- `(S', l')` is equal to `(S, l)` through `h`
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
              (∀ e : ℤ, (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
              IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
          S₂ l₂ φ)
      S l n' X' fX' DX' act' s' S' l' h :=
  IdentityPullback.equalThrough_of_noUnitCentre H (IdentityPullback.noUnitCentre_of_isLabelling hl)

end MMP

end
