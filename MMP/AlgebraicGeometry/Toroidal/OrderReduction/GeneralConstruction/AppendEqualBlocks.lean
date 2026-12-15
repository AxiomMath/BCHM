module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Identifications
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Identity
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Identity
public import MMP.AlgebraicGeometry.IdealSheafComap

/-!
# Appending equal blocks to equal sequences

Let `(S, l)` and `(S', l')` be labelled cobordant sequences on a log smooth `B`-scheme
`(W, D_W, f)`, with last stages `X` and `X'`, and let `(S', l')` be equal to `(S, l)` through
`φ : X' ⟶ X`. Let `(τ, l_τ)` be a labelled cobordant sequence on `X` with last stage `V`, let
`(τ_φ, l_{τ_φ})` be a reduced pullback of `(τ, l_τ)` along `φ`, with last stage `V_φ` and last
morphism `h : V_φ ⟶ V`, and let `(τ', l_{τ'})` be a cobordant sequence on `X'` equal to
`(τ_φ, l_{τ_φ})` through some `χ`. Let `b : ℕ`, let `(σ, l_σ)` be `(S, l)` followed by `(τ, l_τ)`
with the labels `(b, λ)` through some `ϑ`, where `λ` runs over the labels of `l_τ`, and let
`(σ', l_{σ'})` be `(S', l')` followed by `(τ', l_{τ'})` with the labels `(b, λ)` through some `ϑ'`.
Then `(σ', l_{σ'})` is equal to `(σ, l_σ)` through some isomorphism.

Equality through `φ` makes `φ` an isomorphism, and since `l_τ` is a labelling of `τ`, no centre
of `τ` is the unit ideal. Hence no index of `τ` is deleted in the reduced pullback, and for every
`i` the morphism `h_i` from the `i`-th stage of `τ_φ` to the `i`-th stage of `τ` is an
isomorphism. Writing `χ_i : τ'_i ⟶ (τ_φ)_i`, `ϑ_i : σ_i ⟶ τ_i` and `ϑ'_i : σ'_i ⟶ τ'_i` for the
identifications of the `i`-th stages given by `χ`, `ϑ` and `ϑ'`, the `i`-th stage of `σ'` is
identified with that of `σ` by `ϑ_i⁻¹ ∘ h_i ∘ χ_i ∘ ϑ'_i`.

## Main results

* `CobordantSequence.exists_equalThrough_of_followedThrough`: appending equal blocks to equal
  labelled cobordant sequences gives equal sequences.

## Implementation notes

* The relations "equal through" and "followed by a block with the labels `(b, λ)` through" are
  written out by the recursor of `CobordantSequence`, exactly as in
  `CobordantSequence.IsReducedPullback.exists_equalThrough` and
  `CobordantSequence.isIso_of_followedThrough`.
* Of the labelling conditions only `CobordantSequence.IsLabelling` for the block `τ` is assumed:
  it gives that no centre of `τ` is the unit ideal, so that the reduced pullback deletes no
  index. Without it the reduced pullback may be shorter than `τ`, and the statement fails.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace FollowedThroughEqual

open ReducedPullbackUnique

/-- The relation "`(S', l')` is `(S, l)` followed by `(τ, lτ)` with the labels `(b, λ)` through
`φ`", written by the recursor. -/
private abbrev Follow {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k r).X (Over.mk (fX ≫ sB))} {s : Fin r → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW r X fX DX act s) (l : Fin r → Label) (b : ℕ)
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (torK k j).X (Over.mk (fXτ ≫ sB))} {tτ : Fin j → Γ(Xτ, ⊤)}
    (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ) (lτ : Fin j → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (torK k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t') (l' : Fin n' → Label)
    (φ : X' ⟶ Xτ) : Prop :=
  CobordantSequence.rec
    (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
      ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
        (act' : ModObj (torK k n').X (Over.mk (fX' ≫ sB)))
        (t' : Fin n' → Γ(X', ⊤)),
        CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
          (X' ⟶ Xτ) → Prop)
    (fun _ _ _ _ _ _ _ _ S₂ l₂ φ ↦ EqRel S l S₂ l₂ φ)
    (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l' φ ↦
      CobordantSequence.rec
        (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
        (fun _ _ _ ↦ False)
        (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l' φ ↦
          l' (Fin.last m') =
              ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1, List.cons_ne_nil _ _⟩ ∧
          ∃ φ₀ : X'₀ ⟶ Xτ₀,
            ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
            (∀ e : ℤ,
              (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
            IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
        S' l' φ)
    τ lτ n' X' fX' DX' act' t' S' l' φ

/-- Along an isomorphism, the last morphism of a reduced pullback of a sequence none of whose
centres is the unit ideal is an isomorphism. -/
private theorem isIso_of_isReducedPullback {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} [IsIso g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B'} {DX' : X'.IdealSheafData}
    {act' : ModObj (torK k n').X (Over.mk (fX' ≫ sB'))} {s' : Fin n' → Γ(X', ⊤)}
    {S' : CobordantSequence sB' DB' fY DY n' X' fX' DX' act' s'} {l' : Fin n' → Label}
    {h : X' ⟶ X} (H : S.IsReducedPullback g l S' l' h) :
    IdentityPullback.NoUnitCentre S → IsIso h := by
  induction H with
  | nil hW hY => intro _; infer_instance
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK cK cJ X' σ s act' hCB hσ hs
      hX' hact' hK' cK' cJ' Z' σ' s' actZ' hCB' hσ' hs' hZ' hactZ' H hne μ h' comp app ih =>
    rintro ⟨hS, -⟩
    haveI : IsIso h := ih hS
    have hd := hK.pos
    obtain ⟨i₁, -, hb⟩ := hCB
    obtain ⟨j₁, -, hb'⟩ := hCB'
    obtain ⟨ψ', hψ'σ, hψ's⟩ :=
      blowup_map_exists hd hb' hb (sec_inv (L := K.comap h) hd hd h fun _ => rfl)
    exact blowup_isIso_of_maps hb hb' h h' ψ' comp hψ'σ app hψ's
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK cK cJ X' σ s act' hCB hσ hs
      hX' hact' H htop μ h' comp app ih =>
    rintro ⟨hS, hne⟩
    haveI : IsIso h := ih hS
    exact absurd ((comap_eq_top_iff_of_isIso h K).1 htop) hne

/-- The induction behind `CobordantSequence.exists_equalThrough_of_followedThrough`, along the
reduced pullback, recording the identification `ψ ≫ ϑ = ϑ' ≫ χ ≫ h` of the last stages. -/
private theorem exists_eqRel_of_follow {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torK k r).X (Over.mk (fX ≫ sB))}
    {s : Fin r → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW r X fX DX act s}
    {l : Fin r → Label}
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (torK k n').X (Over.mk (fX' ≫ sB))}
    {s' : Fin n' → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'}
    {l' : Fin n' → Label} {φ : X' ⟶ X} (hφ : EqRel S l S' l' φ) (b : ℕ)
    {j : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (torK k j).X (Over.mk (fV ≫ sB))}
    {tV : Fin j → Γ(V, ⊤)} {τ : CobordantSequence sB DB fX DX j V fV DV actV tV}
    {lτ : Fin j → Label}
    {jφ : ℕ} {Vφ : Scheme.{u}} {fVφ : Vφ ⟶ B} {DVφ : Vφ.IdealSheafData}
    {actVφ : ModObj (torK k jφ).X (Over.mk (fVφ ≫ sB))}
    {tVφ : Fin jφ → Γ(Vφ, ⊤)} {τφ : CobordantSequence sB DB fX' DX' jφ Vφ fVφ DVφ actVφ tVφ}
    {lτφ : Fin jφ → Label} {hV : Vφ ⟶ V} (H : τ.IsReducedPullback φ lτ τφ lτφ hV) :
    IdentityPullback.NoUnitCentre τ → IsIso hV →
    ∀ {j' : ℕ} {V' : Scheme.{u}} {fV' : V' ⟶ B} {DV' : V'.IdealSheafData}
      {actV' : ModObj (torK k j').X (Over.mk (fV' ≫ sB))}
      {tV' : Fin j' → Γ(V', ⊤)} {τ' : CobordantSequence sB DB fX' DX' j' V' fV' DV' actV' tV'}
      {lτ' : Fin j' → Label} {χ : V' ⟶ Vφ},
      EqRel τφ lτφ τ' lτ' χ →
    ∀ {m : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
      {actY : ModObj (torK k m).X (Over.mk (fY ≫ sB))}
      {tY : Fin m → Γ(Y, ⊤)} {σ : CobordantSequence sB DB f DW m Y fY DY actY tY}
      {lσ : Fin m → Label} {ϑ : Y ⟶ V},
      Follow S l b τ lτ σ lσ ϑ →
    ∀ {m' : ℕ} {Y' : Scheme.{u}} {fY' : Y' ⟶ B} {DY' : Y'.IdealSheafData}
      {actY' : ModObj (torK k m').X (Over.mk (fY' ≫ sB))}
      {tY' : Fin m' → Γ(Y', ⊤)} {σ' : CobordantSequence sB DB f DW m' Y' fY' DY' actY' tY'}
      {lσ' : Fin m' → Label} {ϑ' : Y' ⟶ V'},
      Follow S' l' b τ' lτ' σ' lσ' ϑ' →
    ∃ ψ : Y' ⟶ Y, EqRel σ lσ σ' lσ' ψ ∧ ψ ≫ ϑ = ϑ' ≫ χ ≫ hV := by
  haveI : IsIso φ := EqRel.isIso S S' hφ
  induction H with
  | nil hW hY =>
    intro _ _ j' V' fV' DV' actV' tV' τ' lτ' χ hχ m Y fY DY actY tY σ lσ ϑ hϑ
      m' Y' fY' DY' actY' tY' σ' lσ' ϑ' hϑ'
    cases τ' with
    | snoc => exact hχ.elim
    | nil hY' =>
      have e : χ = 𝟙 X' := hχ
      subst e
      have h1 : EqRel S l σ lσ ϑ := hϑ
      have h2 : EqRel S' l' σ' lσ' ϑ' := hϑ'
      obtain ⟨hiso, h1'⟩ := EqualThroughRelation.eqRel_symm S l σ lσ ϑ h1
      haveI := hiso
      have h3 := EqualThroughRelation.eqRel_trans σ lσ S l S' l' (inv ϑ) φ h1' hφ
      have h4 := EqualThroughRelation.eqRel_trans σ lσ S' l' σ' lσ' (φ ≫ inv ϑ) ϑ' h3 h2
      exact ⟨ϑ' ≫ φ ≫ inv ϑ, h4, by simp⟩
  | @keep n V₀ fV₀ DV₀ actV₀ tV₀ τ₀ lτ₀ mφ Vφ₀ fVφ₀ DVφ₀ actVφ₀ tVφ₀ τφ₀ lτφ₀ h K d hK cK cJ
      V₁ στ sτ actV₁ hCB hστ hsτ hV₁ hactV₁ hK' cK' cJ' Vφ₁ σφ sφ actVφ₁ hCB' hσφ hsφ hVφ₁
      hactVφ₁ H₀ hne μ h' comp app ih =>
    rintro ⟨hτ₀, -⟩ hh' j' V' fV' DV' actV' tV' τ' lτ' χ hχ m Y fY DY actY tY σ lσ ϑ hϑ
      m' Y' fY' DY' actY' tY' σ' lσ' ϑ' hϑ'
    haveI : IsIso h := isIso_of_isReducedPullback H₀ hτ₀
    cases τ' with
    | nil => exact hχ.elim
    | snoc τ'₀ K' d' hK'' cK'' cJ'' σ'' s'' act'' hCB'' hσ'' hs'' hV'' hact'' =>
      cases σ with
      | nil => exact hϑ.elim
      | snoc σ₀ Kσ dσ hKσ cKσ cJσ σσ sσ actσ hCBσ hσσ hsσ hYσ hactσ =>
        cases σ' with
        | nil => exact hϑ'.elim
        | snoc σ'₀ Kσ' dσ' hKσ' cKσ' cJσ' σσ' sσ' actσ' hCBσ' hσσ' hsσ' hYσ' hactσ' =>
          obtain ⟨hlχ, χ₀, hχ₀, hJχ, hχiso, hχc, hχs⟩ := hχ
          obtain ⟨hlϑ, ϑ₀, hϑ₀, hJϑ, hϑiso, hϑc, hϑs⟩ := hϑ
          obtain ⟨hlϑ', ϑ'₀, hϑ'₀, hJϑ', hϑ'iso, hϑ'c, hϑ's⟩ := hϑ'
          rw [Fin.init_snoc] at hχ₀ hϑ₀
          haveI : IsIso χ₀ := EqRel.isIso _ _ hχ₀
          obtain ⟨ψ₀, hψ₀, hcψ₀⟩ := ih hτ₀ inferInstance hχ₀ hϑ₀ hϑ'₀
          haveI : IsIso ϑ₀ := (CobordantSequence.isIso_of_followedThrough S l b τ₀ lτ₀ σ₀ _ ϑ₀ hϑ₀).1
          haveI := hχiso
          haveI := hϑiso
          haveI := hϑ'iso
          have hd := hK.pos
          have hψϑ : (ϑ' ≫ χ ≫ h' ≫ inv ϑ) ≫ ϑ = ϑ' ≫ χ ≫ h' := by simp
          refine ⟨ϑ' ≫ χ ≫ h' ≫ inv ϑ, ⟨?_, ψ₀, hψ₀, fun e => ?_, inferInstance, ?_, ?_⟩,
            hψϑ⟩
          · rw [hlϑ, hlϑ']
            simp only [← hlχ, Fin.snoc_last]
          · rw [← hJϑ e, ← hJϑ' e, ← hJχ e, weightedSectionIdeal_comap_of_smooth h K hd e]
            simp only [← Scheme.IdealSheafData.comap_comp]
            rw [hcψ₀]
          · rw [← cancel_mono ϑ₀]
            calc (ϑ' ≫ χ ≫ h' ≫ inv ϑ) ≫ σσ ≫ ϑ₀
                = ((ϑ' ≫ χ ≫ h' ≫ inv ϑ) ≫ ϑ) ≫ στ := by
                  rw [← hϑc]; simp only [Category.assoc]
              _ = ϑ' ≫ χ ≫ σφ ≫ h := by rw [hψϑ]; simp only [Category.assoc, comp]
              _ = (ϑ' ≫ σ'') ≫ χ₀ ≫ h := by rw [reassoc_of% hχc, Category.assoc]
              _ = σσ' ≫ ϑ'₀ ≫ χ₀ ≫ h := by rw [hϑ'c, Category.assoc]
              _ = (σσ' ≫ ψ₀) ≫ ϑ₀ := by rw [Category.assoc, hcψ₀]
          · rw [← hϑs, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hψϑ,
              Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
              CommRingCat.comp_apply, app, hχs, hϑ's]
  | @delete n V₀ fV₀ DV₀ actV₀ tV₀ τ₀ lτ₀ mφ Vφ₀ fVφ₀ DVφ₀ actVφ₀ tVφ₀ τφ₀ lτφ₀ h K d hK cK cJ
      V₁ στ sτ actV₁ hCB hστ hsτ hV₁ hactV₁ H₀ htop μ h' comp app ih =>
    rintro ⟨hτ₀, hne⟩
    haveI : IsIso h := isIso_of_isReducedPullback H₀ hτ₀
    exact absurd ((comap_eq_top_iff_of_isIso h K).1 htop) hne

end FollowedThroughEqual

/-- **Appending equal blocks to equal sequences.** Let `(S, l)` and `(S', l')` be cobordant
sequences with label families on the log smooth `B`-scheme `(W, D_W, f)`, with last stages `X` and
`X'`, and let `(S', l')` be equal to `(S, l)` through `φ : X' ⟶ X`. Let `(τ, l_τ)` be a labelled
cobordant sequence on `(X, D_X, f_X)`, let `(τ_φ, l_{τ_φ})` be the reduced pullback of `(τ, l_τ)`
along `φ`, and let `(τ', l_{τ'})` on `(X', D_{X'}, f_{X'})` be equal to `(τ_φ, l_{τ_φ})` through
`χ`. Let `b : ℕ`. If `(σ, l_σ)` is `(S, l)` followed by `(τ, l_τ)` with the labels `(b, λ)` through
`ϑ`, and `(σ', l_{σ'})` is `(S', l')` followed by `(τ', l_{τ'})` with the labels `(b, λ)` through
`ϑ'`, then `(σ', l_{σ'})` is equal to `(σ, l_σ)` through some isomorphism `ψ`. -/
@[mmp "prop_tzn1_al_general_case_cat_equal"]
public theorem CobordantSequence.exists_equalThrough_of_followedThrough {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    -- the sequence `(S, l)` on `W`, with last stage `X`
    {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
      (Over.mk (fX ≫ sB))}
    {s : Fin r → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW r X fX DX act s}
    {l : Fin r → Label}
    -- the sequence `(S', l')` on `W`, with last stage `X'`
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))}
    {s' : Fin n' → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n' X' fX' DX' act' s'}
    {l' : Fin n' → Label}
    -- `(S', l')` is equal to `(S, l)` through `φ`
    {φ : X' ⟶ X}
    (hφ : CobordantSequence.rec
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
      S l n' X' fX' DX' act' s' S' l' φ)
    -- the labelled block `(τ, lτ)` on `X`, with last stage `V`
    {j : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
      (Over.mk (fV ≫ sB))}
    {tV : Fin j → Γ(V, ⊤)} {τ : CobordantSequence sB DB fX DX j V fV DV actV tV}
    {lτ : Fin j → Label} (hlτ : τ.IsLabelling lτ)
    -- the reduced pullback `(τφ, lτφ)` of `(τ, lτ)` along `φ`, with last morphism `hV`
    {jφ : ℕ} {Vφ : Scheme.{u}} {fVφ : Vφ ⟶ B} {DVφ : Vφ.IdealSheafData}
    {actVφ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) jφ).X
      (Over.mk (fVφ ≫ sB))}
    {tVφ : Fin jφ → Γ(Vφ, ⊤)} {τφ : CobordantSequence sB DB fX' DX' jφ Vφ fVφ DVφ actVφ tVφ}
    {lτφ : Fin jφ → Label} {hV : Vφ ⟶ V} (hτφ : τ.IsReducedPullback φ lτ τφ lτφ hV)
    -- the block `(τ', lτ')` on `X'`, with last stage `V'`
    {j' : ℕ} {V' : Scheme.{u}} {fV' : V' ⟶ B} {DV' : V'.IdealSheafData}
    {actV' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j').X
      (Over.mk (fV' ≫ sB))}
    {tV' : Fin j' → Γ(V', ⊤)} {τ' : CobordantSequence sB DB fX' DX' j' V' fV' DV' actV' tV'}
    {lτ' : Fin j' → Label}
    -- `(τ', lτ')` is equal to `(τφ, lτφ)` through `χ`
    {χ : V' ⟶ Vφ}
    (hχ : CobordantSequence.rec
      (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
        ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
          (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB)))
          (t₂ : Fin n₂ → Γ(X₂, ⊤)),
          CobordantSequence sB DB fX' DX' n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
            (X₂ ⟶ X₁) → Prop)
      (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
        CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ X') → Prop)
          (fun _ φ ↦ φ = 𝟙 X')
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
      τφ lτφ j' V' fV' DV' actV' tV' τ' lτ' χ)
    (b : ℕ)
    -- the sequence `(σ, lσ)` on `W`, with last stage `Y`
    {m : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fY ≫ sB))}
    {tY : Fin m → Γ(Y, ⊤)} {σ : CobordantSequence sB DB f DW m Y fY DY actY tY}
    {lσ : Fin m → Label}
    -- `(σ, lσ)` is `(S, l)` followed by `(τ, lτ)` with the labels `(b, λ)` through `ϑ`
    {ϑ : Y ⟶ V}
    (hϑ : CobordantSequence.rec
      (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
        ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
          (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
            (Over.mk (fX' ≫ sB)))
          (t' : Fin n' → Γ(X', ⊤)),
          CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
            (X' ⟶ Xτ) → Prop)
      -- empty block: `(σ, lσ)` is equal to `(S, l)` through `ϑ`
      (fun _ _ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ ↦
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
          (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂
              φ ↦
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
          S l n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ)
      -- one more step of the block: label `(b, λ)`, centres, blow-downs and exceptional
      -- coordinates identified through `φ₀` and `φ`
      (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l' φ ↦
        CobordantSequence.rec
          (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
          (fun _ _ _ ↦ False)
          (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l' φ ↦
            l' (Fin.last m') =
                ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1, List.cons_ne_nil _ _⟩ ∧
            ∃ φ₀ : X'₀ ⟶ Xτ₀,
              ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
              (∀ e : ℤ,
                (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
              IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
          S' l' φ)
      τ lτ m Y fY DY actY tY σ lσ ϑ)
    -- the sequence `(σ', lσ')` on `W`, with last stage `Y'`
    {m' : ℕ} {Y' : Scheme.{u}} {fY' : Y' ⟶ B} {DY' : Y'.IdealSheafData}
    {actY' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
      (Over.mk (fY' ≫ sB))}
    {tY' : Fin m' → Γ(Y', ⊤)} {σ' : CobordantSequence sB DB f DW m' Y' fY' DY' actY' tY'}
    {lσ' : Fin m' → Label}
    -- `(σ', lσ')` is `(S', l')` followed by `(τ', lτ')` with the labels `(b, λ)` through `ϑ'`
    {ϑ' : Y' ⟶ V'}
    (hϑ' : CobordantSequence.rec
      (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
        ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
          (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
            (Over.mk (fX' ≫ sB)))
          (t' : Fin n' → Γ(X', ⊤)),
          CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
            (X' ⟶ Xτ) → Prop)
      -- empty block: `(σ', lσ')` is equal to `(S', l')` through `ϑ'`
      (fun _ _ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ ↦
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
          (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂
              φ ↦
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
          S' l' n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ)
      -- one more step of the block: label `(b, λ)`, centres, blow-downs and exceptional
      -- coordinates identified through `φ₀` and `φ`
      (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l' φ ↦
        CobordantSequence.rec
          (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
          (fun _ _ _ ↦ False)
          (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l' φ ↦
            l' (Fin.last m') =
                ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1, List.cons_ne_nil _ _⟩ ∧
            ∃ φ₀ : X'₀ ⟶ Xτ₀,
              ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
              (∀ e : ℤ,
                (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
              IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
          S' l' φ)
      τ' lτ' m' Y' fY' DY' actY' tY' σ' lσ' ϑ') :
    ∃ ψ : Y' ⟶ Y, IsIso ψ ∧
      -- `(σ', lσ')` is equal to `(σ, lσ)` through `ψ`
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
        σ lσ m' Y' fY' DY' actY' tY' σ' lσ' ψ := by
  haveI : IsIso φ := ReducedPullbackUnique.EqRel.isIso S S' hφ
  have hn := IdentityPullback.noUnitCentre_of_isLabelling hlτ
  haveI := FollowedThroughEqual.isIso_of_isReducedPullback hτφ hn
  obtain ⟨ψ, hψ, -⟩ :=
    FollowedThroughEqual.exists_eqRel_of_follow hφ b hτφ hn inferInstance hχ hϑ hϑ'
  exact ⟨ψ, ReducedPullbackUnique.EqRel.isIso σ σ' hψ, hψ⟩

end MMP

end
