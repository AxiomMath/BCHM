module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence.FlatDescent
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TransformPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling

/-!
# Order reductions descend along surjective étale morphisms

An order reduction of a marked ideal on a log smooth scheme can be checked after a surjective étale
base change. Precisely, consider a log smooth scheme `W` over a base `B`, with structure morphism
`f : W ⟶ B` and boundary `D_W`, and let `p : W̃ ⟶ W` be a surjective étale morphism, `W̃` carrying
the structure morphism `p ≫ f` and the boundary `p⁻¹(D_W)_red`. Let `(ℐ, a)` be a marked ideal on
`W` (`MarkedIdeal`) and `σ` a labelled cobordant sequence on `W` (`CobordantSequence.IsLabelling`).
If the reduced pullback `p^*σ` (`CobordantSequence.IsReducedPullback`) is an order reduction of
`(p^*ℐ, a)` (`MarkedIdeal.IsOrderReduction`), then `σ` is an order reduction of `(ℐ, a)`.

Write `W_0 = W, …, W_n` for the stages of `σ` and `K_i` for its centres. The reduced pullback
omits the indices whose pulled-back centre is the unit ideal. Since `p` is surjective and no
centre of `σ` is the unit ideal, no index is omitted, and `p^*σ` is the fibre-product pullback
with stages `P_i = W̃ ×_W W_i` and centres `K_i 𝒪_{P_i}`. The successive transforms of
`(p^*ℐ, a)` along `p^*σ` are the pullbacks of those of `(ℐ, a)` along `σ`, and the ideals of
sections commute with the pullback. Admissibility descends along the faithfully flat morphisms
`P_i ⟶ W_i`, and the support of the final transform on `W_n` has as preimage the support of the
final transform on `P_n`, which is empty.

## Main results

* `CobordantSequence.IsLabelling.isOrderReduction_of_isReducedPullback_of_etale`: an order
  reduction of `(p^*ℐ, a)` obtained as a reduced pullback along a surjective étale `p` descends to
  an order reduction of `(ℐ, a)`.

## Implementation notes

* The structure morphism and boundary of `W̃` are variables `f'`, `D_{W̃}` with the equations
  `p ≫ f = f'` and `(p⁻¹ D_W)_red = D_{W̃}`, so that the statement applies to any presentation of
  them. The boundary `p⁻¹(D_W)` is reduced since `p` is étale.
* The hypothesis "`p^*σ` is an order reduction of `(p^*ℐ, a)`" is a cobordant sequence `S'` on
  `W̃` with labels `l'` and last morphism `h` such that `IsReducedPullback p S l S' l' h`, and
  `S'` is an order reduction of the marked ideal `⟨ℐ.comap p, a⟩`.
* The base field is assumed of characteristic zero rather than equal to `ℂ`: this is the
  hypothesis under which reduced pullbacks along smooth morphisms are defined and supports pull
  back along them.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Every step of `S` is admissible for the running ideals of `(ℐ, a)`. -/
private def StepsAdm {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} :
    CobordantSequence sB DB f DW n X fX DX act s → W.IdealSheafData → ℕ → Prop
  | .nil _, _, _ => True
  | .snoc S K d _ _ _ _ _ _ _ _ _ _ _, ℐ, a =>
      StepsAdm S ℐ a ∧ IsAdmissibleFor K d (S.transform ℐ a) a

/-- No centre of `S` is the unit ideal. -/
private def NoTopCentres {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} :
    CobordantSequence sB DB f DW n X fX DX act s → Prop
  | .nil _ => True
  | .snoc S K _ _ _ _ _ _ _ _ _ _ _ _ => NoTopCentres S ∧ K ≠ ⊤

private theorem stepsAdm_of_isAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ℐ : W.IdealSheafData} {a : ℕ}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {ℐ' : X.IdealSheafData}
    (h : S.IsAdmissible ℐ a ℐ') : ℐ' = S.transform ℐ a ∧ StepsAdm S ℐ a := by
  induction h with
  | nil hW => exact ⟨rfl, trivial⟩
  | snoc h hadm ih =>
    obtain ⟨rfl, h2⟩ := ih
    exact ⟨rfl, h2, hadm⟩

private theorem isAdmissible_of_stepsAdm {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ℐ : W.IdealSheafData} {a : ℕ}
    (S : CobordantSequence sB DB f DW n X fX DX act s) (h : StepsAdm S ℐ a) :
    S.IsAdmissible ℐ a (S.transform ℐ a) := by
  induction S with
  | nil hW => exact CobordantSequence.IsAdmissible.nil hW
  | snoc S K d hK cK cW σ s act' icb sc ss hX' hact' ih =>
    exact CobordantSequence.IsAdmissible.snoc (ih h.1) h.2

private theorem noTopCentres_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (h : S.IsLabelling l) : NoTopCentres S := by
  induction h with
  | nil hW => trivial
  | snoc h hKtop μ hμ ih => exact ⟨ih, hKtop⟩

section Aux

open Limits

variable {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W}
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
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}

private theorem radical_comap_of_isIso' {X Y : Scheme.{u}} (I : Y.IdealSheafData) (φ : X ⟶ Y)
    [IsIso φ] : I.radical.comap φ = (I.comap φ).radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.radical_ideal,
    Ideal.comap_radical]

private theorem isIso_lift_id_one {C : Type*} [Category C] [CartesianMonoidalCategory C] (Z E : C)
    [MonObj E] (hE : IsIso (toUnit E)) :
    IsIso (lift (𝟙 Z) (toUnit Z ≫ MonObj.one (X := E))) := by
  have key : ∀ (T : C) (a b : T ⟶ E), a = b := fun T a b => by
    rw [← cancel_mono (toUnit E)]
    exact toUnit_unique _ _
  refine ⟨⟨fst Z E, by simp, ?_⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simpa using key _ _ _

private theorem stage_aux {Zo E : Over (Spec (.of k))} [MonObj E] (hE : IsIso (toUnit E))
    {P X : Scheme.{u}} (α : (Zo ⊗ E).left ≅ P) (q : P ⟶ X) [Smooth q] [Surjective q]
    (h : Zo.left ⟶ X)
    (hlift : (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left ≫ α.hom ≫ q = h) :
    Smooth h ∧ Surjective h ∧ ∀ (D : X.IdealSheafData) (D' : Zo.left.IdealSheafData),
      (D.comap q).radical.comap α.hom = D'.comap (fst Zo E).left → (D.comap h).radical = D' := by
  haveI := isIso_lift_id_one Zo E hE
  haveI : IsIso (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left := inferInstance
  haveI : IsIso ((lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left ≫ α.hom) := inferInstance
  have hfst : (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left ≫ (fst Zo E).left = 𝟙 _ := by
    rw [← Over.comp_left]; simp
  subst hlift
  refine ⟨inferInstance, inferInstance, fun D D' hD => ?_⟩
  set ι := (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left with hιdef
  calc (D.comap (ι ≫ α.hom ≫ q)).radical
      = ((D.comap q).comap (ι ≫ α.hom)).radical := by
        rw [← Category.assoc, Scheme.IdealSheafData.comap_comp]
    _ = (D.comap q).radical.comap (ι ≫ α.hom) := (radical_comap_of_isIso' _ _).symm
    _ = ((D.comap q).radical.comap α.hom).comap ι := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = (D'.comap (fst Zo E).left).comap ι := by rw [hD]
    _ = D'.comap (ι ≫ (fst Zo E).left) := by rw [Scheme.IdealSheafData.comap_comp]
    _ = D' := by rw [hfst, Scheme.IdealSheafData.comap_id]

/-- At a stage of a reduced pullback in which no index has been deleted, the last morphism `h` is
smooth and surjective, and it carries the boundary and the structure morphism of `Z` to those of
`X`. -/
private theorem stage_props [Smooth g] [Surjective g]
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (hmn : m = n) :
    Smooth h ∧ Surjective h ∧ (DX.comap h).radical = DZ ∧ h ≫ fX = fZ := by
  subst hmn
  obtain ⟨P, q, p, hP⟩ : ∃ (P : Scheme.{u}) (q : P ⟶ X) (p : P ⟶ Y),
      IsPullback q p
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g :=
    ⟨_, _, _, IsPullback.of_hasPullback _ g⟩
  obtain ⟨hfZ, e, hme, κ, δ, α, -, -, -, -, hp, hq, hlift, hbd, -⟩ :=
    H.exists_iso_pullback_of_smooth q p hP
  obtain rfl : e = 0 := by omega
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hP.flip inferInstance
  haveI : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) hP.flip inferInstance
  have hE : IsIso (toUnit (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) 0).X) :=
    ⟨⟨𝟙 _, toUnit_unique _ _, toUnit_unique _ _⟩⟩
  obtain ⟨hs, hsurj, hbdry⟩ := stage_aux hE α q h hlift
  exact ⟨hs, hsurj, hbdry _ _ hbd, hfZ⟩

private theorem comap_eq_top_iff_of_surjective {X Z : Scheme.{u}} (h : Z ⟶ X) [Flat h]
    [Surjective h] {K : X.IdealSheafData} : K.comap h = ⊤ → K = ⊤ := fun hK => by
  rw [eq_top_iff]
  refine MMP.Resolution.Kollar.le_of_comap_le_of_flat_of_surjective h ?_
  rw [Scheme.IdealSheafData.comap_top, hK]

/-- No index is deleted in the reduced pullback of a labelled sequence along a smooth surjective
morphism. -/
private theorem m_eq_n [Smooth g] [Surjective g]
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (hNT : NoTopCentres S) : m = n := by
  induction H with
  | nil hW hY => rfl
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    obtain ⟨hNT₀, hKne⟩ := hNT
    have := ih hNT₀
    omega
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    exfalso
    obtain ⟨hNT₀, hKne⟩ := hNT
    obtain ⟨hs, hsurj, -, -⟩ := stage_props H (ih hNT₀)
    haveI := hs
    haveI := hsurj
    exact hKne (comap_eq_top_iff_of_surjective h comap_eq_top)

/-- The last stage of a cobordant sequence is log smooth. -/
private theorem seq_isLogSmoothOver {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- The transform along the reduced pullback is the pullback of the transform, and every step of
`S` is admissible. -/
private theorem main_aux [Smooth g] [Surjective g] {I : W.IdealSheafData} {a : ℕ}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (hNT : NoTopCentres S)
    (hA : StepsAdm S' (I.comap g) a) :
    StepsAdm S I a ∧ S'.transform (I.comap g) a = (S.transform I a).comap h := by
  induction H with
  | nil hW hY => exact ⟨trivial, rfl⟩
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    obtain ⟨hNT₀, hKne⟩ := hNT
    obtain ⟨hA₀, hadm'⟩ := hA
    obtain ⟨hS₀, E⟩ := ih hNT₀ hA₀
    obtain ⟨hs, hsurj, -, -⟩ := stage_props H (m_eq_n H hNT₀)
    haveI := hs
    haveI := hsurj
    obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
    obtain ⟨instG', -, hσ'⟩ := isCobordantBlowup'
    have hadm : IsAdmissibleFor K d (S.transform I a) a := by
      change S.transform I a ≤ weightedSectionIdeal K d a
      refine MMP.Resolution.Kollar.le_of_comap_le_of_flat_of_surjective h ?_
      rw [← weightedSectionIdeal_comap_of_smooth h K hK.pos a, ← E]
      exact hadm'
    refine ⟨⟨hS₀, hadm⟩, ?_⟩
    have hD := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ a
    have hle := hσ.comap_le_ofIdealTop_span_pow hadm
    have hY := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ' a
    show cobordantControlledTransform σ' s' (S'.transform (I.comap g) a) a =
      (cobordantControlledTransform σ s (S.transform I a) a).comap h'
    rw [E]
    exact MarkedIdeal.comap_cobordantControlledTransform_of_appTop_eq σ s _ a hD hle σ' s' hY h h'
      comp_σ appTop_s
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    exfalso
    obtain ⟨hNT₀, hKne⟩ := hNT
    obtain ⟨hs, hsurj, -, -⟩ := stage_props H (m_eq_n H hNT₀)
    haveI := hs
    haveI := hsurj
    exact hKne (comap_eq_top_iff_of_surjective h comap_eq_top)

end Aux

/-- **Order reductions descend along surjective étale morphisms.** Let `p : W̃ ⟶ W` be a
surjective étale morphism, `W̃` having the structure morphism `p ≫ f` and the boundary
`p⁻¹(D_W)_red`, let `𝔞 = (ℐ, a)` be a marked ideal on `W` and `(S, l)` a labelled cobordant
sequence on `W`. If the reduced pullback `(S', l')` of `(S, l)` along `p` is an order reduction of
`(p^*ℐ, a)`, then `S` is an order reduction of `(ℐ, a)`. -/
@[mmp "lem_tzn1_al_order_reduction_descends"]
public theorem CobordantSequence.IsLabelling.isOrderReduction_of_isReducedPullback_of_etale
    {k : Type u} [Field k] [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B}
    {DW' : W'.IdealSheafData} (p : W' ⟶ W) [Etale p] [Surjective p]
    (hf : p ≫ f = f') (hD : (DW.comap p).radical = DW')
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
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB DB f' DW' m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} (hpb : S.IsReducedPullback p l S' l' h)
    (𝔞 : MarkedIdeal W) (hS' : MarkedIdeal.IsOrderReduction ⟨𝔞.I.comap p, 𝔞.m⟩ S') :
    𝔞.IsOrderReduction S := by
  subst hf hD
  have hNT := noTopCentres_of_isLabelling hl
  obtain ⟨ℐ', hℐ'⟩ := hS'.1
  have hℐ'' : S'.IsAdmissible (𝔞.I.comap p) 𝔞.m ℐ' := hℐ'
  obtain ⟨hℐeq, hA⟩ := stepsAdm_of_isAdmissible hℐ''
  obtain ⟨hSA, E⟩ := main_aux hpb hNT hA
  obtain ⟨hs, hsurj, hbd, hfZ⟩ := stage_props hpb (m_eq_n hpb hNT)
  haveI := hs
  haveI := hsurj
  refine ⟨⟨_, isAdmissible_of_stepsAdm S hSA⟩, ?_⟩
  have hX := seq_isLogSmoothOver S
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := hsurj.surj x
  have h1 := hX.logOrder_comap_of_smooth h (S.transform 𝔞.I 𝔞.m) z
  rw [hbd, hfZ, ← E] at h1
  have h2 : z ∈ MarkedIdeal.logSupport fZ DZ ⟨S'.transform (𝔞.I.comap p) 𝔞.m, 𝔞.m⟩ := by
    show (𝔞.m : ℕ∞) ≤ logOrder fZ DZ (S'.transform (𝔞.I.comap p) 𝔞.m) z
    rw [h1]
    exact hx
  have h3 := hS'.2
  have h4 : (MarkedIdeal.transform ⟨𝔞.I.comap p, 𝔞.m⟩ S').logSupport fZ DZ = ∅ := h3
  have h5 : z ∈ (MarkedIdeal.transform ⟨𝔞.I.comap p, 𝔞.m⟩ S').logSupport fZ DZ := h2
  rw [h4] at h5
  exact h5

end MMP

end
