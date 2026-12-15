module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Replace
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.TransformEqual
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Admissible
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.StageIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.IsoInvariants
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.AppendEqualBlocks
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.BlowupEqual
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# Runs of the general construction are unique

Let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor k n true`),
`(W, D_W, f)` a log smooth `B`-scheme and `𝔞 = (ℐ, a)` a marked ideal on `W` with `a ≥ 1` and `ℐ`
logarithmically clean. The general construction `𝓖(𝓜')` (`generalConstruction`) is described by its
runs. An *initial part up to a stage after `k` blocks* is a chain `σ_0, …, σ_k` of labelled
cobordant sequences on `W`: `σ_0` is the outcome of Step 1, and for `i < k` the running transform
`ℐ_i` is balanced, the *number* `b_i = sup_{W_i} logord(ℐ_i^cln)` of the stage `i` is a natural
number `≥ a`, the equivariant value `τ_i = 𝓜'^{T_i}(W_i, ℐ_i^cln, b_i)` is a sequence, and
`σ_{i+1}` is `σ_i` followed by `τ_i` with the labels `(b_i, λ)`. A *run with `N` blocks and outcome
`ρ`* is an initial part `σ_0, …, σ_N` with `ℐ_N` balanced and `b_N < a`, where `ρ = σ_N` if
`ℳ(ℐ_N) = 𝒪`, and `ρ` is `σ_N` followed by a blow-up of `𝒲(ℐ_N, a)` with label `(0)` (up to
sections) otherwise. Then:

* (i) two initial parts up to stages after `k` blocks agree up to equality of labelled sequences:
  for every `i ≤ k`, `σ'_i` is equal to `σ_i` through some `φ_i`, `ℐ'_i = φ_i^* ℐ_i`, and the
  numbers of the stages `i` are equal;
* (ii) if `σ_0, …, σ_N` is a run and `σ'_0, …, σ'_k` an initial part up to a stage after `k`
  blocks, then `k ≤ N`, and `k < N` if the number of the stage `k` of `σ'` is `≥ a`;
* (iii) any two runs have the same number of blocks, and their outcomes are equal labelled
  sequences through an isomorphism of their last stages.

## Main results

* `IsLogOrderReductionFunctor.generalConstruction_runs_unique`: the three statements (i), (ii),
  (iii) above.

## Implementation notes

* The comparisons `LEqAt`, `Cat` and `Blow` of labelled sequences, and the conjuncts of a run, are
  those of `generalConstruction`; the predicate `Stage k σ` of an initial part up to a stage after
  `k` blocks is the one of `generalConstruction_stage_update_of_equalThrough`, and `Run N σ ρ` adds
  the conjuncts of `generalConstruction` for the stopping stage `N` and Step 3.
* The number of a stage is the supremum in `ℕ∞` of the logarithmic order of the clean part of the
  running transform; it is `0` on the empty scheme.
* Of the hypothesis `(W, ℐ, a) ∈ 𝒞_n` only the log smoothness of `W` and `a ≥ 1` are assumed; that
  the base is SNC, the bound `n` on the relative logarithmic dimensions and `n ≥ 0` are not used.
  The base field is algebraically closed of characteristic zero, in place of `ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section RunsUniqueAux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- Two labelled sequences equal through some `φ` have the same length. -/
private theorem ru_length {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (GSTor k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ (l₁ : Fin n₁ → Label) {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B}
      {DX₂ : X₂.IdealSheafData} {act₂ : ModObj (GSTor k n₂).X (Over.mk (fX₂ ≫ sB))}
      {t₂ : Fin n₂ → Γ(X₂, ⊤)} (S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂)
      (l₂ : Fin n₂ → Label) (φ : X₂ ⟶ X₁), GSLEq S₁ l₁ S₂ l₂ φ → n₁ = n₂ := by
  induction S₁ with
  | nil hW =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ h
    cases S₂ with
    | nil => rfl
    | snoc => exact h.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ h
    cases S₂ with
    | nil => exact h.elim
    | snoc =>
      obtain ⟨-, φ₀, h₀, -⟩ := h
      exact congrArg Nat.succ (ih _ _ _ φ₀ h₀)

/-- The invariants of the running transform at a stage are transported along the identification
of two equal labelled sequences. -/
private theorem ru_invariants [CharZero k] (𝔞 : MarkedIdeal W)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act t) (l : Fin n → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t') (l' : Fin n' → Label)
    (φ : X' ⟶ X) (hφ : GSLEq S l S' l' φ) (hadm : 𝔞.IsAdmissible S) :
    (𝔞.transform S').I = (𝔞.transform S).I.comap φ ∧
    cleanPart sB fX' DX' (𝔞.transform S').I =
      (cleanPart sB fX DX (𝔞.transform S).I).comap φ ∧
    (⨆ w : X', logOrder fX' DX' (cleanPart sB fX' DX' (𝔞.transform S').I) w) =
      ⨆ w : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) w ∧
    monomialSaturation sB fX' DX' (𝔞.transform S').I =
      (monomialSaturation sB fX DX (𝔞.transform S).I).comap φ ∧
    (∀ (K : X.IdealSheafData) (d : ℕ), 0 < d → ∀ e : ℤ,
      weightedSectionIdeal (K.comap φ) d e = (weightedSectionIdeal K d e).comap φ) ∧
    IsIso φ := by
  have hn := ru_length S l S' l' φ hφ
  subst hn
  obtain ⟨-, hf, hD, hiso, α, hα, -⟩ :=
    CobordantSequence.exists_isModHom_of_equalThrough S l S' l' φ hφ
  subst hα
  haveI : IsIso ((Over.forget (Spec (.of k))).map α) := hiso
  haveI : IsIso α := isIso_of_reflects_iso α (Over.forget _)
  have hX := gs_isLogSmoothOver S
  have htr := ((MarkedIdeal.isAdmissible_and_transform_of_equalThrough 𝔞).1 S l S' l' α.left
    hφ).2 hadm
  obtain ⟨-, -, hM, -, -, hcl, -, hsec, -⟩ :=
    hX.invariants_comap_of_isIso α hf hD (𝔞.transform S).I
  obtain ⟨-, hsup, -⟩ :=
    hX.invariants_comap_of_isIso α hf hD (cleanPart sB fX DX (𝔞.transform S).I)
  refine ⟨htr, ?_, ?_, ?_, hsec, hiso⟩
  · rw [htr, hcl]
  · rw [htr, hcl, hsup]
  · rw [htr, hM]

/-- Equality of labelled sequences to a fixed sequence is transported along an equality of
labelled cobordant sequences on the same base. -/
private theorem ru_transport {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (GSTor k m₁).X (Over.mk (fZ₁ ≫ sB))} {t₁ : Fin m₁ → Γ(Z₁, ⊤)}
    (S₁ : CobordantSequence sB DB fX' DX' m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁) (l₁ : Fin m₁ → Label)
    {τ' τ'' : Σ (m₀ : ℕ) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ B) (D₀ : X₀.IdealSheafData)
      (a₀ : ModObj (GSTor k m₀).X (Over.mk (f₀ ≫ sB))) (s₀ : Fin m₀ → Γ(X₀, ⊤)),
      {p : CobordantSequence sB DB fX' DX' m₀ X₀ f₀ D₀ a₀ s₀ × (Fin m₀ → Label) //
        p.1.IsLabelling p.2}} (he : τ' = τ'') (χ : τ''.2.1 ⟶ Z₁)
    (hχ : GSLEq (W := X') (f := fX') (DW := DX') S₁ l₁ τ''.2.2.2.2.2.2.1.1
      τ''.2.2.2.2.2.2.1.2 χ) :
    ∃ χ' : τ'.2.1 ⟶ Z₁, GSLEq (W := X') (f := fX') (DW := DX') S₁ l₁
      τ'.2.2.2.2.2.2.1.1 τ'.2.2.2.2.2.2.1.2 χ' := by
  subst he
  exact ⟨χ, hχ⟩

/-- The last part of a block of Step 2: appending to the equal sequences `S`, `S'` a block `τ`
and a block `τ'` equal to a reduced pullback of `τ` gives equal sequences. -/
private theorem ru_tail
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
    {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k m').X (Over.mk (fX' ≫ sB))} {t' : Fin m' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW m' X' fX' DX' act' t') (l' : Fin m' → Label)
    (φ : X' ⟶ X) (hφ : GSLEq S l S' l' φ) (b : ℕ) (T : GSSigma sB DB f DW)
    (τ : Σ (m₀ : ℕ) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ B) (D₀ : X₀.IdealSheafData)
      (a₀ : ModObj (GSTor k m₀).X (Over.mk (f₀ ≫ sB))) (s₀ : Fin m₀ → Γ(X₀, ⊤)),
      {p : CobordantSequence sB DB fX DX m₀ X₀ f₀ D₀ a₀ s₀ × (Fin m₀ → Label) //
        p.1.IsLabelling p.2})
    (ϑ : T.2.1 ⟶ τ.2.1)
    (hT : GSCat S l b τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2 T.2.2.2.2.2.2.1.1
      T.2.2.2.2.2.2.1.2 ϑ)
    (T' : GSSigma sB DB f DW)
    (τ' : Σ (m₀ : ℕ) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ B) (D₀ : X₀.IdealSheafData)
      (a₀ : ModObj (GSTor k m₀).X (Over.mk (f₀ ≫ sB))) (s₀ : Fin m₀ → Γ(X₀, ⊤)),
      {p : CobordantSequence sB DB fX' DX' m₀ X₀ f₀ D₀ a₀ s₀ × (Fin m₀ → Label) //
        p.1.IsLabelling p.2})
    (ϑ' : T'.2.1 ⟶ τ'.2.1)
    (hT' : GSCat S' l' b τ'.2.2.2.2.2.2.1.1 τ'.2.2.2.2.2.2.1.2 T'.2.2.2.2.2.2.1.1
      T'.2.2.2.2.2.2.1.2 ϑ')
    {m₂ : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (GSTor k m₂).X (Over.mk (fZ ≫ sB))} {tZ : Fin m₂ → Γ(Z, ⊤)}
    (S₂ : CobordantSequence sB DB fX' DX' m₂ Z fZ DZ actZ tZ) (l₂ : Fin m₂ → Label)
    (hl₂ : S₂.IsLabelling l₂)
    (he : τ' = ⟨m₂, Z, fZ, DZ, actZ, tZ, ⟨(S₂, l₂), hl₂⟩⟩)
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (GSTor k m₁).X (Over.mk (fZ₁ ≫ sB))} {t₁ : Fin m₁ → Γ(Z₁, ⊤)}
    (S₁ : CobordantSequence sB DB fX' DX' m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁) (l₁ : Fin m₁ → Label)
    (h₁ : Z₁ ⟶ τ.2.1) (χ : Z ⟶ Z₁)
    (hRP : τ.2.2.2.2.2.2.1.1.IsReducedPullback φ τ.2.2.2.2.2.2.1.2 S₁ l₁ h₁)
    (hχ : GSLEq (W := X') (f := fX') (DW := DX') S₁ l₁ S₂ l₂ χ) :
    ∃ ψ : T'.2.1 ⟶ T.2.1,
      GSLEq T.2.2.2.2.2.2.1.1 T.2.2.2.2.2.2.1.2 T'.2.2.2.2.2.2.1.1 T'.2.2.2.2.2.2.1.2 ψ :=
  (ru_transport S₁ l₁ he χ hχ).elim fun χ' hχ' =>
    (CobordantSequence.exists_equalThrough_of_followedThrough (S := S) (l := l) (S' := S')
    (l' := l') (φ := φ) hφ (τ := τ.2.2.2.2.2.2.1.1) (lτ := τ.2.2.2.2.2.2.1.2)
    τ.2.2.2.2.2.2.2 (τφ := S₁) (lτφ := l₁) (hV := h₁) hRP (τ' := τ'.2.2.2.2.2.2.1.1)
    (lτ' := τ'.2.2.2.2.2.2.1.2) (χ := χ') hχ' b
    (σ := T.2.2.2.2.2.2.1.1) (lσ := T.2.2.2.2.2.2.1.2) (ϑ := ϑ) hT
    (σ' := T'.2.2.2.2.2.2.1.1) (lσ' := T'.2.2.2.2.2.2.1.2) (ϑ' := ϑ') hT').imp
    fun _ h' => h'.2

/-- One block of Step 2: if the stages `S` and `S'` are equal through `φ` and the next stages
`T`, `T'` are `S`, `S'` followed by the equivariant values of the clean parts of their running
transforms, then `T'` is equal to `T`. -/
private theorem ru_step [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
    {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k m').X (Over.mk (fX' ≫ sB))} {t' : Fin m' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW m' X' fX' DX' act' t') (l' : Fin m' → Label)
    (φ : X' ⟶ X) (hφ : GSLEq S l S' l' φ) (hadm : 𝔞.IsAdmissible S)
    (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I)
    (hst : (𝔞.transform S).I.comap act.smul.left =
      (𝔞.transform S).I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    {b : ℕ}
    (hb : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) w) = b)
    (hab : 𝔞.m ≤ b) (T : GSSigma sB DB f DW)
    (τ : Σ (m₀ : ℕ) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ B) (D₀ : X₀.IdealSheafData)
      (a₀ : ModObj (GSTor k m₀).X (Over.mk (f₀ ≫ sB))) (s₀ : Fin m₀ → Γ(X₀, ⊤)),
      {p : CobordantSequence sB DB fX DX m₀ X₀ f₀ D₀ a₀ s₀ × (Fin m₀ → Label) //
        p.1.IsLabelling p.2})
    (hτ : @equivariantValue k _ n true M' B X sB DB fX DX (GSTor k m).X _ act
      ⟨cleanPart sB fX DX (𝔞.transform S).I, b⟩ = some τ)
    (ϑ : T.2.1 ⟶ τ.2.1)
    (hT : GSCat S l b τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2 T.2.2.2.2.2.2.1.1
      T.2.2.2.2.2.2.1.2 ϑ)
    {b' : ℕ}
    (hb' : (⨆ w : X', logOrder fX' DX' (cleanPart sB fX' DX' (𝔞.transform S').I) w) = b')
    (T' : GSSigma sB DB f DW)
    (τ' : Σ (m₀ : ℕ) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ B) (D₀ : X₀.IdealSheafData)
      (a₀ : ModObj (GSTor k m₀).X (Over.mk (f₀ ≫ sB))) (s₀ : Fin m₀ → Γ(X₀, ⊤)),
      {p : CobordantSequence sB DB fX' DX' m₀ X₀ f₀ D₀ a₀ s₀ × (Fin m₀ → Label) //
        p.1.IsLabelling p.2})
    (hτ' : @equivariantValue k _ n true M' B X' sB DB fX' DX' (GSTor k m').X _ act'
      ⟨cleanPart sB fX' DX' (𝔞.transform S').I, b'⟩ = some τ')
    (ϑ' : T'.2.1 ⟶ τ'.2.1)
    (hT' : GSCat S' l' b' τ'.2.2.2.2.2.2.1.1 τ'.2.2.2.2.2.2.1.2 T'.2.2.2.2.2.2.1.1
      T'.2.2.2.2.2.2.1.2 ϑ') :
    ∃ ψ : T'.2.1 ⟶ T.2.1,
      GSLEq T.2.2.2.2.2.2.1.1 T.2.2.2.2.2.2.1.2 T'.2.2.2.2.2.2.1.1 T'.2.2.2.2.2.2.1.2 ψ := by
  have hm := ru_length S l S' l' φ hφ
  subst hm
  have hinv := ru_invariants 𝔞 S l S' l' φ hφ hadm
  have hbb : b = b' := by
    have h : ((b : ℕ) : ℕ∞) = (b' : ℕ∞) := by rw [← hb', ← hb]; exact hinv.2.2.1.symm
    exact_mod_cast h
  subst hbb
  have hmh := CobordantSequence.exists_isModHom_of_equalThrough S l S' l' φ hφ
  refine hmh.2.2.2.2.elim fun α hαm => ?_
  have hf : α.left ≫ fX = fX' := hαm.1 ▸ hmh.2.1
  have hD : DX.comap α.left = DX' := hαm.1 ▸ hmh.2.2.1
  have hφ' : GSLEq S l S' l' α.left := hαm.1 ▸ hφ
  have hcl : cleanPart sB fX' DX' (𝔞.transform S').I =
      (cleanPart sB fX DX (𝔞.transform S).I).comap α.left := hαm.1 ▸ hinv.2.1
  have hiso : IsIso α.left := hαm.1 ▸ hmh.2.2.2.1
  haveI : IsIso ((Over.forget (Spec (.of k))).map α) := hiso
  haveI : IsIso α := isIso_of_reflects_iso α (Over.forget _)
  have hX := gs_isLogSmoothOver S
  have hX' := gs_isLogSmoothOver S'
  have hact := gs_isLogAction S
  have hact' := gs_isLogAction S'
  have hcln : (cleanPart sB fX DX (𝔞.transform S).I).comap
        (ModObj.smul (M := (GSTor k m).X) (X := Over.mk (fX ≫ sB))).left =
      (cleanPart sB fX DX (𝔞.transform S).I).comap
        (snd (GSTor k m).X (Over.mk (fX ≫ sB))).left := by
    letI : GrpObj (GSTor k m).X := torusGrp k m
    haveI : Smooth (GSTor k m).X.hom := smooth_torusMon k m
    exact comap_smul_cleanPart_eq_comap_snd hX (GSTor k m).X hact hbal hst
  have hval := @equivariantValue_comap_eq_some_of_isIso k _ _ n true M' hM' B X X' sB DB fX DX
    fX' DX' hX hX' (GSTor k m).X _ act act' hact hact' α _ hαm.2 hf hD
    ⟨cleanPart sB fX DX (𝔞.transform S).I, b⟩ (ha.trans hab) hcln
    τ.1 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2.1 τ.2.2.2.2.2.1 τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2
    τ.2.2.2.2.2.2.2 hτ
  refine hval.elim fun m₂ h => h.elim fun Z h => h.elim fun fZ h => h.elim fun DZ h =>
    h.elim fun actZ h => h.elim fun tZ h => h.elim fun S₂ h => h.elim fun l₂ h =>
    h.elim fun hl₂ h => ?_
  have hv : @equivariantValue k _ n true M' B X' sB DB fX' DX' (GSTor k m).X _ act'
      ⟨cleanPart sB fX' DX' (𝔞.transform S').I, b⟩ =
        some ⟨m₂, Z, fZ, DZ, actZ, tZ, ⟨(S₂, l₂), hl₂⟩⟩ := by
    rewrite [hcl]
    exact h.1
  have he := Option.some.inj (hτ'.symm.trans hv)
  refine h.2.elim fun m₁ h => h.elim fun Z₁ h => h.elim fun fZ₁ h => h.elim fun DZ₁ h =>
    h.elim fun actZ₁ h => h.elim fun t₁ h => h.elim fun S₁ h => h.elim fun l₁ h =>
    h.elim fun h₁ h => h.elim fun χ h => ?_
  exact ru_tail S l S' l' α.left hφ' b T τ ϑ hT T' τ' ϑ' hT' S₂ l₂ hl₂ he S₁ l₁ h₁ χ h.1 h.2

/-- Step 1: two initial parts of runs of the general construction start with equal labelled
sequences. -/
private theorem ru_base (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W)
    (σ₀ σ₀' : GSSigma sB DB f DW)
    (h₀ : monomialSaturation sB f DW 𝔞.I = ⊤ →
      σ₀ = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0, ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩)
    (h₀' : monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
      GSBlow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
        (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩
        σ₀.2.2.2.2.2.2.1.1 σ₀.2.2.2.2.2.2.1.2)
    (h₁ : monomialSaturation sB f DW 𝔞.I = ⊤ →
      σ₀' = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0, ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩)
    (h₁' : monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
      GSBlow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
        (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩
        σ₀'.2.2.2.2.2.2.1.1 σ₀'.2.2.2.2.2.2.1.2) :
    ∃ φ : σ₀'.2.1 ⟶ σ₀.2.1,
      GSLEq σ₀.2.2.2.2.2.2.1.1 σ₀.2.2.2.2.2.2.1.2 σ₀'.2.2.2.2.2.2.1.1 σ₀'.2.2.2.2.2.2.1.2 φ := by
  by_cases hM : monomialSaturation sB f DW 𝔞.I = ⊤
  · have e := h₀ hM
    have e' := h₁ hM
    subst e e'
    exact ⟨𝟙 W, rfl⟩
  · exact CobordantSequence.exists_equalThrough_of_followedByBlowup (S := .nil hW)
      (l := Fin.elim0) (S' := .nil hW) (l' := Fin.elim0) (φ := 𝟙 W) rfl
      (K := (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I)
      (d := (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m)
      (K' := (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I)
      (d' := (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m)
      (fun _ ↦ Scheme.IdealSheafData.comap_id _) ⟨[⊤], List.cons_ne_nil _ _⟩
      (ρ := σ₀.2.2.2.2.2.2.1.1) (lρ := σ₀.2.2.2.2.2.2.1.2) (h₀' hM)
      (ρ' := σ₀'.2.2.2.2.2.2.1.1) (lρ' := σ₀'.2.2.2.2.2.2.1.2) (h₁' hM)

/-- An ideal sheaf whose pullback along an isomorphism is the unit ideal is the unit ideal. -/
private theorem ru_eq_top_of_comap {X Y : Scheme.{u}} (φ : X ⟶ Y) [IsIso φ]
    {I : Y.IdealSheafData} (h : I.comap φ = ⊤) : I = ⊤ := by
  have e : (I.comap φ).comap (inv φ) = I := by
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [← e, h, Scheme.IdealSheafData.comap_top]

/-- Transport of a relation between labelled sequences along equalities of both sides. -/
private theorem ru_subst {P : ∀ S S' : GSSigma sB DB f DW, (S'.2.1 ⟶ S.2.1) → Prop}
    {ρ ρ' S S' : GSSigma sB DB f DW} (e : ρ = S) (e' : ρ' = S')
    (h : ∃ ψ : S'.2.1 ⟶ S.2.1, IsIso ψ ∧ P S S' ψ) :
    ∃ ψ : ρ'.2.1 ⟶ ρ.2.1, IsIso ψ ∧ P ρ ρ' ψ := by
  subst e e'
  exact h

end RunsUniqueAux

set_option maxHeartbeats 1000000 in
/-- **Runs of the general construction are unique.** Let `M'` be an order reduction functor on
`𝒞_n^max` over an algebraically closed field of characteristic zero, `(W, D_W, f)` a log smooth
`B`-scheme and `𝔞 = (ℐ, a)` a marked ideal on `W` with `a ≥ 1` and `ℐ` log clean.

1. If `σ` and `σ'` are initial parts of runs of `𝓖(M')` up to stages after `k` blocks, then for
   every `i ≤ k`, `σ' i` is equal to `σ i` through some `φ_i`, the running transforms satisfy
   `ℐ'_i = φ_i^* ℐ_i`, and the numbers of the stages `i` are equal.
2. If `σ` is a run with `N` blocks and `σ'` an initial part up to a stage after `k` blocks, then
   `k ≤ N`, and `k < N` if the number of the stage `k` of `σ'` is `≥ a`.
3. If `ρ` and `ρ'` are outcomes of runs with `N` and `N'` blocks, then `N = N'` and `ρ'` is equal
   to `ρ` through some isomorphism of their last stages. -/
@[mmp "prop_tzn1_al_general_case_unique"]
public theorem IsLogOrderReductionFunctor.generalConstruction_runs_unique
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W}
    (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I) :
    -- equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `W`, through the
    -- identification `φ` of their last stages
    let LEqAt : ∀ {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
        {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
          (Over.mk (fX₁ ≫ sB))}
        {t₁ : Fin n₁ → Γ(X₁, ⊤)},
        CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁ → (Fin n₁ → Label) →
        ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
          {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB))}
          {t₂ : Fin n₂ → Γ(X₂, ⊤)},
        CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop :=
      fun {_ _ _ _ _ _} S₁ l₁ {n₂ X₂ fX₂ DX₂ act₂ t₂} S₂ l₂ φ ↦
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
          S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ
    -- `σ` is `(S₁, l₁)` followed by the block `(τ, lτ)` on its last stage, each label `λ` of `τ`
    -- being replaced by `(b, λ)`
    let Cat : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) → ℕ →
        ∀ {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
          {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
            (Over.mk (fXτ ≫ sB))}
          {tτ : Fin j → Γ(Xτ, ⊤)},
        CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ → (Fin j → Label) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {_ _ _ _ _ _} S₁ l₁ b {_ Xτ _ _ _ _} τ lτ σ ↦
        ∃ φ : σ.2.1 ⟶ Xτ,
          CobordantSequence.rec
            (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
              ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
                (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
                  (Over.mk (fX' ≫ sB)))
                (t' : Fin n' → Γ(X', ⊤)),
                CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
                  (X' ⟶ Xτ) → Prop)
            (fun _ _ _ _ _ _ _ _ S' l' φ ↦ LEqAt S₁ l₁ S' l' φ)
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
            τ lτ σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2.1 σ.2.2.2.2.2.2.1.1
            σ.2.2.2.2.2.2.1.2 φ
    -- `σ` is `(S, l)` followed by one cobordant blow-up along the centre `K^{1/d}`, with label `μ`
    let Blow : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) →
        X.IdealSheafData → ℕ → Label →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {_ X _ _ _ _} S l K d μ σ ↦
        CobordantSequence.rec (motive := fun n' _ _ _ _ _ _ ↦ (Fin n' → Label) → Prop)
          (fun _ _ ↦ False)
          (fun {m' X'₀ _ _ _ _} S'₀ K' d' _ _ _ {_} _ _ _ _ _ _ _ _ _ l' ↦
            l' (Fin.last m') = μ ∧
            ∃ φ₀ : X'₀ ⟶ X, LEqAt S l S'₀ (Fin.init l') φ₀ ∧
              ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e)
          σ.2.2.2.2.2.2.1.1 σ.2.2.2.2.2.2.1.2
    -- the number `b_i = sup logord(ℐ_i^cln)` of a stage, in `ℕ∞`
    let number : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → ℕ∞ := fun S ↦
      ⨆ w : S.2.1, logOrder S.2.2.1 S.2.2.2.1
        (cleanPart sB S.2.2.1 S.2.2.2.1 (𝔞.transform S.2.2.2.2.2.2.1.1).I) w
    -- `σ 0, …, σ N` is the initial part of a run of the general construction on `(W, ℐ, a)`, up
    -- to a stage of Step 2 after Step 1 and `N` blocks
    let Stage : ℕ → (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → Prop := fun N σ ↦
      -- Step 1
      (monomialSaturation sB f DW 𝔞.I = ⊤ →
        σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
          ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ∧
      (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
        Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0)) ∧
      -- Step 2, `N` blocks: `ℐ_i` balanced, `a ≤ b_i < ∞`, `τ_i` a sequence, appended
      (∀ i < N,
        IsBalanced sB DB (σ i).2.2.1 (σ i).2.2.2.1
          (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I ∧
        ∃ b : ℕ, (⨆ w : (σ i).2.1, logOrder (σ i).2.2.1 (σ i).2.2.2.1
            (cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1 (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I)
            w) = b ∧ 𝔞.m ≤ b ∧
          ∃ τ, @equivariantValue k _ n true M' B (σ i).2.1 sB DB (σ i).2.2.1 (σ i).2.2.2.1
              (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                (σ i).1).X _ (σ i).2.2.2.2.1
              ⟨cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1
                (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I, b⟩ = some τ ∧
            Cat (σ i).2.2.2.2.2.2.1.1 (σ i).2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
              τ.2.2.2.2.2.2.1.2 (σ (i + 1)))
    -- `σ 0, …, σ N` is a run with `N` blocks and outcome `ρ`
    let Run : ℕ → (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop := fun N σ ρ ↦
      Stage N σ ∧
      -- Step 2, stopped: `ℐ_N` balanced, `b_N < a`
      IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ∧
      (∃ b : ℕ, (⨆ w : (σ N).2.1, logOrder (σ N).2.2.1 (σ N).2.2.2.1
          (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I)
          w) = b ∧ b < 𝔞.m) ∧
      -- Step 3
      (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤ → ρ = σ N) ∧
      (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ≠ ⊤ →
        Blow (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
          (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
            (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).I
          (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
            (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).m
          ⟨[0], List.cons_ne_nil _ _⟩ ρ)
    -- (i) two initial parts after `K` blocks agree at every stage `i ≤ K`
    (∀ (K : ℕ) (σ σ' : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      Stage K σ → Stage K σ' → ∀ i ≤ K,
        ∃ φ : (σ' i).2.1 ⟶ (σ i).2.1,
          LEqAt (σ i).2.2.2.2.2.2.1.1 (σ i).2.2.2.2.2.2.1.2
            (σ' i).2.2.2.2.2.2.1.1 (σ' i).2.2.2.2.2.2.1.2 φ ∧
          (𝔞.transform (σ' i).2.2.2.2.2.2.1.1).I =
            (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I.comap φ ∧
          number (σ' i) = number (σ i)) ∧
    -- (ii) an initial part has at most as many blocks as a run, fewer if its number is `≥ a`
    (∀ (N K : ℕ) (σ σ' : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})
      (ρ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      Run N σ ρ → Stage K σ' → K ≤ N ∧ ((𝔞.m : ℕ∞) ≤ number (σ' K) → K < N)) ∧
    -- (iii) two runs have the same number of blocks and equal outcomes
    (∀ (N N' : ℕ) (σ σ' : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})
      (ρ ρ' : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      Run N σ ρ → Run N' σ' ρ' →
        N = N' ∧ ∃ ψ : ρ'.2.1 ⟶ ρ.2.1, IsIso ψ ∧
          LEqAt ρ.2.2.2.2.2.2.1.1 ρ.2.2.2.2.2.2.1.2 ρ'.2.2.2.2.2.2.1.1 ρ'.2.2.2.2.2.2.1.2 ψ) := by
  intro LEqAt Cat Blow number Stage Run
  -- an initial part after `K` blocks contains the initial parts after `j ≤ K` blocks
  have trunc : ∀ {K j : ℕ} {σ : ℕ → GSSigma sB DB f DW}, Stage K σ → j ≤ K → Stage j σ :=
    fun h hj ↦ ⟨h.1, h.2.1, fun i hi ↦ h.2.2 i (lt_of_lt_of_le hi hj)⟩
  -- the last sequence of an initial part is admissible, with balanced, torus-stable transform
  have hadmS : ∀ {K : ℕ} {σ : ℕ → GSSigma sB DB f DW}, Stage K σ →
      𝔞.IsAdmissible (σ K).2.2.2.2.2.2.1.1 := fun {K σ} h ↦
    IsLogOrderReductionFunctor.isAdmissible_of_generalConstructionStage hM' hW ha hclean K σ
      h.1 h.2.1 (fun i hi ↦ (h.2.2 i hi).2)
  have hbalS : ∀ {K : ℕ} {σ : ℕ → GSSigma sB DB f DW}, Stage K σ →
      IsBalanced sB DB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I ∧
      (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I.comap (σ K).2.2.2.2.1.smul.left =
        (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I.comap
          (snd _ (Over.mk ((σ K).2.2.1 ≫ sB))).left := fun {K σ} h ↦
    IsLogOrderReductionFunctor.isBalanced_transform_of_generalConstructionStage hM' hW ha hclean
      K σ h.1 h.2.1 (fun i hi ↦ (h.2.2 i hi).2)
  -- the stages `K` of two initial parts after `K` blocks are equal
  have core : ∀ (K : ℕ) (σ σ' : ℕ → GSSigma sB DB f DW), Stage K σ → Stage K σ' →
      ∃ φ : (σ' K).2.1 ⟶ (σ K).2.1, GSLEq (σ K).2.2.2.2.2.2.1.1 (σ K).2.2.2.2.2.2.1.2
        (σ' K).2.2.2.2.2.2.1.1 (σ' K).2.2.2.2.2.2.1.2 φ := by
    intro K
    induction K with
    | zero => exact fun σ σ' h h' ↦ ru_base hW 𝔞 (σ 0) (σ' 0) h.1 h.2.1 h'.1 h'.2.1
    | succ K ih =>
      intro σ σ' h h'
      have hK := trunc h K.le_succ
      have hK' := trunc h' K.le_succ
      have hbs := hbalS hK
      exact Exists.elim (ih σ σ' hK hK') fun φ hφ ↦
        Exists.elim (h.2.2 K K.lt_succ_self).2 fun b hb ↦
        Exists.elim hb.2.2 fun τ hτ ↦ Exists.elim hτ.2 fun ϑ hT ↦
        Exists.elim (h'.2.2 K K.lt_succ_self).2 fun b' hb' ↦
        Exists.elim hb'.2.2 fun τ' hτ' ↦ Exists.elim hτ'.2 fun ϑ' hT' ↦
          ru_step hM' ha (σ K).2.2.2.2.2.2.1.1 (σ K).2.2.2.2.2.2.1.2 (σ' K).2.2.2.2.2.2.1.1
            (σ' K).2.2.2.2.2.2.1.2 φ hφ (hadmS hK) hbs.1 hbs.2 hb.1 hb.2.1 (σ (K + 1)) τ hτ.1
            ϑ hT hb'.1 (σ' (K + 1)) τ' hτ'.1 ϑ' hT'
  -- the numbers of the stages `j` of two initial parts after `j` blocks agree
  have numEq : ∀ (j : ℕ) (σ σ' : ℕ → GSSigma sB DB f DW), Stage j σ → Stage j σ' →
      number (σ' j) = number (σ j) := fun j σ σ' h h' ↦
    Exists.elim (core j σ σ' h h') fun φ hφ ↦
      (ru_invariants 𝔞 (σ j).2.2.2.2.2.2.1.1 (σ j).2.2.2.2.2.2.1.2 (σ' j).2.2.2.2.2.2.1.1
        (σ' j).2.2.2.2.2.2.1.2 φ hφ (hadmS h)).2.2.1
  -- (ii)
  have partii : ∀ (N K : ℕ) (σ σ' : ℕ → GSSigma sB DB f DW) (ρ : GSSigma sB DB f DW),
      Run N σ ρ → Stage K σ' → K ≤ N ∧ ((𝔞.m : ℕ∞) ≤ number (σ' K) → K < N) := by
    intro N K σ σ' ρ hR hK'
    have hS := hR.1
    refine Exists.elim hR.2.2.1 fun bN hbN ↦ ?_
    have hbNa := hbN.2
    have hle : K ≤ N := by
      refine le_of_not_gt fun hlt ↦ ?_
      have e := numEq N σ σ' hS (trunc hK' hlt.le)
      refine Exists.elim (hK'.2.2 N hlt).2 fun b' hb' ↦ ?_
      have h1 : ((b' : ℕ) : ℕ∞) = (bN : ℕ∞) := hb'.1.symm.trans (e.trans hbN.1)
      have h2 : b' = bN := Nat.cast_inj.mp h1
      have h3 := hb'.2.1
      omega
    refine ⟨hle, fun hge ↦ ?_⟩
    refine (Nat.lt_or_eq_of_le hle).elim id fun heq ↦ ?_
    have e := numEq K σ σ' (trunc hS heq.le) hK'
    have e2 : number (σ K) = (bN : ℕ∞) :=
      (congrArg (fun j ↦ number (σ j)) heq).trans hbN.1
    have h4 : 𝔞.m ≤ bN := Nat.cast_le.mp (hge.trans_eq (e.trans e2))
    omega
  refine ⟨fun K σ σ' h h' i hi ↦ ?_, partii, fun N N' σ σ' ρ ρ' hR hR' ↦ ?_⟩
  -- (i)
  · exact Exists.elim (core i σ σ' (trunc h hi) (trunc h' hi)) fun φ hφ ↦
      ⟨φ, hφ, (ru_invariants 𝔞 (σ i).2.2.2.2.2.2.1.1 (σ i).2.2.2.2.2.2.1.2
        (σ' i).2.2.2.2.2.2.1.1 (σ' i).2.2.2.2.2.2.1.2 φ hφ (hadmS (trunc h hi))).1,
        numEq i σ σ' (trunc h hi) (trunc h' hi)⟩
  -- (iii)
  · have h1 := (partii N N' σ σ' ρ hR hR'.1).1
    have h2 := (partii N' N σ' σ ρ' hR' hR.1).1
    have hNN : N' = N := le_antisymm h1 h2
    refine ⟨hNN.symm, ?_⟩
    have hR'' : Run N σ' ρ' := hNN ▸ hR'
    refine Exists.elim (core N σ σ' hR.1 hR''.1) fun φ hφ ↦ ?_
    have hinv := ru_invariants 𝔞 (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
      (σ' N).2.2.2.2.2.2.1.1 (σ' N).2.2.2.2.2.2.1.2 φ hφ (hadmS hR.1)
    haveI := hinv.2.2.2.2.2
    by_cases hMt : monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤
    · have hMt' : monomialSaturation sB (σ' N).2.2.1 (σ' N).2.2.2.1
          (𝔞.transform (σ' N).2.2.2.2.2.2.1.1).I = ⊤ :=
        hinv.2.2.2.1.trans ((congrArg (fun I ↦ Scheme.IdealSheafData.comap I φ) hMt).trans
          (Scheme.IdealSheafData.comap_top φ))
      exact ru_subst (P := fun S S' ψ ↦ LEqAt S.2.2.2.2.2.2.1.1 S.2.2.2.2.2.2.1.2
        S'.2.2.2.2.2.2.1.1 S'.2.2.2.2.2.2.1.2 ψ) (hR.2.2.2.1 hMt) (hR''.2.2.2.1 hMt')
        ⟨φ, hinv.2.2.2.2.2, hφ⟩
    · have hMt' : monomialSaturation sB (σ' N).2.2.1 (σ' N).2.2.2.1
          (𝔞.transform (σ' N).2.2.2.2.2.2.1.1).I ≠ ⊤ := fun h ↦
        hMt (ru_eq_top_of_comap φ (hinv.2.2.2.1.symm.trans h))
      have hB3' := hR''.2.2.2.2
      have hK : ∀ e : ℤ, (weightedSectionIdeal
            (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
              (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).I
            (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
              (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).m e).comap φ =
          weightedSectionIdeal
            (MarkedIdeal.weightedMonomialPart sB (σ' N).2.2.1 (σ' N).2.2.2.1
              (𝔞.transform (σ' N).2.2.2.2.2.2.1.1)).I
            (MarkedIdeal.weightedMonomialPart sB (σ' N).2.2.1 (σ' N).2.2.2.1
              (𝔞.transform (σ' N).2.2.2.2.2.2.1.1)).m e := fun e ↦
        (hinv.2.2.2.2.1 (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I) 𝔞.m (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
          e).symm.trans
          (congrArg (fun I ↦ weightedSectionIdeal I 𝔞.m e) hinv.2.2.2.1.symm)
      exact Exists.elim (CobordantSequence.exists_equalThrough_of_followedByBlowup
        (S := (σ N).2.2.2.2.2.2.1.1) (l := (σ N).2.2.2.2.2.2.1.2)
        (S' := (σ' N).2.2.2.2.2.2.1.1) (l' := (σ' N).2.2.2.2.2.2.1.2) (φ := φ) hφ
        (K := (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).I)
        (d := (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).m)
        (K' := (MarkedIdeal.weightedMonomialPart sB (σ' N).2.2.1 (σ' N).2.2.2.1
          (𝔞.transform (σ' N).2.2.2.2.2.2.1.1)).I)
        (d' := (MarkedIdeal.weightedMonomialPart sB (σ' N).2.2.1 (σ' N).2.2.2.1
          (𝔞.transform (σ' N).2.2.2.2.2.2.1.1)).m) hK ⟨[0], List.cons_ne_nil _ _⟩
        (ρ := ρ.2.2.2.2.2.2.1.1) (lρ := ρ.2.2.2.2.2.2.1.2) (hR.2.2.2.2 hMt)
        (ρ' := ρ'.2.2.2.2.2.2.1.1) (lρ' := ρ'.2.2.2.2.2.2.1.2) (hB3' hMt')) fun ψ hψ ↦
        Exists.elim ((CobordantSequence.equalThrough_refl_symm_trans).2.1
          ρ.2.2.2.2.2.2.1.1 ρ.2.2.2.2.2.2.1.2 ρ'.2.2.2.2.2.2.1.1 ρ'.2.2.2.2.2.2.1.2 ψ hψ)
          fun hi _ ↦ ⟨ψ, hi, hψ⟩

end MMP

end
