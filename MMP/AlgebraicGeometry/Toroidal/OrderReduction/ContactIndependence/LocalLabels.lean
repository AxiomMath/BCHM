module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.LocalEquality
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.LocalEquality

/-!
# Reduced pullbacks equal on a cover have the same labels

Let `σ = (W_i, K_i^{1/d_i}, λ_i)_{i<n}` and `σ' = (W'_i, K_i'^{1/d'_i}, λ'_i)_{i<n'}` be labelled
cobordant sequences on a log smooth `B`-scheme `(W, D_W, f)`, let `g_j : Y_j → W` be a jointly
surjective family of smooth morphisms, `Y_j` carrying the boundary `g_j⁻¹(D_W)_red` and the
morphism `f ∘ g_j`, and for every `j` let `τ_j`, `τ'_j` be reduced pullbacks of `σ`, `σ'` along
`g_j` such that `τ'_j` is equal to `τ_j` through some morphism. Let `i ≤ min(n, n')` be such that,
for every `j`, the same indices `i'' < i` are kept in the constructions of `τ_j` and of `τ'_j`.
Then `i < n` if and only if `i < n'`; and if `i < n`, then `λ_i = λ'_i` and, for every `j`, the
index `i` is kept for `τ_j` if and only if it is kept for `τ'_j`.

## Main results

* `CobordantSequence.IsLabelling.lt_iff_lt_and_label_eq_of_cover`: for reduced pullbacks `τ_j`,
  `τ'_j` of labelled sequences `σ`, `σ'` along a jointly surjective smooth family `g_j`, equal
  through some morphism and keeping the same indices `< i`, one has `i < n ↔ i < n'`, and for
  `i < n` the `i`-th labels agree and the index `i` is kept for `τ_j` if and only if it is kept for
  `τ'_j`.

## Implementation notes

* The labels of a reduced pullback `τ_j` of the labelled sequence `σ` are the labels of the kept
  indices, and the labels of `σ` are strictly decreasing, hence pairwise distinct. So the index
  `p` is kept in the construction of `τ_j` if and only if `λ_p` is a label of `τ_j`; this is how
  "kept" is written, `l p ∈ Set.range (lτ j)`.
* The reduced pullbacks are given by the relation `CobordantSequence.IsReducedPullback` with their
  last morphisms `h j`, `h' j`. The relation "`τ'_j` is equal to `τ_j` through `ψ`" is written out
  by the recursor of `CobordantSequence` over the base `(Y_j, (g_j⁻¹ D_W)_red, g_j ≫ f)`.
* The index `i` is a natural number with `i ≤ n` and `i ≤ n'`; the `p`-th labels are
  `l ⟨p, _⟩ : Label` for `p < n`.
* The family `g` is indexed by an arbitrary type.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace LocalLabelsAux

/-- The torus `𝔾ₘⁿ` of a cobordant sequence. -/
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

/-- The range of a family on `Fin (n + 1)` is its last value inserted in the range of its
initial part. -/
private theorem range_eq_insert_last {α : Type*} {n : ℕ} (l : Fin (n + 1) → α) :
    Set.range l = insert (l (Fin.last n)) (Set.range (Fin.init l)) := by
  conv_lhs => rw [← Fin.snoc_init_self l]
  exact Fin.range_snoc _ _

/-- Equal labelled sequences have the same set of labels. -/
private theorem range_eq_of_eqRel {k : Type u} [Field k] {B W₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ (l₁ : Fin n₁ → Label) {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B}
      {DX₂ : X₂.IdealSheafData} {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))}
      {t₂ : Fin n₂ → Γ(X₂, ⊤)}
      (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
      (φ : X₂ ⟶ X₁), EqRel S₁ l₁ S₂ l₂ φ → Set.range l₁ = Set.range l₂ := by
  induction S₁ with
  | nil hW =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ hE
    cases S₂ with
    | nil hW' => exact Set.ext fun x => ⟨fun ⟨a, _⟩ => a.elim0, fun ⟨a, _⟩ => a.elim0⟩
    | snoc => exact hE.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX hact ih =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ hE
    cases S₂ with
    | nil hW' => exact hE.elim
    | snoc S₂₀ =>
      obtain ⟨hlast, φ₀, h₀, -⟩ := hE
      have e := ih (Fin.init l₁) S₂₀ (Fin.init l₂) φ₀ h₀
      rw [range_eq_insert_last l₁, range_eq_insert_last l₂, e, hlast]

/-- The labels of a labelling are strictly decreasing. -/
private theorem strictAnti_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l) : StrictAnti l := by
  induction hl with
  | nil hW => intro a; exact a.elim0
  | snoc h hKne μ hμ ih =>
    intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a => simpa using hμ a
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt.2 (Fin.le_last _))
      | cast a => simpa using ih (Fin.castSucc_lt_castSucc_iff.1 hab)

/-- **Counting.** For a strictly decreasing family `l` and a finite set `A` of values of `l`, the
values in `A` above `l q` are the values `l p` in `A` with `p < q`. -/
private theorem card_filter_lt {Λ : Type*} [LinearOrder Λ] {n : ℕ} {l : Fin n → Λ}
    (hl : StrictAnti l) {A : Finset Λ} (hA : ∀ a ∈ A, ∃ p, l p = a) (q : Fin n) :
    (A.filter (l q < ·)).card =
      ((Finset.range q).filter (fun p => ∃ hp : p < n, l ⟨p, hp⟩ ∈ A)).card := by
  symm
  refine Finset.card_bij
    (fun p hp => l ⟨p, (Finset.mem_range.1 (Finset.mem_filter.1 hp).1).trans q.2⟩) ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.1 hp
    obtain ⟨hpq, _, hpA⟩ := hp'
    rw [Finset.mem_filter]
    exact ⟨hpA, hl (show (⟨p, _⟩ : Fin n) < q from Finset.mem_range.1 hpq)⟩
  · intro a ha b hb hab
    simpa using hl.injective hab
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨haA, hlt⟩ := ha
    obtain ⟨p, rfl⟩ := hA _ haA
    refine ⟨p.val, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hl.lt_iff_gt.1 hlt, p.2, haA⟩

/-- **Position of a label.** Let `l`, `l'` be strictly decreasing, `A` a finite set of values of
both, and `i` such that the indices `p < i` with `l p ∈ A` and with `l' p ∈ A` agree. If
`l i ∈ A`, then `i` is an index of `l'` and `l i ≤ l' i`. -/
private theorem exists_lt_le {Λ : Type*} [LinearOrder Λ] {n n' : ℕ} {l : Fin n → Λ}
    {l' : Fin n' → Λ} (hl : StrictAnti l) (hl' : StrictAnti l') {A : Set Λ} (hfin : A.Finite)
    (hA : ∀ a ∈ A, ∃ p, l p = a) (hA' : ∀ a ∈ A, ∃ p, l' p = a) {i : ℕ} (hin : i ≤ n)
    (hin' : i ≤ n')
    (hkept : ∀ (p : ℕ) (hp : p < i), l ⟨p, hp.trans_le hin⟩ ∈ A ↔ l' ⟨p, hp.trans_le hin'⟩ ∈ A)
    (hi : i < n) (hmem : l ⟨i, hi⟩ ∈ A) : ∃ hi' : i < n', l ⟨i, hi⟩ ≤ l' ⟨i, hi'⟩ := by
  obtain ⟨q, hq⟩ := hA' _ hmem
  by_cases hiq : i ≤ q.val
  · refine ⟨hiq.trans_lt q.2, ?_⟩
    rw [← hq]
    exact hl'.antitone (show (⟨i, hiq.trans_lt q.2⟩ : Fin n') ≤ q from hiq)
  · exfalso
    rw [not_le] at hiq
    have hF : ∀ a, a ∈ hfin.toFinset ↔ a ∈ A := fun a => hfin.mem_toFinset
    have c1 := card_filter_lt hl (A := hfin.toFinset) (fun a ha => hA a ((hF a).1 ha)) ⟨i, hi⟩
    have c2 := card_filter_lt hl' (A := hfin.toFinset) (fun a ha => hA' a ((hF a).1 ha)) q
    rw [hq, c1] at c2
    have e : (Finset.range i).filter (fun p => ∃ hp : p < n, l ⟨p, hp⟩ ∈ hfin.toFinset) =
        (Finset.range i).filter (fun p => ∃ hp : p < n', l' ⟨p, hp⟩ ∈ hfin.toFinset) := by
      refine Finset.filter_congr fun p hp => ?_
      have hp' := Finset.mem_range.1 hp
      constructor
      · rintro ⟨_, h1⟩
        exact ⟨hp'.trans_le hin', (hF _).2 ((hkept p hp').1 ((hF _).1 h1))⟩
      · rintro ⟨_, h1⟩
        exact ⟨hp'.trans_le hin, (hF _).2 ((hkept p hp').2 ((hF _).1 h1))⟩
    rw [e] at c2
    have hss : (Finset.range q).filter (fun p => ∃ hp : p < n', l' ⟨p, hp⟩ ∈ hfin.toFinset) ⊂
        (Finset.range i).filter (fun p => ∃ hp : p < n', l' ⟨p, hp⟩ ∈ hfin.toFinset) := by
      rw [Finset.ssubset_iff_of_subset
        (Finset.filter_subset_filter _ (Finset.range_mono hiq.le))]
      refine ⟨q.val, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hiq, q.2, (hF _).2 (by rw [Fin.eta, hq]; exact hmem)⟩
      · simp
    exact (Finset.card_lt_card hss).ne' c2

/-- **Covering.** Every label of a labelled sequence is a label of one of its reduced pullbacks
along a jointly surjective family of smooth morphisms. -/
private theorem exists_mem_range_of_cover {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l) :
    ∀ (Q : ∀ j, LocalEqAux.Pre (g j) (g j ≫ f) (DW.comap (g j)).radical S l) (a : Fin n),
      ∃ j, l a ∈ Set.range (Q j).lτ := by
  induction hl with
  | nil hW => intro Q a; exact a.elim0
  | @snoc n X fX DX act s₀ S K d hK comap_K cws X₁ σ s act₁ hCB smul_σ smul_s hX hact l₀ hS₀
      hKne μ hμ ih =>
    intro Q a
    have key : ∀ j (q : LocalEqAux.Pre (g j) (g j ≫ f) (DW.comap (g j)).radical
        (CobordantSequence.snoc S K d hK comap_K cws σ s act₁ hCB smul_σ smul_s hX hact)
        (Fin.snoc (α := fun _ ↦ Label) l₀ μ)),
        ∃ P : LocalEqAux.Pre (g j) (g j ≫ f) (DW.comap (g j)).radical S l₀,
          (K.comap P.h ≠ ⊤ → μ ∈ Set.range q.lτ) ∧ Set.range P.lτ ⊆ Set.range q.lτ := by
      intro j q
      obtain ⟨m, Z, fZ, DZ, actZ, t, τ, lτ, h, H⟩ := q
      have L := LocalEqAux.lastStep_of_isReducedPullback H
      rcases L with ⟨h₀, H₀, hK0, -, -⟩ | L
      · exact ⟨⟨m, Z, fZ, DZ, actZ, t, τ, lτ, h₀, by simpa using H₀⟩,
          fun hne => absurd hK0 hne, subset_rfl⟩
      · cases τ with
        | nil hZ => exact L.elim
        | snoc τ₀ =>
          obtain ⟨h₀, H₀, -, -, -, hll, -, -⟩ := L
          refine ⟨⟨_, _, _, _, _, _, τ₀, Fin.init lτ, h₀, by simpa using H₀⟩,
            fun _ => ⟨Fin.last _, by simpa using hll⟩, ?_⟩
          rintro _ ⟨b, rfl⟩
          exact ⟨b.castSucc, rfl⟩
    choose P hP1 hP2 using fun j => key j (Q j)
    induction a using Fin.lastCases with
    | last =>
      obtain ⟨j, hj⟩ := LocalEqAux.exists_comap_ne_top_pre hKne comap_K g hg P
      exact ⟨j, by simpa using hP1 j hj⟩
    | cast a =>
      obtain ⟨j, hj⟩ := ih P a
      exact ⟨j, by simpa using hP2 j hj⟩

end LocalLabelsAux

/-- **Reduced pullbacks equal on a cover have the same labels.** Let `(S, l)` and `(S', l')` be
labelled cobordant sequences of lengths `n`, `n'` on the log smooth `B`-scheme `(W, D_W, f)`, and
`g j : Y j ⟶ W` a jointly surjective family of smooth morphisms, `Y j` having the boundary
`(g j)⁻¹(D_W)_red` and the morphism `g j ≫ f`. For every `j` let `(τ j, lτ j)` and `(τ' j, lτ' j)`
be reduced pullbacks of `(S, l)` and `(S', l')` along `g j`, with `(τ' j, lτ' j)` equal to
`(τ j, lτ j)` through some morphism. Let `i ≤ n, n'` be such that for every `j` the same indices
`p < i` are kept for `τ j` and for `τ' j`, an index `p` being kept for `τ j` when `l p` is a label
of `τ j`. Then `i < n ↔ i < n'`, and if `i < n` then `l i = l' i` and, for every `j`, the index `i`
is kept for `τ j` if and only if it is kept for `τ' j`. -/
@[mmp "lem_tzn1_al_contact_independence_local_labels"]
public theorem CobordantSequence.IsLabelling.lt_iff_lt_and_label_eq_of_cover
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
    -- the reduced pullbacks `(τ j, lτ j)` of `(S, l)` along `g j`, with last morphisms `h j`
    {m : ι → ℕ} {Z : ι → Scheme.{u}} {fZ : ∀ j, Z j ⟶ B} {DZ : ∀ j, (Z j).IdealSheafData}
    {actZ : ∀ j, ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m j)).X
      (Over.mk (fZ j ≫ sB))}
    {t : ∀ j, Fin (m j) → Γ(Z j, ⊤)}
    {τ : ∀ j, CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical (m j) (Z j) (fZ j)
      (DZ j) (actZ j) (t j)}
    {lτ : ∀ j, Fin (m j) → Label} {h : ∀ j, Z j ⟶ X}
    (hτ : ∀ j, S.IsReducedPullback (g j) l (τ j) (lτ j) (h j))
    -- the reduced pullbacks `(τ' j, lτ' j)` of `(S', l')` along `g j`, with last morphisms `h' j`
    {m' : ι → ℕ} {Z' : ι → Scheme.{u}} {fZ' : ∀ j, Z' j ⟶ B} {DZ' : ∀ j, (Z' j).IdealSheafData}
    {actZ' : ∀ j, ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m' j)).X
      (Over.mk (fZ' j ≫ sB))}
    {t' : ∀ j, Fin (m' j) → Γ(Z' j, ⊤)}
    {τ' : ∀ j, CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical (m' j) (Z' j)
      (fZ' j) (DZ' j) (actZ' j) (t' j)}
    {lτ' : ∀ j, Fin (m' j) → Label} {h' : ∀ j, Z' j ⟶ X'}
    (hτ' : ∀ j, S'.IsReducedPullback (g j) l' (τ' j) (lτ' j) (h' j))
    -- `(τ' j, lτ' j)` is equal to `(τ j, lτ j)` through some `ψ`
    (hψ : ∀ j, ∃ ψ : Z' j ⟶ Z j,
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
        (τ j) (lτ j) (m' j) (Z' j) (fZ' j) (DZ' j) (actZ' j) (t' j) (τ' j) (lτ' j) ψ)
    -- the index `i ≤ min(n, n')`, with the same kept indices `p < i` for `τ j` and `τ' j`
    {i : ℕ} (hin : i ≤ n) (hin' : i ≤ n')
    (hkept : ∀ j (p : ℕ) (hp : p < i),
      l ⟨p, hp.trans_le hin⟩ ∈ Set.range (lτ j) ↔ l' ⟨p, hp.trans_le hin'⟩ ∈ Set.range (lτ' j)) :
    (i < n ↔ i < n') ∧
      ∀ (hi : i < n) (hi' : i < n'), l ⟨i, hi⟩ = l' ⟨i, hi'⟩ ∧
        ∀ j, (l ⟨i, hi⟩ ∈ Set.range (lτ j) ↔ l' ⟨i, hi'⟩ ∈ Set.range (lτ' j)) := by
  have hA := LocalLabelsAux.strictAnti_of_isLabelling hl
  have hA' := LocalLabelsAux.strictAnti_of_isLabelling hl'
  have hrange : ∀ j, Set.range (lτ j) = Set.range (lτ' j) := fun j => by
    obtain ⟨ψ, hψj⟩ := hψ j
    exact LocalLabelsAux.range_eq_of_eqRel (τ j) (lτ j) (τ' j) (lτ' j) ψ hψj
  have hsub : ∀ j, ∀ a ∈ Set.range (lτ j), ∃ p, l p = a := by
    rintro j _ ⟨b, rfl⟩
    obtain ⟨p, hp⟩ := LocalEqAux.exists_label_of_isReducedPullback (hτ j) b
    exact ⟨p, hp.symm⟩
  have hsub' : ∀ j, ∀ a ∈ Set.range (lτ' j), ∃ p, l' p = a := by
    rintro j _ ⟨b, rfl⟩
    obtain ⟨p, hp⟩ := LocalEqAux.exists_label_of_isReducedPullback (hτ' j) b
    exact ⟨p, hp.symm⟩
  have claim1 : ∀ hi : i < n, ∃ hi' : i < n', l ⟨i, hi⟩ ≤ l' ⟨i, hi'⟩ := by
    intro hi
    obtain ⟨j, hj⟩ := LocalLabelsAux.exists_mem_range_of_cover g hg hl
      (fun j => ⟨m j, Z j, fZ j, DZ j, actZ j, t j, τ j, lτ j, h j, hτ j⟩) ⟨i, hi⟩
    exact LocalLabelsAux.exists_lt_le hA hA' (Set.finite_range (lτ j)) (hsub j)
      (fun a ha => hsub' j a (hrange j ▸ ha)) hin hin'
      (fun p hp => (hkept j p hp).trans (by rw [hrange j])) hi hj
  have claim2 : ∀ hi' : i < n', ∃ hi : i < n, l' ⟨i, hi'⟩ ≤ l ⟨i, hi⟩ := by
    intro hi'
    obtain ⟨j, hj⟩ := LocalLabelsAux.exists_mem_range_of_cover g hg hl'
      (fun j => ⟨m' j, Z' j, fZ' j, DZ' j, actZ' j, t' j, τ' j, lτ' j, h' j, hτ' j⟩) ⟨i, hi'⟩
    exact LocalLabelsAux.exists_lt_le hA' hA (Set.finite_range (lτ' j)) (hsub' j)
      (fun a ha => hsub j a ((hrange j).symm ▸ ha)) hin' hin
      (fun p hp => (hkept j p hp).symm.trans (by rw [hrange j])) hi' hj
  refine ⟨⟨fun hi => (claim1 hi).1, fun hi' => (claim2 hi').1⟩, fun hi hi' => ?_⟩
  have heq : l ⟨i, hi⟩ = l' ⟨i, hi'⟩ := le_antisymm (claim1 hi).2 (claim2 hi').2
  exact ⟨heq, fun j => by rw [heq, hrange j]⟩

end MMP

end
