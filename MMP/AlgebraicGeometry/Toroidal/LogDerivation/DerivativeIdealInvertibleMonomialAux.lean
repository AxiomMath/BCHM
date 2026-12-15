module

public import Mathlib
public import MMP.Attr

/-!
Leibniz-rule lemmas for derivations and localized ideal sheaves, used to show that derivative ideals
commute with invertible monomial factors (`DerivativeIdealInvertibleMonomial.lean`).
-/

@[expose] public section

namespace MMP.DerivativeIdealMonomialFactor

universe u

open CategoryTheory AlgebraicGeometry Opposite





section Ring

variable {R α : Type*} [CommRing R] (d : α → R →+ R) (P : α → Prop)

theorem foldr_add (l : List α) (x y : R) :
    l.foldr (fun δ h => d δ h) (x + y) =
      l.foldr (fun δ h => d δ h) x + l.foldr (fun δ h => d δ h) y := by
  induction l with
  | nil => rfl
  | cons δ l ih => simp only [List.foldr_cons, ih, map_add]

theorem foldr_sub (l : List α) (x y : R) :
    l.foldr (fun δ h => d δ h) (x - y) =
      l.foldr (fun δ h => d δ h) x - l.foldr (fun δ h => d δ h) y := by
  induction l with
  | nil => rfl
  | cons δ l ih => simp only [List.foldr_cons, ih, map_sub]

variable {d}

/-- Conjugation by an element of `N`: if `K` contains the iterated derivatives of `N I`, then
`n · (δ₁ ∘ ⋯ ∘ δⱼ)(g) ∈ K` for `n ∈ N`, `g ∈ I`. -/
theorem conj_mem (hmul : ∀ δ x y, d δ (x * y) = x * d δ y + y * d δ x)
    (Nid Iid Kid : Ideal R) (a : ℕ)
    (hN : ∀ δ, P δ → ∀ n ∈ Nid, d δ n ∈ Nid)
    (hK : ∀ l : List α, l.length ≤ a → (∀ δ ∈ l, P δ) → ∀ x ∈ Nid * Iid,
      l.foldr (fun δ h => d δ h) x ∈ Kid) :
    ∀ l : List α, l.length ≤ a → (∀ δ ∈ l, P δ) → ∀ g ∈ Iid, ∀ n ∈ Nid,
      n * l.foldr (fun δ h => d δ h) g ∈ Kid := by
  let Kj : ℕ → Set R := fun j => {x | ∀ l : List α, l.length ≤ j → (∀ δ ∈ l, P δ) →
    l.foldr (fun δ h => d δ h) x ∈ Kid}
  have Kj_sub : ∀ j x y, x ∈ Kj j → y ∈ Kj j → x - y ∈ Kj j := by
    intro j x y hx hy l hl hv
    rw [foldr_sub]
    exact sub_mem (hx l hl hv) (hy l hl hv)
  have Kj_d : ∀ j δ, P δ → ∀ x ∈ Kj (j + 1), d δ x ∈ Kj j := by
    intro j δ hδ x hx l hl hv
    have h := hx (l ++ [δ]) (by simpa using Nat.succ_le_succ hl) (by
      intro δ' hδ'
      rcases List.mem_append.1 hδ' with h | h
      · exact hv δ' h
      · rw [List.mem_singleton.1 h]; exact hδ)
    rw [List.foldr_append] at h
    exact h
  have main : ∀ l : List α, (∀ δ ∈ l, P δ) → ∀ j, l.length + j ≤ a → ∀ g ∈ Iid, ∀ n ∈ Nid,
      n * l.foldr (fun δ h => d δ h) g ∈ Kj j := by
    intro l
    induction l with
    | nil =>
      intro _ j hj g hg n hn l'' hl'' hv
      refine hK l'' (hl''.trans (by simpa using hj)) hv _ ?_
      exact Ideal.mul_mem_mul hn hg
    | cons δ l ih =>
      intro hv j hj g hg n hn
      have hδ : P δ := hv δ (List.mem_cons_self ..)
      have hv' : ∀ δ' ∈ l, P δ' := fun δ' h => hv δ' (List.mem_cons_of_mem _ h)
      have hlen : l.length + 1 + j ≤ a := by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj
      have e : n * d δ (l.foldr (fun δ h => d δ h) g) =
          d δ (n * l.foldr (fun δ h => d δ h) g) -
            l.foldr (fun δ h => d δ h) g * d δ n := by
        rw [hmul]; ring
      rw [List.foldr_cons, e]
      refine Kj_sub _ _ _ (Kj_d j δ hδ _ (ih hv' (j + 1) (by omega) g hg n hn)) ?_
      rw [mul_comm]
      exact ih hv' j (by omega) g hg _ (hN δ hδ n hn)
  intro l hl hv g hg n hn
  have := main l hv 0 (by simpa using hl) g hg n hn [] (by simp) (by simp)
  simpa using this

/-- The Leibniz rule over sublists: if `J` contains the iterated derivatives of `I`, then `N J`
contains those of `N I`, when `N` is stable under the derivations. -/
theorem leibniz_mem (hmul : ∀ δ x y, d δ (x * y) = x * d δ y + y * d δ x)
    (Nid Iid Jid : Ideal R) (a : ℕ)
    (hN : ∀ δ, P δ → ∀ n ∈ Nid, d δ n ∈ Nid)
    (hJ : ∀ l : List α, l.length ≤ a → (∀ δ ∈ l, P δ) → ∀ g ∈ Iid,
      l.foldr (fun δ h => d δ h) g ∈ Jid) :
    ∀ l : List α, l.length ≤ a → (∀ δ ∈ l, P δ) → ∀ x ∈ Nid * Iid,
      l.foldr (fun δ h => d δ h) x ∈ Nid * Jid := by
  intro l hlen hv x hx
  refine Submodule.mul_induction_on hx (fun n hn g hg => ?_)
    (fun x y hx hy => by rw [foldr_add]; exact add_mem hx hy)
  have Φ : ∀ l : List α, (∀ δ ∈ l, P δ) → ∀ n ∈ Nid,
      l.foldr (fun δ h => d δ h) (n * g) ∈ Nid * Ideal.span
        {t | ∃ l' : List α, l'.Sublist l ∧ t = l'.foldr (fun δ h => d δ h) g} := by
    intro l
    induction l with
    | nil =>
      intro _ n hn
      exact Ideal.mul_mem_mul hn (Ideal.subset_span ⟨[], List.Sublist.slnil, rfl⟩)
    | cons δ l ih =>
      intro hv n hn
      have hδ : P δ := hv δ (List.mem_cons_self ..)
      have hv' : ∀ δ' ∈ l, P δ' := fun δ' h => hv δ' (List.mem_cons_of_mem _ h)
      let T : List α → Set R := fun l => {t | ∃ l' : List α, l'.Sublist l ∧
        t = l'.foldr (fun δ h => d δ h) g}
      have hT1 : T l ⊆ T (δ :: l) := fun t ⟨l', h, e⟩ => ⟨l', h.cons δ, e⟩
      have hT2 : ∀ t ∈ T l, d δ t ∈ T (δ :: l) := by
        rintro t ⟨l', h, rfl⟩
        exact ⟨δ :: l', h.cons₂ δ, rfl⟩
      have s1 : ∀ s ∈ Ideal.span (T l),
          s ∈ Ideal.span (T (δ :: l)) ∧ d δ s ∈ Ideal.span (T (δ :: l)) := by
        intro s hs
        induction hs using Submodule.span_induction with
        | mem x hx => exact ⟨Ideal.subset_span (hT1 hx), Ideal.subset_span (hT2 x hx)⟩
        | zero => exact ⟨zero_mem _, by simp⟩
        | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
        | smul r x _ hx =>
          refine ⟨Submodule.smul_mem _ _ hx.1, ?_⟩
          rw [smul_eq_mul, hmul]
          exact add_mem (Submodule.smul_mem _ _ hx.2) (Ideal.mul_mem_right _ _ hx.1)
      have key : ∀ y ∈ Nid * Ideal.span (T l), d δ y ∈ Nid * Ideal.span (T (δ :: l)) := by
        intro y hy
        refine Submodule.mul_induction_on hy (fun m hm s hs => ?_)
          (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
        rw [hmul]
        refine add_mem (Ideal.mul_mem_mul hm (s1 s hs).2) ?_
        rw [mul_comm s]
        exact Ideal.mul_mem_mul (hN δ hδ m hm) (s1 s hs).1
      rw [List.foldr_cons]
      exact key _ (ih hv' n hn)
  have h1 := Φ l hv n hn
  refine Ideal.mul_mono_right ?_ h1
  refine Ideal.span_le.2 ?_
  rintro t ⟨l', hl', rfl⟩
  exact hJ l' (hl'.length_le.trans hlen) (fun δ h => hv δ (hl'.subset h)) g hg

end Ring

section Scheme

variable {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData) (a : ℕ)

/-- The restriction of the ideal sheaf `J` to the affine open `V` of the open subscheme `W₀`. -/
noncomputable abbrev loc (J : W.IdealSheafData) (W₀ : W.Opens) (V : W₀.toScheme.affineOpens) :
    Ideal Γ(W₀.toScheme, V.1) :=
  (J.comap W₀.ι).ideal V



variable (F : ∀ W₀ : W.Opens, Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c))



variable {f DW a F}




end Scheme


end MMP.DerivativeIdealMonomialFactor
