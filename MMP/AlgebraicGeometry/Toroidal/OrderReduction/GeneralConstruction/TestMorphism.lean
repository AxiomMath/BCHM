module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique

/-!
# The general construction along test morphisms

Let `n ≥ 0`, let `𝓜'` be an order reduction functor on `𝒞_n^max`
(`IsLogOrderReductionFunctor k n true`), let `(W, ℐ, a) ∈ 𝒞_n` and let `g : Y ⟶ W` be a test
morphism (`IsTestMorphism`) with `(Y, g^*ℐ, a) ∈ 𝒞_n`. If the value `σ` of the general
construction `𝓖(𝓜')` (`generalConstruction`) at `(W, ℐ, a)` is a labelled cobordant sequence,
then a reduced pullback `g^*σ` along `g` exists (`CobordantSequence.IsReducedPullback`), the
value of `𝓖(𝓜')` at `(Y, g^*ℐ, a)` is a sequence, and it is equal to `g^*σ` as a labelled
sequence, through an isomorphism of the last stages.

## Main results

* `IsTestMorphism.exists_generalConstruction_eq_some_equalThrough_isReducedPullback`: the
  value of `𝓖(𝓜')` at `(Y, g^*ℐ, a)` is a sequence equal, through an isomorphism, to a reduced
  pullback along `g` of the value at `(W, ℐ, a)`.

## Implementation notes

* The value of `𝓖(𝓜')` is a chosen outcome of a run, and runs determine the centres only up to
  their ideals of sections; so the comparison with `g^*σ` is the equality of labelled sequences
  (same length and labels, same ideals of sections on identified stages), not the step-by-step
  relation `CobordantSequence.IsReducedPullback` itself. The equality "`(S', l')` is equal to
  `(T, lT)` through `ψ`" is written out by the recursor of `CobordantSequence`.
* `(W, ℐ, a) ∈ 𝒞_n` and `(Y, g^*ℐ, a) ∈ 𝒞_n` are stated by their conjuncts: an SNC base, log
  smoothness, the bound `n` on the relative logarithmic dimensions of the toroidal charts, and
  `a ≥ 1` (which is the same condition for `g^*ℐ`). The pullback `g^*(ℐ, a)` is
  `⟨ℐ.comap g, a⟩`.
* The base field `k` is any algebraically closed field of characteristic zero rather than `ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case B
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A value `some v` of a chosen witness, or `none` if there is none, satisfies the predicate. -/
private theorem spec_of_dite_choose_eq_some {α : Type*} {P : α → Prop} {v : α}
    (h : (@dite _ (∃ a, P a) (Classical.propDecidable _) (fun h ↦ some (Classical.choose h))
      fun _ ↦ none) = some v) : P v := by
  by_cases hP : ∃ a, P a
  · rw [dif_pos hP] at h
    exact Option.some.inj h ▸ Classical.choose_spec hP
  · rw [dif_neg hP] at h
    exact absurd h (by simp)

/-- If the predicate has a witness, a chosen witness is `some v` with `P v`. -/
private theorem exists_eq_some_of_dite_choose {α : Type*} {P : α → Prop} {o : Option α}
    (ho : (@dite _ (∃ a, P a) (Classical.propDecidable _) (fun h ↦ some (Classical.choose h))
      fun _ ↦ none) = o) (h : ∃ a, P a) : ∃ v, P v ∧ o = some v :=
  ⟨Classical.choose h, Classical.choose_spec h, ho ▸ dif_pos h⟩

/-- **The general construction along test morphisms.** Let `n ≥ 0`, `M'` an order reduction
functor on `𝒞_n^max`, `(W, ℐ, a) ∈ 𝒞_n` and `g : Y ⟶ W` a test morphism with `(Y, g^*ℐ, a) ∈ 𝒞_n`.
If the value of `𝓖(M')` at `(W, ℐ, a)` is the labelled sequence `(S, l)` with last stage `X`, then
`(S, l)` has a reduced pullback `(T, lT)` along `g`, with last stage `Z` and last morphism
`h : Z ⟶ X`, and the value of `𝓖(M')` at `(Y, g^*ℐ, a)` is a labelled sequence `(S', l')`, with
last stage `Z'`, which is equal to `(T, lT)` through some isomorphism `ψ : Z' ⟶ Z`. -/
@[mmp "prop_tzn1_al_general_case_or_two"]
public theorem IsTestMorphism.exists_generalConstruction_eq_some_equalThrough_isReducedPullback
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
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
    -- `(W, ℐ, a) ∈ 𝒞_n`
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (h𝔞 : 1 ≤ 𝔞.m)
    -- `g : Y ⟶ W` a test morphism with `(Y, g^*ℐ, a) ∈ 𝒞_n`
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hB' : IsSNCBase sB' DB') (hY : IsLogSmoothOver sB' DB' fY DY)
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n)
    -- the value `σ = (S, l)` of `𝓖(M')` at `(W, ℐ, a)`, with last stage `X`
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW m X fX DX act s}
    {l : Fin m → Label} {hl : S.IsLabelling l}
    (hσ : generalConstruction k n M' sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩) :
    -- a reduced pullback `g^*σ = (T, lT)`, with last stage `Z` and last morphism `h`
    ∃ (mT : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mT).X
        (Over.mk (fZ ≫ sB')))
      (t : Fin mT → Γ(Z, ⊤)) (T : CobordantSequence sB' DB' fY DY mT Z fZ DZ actZ t)
      (lT : Fin mT → Label) (h : Z ⟶ X),
      S.IsReducedPullback g l T lT h ∧
      -- the value `(S', l')` of `𝓖(M')` at `(Y, g^*ℐ, a)`, with last stage `Z'`
      ∃ (m' : ℕ) (Z' : Scheme.{u}) (fZ' : Z' ⟶ B') (DZ' : Z'.IdealSheafData)
        (actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
          (Over.mk (fZ' ≫ sB')))
        (t' : Fin m' → Γ(Z', ⊤)) (S' : CobordantSequence sB' DB' fY DY m' Z' fZ' DZ' actZ' t')
        (l' : Fin m' → Label) (hl' : S'.IsLabelling l'),
        generalConstruction k n M' sB' DB' fY DY ⟨𝔞.I.comap g, 𝔞.m⟩ =
            some ⟨m', Z', fZ', DZ', actZ', t', ⟨(S', l'), hl'⟩⟩ ∧
        -- `(S', l')` is equal to `(T, lT)` through an isomorphism `ψ`
        ∃ ψ : Z' ⟶ Z, IsIso ψ ∧
          CobordantSequence.rec
            (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
              ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B') (DX₂ : X₂.IdealSheafData)
                (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                  (Over.mk (fX₂ ≫ sB')))
                (t₂ : Fin n₂ → Γ(X₂, ⊤)),
                CobordantSequence sB' DB' fY DY n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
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
                    (∀ e : ℤ,
                      (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                    IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
                S₂ l₂ φ)
            T lT m' Z' fZ' DZ' actZ' t' S' l' ψ := by
  obtain ⟨_, hclean, N, σs, h1, h2, h3, h4, h5, h6, h7⟩ := spec_of_dite_choose_eq_some hσ
  obtain ⟨hex, hall⟩ := IsTestMorphism.exists_isReducedPullback_generalConstruction_run hn hM'
    hB hW hWn h𝔞 hclean hg hY hYn N σs ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩
    ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
  obtain ⟨mT, Z, fZ, DZ, actZ, t, T, lT, h, hRP⟩ := hex
  obtain ⟨hT, N', σY, hRY⟩ := hall mT Z fZ DZ actZ t T lT h hRP
  have hcleanY : IsLogClean sB' fY DY (𝔞.I.comap g) := hg.isLogClean_comap hW hclean
  refine ⟨mT, Z, fZ, DZ, actZ, t, T, lT, h, hRP, ?_⟩
  generalize hgc : generalConstruction k n M' sB' DB' fY DY ⟨𝔞.I.comap g, 𝔞.m⟩ = o
  obtain ⟨ρ', hspec, rfl⟩ := exists_eq_some_of_dite_choose hgc
    ⟨⟨mT, Z, fZ, DZ, actZ, t, ⟨(T, lT), hT⟩⟩, ⟨hB', hY, hYn, h𝔞⟩, hcleanY, N', σY,
      hRY.1.1, hRY.1.2.1, hRY.1.2.2, hRY.2⟩
  obtain ⟨_, -, N'', σ'', g1, g2, g3, g4, g5, g6, g7⟩ := hspec
  obtain ⟨m', Z', fZ', DZ', actZ', t', ⟨⟨S', l'⟩, hl'⟩⟩ := ρ'
  refine ⟨m', Z', fZ', DZ', actZ', t', S', l', hl', rfl, ?_⟩
  have hu := IsLogOrderReductionFunctor.generalConstruction_runs_unique hM' hY
    (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) h𝔞 hcleanY
  obtain ⟨-, -, h3u⟩ := hu
  have hρ := h3u N' N'' σY σ'' ⟨mT, Z, fZ, DZ, actZ, t, ⟨(T, lT), hT⟩⟩
    ⟨m', Z', fZ', DZ', actZ', t', ⟨(S', l'), hl'⟩⟩ hRY ⟨⟨g1, g2, g3⟩, g4, g5, g6, g7⟩
  exact Exists.elim hρ.2 fun ψ hψ ↦ ⟨ψ, hψ.1, hψ.2⟩

end MMP

end
