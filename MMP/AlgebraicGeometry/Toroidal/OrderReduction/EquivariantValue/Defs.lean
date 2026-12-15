module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction

/-!
# The equivariant value of an order reduction functor

Let `𝓕` be an order reduction functor on a class `𝒞` (`IsLogOrderReductionFunctor`), let a torus
`T` act on a log smooth `B`-scheme `(W, D_W, f)` (`IsLogAction`) and let `(ℐ', b)` be a marked
ideal on `W` with `b ≥ 1` and `ℐ'` `T`-stable. For a slice chart `ρ : T × S → W` (`SliceChart`) let
`ι : S → T × S`, `x ↦ (1, x)`, and `ℐ'_ρ = ι^* ρ^* ℐ'`. The *equivariant value* `𝓕^T(W, ℐ', b)` is
`τ` if

* for every slice chart `ρ`, the triple `(S, ℐ'_ρ, b)` lies in `𝒞` and `τ_ρ = 𝓕(S, ℐ'_ρ, b)` is
  a sequence, and
* `τ` is the only labelled cobordant sequence on `W` (`CobordantSequence.IsLabelling`) with
  `ρ^*τ = pr_S^*τ_ρ` (`CobordantSequence.IsReducedPullback`) for every slice chart `ρ`;

otherwise `𝓕^T(W, ℐ', b) = fail`.

## Main definitions

* `equivariantValue k n maxOrder F sB D_B f D_W G 𝔞`: the equivariant value `𝓕^G(W, 𝔞)` of the
  assignment `F` for the class `𝒞_n` (`maxOrder = false`) or `𝒞_n^max` (`maxOrder = true`), at the
  marked ideal `𝔞` on `W` with its action of `G`.

## Implementation notes

* The assignment `F` has the type of `IsLogOrderReductionFunctor`: `fail` is `none`, and a labelled
  cobordant sequence on `W` is the dependent tuple `⟨m, X, f_X, D_X, act, s, (S, λ)⟩`. The class
  `𝒞` is `𝒞_n` (`maxOrder = false`) or `𝒞_n^max` (`maxOrder = true`). The value is defined for any
  `F`, any monoid object `G` of `Over (Spec k)` acting on `W` and any marked ideal: the definition
  does not assume that `F` is an order reduction functor, that the action is an action on the log
  `B`-scheme, that `b ≥ 1` or that `ℐ'` is `G`-stable.
* The product `T × S` of a slice chart is the scheme `(G ⊗ S).left`, a log smooth `B`-scheme with
  structure morphism `f_S ∘ pr_S` and boundary `pr_S⁻¹(D_S)` (`= ρ⁻¹(D_W)`), and
  `ι = lift (toUnit ≫ η) 𝟙`. Pulled-back ideals are
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`, so `ℐ'_ρ = (ℐ'.comap ρ).comap ι`.
* Cobordant blow-ups and reduced pullbacks are characterised up to isomorphism, so the equality
  `ρ^*τ = pr_S^*τ_ρ` is that some reduced pullback of `τ` along `ρ` equals some reduced pullback
  of `τ_ρ` along `pr_S`, in the sense of equality of labelled sequences: the same length and labels
  and, recursively, the same ideals of sections `J_e(K_i, d_i)` of the centres on identified
  stages, the identification of the `i`-th blow-ups being an isomorphism over the identification of
  the `(i - 1)`-st stages which matches the exceptional coordinates. It is written out by recursion
  on both sequences. In the uniqueness condition on `τ`, "the only" means unique up to equality of
  labelled sequences, and the value is a choice of such a `τ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The *equivariant value* `F^G(W, 𝔞)` of the assignment `F` for the class `𝒞 = 𝒞_n`
(`maxOrder = false`), resp. `𝒞 = 𝒞_n^max` (`maxOrder = true`), at a marked ideal `𝔞 = (ℐ', b)` on
the `B`-scheme `W` with an action of `G`. For a slice chart `ρ : G × S → W` let `ℐ'_ρ = ι^* ρ^* ℐ'`
with `ι : S → G × S`, `x ↦ (1, x)`. The value is a labelled cobordant sequence `τ` on `W` if (i)
for every slice chart `ρ` the triple `(S, ℐ'_ρ, b)` lies in `𝒞` and `τ_ρ = F(S, ℐ'_ρ, b)` is a
sequence, and (ii) `τ` is, up to equality of labelled sequences, the only labelled cobordant
sequence on `W` with `ρ^*τ = pr_S^*τ_ρ` for every slice chart `ρ`. Otherwise the value is `none`
(`fail`). -/
@[mmp "def_tzn1_al_equivariant_value"]
public noncomputable def equivariantValue (k : Type u) [Field k] (n : ℤ) (maxOrder : Bool)
    (F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (G : Over (Spec (.of k))) [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
    (𝔞 : MarkedIdeal W) :
    Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) :=
  -- the class `𝒞_n` (`maxOrder = false`), resp. `𝒞_n^max` (`maxOrder = true`), over `(B, D_B)`
  let C : ∀ {W₀ : Scheme.{u}} (f₀ : W₀ ⟶ B) (D₀ : W₀.IdealSheafData), MarkedIdeal W₀ → Prop :=
    fun f₀ D₀ 𝔟 ↦
      IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f₀ D₀ ∧
        (∀ (w : _) (c : ToroidalChartOverBase sB DB f₀ D₀ w), (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ 𝔟.m ∧ (maxOrder = true → 𝔟.HasMaximalLogOrder f₀ D₀)
  -- equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `(W₀, D₀, f₀)`
  let LEq : ∀ {W₀ : Scheme.{u}} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
      {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
      {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
        (Over.mk (fX₁ ≫ sB))}
      {t₁ : Fin n₁ → Γ(X₁, ⊤)},
      CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁ → (Fin n₁ → Label) →
      ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
        {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
          (Over.mk (fX₂ ≫ sB))}
        {t₂ : Fin n₂ → Γ(X₂, ⊤)},
      CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) → Prop :=
    fun {W₀ f₀ D₀ _ X₁ _ _ _ _} S₁ l₁ {n₂ X₂ fX₂ DX₂ act₂ t₂} S₂ l₂ ↦
      ∃ φ : X₂ ⟶ X₁,
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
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
  -- for a slice chart `ρ : G × S ⟶ W`: the projection `pr_S`, the section `ι : x ↦ (1, x)` and
  -- the marked ideal `(ℐ'_ρ, b) = (ι^* ρ^* ℐ', b)` on `S`
  let pr := fun ρ : SliceChart G sB DB f DW ↦ (snd G (Over.mk (ρ.fS ≫ sB))).left
  let ι := fun ρ : SliceChart G sB DB f DW ↦
    (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ Over.mk (ρ.fS ≫ sB)).left
  let Iρ := fun ρ : SliceChart G sB DB f DW ↦
    (⟨(𝔞.I.comap ρ.ρ.left).comap (ι ρ), 𝔞.m⟩ : MarkedIdeal ρ.S)
  -- `ρ^*τ = pr_S^*τ_ρ` for every slice chart `ρ`, where `τ = (S, l)`
  let P : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB))}
      {s : Fin m → Γ(X, ⊤)},
      CobordantSequence sB DB f DW m X fX DX act s → (Fin m → Label) → Prop :=
    fun {_ X _ _ _ _} S l ↦ ∀ (ρ : SliceChart G sB DB f DW)
      {m' : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
      {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fXτ ≫ sB))}
      {sτ : Fin m' → Γ(Xτ, ⊤)}
      (τ : CobordantSequence sB DB ρ.fS ρ.DS m' Xτ fXτ DXτ actτ sτ)
      (lτ : Fin m' → Label) (hτ : τ.IsLabelling lτ),
      F sB DB ρ.fS ρ.DS (Iρ ρ) = some ⟨m', Xτ, fXτ, DXτ, actτ, sτ, ⟨(τ, lτ), hτ⟩⟩ →
        ∃ (m₁ : ℕ) (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B) (DZ₁ : Z₁.IdealSheafData)
          (actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
            (Over.mk (fZ₁ ≫ sB)))
          (t₁ : Fin m₁ → Γ(Z₁, ⊤))
          (S₁ : CobordantSequence sB DB (pr ρ ≫ ρ.fS) (ρ.DS.comap (pr ρ)) m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁)
          (l₁ : Fin m₁ → Label) (h₁ : Z₁ ⟶ X)
          (m₂ : ℕ) (Z₂ : Scheme.{u}) (fZ₂ : Z₂ ⟶ B) (DZ₂ : Z₂.IdealSheafData)
          (actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
            (Over.mk (fZ₂ ≫ sB)))
          (t₂ : Fin m₂ → Γ(Z₂, ⊤))
          (S₂ : CobordantSequence sB DB (pr ρ ≫ ρ.fS) (ρ.DS.comap (pr ρ)) m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂)
          (l₂ : Fin m₂ → Label) (h₂ : Z₂ ⟶ Xτ),
          S.IsReducedPullback ρ.ρ.left l S₁ l₁ h₁ ∧ τ.IsReducedPullback (pr ρ) lτ S₂ l₂ h₂ ∧
            LEq S₁ l₁ S₂ l₂
  -- clauses (i) and (ii)
  let M : Prop :=
    (∀ ρ : SliceChart G sB DB f DW, C ρ.fS ρ.DS (Iρ ρ) ∧ F sB DB ρ.fS ρ.DS (Iρ ρ) ≠ none) ∧
      ∃ τ : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}),
        P τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2 ∧
        ∀ τ' : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
            (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
              (Over.mk (fX ≫ sB)))
            (s : Fin m → Γ(X, ⊤)),
            {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
              p.1.IsLabelling p.2}),
          P τ'.2.2.2.2.2.2.1.1 τ'.2.2.2.2.2.2.1.2 →
            LEq τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2 τ'.2.2.2.2.2.2.1.1 τ'.2.2.2.2.2.2.1.2
  @dite _ M (Classical.propDecidable M) (fun h ↦ some (Classical.choose h.2)) fun _ ↦ none

end MMP

end
