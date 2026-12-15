module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackSmooth
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackBaseChange

/-!
# Equivariant values along reduced pullbacks

Let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor`), `W` a log
smooth `B`-scheme over an SNC base all of whose toroidal charts have relative logarithmic dimension
`≤ n`, `σ` a labelled cobordant sequence on `W` with last stage `(W_m, T_m)`, and `g : Y → W` a
test morphism (`IsTestMorphism`) such that all toroidal charts of `Y` have relative logarithmic
dimension `≤ n`. Let `Y^{(m)}`, `T^Y_m` and `h_m : Y^{(m)} → W_m` be the last stage of the
construction of the reduced pullback `g^*σ` (`CobordantSequence.IsReducedPullback`). Let `(J, b)`
be a marked ideal of maximal order on `W_m` with `b ≥ 1` and `J` `T_m`-stable, such that the
equivariant value `τ = 𝓜'^{T_m}(W_m, J, b)` (`equivariantValue`) is a sequence whose reduced
pullback `h_m^*τ` is defined. Then `𝓜'^{T^Y_m}(Y^{(m)}, h_m^*J, b) = h_m^*τ`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some`: the equivariant
  value at the pulled-back marked ideal `(h_m^*J, b)` on the last stage of `g^*σ` is a sequence,
  equal to the reduced pullback of the equivariant value at `(J, b)` along `h_m`.

## Implementation notes

* The last stage `(Y^{(m)}, T^Y_m)` of `g^*σ` is the last scheme `Z` of the sequence on `Y` in the
  relation `σ.IsReducedPullback g l σ' l' h_m`, with the action `actZ` of the torus of its index.
* `T_m`-stability of `J` is the equation `J.comap act = J.comap pr`, as for the boundary in
  `IsLogAction`.
* The equivariant value is determined only up to equality of labelled sequences (same length and
  labels and, recursively, the same ideals of sections `J_e(K_i, d_i)` of the centres on identified
  stages). The conclusion is therefore that the value at `(h_m^*J, b)` is some labelled sequence,
  equal in this sense to the given reduced pullback `h_m^*τ`. The equality is written out by the
  recursor of `CobordantSequence`, verbatim as in `equivariantValue`.
* Włodarczyk works over `ℂ`; here the base field is algebraically closed of characteristic zero.
  This is the setting of the base changes of cobordant sequences
  (`CobordantSequence.IsLabelling.exists_isReducedPullback_of_isNormalizedBaseChange`) and of the
  pullback of equivariant values along equivariant test morphisms
  (`CobordantSequence.exists_equivariantValue_comap_eq_some_of_isTestMorphism`), which the case of
  a test morphism that is a base change goes through.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Equivariant values along reduced pullbacks.** Let `F` be an order reduction functor on
`𝒞_n^max` (`n ≥ 0`) over an algebraically closed field of characteristic zero, `(W, D_W, f)` a log
smooth `B`-scheme over the SNC base `(B, D_B)` all of whose toroidal charts have relative
logarithmic dimension `≤ n`, `(σ, l)` a labelled cobordant sequence on `W` with last stage
`(X, D_X, f_X)` and torus action `act`, and `g : Y ⟶ W` a test morphism, all toroidal charts of `Y`
having relative logarithmic dimension `≤ n`. Let `(σ', l')` be the reduced pullback `g^*σ`, with
last stage `Z` (action `actZ`) and last morphism `h : Z ⟶ X`. Let `𝔞 = (J, b)` be a marked ideal of
maximal order on `X` with `b ≥ 1` and `J` stable under `act`, whose equivariant value `F^{T}(X, 𝔞)`
is a labelled sequence `(τ, lτ)` with reduced pullback `(τY, lτY)` along `h`. Then the equivariant
value `F^{T^Y}(Z, h^*J, b)` is a labelled sequence `(S₁, l₁)` equal to `(τY, lτY)`: there is a
morphism `φ` from the last stage of `τY` to that of `S₁` identifying the two sequences step by
step, with the same labels and the same ideals of sections of the centres. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant"]
public theorem CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n true F)
    -- the log smooth `B`-scheme `W` and the labelled sequence `(σ, l)` on it
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} {σ : CobordantSequence sB DB f DW m X fX DX act s}
    {l : Fin m → Label} (hl : σ.IsLabelling l)
    -- the test morphism `g : Y ⟶ W`
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n)
    -- the reduced pullback `g^*σ`, with last stage `Z` and last morphism `h : Z ⟶ X`
    {mY : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin mY → Γ(Z, ⊤)} {σY : CobordantSequence sB' DB' fY DY mY Z fZ DZ actZ t}
    {lY : Fin mY → Label} {h : Z ⟶ X} (hσY : σ.IsReducedPullback g l σY lY h)
    -- the marked ideal `𝔞 = (J, b)` on `X`
    (𝔞 : MarkedIdeal X) (h𝔞 : 1 ≤ 𝔞.m) (hmax : 𝔞.HasMaximalLogOrder fX DX)
    (hstable : 𝔞.I.comap act.smul.left =
      𝔞.I.comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB))).left)
    -- the equivariant value `τ = F^{T_m}(X, 𝔞)`
    {mτ : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτ).X
      (Over.mk (fV ≫ sB))}
    {tV : Fin mτ → Γ(V, ⊤)} {τ : CobordantSequence sB DB fX DX mτ V fV DV actV tV}
    {lτ : Fin mτ → Label} {hτ : τ.IsLabelling lτ}
    (heq : @equivariantValue k _ n true F B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _ act 𝔞 =
      some ⟨mτ, V, fV, DV, actV, tV, ⟨(τ, lτ), hτ⟩⟩)
    -- the reduced pullback `h^*τ`, assumed defined
    {mτY : ℕ} {VY : Scheme.{u}} {fVY : VY ⟶ B'} {DVY : VY.IdealSheafData}
    {actVY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτY).X
      (Over.mk (fVY ≫ sB'))}
    {tVY : Fin mτY → Γ(VY, ⊤)} {τY : CobordantSequence sB' DB' fZ DZ mτY VY fVY DVY actVY tVY}
    {lτY : Fin mτY → Label} {hτY' : VY ⟶ V} (hτY : τ.IsReducedPullback h lτ τY lτY hτY') :
    ∃ (m₁ : ℕ) (X₁ : Scheme.{u}) (fX₁ : X₁ ⟶ B') (DX₁ : X₁.IdealSheafData)
      (act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
        (Over.mk (fX₁ ≫ sB')))
      (t₁ : Fin m₁ → Γ(X₁, ⊤)) (S₁ : CobordantSequence sB' DB' fZ DZ m₁ X₁ fX₁ DX₁ act₁ t₁)
      (l₁ : Fin m₁ → Label) (hl₁ : S₁.IsLabelling l₁),
      @equivariantValue k _ n true F B' Z sB' DB' fZ DZ
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X _ actZ
          ⟨𝔞.I.comap h, 𝔞.m⟩ =
        some ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨(S₁, l₁), hl₁⟩⟩ ∧
      -- `(S₁, l₁)` and `(τY, lτY)` are equal labelled sequences on `Z`
      ∃ φ : VY ⟶ X₁,
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B') (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB')))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB' DB' fZ DZ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
                (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ Z) → Prop)
              (fun _ φ ↦ φ = 𝟙 Z)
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
          S₁ l₁ mτY VY fVY DVY actVY tVY τY lτY φ := by
  cases hg with
  | of_smooth g =>
    exact CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some_of_smooth hn hF
      hB hW hWn hl g hYn hσY 𝔞 h𝔞 hmax hstable heq hτY
  | of_isNormalizedBaseChange hβ hbc =>
    exact CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some_of_isNormalizedBaseChange
      hn hF hB hW hWn hl hβ hbc hYn hσY 𝔞 h𝔞 hmax hstable heq hτY

end MMP

end
