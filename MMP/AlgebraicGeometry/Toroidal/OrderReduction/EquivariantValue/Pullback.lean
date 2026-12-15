module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackValueDefined
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackTwoRoutes
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackChartSmooth
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackChartBaseChange
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackTwoRoutes
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Sequence

/-!
# Equivariant values pull back along equivariant test morphisms

Let `𝓕` be an order reduction functor on `𝒞 ∈ {𝒞_n, 𝒞_n^max}` (`IsLogOrderReductionFunctor`), let
`(W_k, T_k)` be the last stage of a cobordant sequence (`CobordantSequence`) on `W_0`, and let
`(ℐ', b)` be a `T_k`-stable marked ideal on `W_k` whose equivariant value `τ = 𝓕^{T_k}(W_k, ℐ', b)`
(`equivariantValue`) is a labelled sequence. Let `g : Y_k → W_k` be an equivariant test morphism
(`IsTestMorphism`) — smooth, or the projection of a base change along a base modification — from
the last stage `(Y_k, T_k)` of a cobordant sequence on `Y_0`, such as the `k`-th stage of the
pullback of the sequence on `W_0` along a test morphism `Y_0 → W_0`
(`CobordantSequence.exists_pullback_of_smooth`, `CobordantSequence.exists_isNormalizedBaseChange`).
If for every slice chart `ρ : T_k × S → Y_k` (`SliceChart`), with `ι : S → T_k × S` the inclusion
`x ↦ (1, x)`, the triple `(S, ι^* ρ^* g^* ℐ', b)` lies in `𝒞`, then
`𝓕^{T_k}(Y_k, g^*ℐ', b) = g^*τ`, the reduced pullback (`CobordantSequence.IsReducedPullback`).

A surjective slice chart `ρ : T_k × S → W_k`, with value `τ_ρ = 𝓕(S, ι^* ρ^* ℐ', b)`, pulls back to
a surjective slice chart `ρ_P : T_k × P_1 → Y_k` with a test morphism `g_1 : P_1 → S`: in the
smooth case `P_1` is the fibre over `1` of the equivariant projection
`(T_k × S) ×_{W_k} Y_k → T_k`; in the base change case `P_1` is the base change of `S` along the
base modification. Since `𝓕` commutes with test morphisms, the value of `𝓕` at every slice chart of
`Y_k` is a sequence, so `τ_Y = 𝓕^{T_k}(Y_k, g^*ℐ', b)` is a sequence with
`ρ_P^* τ_Y = pr^* g_1^* τ_ρ`, where `pr : T_k × P_1 → P_1` is the projection; composing reduced
pullbacks gives `ρ_P^* g^* τ = pr^* g_1^* τ_ρ` as well, and since equality of labelled sequences is
local along the surjective smooth morphism `ρ_P`, `τ_Y = g^* τ`.

## Main results

* `CobordantSequence.exists_equivariantValue_comap_eq_some_of_isTestMorphism`: the equivariant
  value at the pulled-back marked ideal `(g^*ℐ', b)` on `Y_k` is a labelled sequence, equal to any
  reduced pullback of `τ` along `g`.

## Implementation notes

* The stages `(W_k, T_k)` and `(Y_k, T_k)` are the last schemes `X` and `Y` of cobordant sequences
  `S` on `W_0` and `SY` on `Y_0` of the same length `k`, with the actions `act`, `actY` of the
  torus of their index. The statement is made for any equivariant test morphism `g : Y ⟶ X` between
  such last stages; the case in which `SY` is the pullback of `S` along a test morphism `Y_0 → W_0`
  and `g` the induced morphism is an instance. Equivariance of `g` is a morphism `γ` of `k`-schemes
  with underlying morphism `g` intertwining the two actions, as in
  `CobordantSequence.exists_isNormalizedBaseChange`.
* `T_k`-stability of `ℐ'` is `ℐ'.comap act = ℐ'.comap pr`, as in `IsLogAction`.
* The hypothesis on the slice charts of `Y_k` is the defining conjunction of the class `𝒞` of
  `IsLogOrderReductionFunctor` for `(S, ι^* ρ^* g^* ℐ', b)`.
* No hypothesis `b ≥ 1`, nor a bound `n` on the relative logarithmic dimension of the toroidal
  charts of `W_0` and of `Y_0`, is needed: on `W_k` these are part of the definition of the
  equivariant value `τ`, and on `Y_k` part of the membership of the slice restrictions in `𝒞`.
* Cobordant blow-ups, hence reduced pullbacks and the equivariant value, are determined only up to
  isomorphism. The reduced pullback `g^*τ` is therefore given as a hypothesis
  `τ.IsReducedPullback g …` (it is defined, by
  `CobordantSequence.exists_isReducedPullback_of_smooth` in the smooth case and by
  `CobordantSequence.IsLabelling.exists_isReducedPullback_of_isNormalizedBaseChange` in the base
  change case), and the equality `𝓕^{T_k}(Y_k, g^*ℐ', b) = g^*τ` is an equality of labelled
  sequences up to isomorphism, written out by the recursor of `CobordantSequence` as in
  `equivariantValue`.
* The base field `k` is any algebraically closed field of characteristic `0`, as for the base
  changes of cobordant sequences (`CobordantSequence.exists_isNormalizedBaseChange`).

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The torus `T_i = 𝔾ₘⁱ` of a cobordant sequence of length `i`, as an object over `Spec k`. -/
private noncomputable abbrev TorG (k : Type u) [Field k] (i : ℕ) : Over (Spec (.of k)) :=
  (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X

/-- **Equivariant values pull back.** Let `F` be an order reduction functor on `𝒞_n`
(`maxOrder = false`) or `𝒞_n^max` (`maxOrder = true`) over an algebraically closed field of
characteristic zero. Let `S` be a cobordant sequence of length `i` ending at `(X, D_X, f_X)` with
the action `act` of `T_i`, and `𝔞 = (ℐ', b)` a `T_i`-stable marked ideal on `X` whose equivariant
value `F^{T_i}(X, 𝔞)` is the labelled sequence `(τ, l_τ)`. Let `SY` be a cobordant sequence of
length `i` over `(B', D_{B'})` ending at `(Y, D_Y, f_Y)` with the action `actY` of `T_i`, and
`g : Y ⟶ X` an equivariant test morphism. If for every slice chart `ρ : T_i × S' → Y`, with
`ι : x ↦ (1, x)`, the triple `(S', ι^* ρ^* g^* ℐ', b)` lies in `𝒞`, then for every reduced pullback
`(τ_Y, l_{τ_Y})` of `(τ, l_τ)` along `g` the equivariant value `F^{T_i}(Y, g^*ℐ', b)` is a labelled
sequence `(S₁, l₁)` equal to `(τ_Y, l_{τ_Y})`: there is a morphism `φ` from the last stage of `τ_Y`
to that of `S₁` identifying the two sequences step by step, with the same labels and the same
ideals of sections of the centres. -/
@[mmp "lem_tzn1_al_equivariant_pullback"]
public theorem CobordantSequence.exists_equivariantValue_comap_eq_some_of_isTestMorphism
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} {maxOrder : Bool}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n maxOrder F)
    -- the cobordant sequence `σ_0 = S` on `W`, with last stage `(W_i, T_i) = (X, act)`
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX ≫ sB))}
    {s : Fin i → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW i X fX DX act s)
    -- the `T_i`-stable marked ideal `𝔞 = (ℐ', b)` on `X`
    (𝔞 : MarkedIdeal X)
    (hJ : 𝔞.I.comap act.smul.left = 𝔞.I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    -- the equivariant value `τ = F^{T_i}(X, 𝔞)`
    {mτ : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτ).X
      (Over.mk (fV ≫ sB))}
    {tV : Fin mτ → Γ(V, ⊤)} {τ : CobordantSequence sB DB fX DX mτ V fV DV actV tV}
    {lτ : Fin mτ → Label} {hτ : τ.IsLabelling lτ}
    (heq : @equivariantValue k _ n maxOrder F B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ act 𝔞 =
      some ⟨mτ, V, fV, DV, actV, tV, ⟨(τ, lτ), hτ⟩⟩)
    -- the cobordant sequence `SY` on `Y_0`, with last stage `(Y_i, T_i) = (Y, actY)`
    {B' W' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f' : W' ⟶ B'}
    {DW' : W'.IdealSheafData} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fY ≫ sB'))}
    {t : Fin i → Γ(Y, ⊤)} (SY : CobordantSequence sB' DB' f' DW' i Y fY DY actY t)
    -- the equivariant test morphism `g : Y_i ⟶ W_i`
    {g : Y ⟶ X} (hg : IsTestMorphism sB DB fX DX sB' DB' fY DY g)
    (hγ : ∃ γ : Over.mk (fY ≫ sB') ⟶ Over.mk (fX ≫ sB),
      γ.left = g ∧ actY.smul ≫ γ = (_ ◁ γ) ≫ act.smul)
    -- `(S', (g^*ℐ')_ρ, b) ∈ 𝒞` for every slice chart `ρ` of `Y`
    (hρ : ∀ ρ : @SliceChart k _ B' Y (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
        (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _
        sB' DB' fY actY DY,
      IsSNCBase sB' DB' ∧ IsLogSmoothOver sB' DB' ρ.fS ρ.DS ∧
        (∀ (x : ρ.S) (c : ToroidalChartOverBase sB' DB' ρ.fS ρ.DS x),
          (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ 𝔞.m ∧
        (maxOrder = true → MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
          ⟨((𝔞.I.comap g).comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB') ⟶ _ ⊗ _).left, 𝔞.m⟩))
    -- a reduced pullback `g^*τ`
    {mτY : ℕ} {VY : Scheme.{u}} {fVY : VY ⟶ B'} {DVY : VY.IdealSheafData}
    {actVY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτY).X
      (Over.mk (fVY ≫ sB'))}
    {tVY : Fin mτY → Γ(VY, ⊤)} {τY : CobordantSequence sB' DB' fY DY mτY VY fVY DVY actVY tVY}
    {lτY : Fin mτY → Label} {hτY' : VY ⟶ V} (hτY : τ.IsReducedPullback g lτ τY lτY hτY') :
    ∃ (m₁ : ℕ) (X₁ : Scheme.{u}) (fX₁ : X₁ ⟶ B') (DX₁ : X₁.IdealSheafData)
      (act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
        (Over.mk (fX₁ ≫ sB')))
      (t₁ : Fin m₁ → Γ(X₁, ⊤)) (S₁ : CobordantSequence sB' DB' fY DY m₁ X₁ fX₁ DX₁ act₁ t₁)
      (l₁ : Fin m₁ → Label) (hl₁ : S₁.IsLabelling l₁),
      @equivariantValue k _ n maxOrder F B' Y sB' DB' fY DY
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ actY
          ⟨𝔞.I.comap g, 𝔞.m⟩ =
        some ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨(S₁, l₁), hl₁⟩⟩ ∧
      -- `(S₁, l₁)` and `(τY, lτY)` are equal labelled sequences on `Y`
      ∃ φ : VY ⟶ X₁,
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
          S₁ l₁ mτY VY fVY DVY actVY tVY τY lτY φ := by
  obtain ⟨γ, hγl, hγ'⟩ := hγ
  obtain ⟨h1, h2, h3⟩ :=
    CobordantSequence.equivariantValue_comap_ne_none_of_isTestMorphism hF S 𝔞 hJ
      (by rw [heq]; exact Option.some_ne_none _) SY hg ⟨γ, hγl, hγ'⟩ hρ
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h3
  obtain ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨⟨S₁, l₁⟩, hl₁⟩⟩ := x
  refine ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, S₁, l₁, hl₁, hx, ?_⟩
  show ∃ φ : VY ⟶ X₁, EvIso.EqPay S₁ l₁ τY lτY φ
  obtain ⟨hC, hPτ, -⟩ := EvIso.value_spec heq
  obtain ⟨-, hP₁, -⟩ := EvIso.value_spec hx
  obtain ⟨ρ₀, hs⟩ := CobordantSequence.exists_sliceChart_surjective S
  obtain ⟨σx, hσx⟩ := Option.ne_none_iff_exists'.mp (hC ρ₀).2
  obtain ⟨mσ, Xσ, fXσ, DXσ, actσ, tσ, ⟨⟨σ, lσ⟩, hlσ⟩⟩ := σx
  have hpull : ∃ (ρP : @SliceChart k _ B' Y (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
        (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _
        sB' DB' fY actY DY)
      (γ₁ : Over.mk (ρP.fS ≫ sB') ⟶ Over.mk (ρ₀.fS ≫ sB)),
      IsTestMorphism sB DB ρ₀.fS ρ₀.DS sB' DB' ρP.fS ρP.DS γ₁.left ∧
      IsTestMorphism sB DB ((snd (TorG k i) (Over.mk (ρ₀.fS ≫ sB))).left ≫ ρ₀.fS)
        (ρ₀.DS.comap (snd (TorG k i) (Over.mk (ρ₀.fS ≫ sB))).left) sB' DB'
        ((snd (TorG k i) (Over.mk (ρP.fS ≫ sB'))).left ≫ ρP.fS)
        (ρP.DS.comap (snd (TorG k i) (Over.mk (ρP.fS ≫ sB'))).left) (TorG k i ◁ γ₁).left ∧
      ρP.ρ.left ≫ g = (TorG k i ◁ γ₁).left ≫ ρ₀.ρ.left ∧
      (∀ I : X.IdealSheafData, ((I.comap g).comap ρP.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρP.fS ≫ sB') ⟶ TorG k i ⊗ _).left =
        ((I.comap ρ₀.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ₀.fS ≫ sB) ⟶ TorG k i ⊗ _).left).comap
            γ₁.left) ∧
      Surjective ρP.ρ.left := by
    letI : GrpObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X := torusGrp k i
    haveI : Smooth (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X.hom :=
      smooth_torusMon k i
    cases hg with
    | of_smooth _ =>
      obtain ⟨ρP, g₁, -, -, -, hρP, hsurjP, hideal, hTM, hq⟩ :=
        SliceChart.exists_pullback_of_smooth g ⟨γ, hγl, hγ'⟩ ρ₀
      exact ⟨ρP, g₁, hTM, hq, hρP, hideal, hsurjP hs⟩
    | of_isNormalizedBaseChange hβ h =>
      obtain ⟨S'', g₁, fS'', DS'', hS⟩ := exists_isNormalizedBaseChange_aux ρ₀.isLogSmoothOver hβ
      obtain ⟨γ₁, hlog, ρP, hét, hequiv, hfcomp, hbdry, hγ₁l, hρPγ, hsurjP, hideal, hbc⟩ :=
        SliceChart.exists_comap_of_isNormalizedBaseChange hβ ⟨torusGrp k i, rfl⟩ h
          (seq_isLogAction' SY) ⟨γ, hγl, hγ'⟩ ρ₀ hS
      refine ⟨⟨S'', fS'', DS'', hlog, ρP, hét, hequiv, hfcomp, hbdry⟩, γ₁, ?_,
        IsTestMorphism.of_isNormalizedBaseChange hβ hbc, hρPγ, ?_, hsurjP hs⟩
      · rw [hγ₁l]; exact IsTestMorphism.of_isNormalizedBaseChange hβ hS
      · rw [hγ₁l]; exact hideal
  obtain ⟨ρP, γ₁, hTM, hq, hρP, hideal, hsP⟩ := hpull
  have hg₁k : γ₁.left ≫ ρ₀.fS ≫ sB = ρP.fS ≫ sB' := Over.w γ₁
  have hγe : Over.homMk (U := Over.mk (ρP.fS ≫ sB')) (V := Over.mk (ρ₀.fS ≫ sB)) γ₁.left hg₁k =
      γ₁ := Over.OverMorphism.ext rfl
  have hCρ₀ := (hC ρ₀).1
  have hI : EvIso.IRho ρP ⟨𝔞.I.comap g, 𝔞.m⟩ =
      ⟨(EvIso.IRho ρ₀ 𝔞).I.comap γ₁.left, (EvIso.IRho ρ₀ 𝔞).m⟩ := by
    show (⟨_, _⟩ : MarkedIdeal _) = ⟨_, _⟩
    rw [hideal 𝔞.I]
  have hCP : EvIso.CCl n maxOrder sB' DB' ρP.fS ρP.DS (EvIso.IRho ρP ⟨𝔞.I.comap g, 𝔞.m⟩) :=
    hρ ρP
  rw [hI] at hCP
  obtain ⟨mR, VR, fVR, DVR, actVR, tVR, σR, lσR, hP, hRσP, mP, VP, fVP, DVP, actVP, tVP, σP, lσP,
    hlσP, ψσ, hFσP, hEσ⟩ :=
    hF.2.2.1 sB DB ρ₀.fS ρ₀.DS (EvIso.IRho ρ₀ 𝔞) hCρ₀ sB' DB' ρP.fS ρP.DS γ₁.left hTM hCP
      σ lσ hlσ hσx
  rw [← hI] at hFσP
  obtain ⟨mA, ZA, fZA, DZA, actZA, tA, SA, lA, hA, mA₂, ZA₂, fZA₂, DZA₂, actZA₂, tA₂, SA₂, lA₂,
    hA₂, HA, HA₂, φA, hφA⟩ := hP₁ ρP σP lσP hlσP hFσP
  obtain ⟨m₁', Z₁', fZ₁', DZ₁', actZ₁', t₁', S₁', l₁', h₁', m₂', Z₂', fZ₂', DZ₂', actZ₂', t₂',
    S₂', l₂', h₂', H₁, H₂, φ, hφ⟩ := hPτ ρ₀ σ lσ hlσ hσx
  haveI : Smooth ρP.ρ.left := by haveI := ρP.etale; infer_instance
  haveI : Surjective ρP.ρ.left := hsP
  haveI : Smooth (TorG k i).hom := smooth_torusMon k i
  have hTR := CobordantSequence.IsLabelling.reducedPullback_comm_of_sliceChart hτ ρ₀ hlσ H₁ H₂
    ⟨φ, hφ⟩ hg hTM hg₁k (by rw [hγe]; exact hq) ρP.ρ.left (by rw [hγe]; exact hρP)
    ρP.comp_eq ρP.comap_eq
  obtain ⟨m₃, Z₃, fZ₃, DZ₃, actZ₃, t₃, S₃, l₃, h₃, m₄, Z₄, fZ₄, DZ₄, actZ₄, t₄, S₄, l₄, h₄,
    rB1, rB2, ψT, hψT⟩ := hTR.2.2 hτY hRσP
  haveI : IsIso ψσ := EvIso.EqPay.isIso σR σP hEσ
  obtain ⟨ψ₁, -, hψ₁, -⟩ := rpEq _ HA₂ (EqvVal.EqPay_symm σR hEσ) rB2
  haveI : IsIso ψT := EvIso.EqPay.isIso S₃ S₄ hψT
  have hsym := EqvVal.EqPay_symm S₃ hψT
  have hE := EvIso.EqPay.trans SA (EvIso.EqPay.trans SA hφA hψ₁) hsym
  have hDY : IsReduced DY.subscheme := (EvIso.seq_base_isLogSmoothOver S₁).isReduced
  obtain ⟨φf, hφf, -⟩ := EqvVal.uniq_cover (g := ρP.ρ.left) ρP.comp_eq
    (by rw [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      hDY ρP.ρ.left, ρP.comap_eq]) HA (EvIso.labelOK_of_isLabelling hl₁) rB1
    (rpLabelOK hτY (EvIso.labelOK_of_isLabelling hτ)).1 hE
  exact ⟨φf, hφf⟩

end MMP

end
