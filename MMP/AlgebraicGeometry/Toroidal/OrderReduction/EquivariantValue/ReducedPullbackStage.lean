module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Pullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.MarkedIdealRestriction
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals

/-!
# Equivariant values on the stages of a smooth pullback

Let `k` be an algebraically closed field of characteristic zero, let `n` be an integer, and write
`T_m` for the split torus `𝔾_m^m` over `k`. Let `F` be an order reduction functor on the class
`𝒞_n^max` (`IsLogOrderReductionFunctor k n true F`): the triples `(W, ℐ, a)` with `W` a log smooth
scheme over an SNC base, all of whose toroidal charts have relative logarithmic dimension at most
`n`, and `(ℐ, a)` a marked ideal of maximal order on `W` with `a ≥ 1`.

Let `(B, DB)` be an SNC base, `W` a scheme with structure morphism `f : W ⟶ B` and boundary `DW`,
and `S` a cobordant sequence (`CobordantSequence`) of length `m` on `(W, DW, f)` ending at
`(X, DX, fX)`, with the action `act` of `T_m` on `X` and exceptional coordinates `s`. Let `𝔞` be
a marked ideal of maximal order on `X` with `1 ≤ 𝔞.m` and `𝔞.I` stable under `act`, whose
equivariant value `F^{T_m}(X, 𝔞)` (`equivariantValue`) is a labelled sequence `τ`.

Let `g : Y ⟶ W` be smooth, with all toroidal charts of `(Y, (DW.comap g).radical, g ≫ f)` of
relative logarithmic dimension at most `n`, and let `P = X ×_W Y`, with projection `q : P ⟶ X`
and the action `actP` of `T_m` on the factor `X`, be the `m`-th stage of the pullback of `S` along
`g` (`CobordantSequence.exists_pullback_of_smooth`). Then `𝔞.I.comap q` is stable under `actP`; for
every slice chart `ρ : T_m × S' ⟶ P` (`SliceChart`), the marked ideal
`(ι^* ρ^* (𝔞.I.comap q), 𝔞.m)` on `S'`, with `ι : S' ⟶ T_m × S'` the inclusion `x ↦ (1, x)`, lies
in `𝒞_n^max`; and `F^{T_m}(P, (𝔞.I.comap q, 𝔞.m))` is a labelled sequence equal to every reduced
pullback of `τ` along `q` (`CobordantSequence.IsReducedPullback`).

## Main results

* `CobordantSequence.exists_equivariantValue_comap_eq_some_of_isPullback`: in the situation above,
  `𝔞.I.comap q` is stable under `actP`, its restrictions to the slices of the slice charts of `P`
  lie in `𝒞_n^max`, and `F^{T_m}(P, (𝔞.I.comap q, 𝔞.m))` equals every reduced pullback of `τ`
  along `q`.

## Implementation notes

* The `m`-th stage of the pullback of `S` along `g` is given as in the conclusion of
  `CobordantSequence.exists_pullback_of_smooth`: a pullback square of `q : P ⟶ X` and `π₁ : P ⟶ Y`
  over `g` and the composite `X ⟶ W` of the blow-ups of `S`, an action `actP` for which `q` is
  equivariant and `π₁` invariant, and a cobordant sequence on `(Y, (DW.comap g).radical, g ≫ f)`
  ending at `(P, (DX.comap q).radical, q ≫ fX)` with action `actP` and exceptional coordinates the
  pullbacks of `s` along `q`.
* Stability of an ideal `I` on a scheme `Z` under an action `a : T_m × Z ⟶ Z` is
  `I.comap a = I.comap snd`, for the projection `snd : T_m × Z ⟶ Z`, as for the boundary in
  `IsLogAction`. Membership in `𝒞_n^max` is the defining conjunction of the class of
  `IsLogOrderReductionFunctor`.
* Cobordant blow-ups, hence reduced pullbacks and equivariant values, are determined only up to
  isomorphism, so "equal" is equality of labelled sequences (same lengths and labels, and
  recursively the same ideals of sections of the centres on identified stages), written out by the
  recursor of `CobordantSequence` as in `equivariantValue`. A reduced pullback of `τ` along `q`
  exists by `CobordantSequence.exists_isReducedPullback_of_smooth`, `q` being smooth as a base
  change of `g`.
* The base field `k` is an arbitrary algebraically closed field of characteristic zero, not only
  `ℂ`, as in `CobordantSequence.exists_equivariantValue_comap_eq_some_of_isTestMorphism`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Let `F` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor k n true F`)
over an algebraically closed field `k` of characteristic zero, and write `T_m` for the split torus
`𝔾_m^m` over `k`. Let `(B, DB)` be an SNC base, `S` a cobordant sequence of length `m` on
`(W, DW, f)` ending at `(X, DX, fX)` with the action `act` of `T_m`, and `𝔞` a marked ideal of
maximal order on `X` with `1 ≤ 𝔞.m` and `𝔞.I` stable under `act`, whose equivariant value is the
labelled sequence `(τ, lτ)`. Let `g : Y ⟶ W` be smooth, with all toroidal charts of
`(Y, (DW.comap g).radical, g ≫ f)` of relative logarithmic dimension `≤ n`, and let `(P, actP)`
be the `m`-th stage of the pullback of `S` along `g`, with projection `q : P ⟶ X`. Then
`𝔞.I.comap q` is stable under `actP`; for every slice chart `ρ : T_m × S' ⟶ P`, with
`ι : x ↦ (1, x)`, the marked ideal `(ι^* ρ^* (𝔞.I.comap q), 𝔞.m)` on `S'` lies in `𝒞_n^max`; and
for every reduced pullback `(τP, lτP)` of `(τ, lτ)` along `q`, the equivariant value of
`(𝔞.I.comap q, 𝔞.m)` on `P` is a labelled sequence `(S₁, l₁)` equal to `(τP, lτP)`: there is a
morphism `φ` from the last stage of `τP` to that of `S₁` identifying the two sequences step by
step, with the same labels and the same ideals of sections of the centres. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant_pullback_stage"]
public theorem CobordantSequence.exists_equivariantValue_comap_eq_some_of_isPullback
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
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
    -- the cobordant sequence `S` on `W`, with last stage `X` carrying the action `act` of `T_m`
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW m X fX DX act s)
    -- the marked ideal `𝔞` on `X`, of maximal order, with `act`-stable ideal `𝔞.I`
    (𝔞 : MarkedIdeal X) (h𝔞 : 1 ≤ 𝔞.m) (hmax : 𝔞.HasMaximalLogOrder fX DX)
    (hJ : 𝔞.I.comap act.smul.left =
      𝔞.I.comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB))).left)
    -- the equivariant value of `𝔞` is the labelled sequence `(τ, lτ)`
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
    -- the smooth morphism `g : Y ⟶ W`, with the chart bound on `(Y, (DW.comap g).radical, g ≫ f)`
    {Y : Scheme.{u}} (g : Y ⟶ W) [Smooth g]
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y),
      (c.relativeLogDimension : ℤ) ≤ n)
    -- the `m`-th stage `(P, actP)` of the pullback of `S` along `g`, with projection `q : P ⟶ X`
    {P : Scheme.{u}} {q : P ⟶ X} {π₁ : P ⟶ Y}
    {actP : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk ((q ≫ fX) ≫ sB))}
    (hpb : IsPullback q π₁ (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g)
    (hq : actP.smul.left ≫ q = (_ ◁ Over.homMk q ≫ act.smul).left)
    (hπ₁ : actP.smul.left ≫ π₁ = (snd _ (Over.mk ((q ≫ fX) ≫ sB))).left ≫ π₁)
    (SP : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m P (q ≫ fX)
      (DX.comap q).radical actP (fun j ↦ q.appTop (s j))) :
    -- (1) `𝔞.I.comap q` is stable under `actP`
    (𝔞.I.comap q).comap actP.smul.left =
        (𝔞.I.comap q).comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk ((q ≫ fX) ≫ sB))).left ∧
    -- (2) for every slice chart `ρ` of `P`, the restriction to its slice lies in `𝒞_n^max`
    (∀ ρ : @SliceChart k _ B P (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
        (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _
        sB DB (q ≫ fX) actP (DX.comap q).radical,
      IsSNCBase sB DB ∧ IsLogSmoothOver sB DB ρ.fS ρ.DS ∧
        (∀ (x : ρ.S) (c : ToroidalChartOverBase sB DB ρ.fS ρ.DS x),
          (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ 𝔞.m ∧
        MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
          ⟨((𝔞.I.comap q).comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩) ∧
    -- (3) the equivariant value on `P` equals every reduced pullback of `τ` along `q`
    ∀ {mτP : ℕ} {VP : Scheme.{u}} {fVP : VP ⟶ B} {DVP : VP.IdealSheafData}
      {actVP : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτP).X
        (Over.mk (fVP ≫ sB))}
      {tVP : Fin mτP → Γ(VP, ⊤)}
      {τP : CobordantSequence sB DB (q ≫ fX) (DX.comap q).radical mτP VP fVP DVP actVP tVP}
      {lτP : Fin mτP → Label} {hτP' : VP ⟶ V}, τ.IsReducedPullback q lτ τP lτP hτP' →
    ∃ (m₁ : ℕ) (X₁ : Scheme.{u}) (fX₁ : X₁ ⟶ B) (DX₁ : X₁.IdealSheafData)
      (act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
        (Over.mk (fX₁ ≫ sB)))
      (t₁ : Fin m₁ → Γ(X₁, ⊤))
      (S₁ : CobordantSequence sB DB (q ≫ fX) (DX.comap q).radical m₁ X₁ fX₁ DX₁ act₁ t₁)
      (l₁ : Fin m₁ → Label) (hl₁ : S₁.IsLabelling l₁),
      @equivariantValue k _ n true F B P sB DB (q ≫ fX) (DX.comap q).radical
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _ actP
          ⟨𝔞.I.comap q, 𝔞.m⟩ =
        some ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨(S₁, l₁), hl₁⟩⟩ ∧
      -- `(S₁, l₁)` and `(τP, lτP)` are equal labelled sequences on `P`
      ∃ φ : VP ⟶ X₁,
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB (q ≫ fX) (DX.comap q).radical n₂ X₂ fX₂ DX₂ act₂ t₂ →
                (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ P) → Prop)
              (fun _ φ ↦ φ = 𝟙 P)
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
          S₁ l₁ mτP VP fVP DVP actVP tVP τP lτP φ := by
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip ‹_›
  have h1 : (𝔞.I.comap q).comap actP.smul.left =
      (𝔞.I.comap q).comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk ((q ≫ fX) ≫ sB))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hq,
      Over.comp_left, Scheme.IdealSheafData.comap_comp, hJ, ← Scheme.IdealSheafData.comap_comp,
      ← Over.comp_left, whiskerLeft_snd, Over.comp_left]
    rfl
  have hX : IsLogSmoothOver sB DB fX DX := by
    cases S with
    | nil hW => exact hW
    | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'
  have hmaxP : MarkedIdeal.HasMaximalLogOrder (q ≫ fX) (DX.comap q).radical
      ⟨𝔞.I.comap q, 𝔞.m⟩ := by
    rw [MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top]
    have h0 := (MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top fX DX 𝔞).1 hmax
    show logDerivativeIdeal (q ≫ fX) (DX.comap q).radical 𝔞.m (𝔞.I.comap q) = ⊤
    rw [hX.logDerivativeIdeal_comap_of_smooth q 𝔞.I 𝔞.m, h0]
    exact Scheme.IdealSheafData.comap_top _
  have h2 := fun ρ => CobordantSequence.mem_maxOrderClass_of_sliceChart (𝔞 := ⟨𝔞.I.comap q, 𝔞.m⟩)
    SP hB hYn hmaxP h𝔞 h1 ρ
  refine ⟨h1, h2, ?_⟩
  intro mτP VP fVP DVP actVP tVP τP lτP hτP' hτP
  exact CobordantSequence.exists_equivariantValue_comap_eq_some_of_isTestMorphism hF S 𝔞 hJ heq
    SP (IsTestMorphism.of_smooth q) ⟨Over.homMk q, rfl, Over.OverMorphism.ext hq⟩
    (fun ρ => let h := h2 ρ; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2⟩) hτP

end MMP

end
