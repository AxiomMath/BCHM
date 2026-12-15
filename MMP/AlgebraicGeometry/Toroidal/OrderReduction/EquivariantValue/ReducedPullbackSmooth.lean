module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackStage
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackSliceChart
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ConcatenationLiftStep
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealBaseChange
public import MMP.AlgebraicGeometry.IdealSheafFlatSurjective
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.EquivariantRoofAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# Equivariant values along reduced pullbacks: the smooth case

Let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor`), let `f : W → B`
be a log smooth scheme with boundary `D_W` over an SNC base `(B, D_B)`, all of whose toroidal
charts have relative logarithmic dimension `≤ n`, let `σ` be a labelled cobordant sequence on `W`
with last stage `W_m` and torus `T_m`, and let `g : Y → W` be a smooth morphism, `Y` lying over `B`
through `f ∘ g` with boundary `g⁻¹(D_W)_red`, such that all toroidal charts of `Y` have relative
logarithmic dimension `≤ n`. Let `g^*σ` be a reduced pullback of `σ` along `g`
(`CobordantSequence.IsReducedPullback`), with last stage `Y^{(m)}`, torus `T^Y_m` and last morphism
`h_m : Y^{(m)} → W_m`. Let `(J, b)` be a marked ideal of maximal order on `W_m` with `b ≥ 1` and
`J` stable under `T_m`, such that the equivariant value `τ = 𝓜'^{T_m}(W_m, J, b)`
(`equivariantValue`) is a labelled sequence, and let `τ_Y` be a reduced pullback of `τ` along
`h_m`. Then `𝓜'^{T^Y_m}(Y^{(m)}, h_m^*J, b)` is a labelled sequence, equal to `τ_Y`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some_of_smooth`: for a
  smooth `g`, the equivariant value at `(h_m^*J, b)` on the last stage of `g^*σ` is a labelled
  sequence, equal to the reduced pullback `τ_Y` along `h_m` of the equivariant value at `(J, b)`.

## Implementation notes

* The structure on `Y` is that of `IsTestMorphism.of_smooth`: `Y` lies over the base `(B, D_B)`
  through `g ≫ f`, with boundary `(D_W.comap g).radical`.
* The last stage `(Y^{(m)}, T^Y_m)` of `g^*σ` is the last scheme `Z` of the sequence on `Y` in the
  relation `σ.IsReducedPullback g l σ' l' h_m`, with the action `actZ` of the torus of its index.
* Stability of `J` under `T_m` is the equation `J.comap act = J.comap pr`, as for the boundary in
  `IsLogAction`.
* The equivariant value is determined only up to equality of labelled sequences (same length and
  labels and, recursively, the same ideals of sections `J_e(K_i, d_i)` of the centres on identified
  stages). The conclusion is therefore that the value at `(h_m^*J, b)` is some labelled sequence,
  equal in this sense to `τ_Y`. The equality is written out by the recursor of `CobordantSequence`,
  as in `equivariantValue`.
* [Wło] works over `ℂ`; here the base field `k` is any algebraically closed field of characteristic
  zero.

## References

* [Wło] J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*
* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659, §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace ReducedPullbackSmoothAux

/-- The torus `T_n = 𝔾ₘⁿ` of a cobordant sequence. -/
private noncomputable abbrev TorK (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The torus `𝔾ₘᵉ` is smooth over `Spec k`. -/
private theorem smooth_torus_hom {k : Type u} [Field k] (e : ℕ) : Smooth (TorK k e).X.hom := by
  induction e with
  | zero =>
    change Smooth (𝟙 (Spec (.of k)))
    infer_instance
  | succ e ih =>
    haveI := ih
    haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom :=
      Helpers_lem_tzn1_al_centre_descends_euler.smooth_spec_laurent k
    haveI : Smooth (snd (TorK k e).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    have h : ((TorK k e).X ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom =
        (snd (TorK k e).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := (Over.w (snd _ _)).symm
    change Smooth ((TorK k e).X ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom
    rw [h]
    infer_instance

/-- The first projection `A × T ⟶ A` is smooth when `T` is smooth over the base. -/
private theorem smooth_fst_left {S : Scheme.{u}} (A T : Over S) [Smooth T.hom] :
    Smooth (fst A T).left := by
  change Smooth (Limits.pullback.fst A.hom T.hom)
  infer_instance

/-- The square exhibiting `(j ▷ G).left` as the base change of `j.left`. -/
private theorem isPullback_whiskerRight_left {S : Scheme.{u}} {Q X : Over S} (j : Q ⟶ X)
    (G : Over S) : IsPullback (j ▷ G).left (fst Q G).left (fst X G).left j.left := by
  refine IsPullback.of_right (h₁₂ := (snd X G).left) (v₁₃ := G.hom) (h₂₂ := X.hom) ?_ ?_
    (IsPullback.of_hasPullback X.hom G.hom).flip
  · have h1 : (j ▷ G).left ≫ (snd X G).left = (snd Q G).left :=
      congrArg Over.Hom.left (whiskerRight_snd j G)
    rw [h1, Over.w j]
    exact (IsPullback.of_hasPullback Q.hom G.hom).flip
  · exact congrArg Over.Hom.left (whiskerRight_fst j G)

/-- The reduced preimage of the reduction of an ideal sheaf is the reduced preimage of the ideal
sheaf itself. -/
private theorem radical_comap_radical {X Y : Scheme.{u}} (J : Y.IdealSheafData) (g : X ⟶ Y) :
    (J.radical.comap g).radical = (J.comap g).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J.radical.comap g),
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := J.comap g),
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
  congr 2

/-- The preimage of a reduced closed subscheme along a smooth morphism is reduced. -/
private theorem radical_comap_of_smooth {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (Limits.pullback g I.subschemeι) :=
    isReduced_of_smooth (Limits.pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- A morphism with a section is surjective. -/
private theorem surjective_of_section {X Y : Scheme.{u}} (s : Y ⟶ X) (f : X ⟶ Y)
    (h : s ≫ f = 𝟙 Y) : Surjective f := by
  haveI : Surjective (s ≫ f) := by rw [h]; infer_instance
  exact Surjective.of_comp s f

/-- For an isomorphism `Φ : T' × G ≅ T`, the projection `T × S ⟶ T' × S` induced by
`Φ⁻¹ ≫ pr₁` has the section induced by `t ↦ Φ (t, 1)`. -/
private theorem whiskerRight_section {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T' G T : C} [MonObj G] (Φ : T' ⊗ G ⟶ T) [IsIso Φ] (S : C) :
    (lift (𝟙 T') (toUnit T' ≫ MonObj.one) ≫ Φ) ▷ S ≫ (inv Φ ≫ fst T' G) ▷ S = 𝟙 _ := by
  rw [← comp_whiskerRight]
  simp

/-- The last stage of a cobordant sequence is log smooth. -/
private theorem isLogSmoothOver_last {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) : IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

open CobordantSequence in
/-- If the reduced pullback of `τ` along `μ = α ≫ q : Z × 𝔾ₘᵉ ⟶ X` equals the reduced pullback of
`τ_Y` along the first projection `pr₁ : Z × 𝔾ₘᵉ ⟶ Z`, then the equivariant value at `(h^*J, b)` on
the last stage `Z` of `g^*σ` is a labelled sequence equal to `τ_Y`. -/
private theorem exists_value_of_twisted
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} {F : EvIso.FT k}
    (hF : IsLogOrderReductionFunctor k n true F)
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} (σ : CobordantSequence sB DB f DW m X fX DX act s)
    {Y : Scheme.{u}} (g : Y ⟶ W) [Smooth g]
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y),
      (c.relativeLogDimension : ℤ) ≤ n)
    {mY : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k mY).X (Over.mk (fZ ≫ sB))} {t : Fin mY → Γ(Z, ⊤)}
    (σY : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical mY Z fZ DZ actZ t)
    {h : Z ⟶ X} (hfZ : h ≫ fX = fZ)
    (𝔞 : MarkedIdeal X) (h𝔞 : 1 ≤ 𝔞.m) (hmax : 𝔞.HasMaximalLogOrder fX DX)
    (hstable : 𝔞.I.comap act.smul.left =
      𝔞.I.comap (snd (TorK k m).X (Over.mk (fX ≫ sB))).left)
    {mτ : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (TorK k mτ).X (Over.mk (fV ≫ sB))}
    {tV : Fin mτ → Γ(V, ⊤)} {τ : CobordantSequence sB DB fX DX mτ V fV DV actV tV}
    {lτ : Fin mτ → Label} {hτ : τ.IsLabelling lτ}
    (heq : @equivariantValue k _ n true F B X sB DB fX DX (TorK k m).X _ act 𝔞 =
      some ⟨mτ, V, fV, DV, actV, tV, ⟨(τ, lτ), hτ⟩⟩)
    {mτY : ℕ} {VY : Scheme.{u}} {fVY : VY ⟶ B} {DVY : VY.IdealSheafData}
    {actVY : ModObj (TorK k mτY).X (Over.mk (fVY ≫ sB))}
    {tVY : Fin mτY → Γ(VY, ⊤)} {τY : CobordantSequence sB DB fZ DZ mτY VY fVY DVY actVY tVY}
    {lτY : Fin mτY → Label} {hτY' : VY ⟶ V} (hτY : τ.IsReducedPullback h lτ τY lτY hτY')
    -- the fibre product `P = Y ×_W X` with its action and the sequence `SP` on `Y` ending at it
    {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    {actP : ModObj (TorK k m).X (Over.mk ((q ≫ fX) ≫ sB))}
    (hpb : IsPullback q p (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) σ) g)
    (hq : actP.smul.left ≫ q = (_ ◁ Over.homMk q ≫ act.smul).left)
    (hp : actP.smul.left ≫ p = (snd _ (Over.mk ((q ≫ fX) ≫ sB))).left ≫ p)
    (SP : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m P (q ≫ fX)
      (DX.comap q).radical actP (fun j ↦ q.appTop (s j)))
    -- the splitting of the torus and the comparison `α : Z × 𝔾ₘᵉ ≅ P`
    {e : ℕ} (κ : (TorK k mY).X ⟶ (TorK k m).X) (δ : (TorK k e).X ⟶ (TorK k m).X)
    [IsMonHom κ] [IsMonHom δ] [IsIso ((κ ⊗ₘ δ) ≫ MonObj.mul)]
    (hκ : actZ.smul ≫ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ]) =
      (κ ⊗ₘ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul)
    (α : (Over.mk (fZ ≫ sB) ⊗ (TorK k e).X).left ≅ P)
    (hαp : α.hom ≫ p = (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left ≫
      CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Y)
        (fun _ ↦ 𝟙 Y) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) σY)
    (hαq : α.hom ≫ q = (lift (snd _ _ ≫ δ)
      (fst _ _ ≫ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul).left)
    (hαD : (DX.comap q).radical.comap α.hom =
      DZ.comap (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left)
    -- the twisted comparison `μ^*τ = pr₁^*τ_Y`, `μ = α ≫ q`
    [Smooth (α.hom ≫ q)]
    (hμf : (α.hom ≫ q) ≫ fX = (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left ≫ fZ)
    (hμD : (DX.comap (α.hom ≫ q)).radical =
      (DZ.comap (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left).radical)
    (htw : ∀ {rμ : ℕ} {Vμ : Scheme.{u}} {fVμ : Vμ ⟶ B} {DVμ : Vμ.IdealSheafData}
      {actVμ : ModObj (TorK k rμ).X (Over.mk (fVμ ≫ sB))} {tVμ : Fin rμ → Γ(Vμ, ⊤)}
      {τμ : CobordantSequence sB DB ((fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left ≫ fZ)
        (DZ.comap (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left).radical rμ Vμ fVμ DVμ actVμ tVμ}
      {lτμ : Fin rμ → Label} {hμ : Vμ ⟶ V},
      τ.IsReducedPullback (α.hom ≫ q) lτ τμ lτμ hμ →
      ∀ {rpr : ℕ} {Vpr : Scheme.{u}} {fVpr : Vpr ⟶ B} {DVpr : Vpr.IdealSheafData}
      {actVpr : ModObj (TorK k rpr).X (Over.mk (fVpr ≫ sB))} {tVpr : Fin rpr → Γ(Vpr, ⊤)}
      {τpr : CobordantSequence sB DB ((fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left ≫ fZ)
        (DZ.comap (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left).radical rpr Vpr fVpr DVpr
        actVpr tVpr}
      {lτpr : Fin rpr → Label} {hpr : Vpr ⟶ VY},
      τY.IsReducedPullback (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left lτY τpr lτpr hpr →
      ∃ ψ : Vpr ⟶ Vμ, EvIso.EqPay τμ lτμ τpr lτpr ψ) :
    ∃ (m₁ : ℕ) (X₁ : Scheme.{u}) (fX₁ : X₁ ⟶ B) (DX₁ : X₁.IdealSheafData)
      (act₁ : ModObj (TorK k m₁).X (Over.mk (fX₁ ≫ sB)))
      (t₁ : Fin m₁ → Γ(X₁, ⊤)) (S₁ : CobordantSequence sB DB fZ DZ m₁ X₁ fX₁ DX₁ act₁ t₁)
      (l₁ : Fin m₁ → Label) (hl₁ : S₁.IsLabelling l₁),
      @equivariantValue k _ n true F B Z sB DB fZ DZ (TorK k mY).X _ actZ ⟨𝔞.I.comap h, 𝔞.m⟩ =
        some ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨(S₁, l₁), hl₁⟩⟩ ∧
      ∃ φ : VY ⟶ X₁, EvIso.EqPay S₁ l₁ τY lτY φ := by
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
  haveI : Smooth (TorK k e).X.hom := smooth_torus_hom e
  haveI : Smooth (TorK k mY).X.hom := smooth_torus_hom mY
  haveI : Smooth (TorK k m).X.hom := smooth_torus_hom m
  haveI hpr₁ : Smooth (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left := smooth_fst_left _ _
  -- (1) the value on `P` and its equality with `q^*τ`
  obtain ⟨-, -, hvP⟩ := CobordantSequence.exists_equivariantValue_comap_eq_some_of_isPullback
    hF hB σ 𝔞 h𝔞 hmax hstable heq g hYn hpb hq hp SP
  obtain ⟨mP, VP, fVP, DVP, actVP, tVP, τP, lτP, hτP', HτP⟩ :=
    CobordantSequence.exists_isReducedPullback_of_smooth τ lτ q
  obtain ⟨m₁P, X₁P, fX₁P, DX₁P, act₁P, t₁P, S₁P, l₁P, hl₁P, hvalP, φP, hφP⟩ := hvP HτP
  obtain ⟨hCIP, hPP, -⟩ := EvIso.value_spec hvalP
  -- the twisted comparison, on the structure of `Z × 𝔾ₘᵉ` induced by `pr₁`
  obtain ⟨mμ, Vμ, fVμ, DVμ, actVμ, tVμ, τμ, lτμ, hμ, Hτμ⟩ :=
    EvIso.exists_rp_cast (α.hom ≫ q) hμf hμD τ lτ
  obtain ⟨mpr, Vpr, fVpr, DVpr, actVpr, tVpr, τpr, lτpr, hprm, Hτpr⟩ :=
    CobordantSequence.exists_isReducedPullback_of_smooth τY lτY
      (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left
  obtain ⟨ψtw, hψtw⟩ := htw Hτμ Hτpr
  -- labellings
  have hlτY : τY.IsLabelling lτY := EvIso.isLabelling_of_labelOK τY
    (EvIso.rp_labelOK hτY (EvIso.labelOK_of_isLabelling hτ)).1
  -- (2) `h^*J` is stable under the action of `T^Y`
  have hκl := congrArg Over.Hom.left hκ
  simp only [Over.comp_left, Over.homMk_left] at hκl
  have hJZ : (𝔞.I.comap h).comap actZ.smul.left =
      (𝔞.I.comap h).comap (snd (TorK k mY).X (Over.mk (fZ ≫ sB))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hκl,
      Scheme.IdealSheafData.comap_comp, hstable, ← Scheme.IdealSheafData.comap_comp,
      ← Over.comp_left, tensorHom_snd, Over.comp_left]
    rfl
  -- the slice charts of `Z`
  have key : ∀ ρ : @SliceChart k _ B Z (TorK k mY).X _ sB DB fZ actZ DZ,
      ((IsSNCBase sB DB ∧ IsLogSmoothOver sB DB ρ.fS ρ.DS ∧
        (∀ (x : ρ.S) (c : ToroidalChartOverBase sB DB ρ.fS ρ.DS x),
          (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ 𝔞.m ∧
        (true = true → MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
          ⟨((𝔞.I.comap h).comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩)) ∧
      F sB DB ρ.fS ρ.DS
        ⟨((𝔞.I.comap h).comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ ≠
        none) ∧
      @EqvVal.PPredAt k _ F B Z sB DB fZ DZ (TorK k mY).X _ actZ ⟨𝔞.I.comap h, 𝔞.m⟩ ρ
        _ _ _ _ _ _ τY lτY := by
    intro ρ
    obtain ⟨ρP, hρPΦ, hEt, hsm, hcomp, hcomap, -, -, hL, hprρ⟩ :=
      SliceChart.exists_chart_of_iso_pullback σ σY hfZ hpb actP hq hp κ δ hκ α hαp hαq hαD ρ
    let ρP' : @SliceChart k _ B P (TorK k m).X _ sB DB (q ≫ fX) actP (DX.comap q).radical :=
      @SliceChart.mk k _ B P _ _ sB DB (q ≫ fX) actP _ ρ.S ρ.fS ρ.DS ρ.isLogSmoothOver ρP hEt
        hsm hcomp hcomap
    have hI : EvIso.IRho ρP' ⟨𝔞.I.comap q, 𝔞.m⟩ =
        ⟨((𝔞.I.comap h).comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ := by
      show (⟨_, _⟩ : MarkedIdeal ρ.S) = ⟨_, _⟩
      congr 1
      exact hL 𝔞.I
    obtain ⟨hC, hFne⟩ := hCIP ρP'
    rw [hI] at hC hFne
    refine ⟨⟨hC, hFne⟩, ?_⟩
    intro m' Xτ fXτ DXτ actτ sτ τρ lτρ hτρ hFρ
    -- the slice condition for the value on `P` at `ρ_P`
    have hFρ' : F sB DB ρP'.fS ρP'.DS (EvIso.IRho ρP' ⟨𝔞.I.comap q, 𝔞.m⟩) =
        some ⟨m', Xτ, fXτ, DXτ, actτ, sτ, ⟨(τρ, lτρ), hτρ⟩⟩ := by
      rw [hI]; exact hFρ
    obtain ⟨mR₁, ZR₁, fZR₁, DZR₁, actZR₁, tR₁, R₁, lR₁, hR₁, mR₂, ZR₂, fZR₂, DZR₂, actZR₂, tR₂,
      R₂, lR₂, hR₂, HR₁, HR₂, φR, hφR⟩ := hPP ρP' τρ lτρ hτρ hFρ'
    -- the reduced pullbacks of `τ_Y` along `ρ` and of `τ_ρ` along `pr`
    haveI : IsReduced ρ.DS.subscheme := ρ.isLogSmoothOver.isReduced
    haveI : Smooth (snd (TorK k mY).X (Over.mk (ρ.fS ≫ sB))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    haveI : Smooth (snd (TorK k m).X (Over.mk (ρ.fS ≫ sB))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    have hDρ : (DZ.comap ρ.ρ.left).radical =
        ρ.DS.comap (snd (TorK k mY).X (Over.mk (ρ.fS ≫ sB))).left := by
      rw [ρ.comap_eq]; exact radical_comap_of_smooth _ _
    obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, H₁⟩ :=
      EvIso.exists_rp_cast ρ.ρ.left ρ.comp_eq hDρ τY lτY
    obtain ⟨m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂, H₂⟩ :=
      EvIso.exists_rp_cast (snd (TorK k mY).X (Over.mk (ρ.fS ≫ sB))).left rfl
        (radical_comap_of_smooth _ _) τρ lτρ
    -- the smooth surjection `p × id : T × S ⟶ T^Y × S`
    let pT : (TorK k m).X ⟶ (TorK k mY).X :=
      inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ≫ fst (TorK k mY).X (TorK k e).X
    haveI : Smooth (fst (TorK k mY).X (TorK k e).X).left := smooth_fst_left _ _
    haveI : Smooth pT.left := by
      simp only [pT, Over.comp_left]; infer_instance
    haveI hg'sm : Smooth (pT ▷ Over.mk (ρ.fS ≫ sB)).left :=
      MorphismProperty.of_isPullback (P := @Smooth)
        (isPullback_whiskerRight_left pT (Over.mk (ρ.fS ≫ sB))).flip inferInstance
    haveI hg'su : Surjective (pT ▷ Over.mk (ρ.fS ≫ sB)).left := by
      refine surjective_of_section ((lift (𝟙 _) (toUnit _ ≫ MonObj.one) ≫
        ((κ ⊗ₘ δ) ≫ MonObj.mul)) ▷ Over.mk (ρ.fS ≫ sB)).left _ ?_
      rw [← Over.comp_left, whiskerRight_section]
      rfl
    have hsnd : (pT ▷ Over.mk (ρ.fS ≫ sB)).left ≫
        (snd (TorK k mY).X (Over.mk (ρ.fS ≫ sB))).left =
        (snd (TorK k m).X (Over.mk (ρ.fS ≫ sB))).left := by
      rw [← Over.comp_left, whiskerRight_snd]
    have hfg' : (pT ▷ Over.mk (ρ.fS ≫ sB)).left ≫
        ((snd (TorK k mY).X (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) =
        (snd (TorK k m).X (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := by
      rw [← Category.assoc, hsnd]
    have hDg' : ((ρ.DS.comap (snd (TorK k mY).X (Over.mk (ρ.fS ≫ sB))).left).comap
        (pT ▷ Over.mk (ρ.fS ≫ sB)).left).radical =
        ρ.DS.comap (snd (TorK k m).X (Over.mk (ρ.fS ≫ sB))).left := by
      rw [← Scheme.IdealSheafData.comap_comp, hsnd]; exact radical_comap_of_smooth _ _
    -- the reduced pullbacks of `ρ^*τ_Y` and `pr^*τ_ρ` along `p × id`
    obtain ⟨mT, ZT, fZT, DZT, actZT, tT, T₁, lT₁, hT₁, HT₁⟩ :=
      EvIso.exists_rp_cast (pT ▷ Over.mk (ρ.fS ≫ sB)).left hfg' hDg' S₁ l₁
    obtain ⟨mT', ZT', fZT', DZT', actZT', tT', T₂, lT₂, hT₂, HT₂⟩ :=
      EvIso.exists_rp_cast (pT ▷ Over.mk (ρ.fS ≫ sB)).left hfg' hDg' S₂ l₂
    -- `ρ ∘ (p × id) = pr₁ ∘ α⁻¹ ∘ ρ_P`
    haveI : Etale ρP.left := hEt
    have hw1 : (pT ▷ Over.mk (ρ.fS ≫ sB)).left ≫ ρ.ρ.left =
        (ρP.left ≫ α.inv) ≫ (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left := by
      rw [Category.assoc, hprρ, Over.comp_left]
    have hfA : (ρP.left ≫ α.inv) ≫ ((fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left ≫ fZ) =
        (snd (TorK k m).X (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := by
      rw [← Category.assoc, ← hw1, Category.assoc, ρ.comp_eq, ← Category.assoc, hsnd]
    have hDA : (((DZ.comap (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left).radical).comap
        (ρP.left ≫ α.inv)).radical =
        ρ.DS.comap (snd (TorK k m).X (Over.mk (ρ.fS ≫ sB))).left := by
      rw [radical_comap_radical, ← Scheme.IdealSheafData.comap_comp, ← hw1,
        Scheme.IdealSheafData.comap_comp, ρ.comap_eq, ← Scheme.IdealSheafData.comap_comp, hsnd]
      exact radical_comap_of_smooth _ _
    have hD4 : (((DX.comap q).radical).comap ρP.left).radical =
        ρ.DS.comap (snd (TorK k m).X (Over.mk (ρ.fS ≫ sB))).left := by
      rw [hcomap]; exact radical_comap_of_smooth _ _
    obtain ⟨mA, ZA, fZA, DZA, actZA, tA, A₂, lA₂, hA₂, HA₂⟩ :=
      EvIso.exists_rp_cast (ρP.left ≫ α.inv) hfA hDA τpr lτpr
    obtain ⟨mA', ZA', fZA', DZA', actZA', tA', A₃, lA₃, hA₃, HA₃⟩ :=
      EvIso.exists_rp_cast (ρP.left ≫ α.inv) hfA hDA τμ lτμ
    obtain ⟨mA'', ZA'', fZA'', DZA'', actZA'', tA'', A₄, lA₄, hA₄, HA₄⟩ :=
      EvIso.exists_rp_cast ρP.left hcomp hD4 τP lτP
    -- the chain of equalities on `T × S`
    obtain ⟨ψ₁, hψ₁⟩ := EqvVal.two_routes hw1 H₁ HT₁ Hτpr HA₂
    obtain ⟨ψ₂, hψ₂iso, hψ₂, -⟩ := EvIso.rp_aux _ HA₃ hψtw HA₂
    haveI := hψ₂iso
    have hψ₂' := EqvVal.EqPay_symm A₃ hψ₂
    have hw3 : (ρP.left ≫ α.inv) ≫ (α.hom ≫ q) = ρP.left ≫ q := by simp
    obtain ⟨ψ₃, hψ₃⟩ := EqvVal.two_routes hw3 Hτμ HA₃ HτP HA₄
    obtain ⟨ψ₄, hψ₄iso, hψ₄, -⟩ := EvIso.rp_aux _ HR₁ hφP HA₄
    haveI := hψ₄iso
    have hψ₄' := EqvVal.EqPay_symm R₁ hψ₄
    have c6 := H₂.comp HT₂
    rw [hsnd] at c6
    obtain ⟨ψ₆, -, hψ₆, -⟩ := EvIso.rp_aux _ HR₂ (EvIso.EqPay.refl τρ lτρ) c6
    have hEq := EvIso.EqPay.trans _ (EvIso.EqPay.trans _ (EvIso.EqPay.trans _
      (EvIso.EqPay.trans _ (EvIso.EqPay.trans _ hψ₁ hψ₂') hψ₃) hψ₄') hφR) hψ₆
    -- descent along `p × id`
    obtain ⟨φ', hφ', -⟩ := EqvVal.uniq_cover (pT ▷ Over.mk (ρ.fS ≫ sB)).left hfg' hDg' HT₁
      (EvIso.rp_labelOK H₁ (EvIso.labelOK_of_isLabelling hlτY)).1 HT₂
      (EvIso.rp_labelOK H₂ (EvIso.labelOK_of_isLabelling hτρ)).1 hEq
    exact ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂,
      H₁, H₂, φ', hφ'⟩
  -- the value on `Z` is a labelled sequence, equal to `τ_Y`
  have hne := CobordantSequence.equivariantValue_ne_none hF σY ⟨𝔞.I.comap h, 𝔞.m⟩ hJZ
    (fun ρ => (key ρ).1)
  obtain ⟨⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨⟨S₁, l₁⟩, hl₁⟩⟩, hvZ⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨-, -, huniq⟩ := EvIso.value_spec hvZ
  obtain ⟨φ, hφ⟩ := huniq τY lτY hlτY
    ((EqvVal.PPred_iff F sB DB fZ DZ _ _ τY lτY).mpr (fun ρ => (key ρ).2))
  exact ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, S₁, l₁, hl₁, hvZ, φ, hφ⟩

/-! ### The actions of the torus on the stages of an equivariant value -/

namespace StageActs

private theorem isPullback_whiskerLeft_left {Y : Scheme.{u}} (V W W' : Over Y) (f : W ⟶ W') :
    IsPullback (snd V W).left (V ◁ f).left f.left (snd V W').left := by
  have h1 : IsPullback (Limits.pullback.fst V.hom W.hom) (Limits.pullback.snd V.hom W.hom)
      V.hom W.hom := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (Limits.pullback.fst V.hom W'.hom)
      (Limits.pullback.snd V.hom W'.hom) V.hom W'.hom := IsPullback.of_hasPullback _ _
  have e1 : (V ◁ f).left ≫ Limits.pullback.fst V.hom W'.hom = Limits.pullback.fst V.hom W.hom := by
    have := congrArg (·.left) (whiskerLeft_fst V f)
    simpa using this
  have e2 : (V ◁ f).left ≫ Limits.pullback.snd V.hom W'.hom =
      Limits.pullback.snd V.hom W.hom ≫ f.left := by
    have := congrArg (·.left) (whiskerLeft_snd V f)
    simpa using this
  have h3 : IsPullback ((V ◁ f).left ≫ Limits.pullback.fst V.hom W'.hom)
      (Limits.pullback.snd V.hom W.hom) V.hom (f.left ≫ W'.hom) := by
    rw [e1, Over.w f]; exact h1
  exact (IsPullback.of_right h3 e2 h2).flip

private theorem smooth_snd_left {Y : Scheme.{u}} (V W : Over Y) [Smooth V.hom] :
    Smooth (snd V W).left := by
  change Smooth (Limits.pullback.snd V.hom W.hom)
  infer_instance

private theorem e1_aux {Y : Scheme.{u}} (G : Over Y)
    [MonObj G] {X S₁ : Over Y} [ModObj G X] (r : G ⊗ S₁ ⟶ X)
    (hrG : (α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁) ≫ r = (G ◁ r) ≫ ModObj.smul (M := G) (X := X)) :
    (G ◁ r).left ≫ (ModObj.smul (M := G) (X := X)).left =
      ((α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁)).left ≫ r.left := by
  rw [← Over.comp_left, ← Over.comp_left, ← hrG, Category.assoc]

private theorem e2_aux {Y : Scheme.{u}} (G : Over Y)
    [MonObj G] {X S₁ : Over Y} (r : G ⊗ S₁ ⟶ X) :
    (G ◁ r).left ≫ (snd G X).left = (snd G (G ⊗ S₁)).left ≫ r.left := by
  rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left]

private theorem e3_aux {Y : Scheme.{u}} (G : Over Y)
    [MonObj G] {S₁ : Over Y} :
    ((α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁)).left ≫ (snd G S₁).left =
      (snd G (G ⊗ S₁)).left ≫ (snd G S₁).left := by
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  simp

/-- Stability of the ideals of sections descends along a translation chart `r : G × S₁ ⟶ X`. -/
private theorem stable_step {Y : Scheme.{u}} (G : Over Y)
    [MonObj G] [Smooth G.hom] {X S₁ : Over Y} [ModObj G X] (r : G ⊗ S₁ ⟶ X) [Smooth r.left]
    (hr : Function.Surjective r.left)
    (hrG : (α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁) ≫ r = (G ◁ r) ≫ ModObj.smul (M := G) (X := X))
    (K : X.left.IdealSheafData) (K₁ : S₁.left.IdealSheafData) {d : ℕ} (hd : 0 < d) {e : ℤ}
    (hK : weightedSectionIdeal (K.comap r.left) d e =
      weightedSectionIdeal (K₁.comap (snd G S₁).left) d e) :
    (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := X)).left =
      (weightedSectionIdeal K d e).comap (snd G X).left := by
  have hP := isPullback_whiskerLeft_left G (G ⊗ S₁) X r
  haveI : Smooth (G ◁ r).left :=
    MorphismProperty.of_isPullback (P := @Smooth) hP (show Smooth r.left from inferInstance)
  haveI hsr : Surjective r.left := ⟨fun y => hr y⟩
  haveI : Surjective (G ◁ r).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hP hsr
  haveI : Smooth (snd G S₁).left := smooth_snd_left G S₁
  have hL : (weightedSectionIdeal K d e).comap r.left =
      (weightedSectionIdeal K₁ d e).comap (snd G S₁).left := by
    rw [← weightedSectionIdeal_comap_of_smooth r.left K hd e, hK,
      weightedSectionIdeal_comap_of_smooth (snd G S₁).left K₁ hd e]
  refine IdealSheafData.eq_of_comap_eq_of_flat_of_surjective (G ◁ r).left ?_
  have A := (Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K d e)
    (G ◁ r).left (ModObj.smul (M := G) (X := X)).left).symm
  have B := (Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K d e)
    (G ◁ r).left (snd G X).left).symm
  have C := Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K₁ d e)
    ((α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁)).left (snd G S₁).left
  have D := Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K₁ d e)
    (snd G (G ⊗ S₁)).left (snd G S₁).left
  have E := Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K d e)
    ((α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁)).left r.left
  have F := Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K d e)
    (snd G (G ⊗ S₁)).left r.left
  rw [e1_aux G r hrG] at A
  rw [e2_aux G r] at B
  rw [e3_aux] at C
  rw [A, B, E, F, hL, ← C, ← D]

/-- `A ≤ J_e(L, d)` as soon as `g^d ∈ L^e` for `g ∈ A`. -/
private lemma le_weightedSectionIdeal_of_pow_mem {X : Scheme.{u}} (A L : X.IdealSheafData) {d e : ℕ}
    (h : ∀ (U : X.affineOpens) (g : Γ(X, U)), g ∈ A.ideal U → g ^ d ∈ (L ^ e).ideal U) :
    A ≤ weightedSectionIdeal L d (e : ℤ) := by
  unfold weightedSectionIdeal
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U g hg
  refine Ideal.subset_span ⟨Polynomial.X - Polynomial.C (g ^ d), Polynomial.monic_X_sub_C _,
    by simp, ?_⟩
  intro i
  simp only [Int.toNat_natCast]
  rcases subsingleton_or_nontrivial Γ(X, U.1) with hs | hnt
  · rw [Subsingleton.elim (Polynomial.coeff _ i) 0]; exact Ideal.zero_mem _
  by_cases h' : 1 < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
    · exact Ideal.zero_mem _
    · rw [Polynomial.natDegree_X_sub_C]; exact h'
  · have h'' : i = 0 ∨ i = 1 := by omega
    rcases h'' with rfl | rfl
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
        zero_sub, Polynomial.natDegree_X_sub_C, tsub_zero, pow_one]
      exact (Ideal.neg_mem_iff _).2 (h U g hg)
    · rw [Polynomial.natDegree_X_sub_C, Nat.sub_self, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top

/-- `J_e(K^c, c d) = J_e(K, d)`. -/
private theorem weightedSectionIdeal_pow_mul {X : Scheme.{u}} (K : X.IdealSheafData) {c d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (e : ℤ) :
    weightedSectionIdeal (K ^ c) (c * d) e = weightedSectionIdeal K d e := by
  refine le_antisymm ?_ ?_
  · refine weightedSectionIdeal_le_of_le_weightedSectionIdeal' (Nat.mul_pos hc hd) hd ?_ e
    refine le_weightedSectionIdeal_of_pow_mem (K ^ c) K (d := d) (e := c * d) ?_
    intro U g hg
    have : g ^ d ∈ ((K ^ c).ideal U) ^ d := Ideal.pow_mem_pow hg d
    simpa [Scheme.IdealSheafData.ideal_pow, pow_mul] using this
  · refine weightedSectionIdeal_le_of_le_weightedSectionIdeal' hd (Nat.mul_pos hc hd) ?_ e
    refine le_weightedSectionIdeal_of_pow_mem K (K ^ c) (d := c * d) (e := d) ?_
    intro U g hg
    have : g ^ (c * d) ∈ (K.ideal U) ^ (c * d) := Ideal.pow_mem_pow hg _
    simpa [Scheme.IdealSheafData.ideal_pow, pow_mul] using this

private noncomputable abbrev saGm (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- A cobordant blow-up depends only on the ideals of sections of its centre. -/
private theorem isCobordantBlowup_of_sections_eq {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) {K K' : W.IdealSheafData} {d d' : ℕ} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    [ModObj (saGm k) (Over.mk (σ ≫ p))]
    (hJ : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e)
    (h : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d' σ s := by
  have hR : ∀ U : W.affineOpens, weightedReesAlgebra K d U = weightedReesAlgebra K' d' U := by
    intro U
    refine Submodule.ext fun g => ?_
    change (∀ e : ℤ, _ ∈ _) ↔ (∀ e : ℤ, _ ∈ _)
    simp only [hJ]
  refine ⟨h.smul_comp, fun U => ?_⟩
  have := h.exists_chart U
  have hV : weightedReesVertexIdeal K d U = weightedReesVertexIdeal K' d' U := by
    unfold weightedReesVertexIdeal
    rw [hR U]
  rw [hR U, hV] at this
  exact this

private theorem isPullback_whiskerLeft_left' {Y : Scheme.{u}} (V W W' : Over Y) (f : W ⟶ W') :
    IsPullback (snd V W).left (V ◁ f).left f.left (snd V W').left := by
  have h1 : IsPullback (Limits.pullback.fst V.hom W.hom) (Limits.pullback.snd V.hom W.hom)
      V.hom W.hom := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (Limits.pullback.fst V.hom W'.hom)
      (Limits.pullback.snd V.hom W'.hom) V.hom W'.hom := IsPullback.of_hasPullback _ _
  have e1 : (V ◁ f).left ≫ Limits.pullback.fst V.hom W'.hom = Limits.pullback.fst V.hom W.hom := by
    have := congrArg (·.left) (whiskerLeft_fst V f)
    simpa using this
  have e2 : (V ◁ f).left ≫ Limits.pullback.snd V.hom W'.hom =
      Limits.pullback.snd V.hom W.hom ≫ f.left := by
    have := congrArg (·.left) (whiskerLeft_snd V f)
    simpa using this
  have h3 : IsPullback ((V ◁ f).left ≫ Limits.pullback.fst V.hom W'.hom)
      (Limits.pullback.snd V.hom W.hom) V.hom (f.left ≫ W'.hom) := by
    rw [e1, Over.w f]; exact h1
  exact (IsPullback.of_right h3 e2 h2).flip

private theorem smooth_snd_left' {Y : Scheme.{u}} (V W : Over Y) [Smooth V.hom] :
    Smooth (snd V W).left := by
  change Smooth (Limits.pullback.snd V.hom W.hom)
  infer_instance

private theorem eqv_of_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G Q Q' Z Y : C} [MonObj G] (f : Q' ⟶ Q) (ι : Z ≅ G ⊗ Q') (r' : G ⊗ Q' ⟶ Y)
    (act : G ⊗ Y ⟶ Y)
    (h : ∀ τZ : G ⊗ Z ⟶ Z,
      τZ ≫ ι.hom ≫ (G ◁ f) = (G ◁ (ι.hom ≫ (G ◁ f))) ≫ ((α_ G G Q).inv ≫ (MonObj.mul ▷ Q)) →
      τZ ≫ ι.hom ≫ snd G Q' = snd G Z ≫ ι.hom ≫ snd G Q' →
      (G ◁ (ι.hom ≫ r')) ≫ act = τZ ≫ ι.hom ≫ r') :
    (α_ G G Q').inv ≫ (MonObj.mul ▷ Q') ≫ r' = (G ◁ r') ≫ act := by
  let τZ : G ⊗ Z ⟶ Z := (G ◁ ι.hom) ≫ ((α_ G G Q').inv ≫ (MonObj.mul ▷ Q')) ≫ ι.inv
  have hnat : (α_ G G Q').inv ≫ (MonObj.mul ▷ Q') ≫ (G ◁ f) =
      (G ◁ (G ◁ f)) ≫ (α_ G G Q).inv ≫ (MonObj.mul ▷ Q) := by
    rw [← whisker_exchange, ← Category.assoc, ← Category.assoc,
      associator_inv_naturality_right]
  have hsnd : (α_ G G Q').inv ≫ (MonObj.mul ▷ Q') ≫ snd G Q' = snd G (G ⊗ Q') ≫ snd G Q' := by
    simp
  have h1 : τZ ≫ ι.hom ≫ (G ◁ f) =
      (G ◁ (ι.hom ≫ (G ◁ f))) ≫ ((α_ G G Q).inv ≫ (MonObj.mul ▷ Q)) := by
    simp only [τZ, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [hnat]
  have h2 : τZ ≫ ι.hom ≫ snd G Q' = snd G Z ≫ ι.hom ≫ snd G Q' := by
    simp only [τZ, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hsnd, ← Category.assoc, whiskerLeft_snd, Category.assoc]
  have h3 := h τZ h1 h2
  simp only [τZ, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc] at h3
  have : IsIso (G ◁ ι.hom) := inferInstance
  exact ((cancel_epi (G ◁ ι.hom)).1 h3).symm

/-- One step of the induction: stability of the ideals of sections, the lifted action, and the
equivariance of the next chart map. -/
private theorem stage_step {k : Type u} [Field k]
    {X X' Q Q' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pQ : Q ⟶ Spec (.of k)}
    {G G' : Over (Spec (.of k))} [GrpObj G] [GrpObj G'] [Smooth G.hom] [Smooth G'.hom]
    (actG : ModObj G (Over.mk pX)) (actG' : ModObj G' (Over.mk pX))
    (hcomm : (G ◁ actG'.smul) ≫ actG.smul =
      lift (snd G (G' ⊗ Over.mk pX) ≫ fst G' (Over.mk pX))
          (lift (fst G (G' ⊗ Over.mk pX)) (snd G (G' ⊗ Over.mk pX) ≫ snd G' (Over.mk pX))) ≫
        (G' ◁ actG.smul) ≫ actG'.smul)
    (r : G ⊗ Over.mk pQ ⟶ Over.mk pX) [Smooth r.left] (hr : Function.Surjective r.left)
    (hrG : (α_ G G (Over.mk pQ)).inv ≫ (MonObj.mul ▷ Over.mk pQ) ≫ r =
      (G ◁ r) ≫ ModObj.smul (M := G) (X := Over.mk pX))
    {K : X.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj (saGm k) (Over.mk (σ ≫ pX))] (hσ : IsCobordantBlowup pX K d σ s)
    (hJ' : ∀ e : ℤ, (weightedSectionIdeal K d e).comap actG'.smul.left =
      (weightedSectionIdeal K d e).comap (snd G' (Over.mk pX)).left)
    (actX'τ : ModObj (G' ⊗ saGm k) (Over.mk (σ ≫ pX)))
    (hστ : actX'τ.smul.left ≫ σ =
      ((fst G' (saGm k) ⊗ₘ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ) ≫
        actG'.smul).left)
    (hsτ : actX'τ.smul.left.appTop s =
      (fst _ _ ≫ snd G' (saGm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ pX))).left.appTop s)
    {Kρ : Q.IdealSheafData} {dρ : ℕ} (hdρ : 0 < dρ) {σρ : Q' ⟶ Q} {sρ : Γ(Q', ⊤)}
    [ModObj (saGm k) (Over.mk (σρ ≫ pQ))] (hσρ : IsCobordantBlowup pQ Kρ dρ σρ sρ)
    (hE : ∀ e : ℤ, weightedSectionIdeal (K.comap r.left) d e =
      weightedSectionIdeal (Kρ.comap (snd G (Over.mk pQ)).left) dρ e)
    (r' : G ⊗ Over.mk (σρ ≫ pQ) ⟶ Over.mk (σ ≫ pX))
    (hr'σ : r'.left ≫ σ =
      (G ◁ Over.homMk (U := Over.mk (σρ ≫ pQ)) (V := Over.mk pQ) σρ).left ≫ r.left)
    (hr's : r'.left.appTop s = (snd G (Over.mk (σρ ≫ pQ))).left.appTop sρ) :
    (∀ e : ℤ, (weightedSectionIdeal K d e).comap actG.smul.left =
      (weightedSectionIdeal K d e).comap (snd G (Over.mk pX)).left) ∧
    ∃ (b : ModObj ((G ⊗ G') ⊗ saGm k) (Over.mk (σ ≫ pX)))
      (actT : ModObj G (Over.mk (σ ≫ pX))),
      b.smul.left ≫ σ =
        ((fst (G ⊗ G') (saGm k) ⊗ₘ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ) ≫
          (α_ G G' (Over.mk pX)).hom ≫ (G ◁ actG'.smul) ≫ actG.smul).left ∧
      b.smul.left.appTop s =
        (fst _ _ ≫ snd (G ⊗ G') (saGm k)).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk (σ ≫ pX))).left.appTop s ∧
      actT.smul = (lift (lift (𝟙 G) (toUnit G ≫ MonObj.one)) (toUnit G ≫ MonObj.one) ▷
          Over.mk (σ ≫ pX)) ≫ b.smul ∧
      actX'τ.smul = (((lift (toUnit G' ≫ MonObj.one) (𝟙 G')) ▷ saGm k) ▷
          Over.mk (σ ≫ pX)) ≫ b.smul ∧
      (G ◁ actX'τ.smul) ≫ actT.smul =
        lift (snd G _ ≫ fst (G' ⊗ saGm k) (Over.mk (σ ≫ pX)))
          (lift (fst G _) (snd G _ ≫ snd (G' ⊗ saGm k) (Over.mk (σ ≫ pX)))) ≫
          ((G' ⊗ saGm k) ◁ actT.smul) ≫ actX'τ.smul ∧
      (α_ G G (Over.mk (σρ ≫ pQ))).inv ≫ (MonObj.mul ▷ Over.mk (σρ ≫ pQ)) ≫ r' =
        (G ◁ r') ≫ actT.smul := by
  letI := actG
  letI := actG'
  haveI : Smooth (snd G (Over.mk pQ)).left := smooth_snd_left' G _
  have hD : 0 < dρ * d := Nat.mul_pos hdρ hd
  have hĴ : ∀ e : ℤ, weightedSectionIdeal (K ^ dρ) (dρ * d) e = weightedSectionIdeal K d e :=
    weightedSectionIdeal_pow_mul K hdρ hd
  have hĴρ : ∀ e : ℤ, weightedSectionIdeal (Kρ ^ d) (dρ * d) e = weightedSectionIdeal Kρ dρ e := by
    intro e
    rw [Nat.mul_comm dρ d]
    exact weightedSectionIdeal_pow_mul Kρ hd hdρ e
  have hstab : ∀ e : ℤ, (weightedSectionIdeal K d e).comap actG.smul.left =
      (weightedSectionIdeal K d e).comap (snd G (Over.mk pX)).left := by
    intro e
    have := stable_step G r hr hrG (K ^ dρ) (Kρ ^ d)
      hD (e := e) (by
        rw [weightedSectionIdeal_comap_of_smooth r.left (K ^ dρ) hD e, hĴ,
          ← weightedSectionIdeal_comap_of_smooth r.left K hd e, hE e,
          weightedSectionIdeal_comap_of_smooth (snd G (Over.mk pQ)).left Kρ hdρ e, ← hĴρ,
          ← weightedSectionIdeal_comap_of_smooth (snd G (Over.mk pQ)).left (Kρ ^ d) hD e])
    rwa [hĴ] at this
  refine ⟨hstab, ?_⟩
  have hσK : IsCobordantBlowup pX (K ^ dρ) (dρ * d) σ s :=
    isCobordantBlowup_of_sections_eq pX σ s (fun e => (hĴ e).symm) hσ
  have hσρK : IsCobordantBlowup pQ (Kρ ^ d) (dρ * d) σρ sρ :=
    isCobordantBlowup_of_sections_eq pQ σρ sρ (fun e => (hĴρ e).symm) hσρ
  have hJK : ∀ e : ℤ, (weightedSectionIdeal (K ^ dρ) (dρ * d) e).comap actG.smul.left =
      (weightedSectionIdeal (K ^ dρ) (dρ * d) e).comap (snd G (Over.mk pX)).left := by
    intro e; rw [hĴ]; exact hstab e
  have hJK' : ∀ e : ℤ, (weightedSectionIdeal (K ^ dρ) (dρ * d) e).comap actG'.smul.left =
      (weightedSectionIdeal (K ^ dρ) (dρ * d) e).comap (snd G' (Over.mk pX)).left := by
    intro e; rw [hĴ]; exact hJ' e
  let σρo : Over.mk (σρ ≫ pQ) ⟶ Over.mk pQ := Over.homMk σρ
  have hpb := isPullback_whiskerLeft_left' G (Over.mk (σρ ≫ pQ)) (Over.mk pQ) σρo
  let r'₁ : Over.mk ((G ◁ σρo).left ≫ (G ⊗ Over.mk pQ).hom) ⟶ Over.mk (σ ≫ pX) :=
    Over.homMk r'.left ((Over.w r').trans (Over.w (G ◁ σρo)).symm)
  obtain ⟨-, -, -, -, a, actT, ha1, ha2, ha3, hc4, hactT, hc6, hc7, hc8, hτ⟩ :=
    IsCobordantBlowup.exists_liftedAction_tensor_of_commute actG actG' hcomm hD hσK hJK hJK'
      actX'τ hστ hsτ hσρK hpb r hrG.symm r'₁ hr'σ hr's
  refine ⟨a, actT, ha2, ha3, hactT, hc4.symm, hc8, ?_⟩
  -- equivariance of `r'`
  let σ₁o : Over.mk ((G ◁ σρo).left ≫ (G ⊗ Over.mk pQ).hom) ⟶ G ⊗ Over.mk pQ :=
    Over.homMk (G ◁ σρo).left
  let ι : Over.mk ((G ◁ σρo).left ≫ (G ⊗ Over.mk pQ).hom) ≅ G ⊗ Over.mk (σρ ≫ pQ) :=
    Over.isoMk (Iso.refl _) (by simpa using (Over.w (G ◁ σρo)).symm)
  have hr1 : r'₁ = ι.hom ≫ r' := Over.OverMorphism.ext (by simp [r'₁, ι])
  have hσ1 : σ₁o = ι.hom ≫ (G ◁ σρo) := Over.OverMorphism.ext (by simp [σ₁o, ι])
  refine eqv_of_iso σρo ι r' actT.smul ?_
  intro τZ h1 h2
  have := hτ τZ (by rw [← hσ1] at h1; exact congrArg Over.Hom.left h1)
    (by simpa [ι] using congrArg Over.Hom.left h2)
  rw [hr1] at this
  exact this

/-- No centre of `S` is the unit ideal. -/
private abbrev NeTop {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}}
    {fX : X ⟶ B} {DX : X.IdealSheafData} {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : Prop :=
  CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop) (fun _ ↦ True)
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦ ih ∧ K ≠ ⊤) S

private theorem neTop_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (h : S.IsLabelling l) : NeTop S := by
  induction h with
  | nil hW => trivial
  | snoc h hK_ne_top μ hμ ih => exact ⟨ih, hK_ne_top⟩

/-- The equality of labelled sequences of the definition of the equivariant value, with the
comparison isomorphism `φ` made explicit. -/
private abbrev Payload {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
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

/-- The data relating the stages of the reduced pullback `pr^* τ_ρ` of a sequence `Sρ` on the slice
`S` along the projection `T_r × S ⟶ S` to the stages `T_r × Sρ_j`. -/
private abbrev Desc₂ {k : Type u} [Field k] {B S0 : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {r : ℕ} {fS : S0 ⟶ B} {DS : S0.IdealSheafData}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB ((snd (TorK k r).X (Over.mk (fS ≫ sB))).left ≫ fS)
      (DS.comap (snd (TorK k r).X (Over.mk (fS ≫ sB))).left) n₂ X₂ fX₂ DX₂ act₂ t₂)
    {m : ℕ} {Xρ : Scheme.{u}} {fρ : Xρ ⟶ B} {DXρ : Xρ.IdealSheafData}
    {actρ : ModObj (TorK k m).X (Over.mk (fρ ≫ sB))} {tρ : Fin m → Γ(Xρ, ⊤)}
    (Sρ : CobordantSequence sB DB fS DS m Xρ fρ DXρ actρ tρ)
    (h₂ : X₂ ⟶ Xρ) (β : ((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ X₂) : Prop :=
  CobordantSequence.rec
    (motive := fun _ X₂ _ _ _ _ _ ↦ ∀ (m : ℕ) (Xρ : Scheme.{u}) (fρ : Xρ ⟶ B)
      (DXρ : Xρ.IdealSheafData) (actρ : ModObj (TorK k m).X (Over.mk (fρ ≫ sB)))
      (tρ : Fin m → Γ(Xρ, ⊤)), CobordantSequence sB DB fS DS m Xρ fρ DXρ actρ tρ →
      (X₂ ⟶ Xρ) → (((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ X₂) → Prop)
    (fun _ m Xρ fρ DXρ actρ tρ Sρ h₂ β ↦
      CobordantSequence.rec
        (motive := fun _ Xρ fρ _ _ _ _ ↦
          (((TorK k r).X ⊗ Over.mk (fS ≫ sB)).left ⟶ Xρ) →
          (((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ ((TorK k r).X ⊗ Over.mk (fS ≫ sB)).left) →
          Prop)
        (fun _ h₂ β ↦ h₂ = (snd (TorK k r).X (Over.mk (fS ≫ sB))).left ∧ β = 𝟙 _)
        (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ _ ↦ False) Sρ h₂ β)
    (fun {n₂₀ X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {X₂} σ₂ s₂ _ _ _ _ _ _ ih
        m Xρ fρ DXρ actρ tρ Sρ h₂ β ↦
      CobordantSequence.rec
        (motive := fun _ Xρ fρ _ _ _ _ ↦
          (X₂ ⟶ Xρ) → (((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ X₂) → Prop)
        (fun _ _ _ ↦ False)
        (fun {m₀ Xρ₀ fρ₀ DXρ₀ actρ₀ tρ₀} Sρ₀ Kρ dρ _ _ _ {Xρ} σρ sρ _ _ _ _ _ _ _ h₂ β ↦
          ∃ (h₂₀ : X₂₀ ⟶ Xρ₀) (β₀ : ((TorK k r).X ⊗ Over.mk (fρ₀ ≫ sB)).left ⟶ X₂₀),
            ih m₀ Xρ₀ fρ₀ DXρ₀ actρ₀ tρ₀ Sρ₀ h₂₀ β₀ ∧
            IsIso β₀ ∧ β₀ ≫ h₂₀ = (snd (TorK k r).X (Over.mk (fρ₀ ≫ sB))).left ∧
            Smooth h₂₀ ∧ h₂₀ ≫ fρ₀ = fX₂₀ ∧
            K₂ = Kρ.comap h₂₀ ∧ d₂ = dρ ∧
            h₂ ≫ σρ = σ₂ ≫ h₂₀ ∧ h₂.appTop sρ = s₂ ∧
            IsIso β ∧
            β ≫ h₂ = (snd (TorK k r).X (Over.mk ((σρ ≫ fρ₀) ≫ sB))).left ∧
            β ≫ σ₂ = ((TorK k r).X ◁ Over.homMk (U := Over.mk ((σρ ≫ fρ₀) ≫ sB))
              (V := Over.mk (fρ₀ ≫ sB)) σρ).left ≫ β₀ ∧
            h₂ ≫ (σρ ≫ fρ₀) = σ₂ ≫ fX₂₀ ∧
            IsPullback h₂ σ₂ σρ h₂₀)
        Sρ h₂ β)
    S₂ m Xρ fρ DXρ actρ tρ Sρ h₂ β

private lemma eq_top_of_comap_eq_top {X Y : Scheme.{u}} (K : Y.IdealSheafData) (f : X ⟶ Y)
    (hf : Function.Surjective f) (h : K.comap f = ⊤) : K = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  refine eq_bot_iff.2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := hf y
  have h1 : x ∈ (K.comap f).support := by
    rw [Scheme.IdealSheafData.support_comap]; exact hy
  rw [h, Scheme.IdealSheafData.support_top] at h1
  exact h1

private lemma snd_surjective {S : Scheme.{u}} (G Q : Over S) [MonObj G] :
    Function.Surjective (snd G Q).left := by
  have h : (lift (toUnit Q ≫ MonObj.one) (𝟙 Q) : Q ⟶ G ⊗ Q).left ≫ (snd G Q).left = 𝟙 _ := by
    rw [← Over.comp_left]; simp
  intro y
  refine ⟨(lift (toUnit Q ≫ MonObj.one) (𝟙 Q) : Q ⟶ G ⊗ Q).left y, ?_⟩
  rw [← Scheme.Hom.comp_apply, h]
  rfl

/-- The square of a step of a reduced pullback along a smooth morphism is cartesian. -/
private theorem isPullback_of_keep {k : Type u} [Field k] {B X Z X' Z' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {fX : X ⟶ B} {K : X.IdealSheafData} {d : ℕ} (hd : 0 < d)
    {σ : X' ⟶ X} {s : Γ(X', ⊤)} [ModObj (saGm k) (Over.mk (σ ≫ fX ≫ sB))]
    (hσ : IsCobordantBlowup (fX ≫ sB) K d σ s) (h : Z ⟶ X) [Smooth h] {σ' : Z' ⟶ Z}
    {s' : Γ(Z', ⊤)} [ModObj (saGm k) (Over.mk (σ' ≫ (h ≫ fX) ≫ sB))]
    (hσ' : IsCobordantBlowup ((h ≫ fX) ≫ sB) (K.comap h) d σ' s') (h' : Z' ⟶ X')
    (comp_σ : h' ≫ σ = σ' ≫ h) (appTop_s : h'.appTop s = s') : IsPullback h' σ' σ h := by
  obtain ⟨instP, -, hσP, -⟩ := IsCobordantBlowup.of_isPullback_of_smooth (sB := sB) (f := fX)
    (DW := ⊤) hd hσ h (IsPullback.of_hasPullback σ h)
  let a : Z' ⟶ Limits.pullback σ h := Limits.pullback.lift h' σ' comp_σ
  have ha : a ≫ Limits.pullback.snd σ h = σ' := Limits.pullback.lift_snd _ _ _
  have haf : a ≫ Limits.pullback.fst σ h = h' := Limits.pullback.lift_fst _ _ _
  haveI : IsIso a := IsCobordantBlowup.isIso_of_comp hσ' hσP ha (by
    rw [← appTop_s, ← haf]; rfl)
  exact IsPullback.of_iso_pullback ⟨comp_σ⟩ (asIso a) haf ha

/-- The stage maps of the reduced pullback along a surjective étale morphism are étale and
surjective, over `B`, as long as no centre of the sequence is the unit ideal. -/
private theorem isReducedPullback_props {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} [Etale g] [Surjective g] {fY : Y ⟶ B} (hfY : g ≫ f = fY)
    {DY : Y.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t} {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    NeTop S → ∃ _ : h ≫ fX = fZ, Etale h ∧ Surjective h := by
  induction H with
  | nil hW hY => intro _; exact ⟨hfY, inferInstance, inferInstance⟩
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨hfZ, hEt, hSurj⟩ := ih hne.1
    subst hfZ
    obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
    obtain ⟨instG', -, hσ'⟩ := isCobordantBlowup'
    have hd : 0 < d := hK.pos
    haveI := hEt
    have hsq : IsPullback h' σ' σ h := isPullback_of_keep hd hσ h hσ' h' comp_σ appTop_s
    refine ⟨?_, MorphismProperty.of_isPullback (P := @Etale) hsq.flip hEt,
      MorphismProperty.of_isPullback (P := @Surjective) hsq.flip hSurj⟩
    rw [← Category.assoc, comp_σ, Category.assoc]
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨hfZ, hEt, hSurj⟩ := ih hne.1
    exact absurd (eq_top_of_comap_eq_top K h hSurj.surj comap_eq_top) hne.2

private theorem beta_step {C : Type*} [Category C] {P P₀ Xρ' Xρ₀ Z Z' : C}
    {snd' : P ⟶ Xρ'} {gσ : P ⟶ P₀} {σ : Xρ' ⟶ Xρ₀} {snd₀ : P₀ ⟶ Xρ₀}
    (hW : IsPullback snd' gσ σ snd₀) {h' : Z' ⟶ Xρ'} {σ' : Z' ⟶ Z} {h : Z ⟶ Xρ₀}
    (hsq : IsPullback h' σ' σ h) (β₀ : P₀ ⟶ Z) [IsIso β₀] (hβh : β₀ ≫ h = snd₀) :
    ∃ β' : P ⟶ Z', IsIso β' ∧ β' ≫ h' = snd' ∧ β' ≫ σ' = gσ ≫ β₀ := by
  have hc : snd' ≫ σ = (gσ ≫ β₀) ≫ h := by
    rw [Category.assoc, hβh]; exact hW.w
  let β' := hsq.lift snd' (gσ ≫ β₀) hc
  have e1 : β' ≫ h' = snd' := hsq.lift_fst _ _ _
  have e2 : β' ≫ σ' = gσ ≫ β₀ := hsq.lift_snd _ _ _
  have hinv : inv β₀ ≫ snd₀ = h := by rw [← hβh]; simp
  let γ : Z' ⟶ P := hW.lift h' (σ' ≫ inv β₀) (by rw [Category.assoc, hinv]; exact hsq.w)
  have f1 : γ ≫ snd' = h' := hW.lift_fst _ _ _
  have f2 : γ ≫ gσ = σ' ≫ inv β₀ := hW.lift_snd _ _ _
  refine ⟨β', ⟨⟨γ, ?_, ?_⟩⟩, e1, e2⟩
  · refine hW.hom_ext ?_ ?_
    · simp only [Category.assoc, f1, e1, Category.id_comp]
    · simp only [Category.assoc, f2, reassoc_of% e2, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp]
  · refine hsq.hom_ext ?_ ?_
    · simp only [Category.assoc, e1, f1, Category.id_comp]
    · simp only [Category.assoc, e2, reassoc_of% f2, IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp]

/-- The reduced pullback of a sequence along the projection `T_r × S ⟶ S` is described by the
product stages. -/
private theorem desc₂_of_isReducedPullback {k : Type u} [Field k] {B S0 : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {r : ℕ} {fS : S0 ⟶ B}
    {DS : S0.IdealSheafData} [Smooth (TorK k r).X.hom]
    {m : ℕ} {Xρ : Scheme.{u}} {fρ : Xρ ⟶ B} {DXρ : Xρ.IdealSheafData}
    {actρ : ModObj (TorK k m).X (Over.mk (fρ ≫ sB))} {tρ : Fin m → Γ(Xρ, ⊤)}
    {Sρ : CobordantSequence sB DB fS DS m Xρ fρ DXρ actρ tρ} {lρ : Fin m → Label}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB ((snd (TorK k r).X (Over.mk (fS ≫ sB))).left ≫ fS)
      (DS.comap (snd (TorK k r).X (Over.mk (fS ≫ sB))).left) n₂ X₂ fX₂ DX₂ act₂ t₂}
    {l₂ : Fin n₂ → Label} {h₂ : X₂ ⟶ Xρ}
    (H : CobordantSequence.IsReducedPullback (snd (TorK k r).X (Over.mk (fS ≫ sB))).left Sρ lρ
      S₂ l₂ h₂) :
    NeTop Sρ → ∃ β, Desc₂ S₂ Sρ h₂ β ∧ IsIso β ∧
      β ≫ h₂ = (snd (TorK k r).X (Over.mk (fρ ≫ sB))).left ∧ Smooth h₂ ∧ h₂ ≫ fρ = fX₂ := by
  induction H with
  | nil hW hY =>
    intro _
    exact ⟨𝟙 _, ⟨rfl, rfl⟩, inferInstance, Category.id_comp _, smooth_snd_left' _ _, rfl⟩
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨β₀, hD, hiso, hβh, hsm, hfZ⟩ := ih hne.1
    subst hfZ
    obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
    obtain ⟨instG', -, hσ'⟩ := isCobordantBlowup'
    have hd : 0 < d := hK.pos
    haveI := hsm
    have hsq : IsPullback h' σ' σ h := isPullback_of_keep hd hσ h hσ' h' comp_σ appTop_s
    haveI : Smooth h' := MorphismProperty.of_isPullback (P := @Smooth) hsq.flip hsm
    let σo : Over.mk ((σ ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σ
    have hW := isPullback_whiskerLeft_left' (TorK k r).X (Over.mk ((σ ≫ fX) ≫ sB))
      (Over.mk (fX ≫ sB)) σo
    haveI := hiso
    obtain ⟨β', hβ'iso, hβ'h, hβ'σ⟩ := beta_step hW hsq β₀ hβh
    have hover : h' ≫ (σ ≫ fX) = σ' ≫ h ≫ fX := by
      rw [← Category.assoc, comp_σ, Category.assoc]
    exact ⟨β', ⟨h, β₀, hD, hiso, hβh, hsm, rfl, rfl, rfl, comp_σ, appTop_s, hβ'iso, hβ'h, hβ'σ,
      hover, hsq⟩, hβ'iso, hβ'h, inferInstance, hover⟩
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨β₀, hD, hiso, hβh, hsm, hfZ⟩ := ih hne.1
    exfalso
    have h1 : K.comap (snd (TorK k r).X (Over.mk (fX ≫ sB))).left = ⊤ := by
      rw [← hβh, Scheme.IdealSheafData.comap_comp, comap_eq_top, Scheme.IdealSheafData.comap_top]
    exact hne.2 (eq_top_of_comap_eq_top K _ (snd_surjective _ _) h1)

private theorem hE_gen {X Z Z₂ P Xρ : Scheme.{u}} (K : X.IdealSheafData) (Kρ : Xρ.IdealSheafData)
    {d dρ : ℕ} (hd : 0 < d) (hdρ : 0 < dρ)
    (h : Z ⟶ X) [Smooth h] (φ : Z₂ ⟶ Z) [IsIso φ] (β : P ⟶ Z₂) [IsIso β] (h₂ : Z₂ ⟶ Xρ)
    [Smooth h₂] (q : P ⟶ Xρ) [Smooth q] (hβh : β ≫ h₂ = q)
    (hP : ∀ e : ℤ, (weightedSectionIdeal (K.comap h) d e).comap φ =
      weightedSectionIdeal (Kρ.comap h₂) dρ e) (e : ℤ) :
    weightedSectionIdeal (K.comap (β ≫ φ ≫ h)) d e = weightedSectionIdeal (Kρ.comap q) dρ e := by
  have e1 : weightedSectionIdeal (K.comap (β ≫ φ ≫ h)) d e =
      (weightedSectionIdeal K d e).comap (β ≫ φ ≫ h) :=
    weightedSectionIdeal_comap_of_smooth _ K hd e
  have e2 : weightedSectionIdeal (Kρ.comap q) dρ e = (weightedSectionIdeal Kρ dρ e).comap q :=
    weightedSectionIdeal_comap_of_smooth _ Kρ hdρ e
  have e3 := hP e
  rw [weightedSectionIdeal_comap_of_smooth h K hd e,
    weightedSectionIdeal_comap_of_smooth h₂ Kρ hdρ e] at e3
  rw [e1, e2, ← hβh]
  calc (weightedSectionIdeal K d e).comap (β ≫ φ ≫ h)
      = (((weightedSectionIdeal K d e).comap h).comap φ).comap β := by
        simp only [Scheme.IdealSheafData.comap_comp]
    _ = ((weightedSectionIdeal Kρ dρ e).comap h₂).comap β := by rw [e3]
    _ = (weightedSectionIdeal Kρ dρ e).comap (β ≫ h₂) := by
        simp only [Scheme.IdealSheafData.comap_comp]

/-- The torus action of `T_r` commutes with the action of `T_n`. -/
private abbrev CommT {k : Type u} [Field k] {r n : ℕ} {Xo : Over (Spec (.of k))}
    (a : ModObj (TorK k r).X Xo) (act : ModObj (TorK k n).X Xo) : Prop :=
  ((TorK k r).X ◁ act.smul) ≫ a.smul =
    lift (snd (TorK k r).X ((TorK k n).X ⊗ Xo) ≫ fst (TorK k n).X Xo)
      (lift (fst (TorK k r).X ((TorK k n).X ⊗ Xo))
        (snd (TorK k r).X ((TorK k n).X ⊗ Xo) ≫ snd (TorK k n).X Xo) ≫ a.smul) ≫ act.smul

/-- The recursive description of the actions on the stages of a sequence on `W`. -/
private noncomputable abbrev StageRec {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {r : ℕ} {fW : W ⟶ B}
    {DW : W.IdealSheafData} (actW : ModObj (TorK k r).X (Over.mk (fW ≫ sB))) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB fW DW n X fX DX act s) :
    ModObj (TorK k r).X (Over.mk (fX ≫ sB)) → Prop :=
  CobordantSequence.rec
    (motive := fun _ Xj fXj _ _ _ _ ↦
      ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
        (Over.mk (fXj ≫ sB)) → Prop)
    (fun _ aT' ↦ aT' = actW)
    (fun {j Xj fXj _ actj _} _ K d _ _ _ {_} σ s act' _ _ _ _ _ ih aT' ↦
      ∃ aT₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
          (Over.mk (fXj ≫ sB)),
        ih aT₀ ∧
        (_ ◁ actj.smul) ≫ aT₀.smul =
          lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aT₀.smul) ≫
            actj.smul ∧
        (∀ e : ℤ, (weightedSectionIdeal K d e).comap aT₀.smul.left =
          (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
        ∃ b : ModObj (((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X ⊗
            (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X) ⊗
            (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ fXj) ≫ sB)),
          b.smul.left ≫ σ =
            ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
              (α_ _ _ _).hom ≫ (_ ◁ actj.smul) ≫ aT₀.smul).left ∧
          b.smul.left.appTop s =
            (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
                ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
              (snd _ (Over.mk ((σ ≫ fXj) ≫ sB))).left.appTop s ∧
          aT'.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷
            _) ≫ b.smul ∧
          act'.smul = ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ▷ _) ≫ b.smul) S

private theorem unit_comm_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G Xo : C} [MonObj G] (a : ModObj G Xo) :
    (G ◁ (ModObj.instTensorUnit (C := C) Xo).smul) ≫ a.smul =
      lift (snd G (𝟙_ C ⊗ Xo) ≫ fst (𝟙_ C) Xo)
        (lift (fst G (𝟙_ C ⊗ Xo)) (snd G (𝟙_ C ⊗ Xo) ≫ snd (𝟙_ C) Xo) ≫ a.smul) ≫
        (ModObj.instTensorUnit (C := C) Xo).smul := by
  show (G ◁ (λ_ Xo).hom) ≫ a.smul = _ ≫ (λ_ Xo).hom
  rw [leftUnitor_hom, lift_snd]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem choose_eq_spec {α : Sort*} {p : α → Prop} (h : ∃ x, p x) (a : α)
    (ha : Classical.choose h = a) : p a := ha ▸ Classical.choose_spec h

private theorem commT_unit {k : Type u} [Field k] {r : ℕ} {Xo : Over (Spec (.of k))}
    (a : ModObj (TorK k r).X Xo) :
    CommT a (show ModObj (TorK k 0).X Xo from ModObj.instTensorUnit (C := Over (Spec (.of k))) Xo) := by
  exact unit_comm_aux a

private theorem commT_of_lift {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G G' Xo : C} [MonObj G] [MonObj G'] (a : ModObj G Xo) (b : ModObj G' Xo)
    (h : (G ◁ b.smul) ≫ a.smul =
      lift (snd G (G' ⊗ Xo) ≫ fst G' Xo)
          (lift (fst G (G' ⊗ Xo)) (snd G (G' ⊗ Xo) ≫ snd G' Xo)) ≫
        (G' ◁ a.smul) ≫ b.smul) :
    (G ◁ b.smul) ≫ a.smul =
      lift (snd G (G' ⊗ Xo) ≫ fst G' Xo)
        (lift (fst G (G' ⊗ Xo)) (snd G (G' ⊗ Xo) ≫ snd G' Xo) ≫ a.smul) ≫ b.smul := by
  rw [h, lift_whiskerLeft_assoc]

/-- The induction along the reduced pullback of `S` along the slice chart `ρ`. -/
private theorem main_ind {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {r : ℕ} {fW : W ⟶ B} {DW : W.IdealSheafData}
    {actW : ModObj (TorK k r).X (Over.mk (fW ≫ sB))}
    (ρ : @SliceChart k _ B W (TorK k r).X _ sB DB fW actW DW) [Surjective ρ.ρ.left]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB fW DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {S₁ : CobordantSequence sB DB ((snd (TorK k r).X (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
      (ρ.DS.comap (snd (TorK k r).X (Over.mk (ρ.fS ≫ sB))).left) m Z fZ DZ actZ t}
    {l₁ : Fin m → Label} {h₁ : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback ρ.ρ.left S l S₁ l₁ h₁) :
    NeTop S → ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
      {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
      (S₂ : CobordantSequence sB DB ((snd (TorK k r).X (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
        (ρ.DS.comap (snd (TorK k r).X (Over.mk (ρ.fS ≫ sB))).left) n₂ X₂ fX₂ DX₂ act₂ t₂)
      (l₂ : Fin n₂ → Label) (φ : X₂ ⟶ Z)
      {m' : ℕ} {Xρ : Scheme.{u}} {fρ : Xρ ⟶ B} {DXρ : Xρ.IdealSheafData}
      {actρ : ModObj (TorK k m').X (Over.mk (fρ ≫ sB))} {tρ : Fin m' → Γ(Xρ, ⊤)}
      (Sρ : CobordantSequence sB DB ρ.fS ρ.DS m' Xρ fρ DXρ actρ tρ) (h₂ : X₂ ⟶ Xρ)
      (β : ((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ X₂),
      Payload S₁ l₁ S₂ l₂ φ → Desc₂ S₂ Sρ h₂ β → IsIso β →
      β ≫ h₂ = (snd (TorK k r).X (Over.mk (fρ ≫ sB))).left → Smooth h₂ → h₂ ≫ fρ = fX₂ →
      ∃ aT : ModObj (TorK k r).X (Over.mk (fX ≫ sB)),
        StageRec actW S aT ∧ CommT aT act ∧ IsIso φ ∧ φ ≫ fZ = fX₂ ∧
        ∃ rr : (TorK k r).X ⊗ Over.mk (fρ ≫ sB) ⟶ Over.mk (fX ≫ sB),
          rr.left = β ≫ φ ≫ h₁ ∧
          (α_ (TorK k r).X (TorK k r).X (Over.mk (fρ ≫ sB))).inv ≫
              (MonObj.mul ▷ Over.mk (fρ ≫ sB)) ≫ rr = ((TorK k r).X ◁ rr) ≫ aT.smul := by
  haveI hG : Smooth (TorK k r).X.hom := smooth_torusMon k r
  induction H with
  | nil hW hY =>
    intro hne n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m' Xρ fρ DXρ actρ tρ Sρ h₂ β hp hd hβiso hβh hsm hov
    cases S₂ with
    | nil hW₂ =>
      cases Sρ with
      | nil hWρ =>
        obtain rfl : φ = 𝟙 _ := hp
        obtain ⟨rfl, rfl⟩ := hd
        exact ⟨actW, rfl, commT_unit actW, inferInstance, Category.id_comp _, ρ.ρ, by simp,
          ρ.smul_comp⟩
      | snoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact (hd : False).elim
    | snoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact (hp : False).elim
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S₁ l₁ h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro hne n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m' Xρ fρ DXρ actρ tρ Sρ h₂ β hp hd hβiso hβh hsm hov
    obtain ⟨hfZ, hEt, hSurj⟩ := isReducedPullback_props ρ.comp_eq H hne.1
    subst hfZ
    cases S₂ with
    | nil hW₂ => exact (hp : False).elim
    | @snoc n₂₀ X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ K₂ d₂ hK₂ cK₂ cW₂ X₂' σ₂ s₂ act₂' hcb₂ hsc₂ hs₂ hX₂
        hact₂ =>
      cases Sρ with
      | nil hWρ => exact (hd : False).elim
      | @snoc m₀ Xρ₀ fρ₀ DXρ₀ actρ₀ tρ₀ Sρ₀ Kρ dρ hKρ cKρ cWρ Xρ' σρ sρ actρ' hcbρ hscρ hsρ hXρ
          hactρ =>
        obtain ⟨-, φ₀, hp₀, hJe, hφiso, hφσ, hφs⟩ := hp
        obtain ⟨h₂₀, β₀, hd₀, hiso₀, hβh₀, hsm₀, hov₀, hK₂, hd₂, hcomp₂, happ₂, hβiso', hβh',
          hβσ', hover', hsq₂⟩ := hd
        subst hK₂
        subst hd₂
        simp only [Fin.init_snoc] at hp₀
        obtain ⟨aT₀, hrec₀, hcomm₀, hφ₀iso, hφ₀fZ, rr₀, hrr₀, heqv₀⟩ :=
          ih hne.1 S₂₀ (Fin.init l₂) φ₀ Sρ₀ h₂₀ β₀ hp₀ hd₀ hiso₀ hβh₀ hsm₀ hov₀
        obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
        obtain ⟨instρ, -, hσρ⟩ := hcbρ
        have hd0 : 0 < d := hK.pos
        have hdρ : 0 < d₂ := hKρ.pos
        letI : GrpObj (TorK k r).X := torusGrp k r
        letI : GrpObj (TorK k n).X := torusGrp k n
        haveI : Smooth (TorK k n).X.hom := smooth_torusMon k n
        haveI := hiso₀
        haveI := hφ₀iso
        haveI := hEt
        haveI := hsm₀
        haveI := hSurj
        haveI : Smooth rr₀.left := by rw [hrr₀]; infer_instance
        have hrr₀s : Function.Surjective rr₀.left := by
          rw [hrr₀]; exact (inferInstance : Surjective (β₀ ≫ φ₀ ≫ h)).surj
        haveI : Smooth (snd (TorK k r).X (Over.mk (fρ₀ ≫ sB))).left := smooth_snd_left' _ _
        have hE : ∀ e : ℤ, weightedSectionIdeal (K.comap rr₀.left) d e =
            weightedSectionIdeal (Kρ.comap (snd (TorK k r).X (Over.mk (fρ₀ ≫ sB))).left) d₂ e := by
          intro e
          rw [hrr₀]
          exact hE_gen K Kρ hd0 hdρ h φ₀ β₀ h₂₀ _ hβh₀ hJe e
        -- the next chart map
        have hover1 : h' ≫ (σ ≫ fX) = σ' ≫ h ≫ fX := by
          rw [← Category.assoc, comp_σ, Category.assoc]
        have hover2 : φ ≫ (σ' ≫ h ≫ fX) = σ₂ ≫ fX₂₀ := by
          rw [← Category.assoc, hφσ, Category.assoc, hφ₀fZ]
        have hw : (β ≫ φ ≫ h') ≫ ((σ ≫ fX) ≫ sB) =
            ((TorK k r).X ⊗ Over.mk ((σρ ≫ fρ₀) ≫ sB)).hom := by
          have e1 : φ ≫ h' ≫ (σ ≫ fX) = h₂ ≫ (σρ ≫ fρ₀) := by
            rw [hover1, hover2, hover']
          calc (β ≫ φ ≫ h') ≫ ((σ ≫ fX) ≫ sB)
              = β ≫ (φ ≫ h' ≫ (σ ≫ fX)) ≫ sB := by simp only [Category.assoc]
            _ = β ≫ (h₂ ≫ (σρ ≫ fρ₀)) ≫ sB := by rw [e1]
            _ = (β ≫ h₂) ≫ ((σρ ≫ fρ₀) ≫ sB) := by simp only [Category.assoc]
            _ = _ := by
                rw [hβh']
                exact Over.w (snd (TorK k r).X (Over.mk ((σρ ≫ fρ₀) ≫ sB)))
        let rr' : (TorK k r).X ⊗ Over.mk ((σρ ≫ fρ₀) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB) :=
          Over.homMk (β ≫ φ ≫ h') hw
        have hcompApp : ∀ {A B' C : Scheme.{u}} (f : A ⟶ B') (g : B' ⟶ C) (x : Γ(C, ⊤)),
            (f ≫ g).appTop x = f.appTop (g.appTop x) := fun f g x => by
          rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
        have hr'σ : rr'.left ≫ σ =
            ((TorK k r).X ◁ Over.homMk (U := Over.mk ((σρ ≫ fρ₀) ≫ sB))
              (V := Over.mk (fρ₀ ≫ sB)) σρ).left ≫ rr₀.left := by
          rw [hrr₀]
          calc (β ≫ φ ≫ h') ≫ σ = β ≫ φ ≫ σ' ≫ h := by
                simp only [Category.assoc, comp_σ]
            _ = β ≫ (σ₂ ≫ φ₀) ≫ h := by rw [← hφσ]; simp only [Category.assoc]
            _ = (β ≫ σ₂) ≫ φ₀ ≫ h := by simp only [Category.assoc]
            _ = _ := by rw [hβσ']; simp only [Category.assoc]
        have hr's : rr'.left.appTop s =
            (snd (TorK k r).X (Over.mk ((σρ ≫ fρ₀) ≫ sB))).left.appTop sρ := by
          show (β ≫ φ ≫ h').appTop s = _
          rw [hcompApp, hcompApp, appTop_s, hφs, ← happ₂, ← hcompApp, hβh']
        have hcomm : ((TorK k r).X ◁ act.smul) ≫ aT₀.smul =
            lift (snd (TorK k r).X ((TorK k n).X ⊗ Over.mk (fX ≫ sB)) ≫
                fst (TorK k n).X (Over.mk (fX ≫ sB)))
              (lift (fst (TorK k r).X ((TorK k n).X ⊗ Over.mk (fX ≫ sB)))
                (snd (TorK k r).X ((TorK k n).X ⊗ Over.mk (fX ≫ sB)) ≫
                  snd (TorK k n).X (Over.mk (fX ≫ sB)))) ≫
              ((TorK k n).X ◁ aT₀.smul) ≫ act.smul := by
          rw [lift_whiskerLeft_assoc]; exact hcomm₀
        obtain ⟨hstab, b, actT, hb1, hb2, hactT, hact'T, hc8, heqv'⟩ :=
          stage_step aT₀ act hcomm rr₀ hrr₀s heqv₀ hd0 hσ comap_weightedSectionIdeal act'
            smul_comp_σ smul_s hdρ hσρ hE rr' hr'σ hr's
        refine ⟨actT, ⟨aT₀, hrec₀, hcomm₀, hstab, b, hb1, hb2, hactT, hact'T⟩, ?_, hφiso, hover2,
          rr', rfl, heqv'⟩
        exact commT_of_lift actT act' hc8
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S₁ l₁ h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨hfZ, hEt, hSurj⟩ := isReducedPullback_props ρ.comp_eq H hne.1
    exact absurd (eq_top_of_comap_eq_top K h hSurj.surj comap_eq_top) hne.2

/-- The actions of the torus `T` of the last stage of `σ₀` on the stages of the equivariant value
`τ = F^T(W, 𝔞)`, lifted along the steps of `τ`. -/
private theorem exists_stage_actions {k : Type u}
    [Field k] [CharZero k] {n : ℤ} {maxOrder : Bool}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (_hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B}
    {D₀ : W₀.IdealSheafData}
    {r : ℕ} {W : Scheme.{u}} {fW : W ⟶ B} {DW : W.IdealSheafData}
    {actW : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
      (Over.mk (fW ≫ sB))}
    {sW : Fin r → Γ(W, ⊤)} (σ₀ : CobordantSequence sB DB f₀ D₀ r W fW DW actW sW)
    (𝔞 : MarkedIdeal W) (_h𝔞 : 1 ≤ 𝔞.m)
    (_h𝔞T : 𝔞.I.comap actW.smul.left = 𝔞.I.comap (snd _ (Over.mk (fW ≫ sB))).left)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {sτ : Fin m → Γ(X, ⊤)} (τ : CobordantSequence sB DB fW DW m X fX DX actτ sτ)
    (l : Fin m → Label) (hl : τ.IsLabelling l)
    (hτ : @equivariantValue k _ n maxOrder F B W sB DB fW DW _ _ actW 𝔞 =
      some ⟨m, X, fX, DX, actτ, sτ, ⟨(τ, l), hl⟩⟩) :
    ∃ aT : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
        (Over.mk (fX ≫ sB)),
      (_ ◁ actτ.smul) ≫ aT.smul =
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aT.smul) ≫ actτ.smul ∧
      StageRec actW τ aT := by
  obtain ⟨ρ, hρ⟩ := σ₀.exists_sliceChart_surjective
  haveI : Surjective ρ.ρ.left := hρ
  unfold equivariantValue at hτ
  simp only [] at hτ
  split at hτ
  · rename_i hM
    obtain ⟨hC, hex⟩ := hM
    have h2 := (choose_eq_spec hex _ (Option.some.inj hτ)).1
    obtain ⟨⟨m', Xρ, fρ, DXρ, actρ, tρ, ⟨⟨τρ, lρ⟩, hlρ⟩⟩, hFρ⟩ :=
      Option.ne_none_iff_exists'.1 (hC ρ).2
    obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂,
      H₁, H₂, φ, hφ⟩ := h2 ρ τρ lρ hlρ hFρ
    have H₁' : CobordantSequence.IsReducedPullback ρ.ρ.left τ l S₁ l₁ h₁ := H₁
    haveI : Smooth (TorK k r).X.hom := smooth_torusMon k r
    obtain ⟨β, hDesc, hiso, hβh, hsm, hov⟩ :=
      desc₂_of_isReducedPullback H₂ (neTop_of_isLabelling hlρ)
    obtain ⟨aT, hrec, hcomm, -⟩ :=
      main_ind ρ H₁' (neTop_of_isLabelling hl) S₂ l₂ φ τρ h₂ β hφ hDesc hiso hβh hsm hov
    exact ⟨aT, hcomm, hrec⟩
  · cases hτ

end StageActs

/-! ### The twisted pullback of a stable sequence -/

namespace Twisted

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

/-- The composite `W_n ⟶ W` of the blow-down maps of a cobordant sequence. -/
private noncomputable abbrev down {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

/-- The structure morphism of the last stage factors through the blow-down maps. -/
private theorem fX_eq_down {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) : fX = down S ≫ f := by
  induction S with
  | nil hW => exact (Category.id_comp f).symm
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    change σ ≫ _ = (σ ≫ down S₀) ≫ f
    exact (congrArg (σ ≫ ·) ih).trans (Category.assoc _ _ _).symm

/-- The actions of `T_n` on the stages of a sequence `τ` on `X`, obtained from `act` by lifting. -/
private abbrev StageAct {k : Type u} [Field k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {fX : X ⟶ B} {DX : X.IdealSheafData} {n : ℕ}
    (act : ModObj (TorK k n).X (Over.mk (fX ≫ sB)))
    {r : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (TorK k r).X (Over.mk (fV ≫ sB))} {tV : Fin r → Γ(V, ⊤)}
    (τ : CobordantSequence sB DB fX DX r V fV DV actV tV)
    (aT : ModObj (TorK k n).X (Over.mk (fV ≫ sB))) : Prop :=
  CobordantSequence.rec
    (motive := fun _ Xj fXj _ _ _ _ ↦ ModObj (TorK k n).X (Over.mk (fXj ≫ sB)) → Prop)
    (fun _ aT' ↦ aT' = act)
    (fun {j Xj fXj _ actj _} _ K d _ _ _ {_} σ s act' _ _ _ _ _ ih aT' ↦
      ∃ aT₀ : ModObj (TorK k n).X (Over.mk (fXj ≫ sB)),
        ih aT₀ ∧
        (_ ◁ actj.smul) ≫ aT₀.smul =
          lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aT₀.smul) ≫
            actj.smul ∧
        (∀ e : ℤ, (weightedSectionIdeal K d e).comap aT₀.smul.left =
          (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
        ∃ b : ModObj (((TorK k n).X ⊗ (TorK k j).X) ⊗
            (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ fXj) ≫ sB)),
          b.smul.left ≫ σ =
            ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
              (α_ _ _ _).hom ≫ (_ ◁ actj.smul) ≫ aT₀.smul).left ∧
          b.smul.left.appTop s =
            (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
                ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
              (snd _ (Over.mk ((σ ≫ fXj) ≫ sB))).left.appTop s ∧
          aT'.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷
            _) ≫ b.smul ∧
          act'.smul = ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ▷ _) ≫ b.smul)
    τ aT

private abbrev Packed {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :=
  Σ (n : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))) (s : Fin n → Γ(X, ⊤)),
    CobordantSequence sB DB f DW n X fX DX act s

private abbrev SnocData {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :=
  Σ (n : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))) (s₀ : Fin n → Γ(X, ⊤))
    (_ : CobordantSequence sB DB f DW n X fX DX act s₀) (K : X.IdealSheafData) (d : ℕ)
    (X' : Scheme.{u}) (σ : X' ⟶ X) (s : Γ(X', ⊤)),
    ModObj (TorK k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))

/-- The data of the last step of a cobordant sequence, `none` for the empty sequence. -/
private noncomputable def snocData {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (P : Packed sB DB f DW) : Option (SnocData sB DB f DW) :=
  match P with
  | ⟨_, _, _, _, _, _, .nil _⟩ => none
  | ⟨_, _, _, _, _, _, .snoc S K d _ _ _ σ s act' _ _ _ _ _⟩ =>
      some ⟨_, _, _, _, _, _, S, K, d, _, σ, s, act'⟩

/-- The unit of a monoid acts trivially. -/
private theorem lift_one_smul {C : Type*} [Category C] [CartesianMonoidalCategory C] {M Y X : C}
    [MonObj M] (a : ModObj M X) (f : Y ⟶ X) :
    lift (toUnit Y ≫ (MonObj.one : 𝟙_ C ⟶ M)) f ≫ a.smul = f := by
  have h1 : lift (toUnit Y ≫ (MonObj.one : 𝟙_ C ⟶ M)) f =
      f ≫ lift (toUnit X) (𝟙 X) ≫ ((MonObj.one : 𝟙_ C ⟶ M) ▷ X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2 := a.one_smul
  rw [h1]
  simp only [Category.assoc]
  change f ≫ lift (toUnit X) (𝟙 X) ≫ ((MonObj.one : 𝟙_ C ⟶ M) ▷ X ≫ a.smul) = f
  erw [h2]
  simp

/-- The restriction to `T_n` of a lifted action of `(T_n × T_j) × 𝔾ₘ` makes the blow-down map
`T_n`-equivariant. -/
private theorem smul_comp_of_lift {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C]
    {Tn Tj G V' V : C} [MonObj Tn] [MonObj Tj] [MonObj G] (actj : ModObj Tj V) (aT₀ : ModObj Tn V)
    (b : ModObj ((Tn ⊗ Tj) ⊗ G) V') (aT : ModObj Tn V') (σo : V' ⟶ V)
    (hb : b.smul ≫ σo = (fst (Tn ⊗ Tj) G ⊗ₘ σo) ≫ (α_ _ _ _).hom ≫ (Tn ◁ actj.smul) ≫ aT₀.smul)
    (haT : aT.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷ V') ≫
      b.smul) :
    aT.smul ≫ σo = (Tn ◁ σo) ≫ aT₀.smul := by
  rw [haT, Category.assoc, hb]
  have key : (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷ V') ≫
      (fst (Tn ⊗ Tj) G ⊗ₘ σo) ≫ (α_ _ _ _).hom =
      lift (fst Tn V') (lift (toUnit _ ≫ (MonObj.one : 𝟙_ C ⟶ Tj)) (snd Tn V' ≫ σo)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [reassoc_of% key, lift_whiskerLeft_assoc, lift_one_smul]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma appTop_specMap_inv {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

/-- The unit of `𝔾ₘ` pulls the coordinate `T⁻¹` back to `1`. -/
private lemma one_appTop_chi {k : Type u} [Field k] (W : Over (Spec (.of k))) :
    (toUnit W ≫ MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
  have h1 : (MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
    have : (MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left =
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom) :=
      one_spec_asOver_spec_left
    rw [this]
    erw [appTop_specMap_inv]
    simp
  have h2 : (toUnit W ≫ MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) =
     (toUnit W).left.appTop ((MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver
      (Spec (.of k)))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) := rfl
  rw [h2, h1, map_one]

/-- The restriction to `T_n` of a lifted action fixes the exceptional coordinate. -/
private theorem appTop_smul_s {k : Type u} [Field k] {Tn Tj V' : Over (Spec (.of k))}
    [MonObj Tn] [MonObj Tj]
    (b : ModObj ((Tn ⊗ Tj) ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) V')
    (aT : ModObj Tn V') (s : Γ(V'.left, ⊤))
    (hbs : b.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) * (snd _ V').left.appTop s)
    (haT : aT.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷ V') ≫
      b.smul) :
    aT.smul.left.appTop s = (snd Tn V').left.appTop s := by
  rw [haT]
  change (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷ V').left.appTop
    (b.smul.left.appTop s) = _
  rw [hbs, map_mul]
  set F := (lift (lift (𝟙 Tn) (toUnit _ ≫ (MonObj.one : 𝟙_ _ ⟶ Tj)))
      (toUnit _ ≫ MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) ▷ V') with hF
  have e1 : F ≫ fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) =
      toUnit _ ≫ MonObj.one := by
    rw [hF, whiskerRight_fst_assoc, lift_snd, ← Category.assoc]
    congr 1
  have e2 : F ≫ snd _ V' = snd Tn V' := by
    rw [hF, whiskerRight_snd]
  have e1' : F.left.appTop ((fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver
      (Spec (.of k)))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) = 1 := by
    have : F.left.appTop ((fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver
        (Spec (.of k)))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) =
        (F ≫ fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) := rfl
    rw [this, e1]
    exact one_appTop_chi _
  have e2' : F.left.appTop ((snd _ V').left.appTop s) = (snd Tn V').left.appTop s := by
    have : F.left.appTop ((snd _ V').left.appTop s) = (F ≫ snd _ V').left.appTop s := rfl
    rw [this, e2]
  rw [e1', e2', one_mul]

/-- The torus `𝔾ₘⁿ` as a group object whose underlying monoid object is the one of `Nat.rec`. -/
@[instance_reducible]
private noncomputable def torusGrp (k : Type u) [Field k] (n : ℕ) : GrpObj (TorK k n).X := by
  let g := (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n).choose
  have hg := (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n).choose_spec
  exact GrpObj.mk (X := (TorK k n).X) g.inv
    (by have := g.left_inv; rwa [hg] at this) (by have := g.right_inv; rwa [hg] at this)

/-- For a centre whose ideals of sections are `T_n`-stable, the ideals of sections of its
extensions along `u ≫ act` and `u ≫ pr` agree. -/
private theorem stable_comap {k : Type u} [Field k] {n : ℕ} {Vo : Over (Spec (.of k))}
    (aT₀ : ModObj (TorK k n).X Vo) {K : Vo.left.IdealSheafData} {d : ℕ} (hd : 0 < d)
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap aT₀.smul.left =
      (weightedSectionIdeal K d e).comap (snd (TorK k n).X Vo).left)
    {Y : Scheme.{u}} (u : Y ⟶ ((TorK k n).X ⊗ Vo).left) :
    (∀ e : ℤ, weightedSectionIdeal (K.comap (u ≫ aT₀.smul.left)) d e =
      weightedSectionIdeal (K.comap (u ≫ (snd (TorK k n).X Vo).left)) d e) ∧
    (K.comap (u ≫ aT₀.smul.left) = ⊤ ↔ K.comap (u ≫ (snd (TorK k n).X Vo).left) = ⊤) := by
  haveI : Smooth (TorK k n).X.hom := smooth_torus_hom n
  haveI : Smooth aT₀.smul.left :=
    @Helpers_lem_tzn1_qt_slice_torified_toroidal_roof.roof_smooth_smul _ _ _ (torusGrp k n) _ aT₀
  haveI : Smooth (snd (TorK k n).X Vo).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
  have h : ∀ e : ℤ, weightedSectionIdeal (K.comap aT₀.smul.left) d e =
      weightedSectionIdeal (K.comap (snd (TorK k n).X Vo).left) d e := by
    intro e
    rw [weightedSectionIdeal_comap_of_smooth _ _ hd, weightedSectionIdeal_comap_of_smooth _ _ hd,
      hJ e]
  have := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq u hd hd h
  simpa only [Scheme.IdealSheafData.comap_comp] using this

/-- A cobordant blow-up depends only on the ideals of sections of its centre. -/
private theorem isCobordantBlowup_of_sections_eq {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) {K K' : W.IdealSheafData} {d d' : ℕ} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hJ : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e)
    (h : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d' σ s := by
  have hR : ∀ U : W.affineOpens, weightedReesAlgebra K d U = weightedReesAlgebra K' d' U := by
    intro U
    refine Submodule.ext fun g => ?_
    change (∀ e : ℤ, _ ∈ _) ↔ (∀ e : ℤ, _ ∈ _)
    simp only [hJ]
  refine ⟨h.smul_comp, fun U => ?_⟩
  have := h.exists_chart U
  have hV : weightedReesVertexIdeal K d U = weightedReesVertexIdeal K' d' U := by
    unfold weightedReesVertexIdeal
    rw [hR U]
  rw [hR U, hV] at this
  exact this

private theorem blowup_map_exists {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {h : Z ⟶ X} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hd : 0 < d) (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (hJ : ∀ e : ℤ, weightedSectionIdeal L d' e = weightedSectionIdeal (K.comap h) d e) :
    ∃ h' : Z' ⟶ X', h' ≫ σ = σ' ≫ h ∧ h'.appTop s = s' :=
  (IsCobordantBlowup.existsUnique_map hd hσ
    (isCobordantBlowup_of_sections_eq pZ σ' s' hJ hσ')).1.exists

private theorem blowup_map_unique {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    {u v : Z' ⟶ X'} (huv : u ≫ σ = v ≫ σ) (hu : u.appTop s = s') (hv : v.appTop s = s') :
    u = v := by
  refine hσ.hom_ext huv (hu.trans hv.symm) fun O => ?_
  have h1 : u.appTop s = Scheme.Hom.appTop (𝟙 Z') s' := by rw [hu]; rfl
  rw [h1]
  exact hσ'.appLE_mem_nonZeroDivisors (𝟙 Z') O

private theorem blowup_map_unique_one {k : Type u} [Field k]
    {X X' Z : Scheme.{u}} {pX : X ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    {u v : Z ⟶ X'} (huv : u ≫ σ = v ≫ σ) (hu : u.appTop s = 1) (hv : v.appTop s = 1) :
    u = v := by
  refine hσ.hom_ext huv (hu.trans hv.symm) fun O => ?_
  rw [hu]
  have h1 : ((1 : Γ(Z, ⊤)) |_ O) = 1 := map_one _
  rw [h1]
  exact one_mem _

private theorem blowup_isIso_of_maps {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (ψ₀ : Z ⟶ X) [IsIso ψ₀] (ψ : Z' ⟶ X') (ψ' : X' ⟶ Z')
    (h1 : ψ ≫ σ = σ' ≫ ψ₀) (h2 : ψ' ≫ σ' = σ ≫ inv ψ₀)
    (s1 : ψ.appTop s = s') (s2 : ψ'.appTop s' = s) : IsIso ψ := by
  refine ⟨ψ', ?_, ?_⟩
  · refine blowup_map_unique hσ' hσ' (u := ψ ≫ ψ') (v := 𝟙 Z') ?_ ?_ ?_
    · rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc]; simp
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, s2, s1]
    · simp
  · refine blowup_map_unique hσ hσ (u := ψ' ≫ ψ) (v := 𝟙 X') ?_ ?_ ?_
    · rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]; simp
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, s1, s2]
    · simp

private theorem comap_eq_top_iff_of_isIso {X Y : Scheme.{u}} (ψ : Y ⟶ X) [IsIso ψ]
    (I : X.IdealSheafData) : I.comap ψ = ⊤ ↔ I = ⊤ := by
  constructor
  · intro h
    have : (I.comap ψ).comap (inv ψ) = I := by
      rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← this, h, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [h, Scheme.IdealSheafData.comap_top]

private theorem sec_inv {X Z : Scheme.{u}} {K : X.IdealSheafData} {L : Z.IdealSheafData}
    {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (ψ₀ : Z ⟶ X) [IsIso ψ₀]
    (hJ : ∀ e : ℤ, weightedSectionIdeal L d' e = weightedSectionIdeal (K.comap ψ₀) d e) :
    ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal (L.comap (inv ψ₀)) d' e := by
  intro e
  rw [weightedSectionIdeal_comap_of_smooth (inv ψ₀) L hd' e, hJ e,
    weightedSectionIdeal_comap_of_smooth ψ₀ K hd e, ← Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]

open CobordantSequence in
/-- The comparison of the reduced pullbacks of a stable sequence `τ` along `ν` and along the
twisted morphism `(γ, ν) ≫ act`: an isomorphism `ψ` of the last stages, through which the
second is equal to the first, and which twists the last morphisms by the action of `T_n`. -/
private theorem twist_aux {k : Type u} [Field k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {fX : X ⟶ B} {DX : X.IdealSheafData} {n : ℕ}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))}
    {E : Over (Spec (.of k))} {B' : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)}
    {DB' : Mori.Divisor B'} {fP : E.left ⟶ B'} {DP : E.left.IdealSheafData}
    (γ : E ⟶ (TorK k n).X) (ν : E ⟶ Over.mk (fX ≫ sB))
    {r : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (TorK k r).X (Over.mk (fV ≫ sB))} {tV : Fin r → Γ(V, ⊤)}
    {τ : CobordantSequence sB DB fX DX r V fV DV actV tV} {lτ : Fin r → Label}
    {rA : ℕ} {VA : Scheme.{u}} {fVA : VA ⟶ B'} {DVA : VA.IdealSheafData}
    {actVA : ModObj (TorK k rA).X (Over.mk (fVA ≫ sB'))} {tVA : Fin rA → Γ(VA, ⊤)}
    {A : CobordantSequence sB' DB' fP DP rA VA fVA DVA actVA tVA} {lA : Fin rA → Label}
    {c : VA ⟶ V}
    (H₁ : IsReducedPullback ν.left τ lτ A lA c) :
    ∀ {aT : ModObj (TorK k n).X (Over.mk (fV ≫ sB))}, StageAct act τ aT →
    ∀ {r₂ : ℕ} {V₂ : Scheme.{u}} {fV₂ : V₂ ⟶ B} {DV₂ : V₂.IdealSheafData}
      {actV₂ : ModObj (TorK k r₂).X (Over.mk (fV₂ ≫ sB))} {tV₂ : Fin r₂ → Γ(V₂, ⊤)}
      {τ₂ : CobordantSequence sB DB fX DX r₂ V₂ fV₂ DV₂ actV₂ tV₂} {L₂ : Fin r₂ → Label}
      {rM : ℕ} {VM : Scheme.{u}} {fVM : VM ⟶ B'} {DVM : VM.IdealSheafData}
      {actVM : ModObj (TorK k rM).X (Over.mk (fVM ≫ sB'))} {tVM : Fin rM → Γ(VM, ⊤)}
      {M : CobordantSequence sB' DB' fP DP rM VM fVM DVM actVM tVM} {lM : Fin rM → Label}
      {hM : VM ⟶ V₂},
      (⟨_, _, _, _, _, _, τ₂⟩ : Packed sB DB fX DX) = ⟨_, _, _, _, _, _, τ⟩ → HEq L₂ lτ →
      IsReducedPullback (lift γ ν ≫ act.smul).left τ₂ L₂ M lM hM →
      ∃ ψ : VA ⟶ VM, IsIso ψ ∧ EqRel M lM A lA ψ ∧
        ∃ w : Over.mk (down A ≫ E.hom) ⟶ Over.mk (fV ≫ sB), w.left = c ∧
          ∀ κ : VM ⟶ V, HEq κ hM →
            ψ ≫ κ = (lift (Over.homMk (U := Over.mk (down A ≫ E.hom)) (V := E) (down A) ≫ γ)
              w ≫ aT.smul).left := by
  induction H₁ with
  | nil hW hY =>
    intro aT haT r₂ V₂ fV₂ DV₂ actV₂ tV₂ τ₂ L₂ rM VM fVM DVM actVM tVM M lM hM e hL H₂
    cases H₂ with
    | nil hW' hY' =>
      have haT' : aT = act := haT
      subst haT'
      refine ⟨𝟙 _, inferInstance, rfl, Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom))
        (V := Over.mk (fX ≫ sB)) ν.left ((Over.w ν).trans (Category.id_comp _).symm), rfl, ?_⟩
      intro κ hκ
      obtain rfl := eq_of_heq hκ
      have hl : lift (Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := E) (𝟙 E.left) ≫ γ)
          (Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := Over.mk (fX ≫ sB)) ν.left
            ((Over.w ν).trans (Category.id_comp _).symm)) =
          Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := E) (𝟙 E.left) ≫ lift γ ν := by
        rw [comp_lift]
        congr 1
      change 𝟙 E.left ≫ _ = (lift (Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := E)
        (𝟙 E.left) ≫ γ) (Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := Over.mk (fX ≫ sB))
          ν.left ((Over.w ν).trans (Category.id_comp _).symm)) ≫ aT.smul).left
      rw [hl, Category.assoc, Over.comp_left]
      rfl
    | keep =>
      have := congrArg snocData e
      cases this
    | delete =>
      have := congrArg snocData e
      cases this
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro aT haT r₂ V₂ fV₂ DV₂ actV₂ tV₂ τ₂ L₂ rM VM fVM DVM actVM tVM M lM hM e hL H₂
    obtain ⟨aT₀, hS₁, -, hJst, b, hbσ, hbs, haTb, -⟩ := haT
    cases H₂ with
    | nil =>
      have := congrArg snocData e
      cases this
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain ⟨ψ₀, hψ₀, hE₀, w₀, hw₀, hc₀⟩ := ih hS₁ rfl HEq.rfl H₂
      have hc := hc₀ h₂ HEq.rfl
      haveI := hψ₀
      have hd := hK₁.pos
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E)
          (down A₁) ≫ γ) w₀).left := ⟨_, rfl⟩
      have hcu : ψ₀ ≫ h₂ = u₀ ≫ aT₀.smul.left := by rw [hu₀]; exact hc
      have hh₁ : h₁ = u₀ ≫ (snd (TorK k n).X (Over.mk (fX₁ ≫ sB))).left := by
        rw [hu₀, ← Over.comp_left, lift_snd, hw₀]
      obtain ⟨hF1, -⟩ := stable_comap aT₀ hd hJst u₀
      have hb : b.smul ≫ Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁ = _ :=
        Over.OverMorphism.ext hbσ
      have haσ := smul_comp_of_lift act₁ aT₀ b aT (Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁)
        hb haTb
      have hJ' : ∀ e : ℤ, weightedSectionIdeal (K₁.comap h₁) d₁ e =
          weightedSectionIdeal ((K₁.comap h₂).comap ψ₀) d₁ e := by
        intro e
        rw [← Scheme.IdealSheafData.comap_comp, hcu, hF1 e, ← hh₁]
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      obtain ⟨j₁, -, hbA₁⟩ := hCB₁'
      obtain ⟨j₂, -, hbA₂⟩ := hCB₂'
      obtain ⟨ψ, hψσ, hψs⟩ := blowup_map_exists hd hbA₂ hbA₁ hJ'
      obtain ⟨ψ', hψ'σ, hψ's⟩ := blowup_map_exists hd hbA₁ hbA₂ (sec_inv hd hd ψ₀ hJ')
      have hψiso : IsIso ψ := blowup_isIso_of_maps hbA₂ hbA₁ ψ₀ ψ ψ' hψσ hψ'σ hψs hψ's
      have hwp : h₁' ≫ (σ₁ ≫ fX₁) ≫ sB = (σ₁' ≫ down A₁) ≫ E.hom := by
        simp only [Category.assoc]
        rw [reassoc_of% comp₁, ← hw₀]
        congr 1
        exact Over.w w₀
      refine ⟨ψ, hψiso, ⟨?_, ψ₀, ?_, fun e => ?_, hψiso, hψσ, hψs⟩,
        Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom))
          (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp, rfl, ?_⟩
      · simp
      · rw [Fin.init_snoc, Fin.init_snoc]; exact hE₀
      · rw [← weightedSectionIdeal_comap_of_smooth ψ₀ _ hd e]
        exact (hJ' e).symm
      · intro κ hκ
        obtain rfl := eq_of_heq hκ
        have hlift : lift (Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom)) (V := E)
              (σ₁' ≫ down A₁) ≫ γ)
            (Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom))
              (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp ≫
              Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁) =
            Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom))
              (V := Over.mk (down A₁ ≫ E.hom)) σ₁' ≫
              lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E) (down A₁) ≫ γ) w₀ := by
          rw [comp_lift]
          congr 1
          apply Over.OverMorphism.ext
          change h₁' ≫ σ₁ = σ₁' ≫ w₀.left
          rw [comp₁, hw₀]
        change ψ ≫ κ = (lift (Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom)) (V := E)
              (σ₁' ≫ down A₁) ≫ γ)
            (Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom))
              (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp) ≫ aT.smul).left
        have e1 : ∀ F : Over.mk ((σ₁' ≫ down A₁) ≫ E.hom) ⟶
            (TorK k n).X ⊗ Over.mk ((σ₁ ≫ fX₁) ≫ sB),
            (F ≫ aT.smul).left ≫ σ₁ = (F ≫ ((TorK k n).X ◁
              Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁) ≫ aT₀.smul).left := by
          intro F
          rw [← haσ, ← Category.assoc F, Over.comp_left (f := F ≫ aT.smul)]
          rfl
        refine blowup_map_unique hb₁ hbA₁ ?_ ?_ ?_
        · rw [Category.assoc, comp₂, ← Category.assoc, hψσ, Category.assoc, hcu, hu₀, e1,
            lift_whiskerLeft_assoc, hlift]
          simp only [Over.comp_left, Over.homMk_left, Category.assoc]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₂, hψs]
        · rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            appTop_smul_s b aT s₁ hbs haTb, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            ← Over.comp_left, lift_snd]
          exact app₁
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain ⟨ψ₀, hψ₀, hE₀, w₀, hw₀, hc₀⟩ := ih hS₁ rfl HEq.rfl H₂
      have hc := hc₀ h₂ HEq.rfl
      haveI := hψ₀
      have hd := hK₁.pos
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E)
          (down A₁) ≫ γ) w₀).left := ⟨_, rfl⟩
      have hcu : ψ₀ ≫ h₂ = u₀ ≫ aT₀.smul.left := by rw [hu₀]; exact hc
      have hh₁ : h₁ = u₀ ≫ (snd (TorK k n).X (Over.mk (fX₁ ≫ sB))).left := by
        rw [hu₀, ← Over.comp_left, lift_snd, hw₀]
      obtain ⟨-, hF2⟩ := stable_comap aT₀ hd hJst u₀
      exfalso
      apply hne₁
      have h1 : K₁.comap (u₀ ≫ aT₀.smul.left) = ⊤ := by
        rw [← hcu, Scheme.IdealSheafData.comap_comp, htop₂, Scheme.IdealSheafData.comap_top]
      rw [hh₁]
      exact hF2.1 h1
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro aT haT r₂ V₂ fV₂ DV₂ actV₂ tV₂ τ₂ L₂ rM VM fVM DVM actVM tVM M lM hM e hL H₂
    obtain ⟨aT₀, hS₁, -, hJst, b, hbσ, hbs, haTb, -⟩ := haT
    cases H₂ with
    | nil =>
      have := congrArg snocData e
      cases this
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain ⟨ψ₀, hψ₀, hE₀, w₀, hw₀, hc₀⟩ := ih hS₁ rfl HEq.rfl H₂
      have hc := hc₀ h₂ HEq.rfl
      haveI := hψ₀
      have hd := hK₁.pos
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E)
          (down A₁) ≫ γ) w₀).left := ⟨_, rfl⟩
      have hcu : ψ₀ ≫ h₂ = u₀ ≫ aT₀.smul.left := by rw [hu₀]; exact hc
      have hh₁ : h₁ = u₀ ≫ (snd (TorK k n).X (Over.mk (fX₁ ≫ sB))).left := by
        rw [hu₀, ← Over.comp_left, lift_snd, hw₀]
      obtain ⟨-, hF2⟩ := stable_comap aT₀ hd hJst u₀
      exfalso
      apply hne₂
      have h1 : K₁.comap (u₀ ≫ aT₀.smul.left) = ⊤ := hF2.2 (hh₁ ▸ htop₁)
      rw [← hcu, Scheme.IdealSheafData.comap_comp] at h1
      exact (comap_eq_top_iff_of_isIso ψ₀ _).1 h1
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain ⟨ψ₀, hψ₀, hE₀, w₀, hw₀, hc₀⟩ := ih hS₁ rfl HEq.rfl H₂
      have hc := hc₀ h₂ HEq.rfl
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E)
          (down A₁) ≫ γ) w₀).left := ⟨_, rfl⟩
      have hcu : ψ₀ ≫ h₂ = u₀ ≫ aT₀.smul.left := by rw [hu₀]; exact hc
      have hb : b.smul ≫ Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁ = _ :=
        Over.OverMorphism.ext hbσ
      have haσ := smul_comp_of_lift act₁ aT₀ b aT (Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁)
        hb haTb
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      have hwp : h₁' ≫ (σ₁ ≫ fX₁) ≫ sB = down A₁ ≫ E.hom := by
        simp only [Category.assoc]
        rw [reassoc_of% comp₁, ← hw₀]
        exact Over.w w₀
      refine ⟨ψ₀, hψ₀, hE₀, Over.homMk (U := Over.mk (down A₁ ≫ E.hom))
          (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp, rfl, ?_⟩
      intro κ hκ
      obtain rfl := eq_of_heq hκ
      have hw' : Over.homMk (U := Over.mk (down A₁ ≫ E.hom))
          (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp ≫
          Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁ = w₀ := by
        apply Over.OverMorphism.ext
        change h₁' ≫ σ₁ = w₀.left
        rw [comp₁, hw₀]
      have e1 : ∀ F : Over.mk (down A₁ ≫ E.hom) ⟶
          (TorK k n).X ⊗ Over.mk ((σ₁ ≫ fX₁) ≫ sB),
          (F ≫ aT.smul).left ≫ σ₁ = (F ≫ ((TorK k n).X ◁
            Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁) ≫ aT₀.smul).left := by
        intro F
        rw [← haσ, ← Category.assoc F, Over.comp_left (f := F ≫ aT.smul)]
        rfl
      refine blowup_map_unique_one hb₁ ?_ ?_ ?_
      · rw [Category.assoc, comp₂, hcu, hu₀, e1, lift_whiskerLeft_assoc, hw']
        rfl
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₂, map_one]
      · rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          appTop_smul_s b aT s₁ hbs haTb, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          ← Over.comp_left, lift_snd]
        exact app₁

/-- The twisted comparison: for a sequence `τ` on `X` with stage actions `aT` lifted from `act`,
the reduced pullbacks of `τ` along `μ = α ≫ q` and of `h^*τ` along `pr₁` are equal. -/
private theorem exists_equalThrough_twisted
    {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))}
    {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {h : Z ⟶ X} (hfZ : h ≫ fX = fZ)
    {P : Scheme.{u}} {q : P ⟶ X}
    {e : ℕ} (δ : (TorK k e).X ⟶ (TorK k n).X)
    (α : (Over.mk (fZ ≫ sB) ⊗ (TorK k e).X).left ≅ P)
    (hαq : α.hom ≫ q = (lift (snd _ _ ≫ δ)
      (fst _ _ ≫ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul).left)
    {r : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (TorK k r).X (Over.mk (fV ≫ sB))}
    {tV : Fin r → Γ(V, ⊤)} {τ : CobordantSequence sB DB fX DX r V fV DV actV tV}
    {lτ : Fin r → Label}
    {aT : ModObj (TorK k n).X (Over.mk (fV ≫ sB))} (haT : StageAct act τ aT)
    {rZ : ℕ} {VZ : Scheme.{u}} {fVZ : VZ ⟶ B} {DVZ : VZ.IdealSheafData}
    {actVZ : ModObj (TorK k rZ).X (Over.mk (fVZ ≫ sB))}
    {tVZ : Fin rZ → Γ(VZ, ⊤)} {τZ : CobordantSequence sB DB fZ DZ rZ VZ fVZ DVZ actVZ tVZ}
    {lτZ : Fin rZ → Label} {hZ : VZ ⟶ V} (hτZ : τ.IsReducedPullback h lτ τZ lτZ hZ)
    {B' : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {fP : (Over.mk (fZ ≫ sB) ⊗ (TorK k e).X).left ⟶ B'}
    {DP : (Over.mk (fZ ≫ sB) ⊗ (TorK k e).X).left.IdealSheafData}
    {rμ : ℕ} {Vμ : Scheme.{u}} {fVμ : Vμ ⟶ B'} {DVμ : Vμ.IdealSheafData}
    {actVμ : ModObj (TorK k rμ).X (Over.mk (fVμ ≫ sB'))}
    {tVμ : Fin rμ → Γ(Vμ, ⊤)} {τμ : CobordantSequence sB' DB' fP DP rμ Vμ fVμ DVμ actVμ tVμ}
    {lτμ : Fin rμ → Label} {hμ : Vμ ⟶ V} (hτμ : τ.IsReducedPullback (α.hom ≫ q) lτ τμ lτμ hμ)
    {rpr : ℕ} {Vpr : Scheme.{u}} {fVpr : Vpr ⟶ B'} {DVpr : Vpr.IdealSheafData}
    {actVpr : ModObj (TorK k rpr).X (Over.mk (fVpr ≫ sB'))}
    {tVpr : Fin rpr → Γ(Vpr, ⊤)}
    {τpr : CobordantSequence sB' DB' fP DP rpr Vpr fVpr DVpr actVpr tVpr}
    {lτpr : Fin rpr → Label} {hpr : Vpr ⟶ VZ}
    (hτpr : τZ.IsReducedPullback (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left
      lτZ τpr lτpr hpr) :
    ∃ ψ : Vpr ⟶ Vμ, EqRel τμ lτμ τpr lτpr ψ := by
  rw [hαq] at hτμ
  have H₁ : CobordantSequence.IsReducedPullback
      (fst (Over.mk (fZ ≫ sB)) (TorK k e).X ≫
        Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])).left
      τ lτ τpr lτpr (hpr ≫ hZ) := hτZ.comp hτpr
  have H₂ : CobordantSequence.IsReducedPullback
      (lift (snd (Over.mk (fZ ≫ sB)) (TorK k e).X ≫ δ)
        (fst (Over.mk (fZ ≫ sB)) (TorK k e).X ≫
          Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul).left
      τ lτ τμ lτμ hμ := hτμ
  obtain ⟨ψ, -, hE, -⟩ := twist_aux _ _ H₁ haT rfl HEq.rfl H₂
  exact ⟨ψ, hE⟩

end Twisted

end ReducedPullbackSmoothAux

/-- **Equivariant values along reduced pullbacks: the smooth case.** Let `F` be an order reduction
functor on `𝒞_n^max` (`n ≥ 0`) over an algebraically closed field of characteristic zero,
`(W, D_W, f)` a log smooth `B`-scheme over the SNC base `(B, D_B)` all of whose toroidal charts
have relative logarithmic dimension `≤ n`, `(σ, l)` a labelled cobordant sequence on `W` with last
stage `(X, D_X, f_X)` and torus action `act`, and `g : Y ⟶ W` a smooth morphism, `Y` lying over `B`
through `g ≫ f` with boundary `g⁻¹(D_W)_red`, all toroidal charts of `Y` having relative
logarithmic dimension `≤ n`. Let `(σY, lY)` be a reduced pullback `g^*σ`, with last stage `Z`
(action `actZ`) and last morphism `h : Z ⟶ X`. Let `𝔞 = (J, b)` be a marked ideal of maximal order
on `X` with `b ≥ 1` and `J` stable under `act`, whose equivariant value `F^{T}(X, 𝔞)` is a labelled
sequence `(τ, lτ)`, and let `(τY, lτY)` be a reduced pullback of it along `h`. Then the equivariant
value `F^{T^Y}(Z, h^*J, b)` is a labelled sequence `(S₁, l₁)` equal to `(τY, lτY)`: there is a
morphism `φ` from the last stage of `τY` to that of `S₁` identifying the two sequences step by
step, with the same labels and the same ideals of sections of the centres. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant_smooth"]
public theorem CobordantSequence.IsReducedPullback.exists_equivariantValue_comap_eq_some_of_smooth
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
    -- the smooth morphism `g : Y ⟶ W`, `Y` over `B` through `g ≫ f` with boundary `g⁻¹(D_W)_red`
    {Y : Scheme.{u}} (g : Y ⟶ W) [Smooth g]
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y),
      (c.relativeLogDimension : ℤ) ≤ n)
    -- the reduced pullback `g^*σ`, with last stage `Z` and last morphism `h : Z ⟶ X`
    {mY : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin mY → Γ(Z, ⊤)}
    {σY : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical mY Z fZ DZ actZ t}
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
    -- a reduced pullback `τ_Y` of `τ` along `h`
    {mτY : ℕ} {VY : Scheme.{u}} {fVY : VY ⟶ B} {DVY : VY.IdealSheafData}
    {actVY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτY).X
      (Over.mk (fVY ≫ sB))}
    {tVY : Fin mτY → Γ(VY, ⊤)} {τY : CobordantSequence sB DB fZ DZ mτY VY fVY DVY actVY tVY}
    {lτY : Fin mτY → Label} {hτY' : VY ⟶ V} (hτY : τ.IsReducedPullback h lτ τY lτY hτY') :
    ∃ (m₁ : ℕ) (X₁ : Scheme.{u}) (fX₁ : X₁ ⟶ B) (DX₁ : X₁.IdealSheafData)
      (act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
        (Over.mk (fX₁ ≫ sB)))
      (t₁ : Fin m₁ → Γ(X₁, ⊤)) (S₁ : CobordantSequence sB DB fZ DZ m₁ X₁ fX₁ DX₁ act₁ t₁)
      (l₁ : Fin m₁ → Label) (hl₁ : S₁.IsLabelling l₁),
      @equivariantValue k _ n true F B Z sB DB fZ DZ
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X _ actZ
          ⟨𝔞.I.comap h, 𝔞.m⟩ =
        some ⟨m₁, X₁, fX₁, DX₁, act₁, t₁, ⟨(S₁, l₁), hl₁⟩⟩ ∧
      -- `(S₁, l₁)` and `(τY, lτY)` are equal labelled sequences on `Z`
      ∃ φ : VY ⟶ X₁,
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB fZ DZ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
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
  open ReducedPullbackSmoothAux in
  -- the fibre product `P = Y ×_W X`, with the action of `T_m` and the pulled-back sequence
  obtain ⟨P, q, p, actP, hpb, hq, hp, ⟨SP⟩⟩ := CobordantSequence.exists_pullback_of_smooth σ g
  -- the comparison `α : Z × 𝔾ₘᵉ ≅ P` with the reduced pullback
  obtain ⟨hfZ, e, -, κ, δ, α, hκm, hδm, hΦ, hκ, hαp, hαq, -, hαD, -⟩ :=
    hσY.exists_iso_pullback_of_smooth q p hpb
  haveI := hκm
  haveI := hδm
  haveI := hΦ
  -- `μ = α ≫ q` is smooth and gives `Z × 𝔾ₘᵉ` the structure induced by `pr₁`
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
  have hμsm : Smooth (α.hom ≫ q) := inferInstance
  have hμf : (α.hom ≫ q) ≫ fX = (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left ≫ fZ := by
    calc (α.hom ≫ q) ≫ fX = α.hom ≫ q ≫ Twisted.down σ ≫ f := by
          rw [Category.assoc, ← Twisted.fX_eq_down σ]
      _ = α.hom ≫ p ≫ g ≫ f := by rw [reassoc_of% hpb.w]
      _ = _ ≫ Twisted.down σY ≫ g ≫ f := by rw [reassoc_of% hαp]
      _ = _ := by rw [← Twisted.fX_eq_down σY]
  have hμD : (DX.comap (α.hom ≫ q)).radical =
      (DZ.comap (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left).radical := by
    rw [Scheme.IdealSheafData.comap_comp, ← radical_comap_radical, hαD]
  -- the actions of `T_m` on the stages of `τ`
  obtain ⟨aT, -, haT⟩ := StageActs.exists_stage_actions hF σ 𝔞 h𝔞 hstable τ lτ hτ heq
  have htw : ∀ {rμ : ℕ} {Vμ : Scheme.{u}} {fVμ : Vμ ⟶ B} {DVμ : Vμ.IdealSheafData}
      {actVμ : ModObj (TorK k rμ).X (Over.mk (fVμ ≫ sB))} {tVμ : Fin rμ → Γ(Vμ, ⊤)}
      {τμ : CobordantSequence sB DB ((fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left ≫ fZ)
        (DZ.comap (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left).radical rμ Vμ fVμ DVμ actVμ tVμ}
      {lτμ : Fin rμ → Label} {hμ : Vμ ⟶ V},
      τ.IsReducedPullback (α.hom ≫ q) lτ τμ lτμ hμ →
      ∀ {rpr : ℕ} {Vpr : Scheme.{u}} {fVpr : Vpr ⟶ B} {DVpr : Vpr.IdealSheafData}
      {actVpr : ModObj (TorK k rpr).X (Over.mk (fVpr ≫ sB))} {tVpr : Fin rpr → Γ(Vpr, ⊤)}
      {τpr : CobordantSequence sB DB ((fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left ≫ fZ)
        (DZ.comap (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left).radical rpr Vpr fVpr DVpr
        actVpr tVpr}
      {lτpr : Fin rpr → Label} {hpr : Vpr ⟶ VY},
      τY.IsReducedPullback (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left lτY τpr lτpr hpr →
      ∃ ψ : Vpr ⟶ Vμ, EvIso.EqPay τμ lτμ τpr lτpr ψ :=
    fun Hτμ ↦ fun Hτpr ↦ Twisted.exists_equalThrough_twisted hfZ δ α hαq (aT := aT) haT hτY Hτμ Hτpr
  exact exists_value_of_twisted hF hB σ g hYn σY hfZ 𝔞 h𝔞 hmax hstable heq hτY hpb hq hp SP
    κ δ hκ α hαp hαq hαD hμf hμD htw

end MMP

end
