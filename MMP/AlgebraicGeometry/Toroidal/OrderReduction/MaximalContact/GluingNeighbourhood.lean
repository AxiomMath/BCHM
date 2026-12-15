module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LiftedCoaction
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.AdmissibleSequencePullback
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.GluingSchemeTaylorPair
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.GlobalFunctionPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.InducedMap
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Equivariance
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContactSupport
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeParameterCriterion
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeParametersJacobianCriterion
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.LiftCobordantBlowup
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.AdmissibleSequenceSections
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.AdmissibleSmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.GluingScheme
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.GluingSchemeTaylorPair
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizationTestPullback

/-!
# Gluing neighbourhoods of two maximal contacts

Let `(Y, D_Y, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)` and a field of
characteristic zero, `(ℐ, a)` a marked ideal on `Y` with `a ≥ 1`, `𝒳` the ideal of its
homogenization `ℋ(ℐ, a)` (`MarkedIdeal.homogenization`), `H¹, H²` two maximal contacts for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`) and `y` a point of the support `supp(ℐ, a)`
(`MarkedIdeal.logSupport`). Then there are a log smooth `B`-scheme `W̄` and étale morphisms
`ψ, χ : W̄ ⟶ Y` with `f ψ = f χ` and `ψ⁻¹(D_Y) = χ⁻¹(D_Y)`, together with a point `ȳ` over `y` for
both, such that `ψ^*𝒳 = χ^*𝒳` and `ψ⁻¹(H¹) = χ⁻¹(H²)`. Moreover, for every `(ℐ, a)`-admissible
cobordant sequence `Y_n → ⋯ → Y_0 = Y` (`MarkedIdeal.IsAdmissible`) with centres `K_k^{1/d_k}`, the
stages `W̄_{k+1}` obtained by blowing up `W̄_k` along `ψ_k^* K_k` (`IsCobordantBlowup`) carry
morphisms `ψ_k, χ_k : W̄_k ⟶ Y_k` identifying `W̄_k` `T_k`-equivariantly with both
`W̄ ×_{ψ, Y} Y_k` and `W̄ ×_{χ, Y} Y_k`, compatibly with the blow-down maps and the exceptional
coordinates; the centres `ψ_k^* K_k` and `χ_k^* K_k` have the same ideals of sections. So the
pullbacks of the sequence along `ψ` and along `χ` (`CobordantSequence.exists_pullback_of_smooth`)
are the same cobordant sequence on `W̄`.

## Main results

* `MarkedIdeal.exists_etale_comap_eq_of_isMaximalContact`: the étale neighbourhood `(W̄, ψ, χ, ȳ)`
  of `y` identifying `H¹` with `H²` and the two pullbacks of every admissible sequence.

## Implementation notes

* The point `ȳ` is a point of `W̄` with `ψ(ȳ) = χ(ȳ) = y`. The boundary of `W̄` is
  `D_{W̄} = ψ⁻¹(D_Y) = χ⁻¹(D_Y)`, the scheme-theoretic preimage `Scheme.IdealSheafData.comap`;
  since `ψ` is étale and `D_Y` is reduced it is reduced, and its log smoothness is stated in the
  form `(ψ⁻¹(D_Y))_red` of `IsLogSmoothOver.comp_of_smooth`.
* The tower `(W̄_k, ψ_k, χ_k, π_k)` attached to a sequence `S` ending at `Y_n` is described by a
  predicate on its last stage `(W̄_n, ψ_n, χ_n, π_n)` and an action of `T_n` on `W̄_n`, defined by
  recursion on `S` (as `CobordantSequence.exists_pullback_of_smooth` defines the composite of the
  blow-ups). For the empty sequence it says that `π_0 : W̄_0 ⟶ W̄` is an isomorphism with
  `ψ_0 = ψ ∘ π_0` and `χ_0 = χ ∘ π_0`. For the extension of `S` by the blow-up `σ : Y_{k+1} ⟶ Y_k`
  along `K^{1/d}` with exceptional coordinate `s` it says: there is a stage `(W̄_k, ψ_k, χ_k, π_k)`
  for `S`, with an action of `T_k`; `J_e(χ_k^* K, d) = J_e(ψ_k^* K, d)` for all `e`
  (`weightedSectionIdeal`); `σ̄ : W̄_{k+1} ⟶ W̄_k` is the cobordant blow-up of `W̄_k` along
  `(ψ_k^* K)^{1/d}` with exceptional coordinate `s̄`; `π_{k+1} = π_k ∘ σ̄`; the squares
  `σ ∘ ψ_{k+1} = ψ_k ∘ σ̄` and `σ ∘ χ_{k+1} = χ_k ∘ σ̄` are cartesian;
  `ψ_{k+1}^* s = χ_{k+1}^* s = s̄`; and the action of `T_{k+1}` on `W̄_{k+1}` makes `ψ_{k+1}` and
  `χ_{k+1}` equivariant and `π_{k+1}` invariant.
* Pasting the cartesian squares, `(π_k, ψ_k) : W̄_k ⟶ W̄ ×_{ψ, Y} Y_k` and
  `(π_k, χ_k) : W̄_k ⟶ W̄ ×_{χ, Y} Y_k` are isomorphisms compatible with the blow-down maps. An
  action on `W̄ ×_{ψ, Y} Y_k` for which the projections are equivariant, resp. invariant, is
  unique, so the equivariance conditions say that both isomorphisms are `T_k`-equivariant and
  determine the action of `T_k` on `W̄_k`; it is the lifted action of `liftedCoaction`. The action
  of `𝔾ₘ` for which `σ̄` is a cobordant blow-up is likewise determined by `σ̄` and `s̄`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite

universe u

namespace MMP

namespace GluingNbhdAux

/-- The tower predicate of the statement. -/
private abbrev PredT {k : Type u} [Field k] {B Y W : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {DB : Mori.Divisor B} {f : Y ⟶ B} {DY : Y.IdealSheafData} (ψ χ : W ⟶ Y) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DY n X fX DX act s)
    (Z : Scheme.{u}) (ψZ χZ : Z ⟶ X) (πZ : Z ⟶ W)
    (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk ((ψZ ≫ fX) ≫ sB))) : Prop :=
  CobordantSequence.rec
    (motive := fun n X fX _ _ _ _ ↦ (Z : Scheme.{u}) → (ψZ χZ : Z ⟶ X) → (Z ⟶ W) →
      ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk ((ψZ ≫ fX) ≫ sB)) → Prop)
    (fun _ _ ψ₀ χ₀ π₀ _ ↦ IsIso π₀ ∧ ψ₀ = π₀ ≫ ψ ∧ χ₀ = π₀ ≫ χ)
    (fun {n₀ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ act₁ _ _ _ _ _ ih Z₁ ψ₁ χ₁ π₁ a₁ ↦
      ∃ (Z₀ : Scheme.{u}) (ψ₀ χ₀ : Z₀ ⟶ X₀) (π₀ : Z₀ ⟶ W)
        (a₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₀).X
          (Over.mk ((ψ₀ ≫ fX₀) ≫ sB)))
        (σ' : Z₁ ⟶ Z₀) (s' : Γ(Z₁, ⊤))
        (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ' ≫ (ψ₀ ≫ fX₀) ≫ sB))),
        ih Z₀ ψ₀ χ₀ π₀ a₀ ∧
        (∀ e : ℤ, weightedSectionIdeal (K₀.comap χ₀) d₀ e =
          weightedSectionIdeal (K₀.comap ψ₀) d₀ e) ∧
        IsCobordantBlowup ((ψ₀ ≫ fX₀) ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
        π₁ = σ' ≫ π₀ ∧ IsPullback ψ₁ σ' σ ψ₀ ∧ IsPullback χ₁ σ' σ χ₀ ∧
        ψ₁.appTop s₁ = s' ∧ χ₁.appTop s₁ = s' ∧
        a₁.smul.left ≫ ψ₁ = (_ ◁ Over.homMk ψ₁ ≫ act₁.smul).left ∧
        (∃ h : χ₁ ≫ σ ≫ fX₀ = ψ₁ ≫ σ ≫ fX₀,
          a₁.smul.left ≫ χ₁ = (_ ◁ Over.homMk (V := Over.mk ((σ ≫ fX₀) ≫ sB)) χ₁
            (by simp [reassoc_of% h]) ≫ act₁.smul).left) ∧
        a₁.smul.left ≫ π₁ = (snd _ (Over.mk ((ψ₁ ≫ σ ≫ fX₀) ≫ sB))).left ≫ π₁)
    S Z ψZ χZ πZ actZ

/-- The torus `T_n = 𝔾ₘⁿ` of the `n`-th stage of a cobordant sequence. -/
private noncomputable abbrev Tor (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- A property of an action on `Over.mk c` transfers along an equality `c = c'`. -/
private theorem exists_modObj_cast {S : Scheme.{u}} {G : Over S} [MonObj G] {Z : Scheme.{u}}
    {c c' : Z ⟶ S} (e : c = c') (a : ModObj G (Over.mk c))
    (F : ∀ c : Z ⟶ S, ModObj G (Over.mk c) → Prop) (h : F c a) :
    ∃ a' : ModObj G (Over.mk c'), F c' a' := by
  subst e
  exact ⟨a, h⟩

/-- **The tower of a Taylor pair.** Let `φ : U ⟶ Y` be étale, `(ψ', χ')` a Taylor pair for the
pullback of `(ℐ, a)` to `U`, and `S` an `a`-admissible cobordant sequence on `Y`. Then the tower
`W̄_k` of cobordant blow-ups of `W̄` along `(ψ' φ)_k^* K_k` exists, with the stagewise cartesian
squares, the equivariance, and the equality of the ideals of sections, together with the Taylor
pair on the pullback `U_n` of `Y_n` to `U`. -/
private theorem tower_exists {k : Type u} [Field k] [CharZero k]
    {B Y U W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} {𝔞 : MarkedIdeal Y} (hB : IsSNCBase sB DB) (ha : 1 ≤ 𝔞.m)
    (φ : U ⟶ Y) [Smooth φ]
    (hUls : IsLogSmoothOver sB DB (φ ≫ f) (DY.comap φ).radical)
    {ψ' χ' : W ⟶ U} {fW : W ⟶ B} {DW : W.IdealSheafData}
    {D D' : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation (φ ≫ f).c}
    {h h' : Γ(U, ⊤)}
    (hT : IsTaylorPair (φ ≫ f) (DY.comap φ).radical fW DW ⟨𝔞.I.comap φ, 𝔞.m⟩ ψ' χ' D h D' h')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DY n X fX DX act s}
    {ℐ' : X.IdealSheafData} (hS : S.IsAdmissible 𝔞.I 𝔞.m ℐ') :
    ∃ (XU : Scheme.{u}) (p : XU ⟶ X) (_ : Smooth p) (c : XU ⟶ B) (_ : p ≫ fX = c)
      (DU : XU.IdealSheafData) (_ : DU = (DX.comap p).radical)
      (Z : Scheme.{u}) (ψU χU : Z ⟶ XU) (πZ : Z ⟶ W)
      (actZ : ModObj (Tor k n).X (Over.mk (((ψU ≫ p) ≫ fX) ≫ sB))),
      PredT sB (ψ' ≫ φ) (χ' ≫ φ) S Z (ψU ≫ p) (χU ≫ p) πZ actZ ∧
      actZ.smul.left ≫ (ψU ≫ p) =
        ((Tor k n).X ◁ Over.homMk (V := Over.mk (fX ≫ sB)) (ψU ≫ p) (by simp) ≫ act.smul).left ∧
      (∃ hf : (χU ≫ p) ≫ fX = (ψU ≫ p) ≫ fX,
        actZ.smul.left ≫ (χU ≫ p) =
          ((Tor k n).X ◁ Over.homMk (V := Over.mk (fX ≫ sB)) (χU ≫ p) (by simp [reassoc_of% hf]) ≫
            act.smul).left) ∧
      actZ.smul.left ≫ πZ = (snd _ (Over.mk (((ψU ≫ p) ≫ fX) ≫ sB))).left ≫ πZ ∧
      IsLogSmoothOver sB DB c DU ∧
      ∃ (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
        (D : (PresheafOfModulesOfCommRing.unit XU.presheaf).Derivation c.c) (h : Γ(XU, ⊤))
        (D' : (PresheafOfModulesOfCommRing.unit XU.presheaf).Derivation c.c) (h' : Γ(XU, ⊤)),
        IsTaylorPair c DU fZ DZ ⟨ℐ'.comap p, 𝔞.m⟩ ψU χU D h D' h' := by
  induction hS with
  | nil hW =>
    refine ⟨U, φ, inferInstance, φ ≫ f, rfl, (DY.comap φ).radical, rfl, W, ψ', χ', 𝟙 W,
      ModObj.instTensorUnit _, ⟨inferInstance, by simp, by simp⟩, ?_, ⟨?_, ?_⟩, ?_, hUls,
      fW, DW, D, h, D', h', hT⟩
    · simp [ModObj.instTensorUnit]
    · rw [Category.assoc, Category.assoc]
      exact hT.comp_right.trans hT.comp_left.symm
    · simp [ModObj.instTensorUnit]
    · simp [ModObj.instTensorUnit]
  | @snoc n₀ X₀ fX₀ DX₀ act₀ s₀ S₀ K₀ d₀ hK₀ cK cW X₁ σ s₁ act₁ isCB sc ss hX' hact' ℐ₀ hS₀
      hadm ih =>
    obtain ⟨XU₀, p₀, hp₀, c₀, hc₀, DU₀, hDU₀, Z₀, ψU₀, χU₀, π₀, a₀, hPred₀, hEqψ₀,
      ⟨hfib₀, hEqχ₀⟩, hEqπ₀, hls₀, fZ₀, DZ₀, D₀, h₀, D₀', h₀', hT₀⟩ := ih
    subst hc₀ hDU₀
    obtain ⟨instG, hsmulG, hσ⟩ := isCB
    haveI := hT₀.etale_left
    haveI := hT₀.etale_right
    have hd : 0 < d₀ := hK₀.pos
    have ha' : 1 ≤ (⟨ℐ₀.comap p₀, 𝔞.m⟩ : MarkedIdeal XU₀).m := ha
    -- the centre on the `U`-level
    have hK₀U := hK₀.comap_of_smooth p₀
    have hadmU : IsAdmissibleFor (K₀.comap p₀) d₀ (ℐ₀.comap p₀) 𝔞.m := by
      change ℐ₀.comap p₀ ≤ weightedSectionIdeal (K₀.comap p₀) d₀ 𝔞.m
      rw [weightedSectionIdeal_comap_of_smooth p₀ K₀ hd 𝔞.m]
      exact Scheme.IdealSheafData.comap_mono p₀ hadm
    -- the `U`-level blow-up
    obtain ⟨XU₁, p₁, σU, hpbU⟩ : ∃ (XU₁ : Scheme.{u}) (p₁ : XU₁ ⟶ X₁) (σU : XU₁ ⟶ XU₀),
        IsPullback p₁ σU σ p₀ := ⟨_, _, _, IsPullback.of_hasPullback σ p₀⟩
    haveI : Smooth p₁ := MorphismProperty.of_isPullback (P := @Smooth) hpbU.flip inferInstance
    obtain ⟨instU, hhU, hCBU, hbdU⟩ :=
      IsCobordantBlowup.of_isPullback_of_smooth (DW := DX₀) hd hσ p₀ hpbU
    -- the blow-up of the tower along `ψU₀`
    obtain ⟨Z₁, ψU₁, σ', hpbZ⟩ : ∃ (Z₁ : Scheme.{u}) (g : Z₁ ⟶ XU₁) (σ' : Z₁ ⟶ Z₀),
        IsPullback g σ' σU ψU₀ := ⟨_, _, _, IsPullback.of_hasPullback σU ψU₀⟩
    obtain ⟨instZ, hhZ, hCBZ, hbdZ⟩ :=
      IsCobordantBlowup.of_isPullback_of_smooth (DW := (DX₀.comap p₀).radical) hd hCBU ψU₀ hpbZ
    -- the sections agree
    have hsecU : ∀ e : ℤ, weightedSectionIdeal ((K₀.comap p₀).comap χU₀) d₀ e =
        weightedSectionIdeal ((K₀.comap p₀).comap ψU₀) d₀ e := fun e => by
      rw [weightedSectionIdeal_comap_of_smooth χU₀ (K₀.comap p₀) hd e,
        weightedSectionIdeal_comap_of_smooth ψU₀ (K₀.comap p₀) hd e]
      exact (IsTaylorPair.comap_weightedSectionIdeal_eq hB hls₀ ha' hT₀ hK₀U hadmU e).symm
    have hfibU : ψU₀ ≫ p₀ ≫ fX₀ = χU₀ ≫ p₀ ≫ fX₀ := hT₀.comp_left.trans hT₀.comp_right.symm
    have e : ψU₀ ≫ (p₀ ≫ fX₀) ≫ sB = χU₀ ≫ (p₀ ≫ fX₀) ≫ sB := by
      simpa only [Category.assoc] using congrArg (· ≫ sB) hfibU
    letI instZ₁ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ ψU₀ ≫ (p₀ ≫ fX₀) ≫ sB)) := instZ
    have hCBZ₁ : IsCobordantBlowup (ψU₀ ≫ (p₀ ≫ fX₀) ≫ sB) ((K₀.comap p₀).comap ψU₀) d₀ σ'
        (ψU₁.appTop (p₁.appTop s₁)) := hCBZ
    letI inst₂ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ χU₀ ≫ (p₀ ≫ fX₀) ≫ sB)) :=
      Eq.rec (motive := fun p _ => ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ p))) instZ₁ e
    have hCBZ₂ : IsCobordantBlowup (χU₀ ≫ (p₀ ≫ fX₀) ≫ sB) ((K₀.comap p₀).comap χU₀) d₀ σ'
        (ψU₁.appTop (p₁.appTop s₁)) :=
      GluingLiftAux.isCobordantBlowup_congr e (fun e' => (hsecU e').symm)
        (HEq.symm (eqRec_heq (φ := fun p =>
          ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ p))) e instZ₁)) hCBZ₁
    obtain ⟨χU₁, hχU₁σ, hχU₁s⟩ := (IsCobordantBlowup.existsUnique_map hd hCBU hCBZ₂).1.exists
    have pbχU : IsPullback χU₁ σ' σU χU₀ :=
      GluingLiftAux.isPullback_of_isCobordantBlowup_of_sections hd hCBU ψU₀ χU₀ hfibU
        (fun e' => (hsecU e').symm) hCBZ₁ hχU₁σ hχU₁s
    -- the Taylor pair on the next stage
    obtain ⟨D₁, hD₁⟩ := SeqSectionsAux.exists_D₁ hls₀ hK₀U hCBU hT₀.isLogDerivation
    obtain ⟨D₁', hD₁'⟩ := SeqSectionsAux.exists_D₁ hls₀ hK₀U hCBU hT₀.isLogDerivation'
    obtain ⟨h₁, hh₁⟩ := SeqSectionsAux.exists_h₁ hls₀ hK₀U hCBU ha' hadmU hT₀.mem_logDerivativeIdeal
    obtain ⟨h₁', hh₁'⟩ :=
      SeqSectionsAux.exists_h₁ hls₀ hK₀U hCBU ha' hadmU hT₀.mem_logDerivativeIdeal'
    have hT₁ := IsTaylorPair.lift_isCobordantBlowup hB hls₀ ha' hT₀ hK₀U hadmU hCBU hCBZ₁
      hpbZ.w rfl hχU₁σ hχU₁s hD₁ hD₁' hh₁ hh₁'
    -- the running ideal
    have hw : p₁ ≫ σ = σU ≫ p₀ := hpbU.w
    have hD₀c := isEffectiveCartierDivisor_exceptional hσ 𝔞.m
    have hle := hσ.comap_le_ofIdealTop_span_pow hadm
    have hY₀c := isEffectiveCartierDivisor_exceptional hCBU 𝔞.m
    have hkey := comap_cobordantControlledTransform_of_appTop_eq σ s₁ ℐ₀ 𝔞.m hD₀c hle σU
      (p₁.appTop s₁) hY₀c p₀ p₁ hw rfl
    have hls₁ := hCBU.isLogSmoothOver hls₀ hK₀U
    -- the `Y`-level pullback squares
    have pbY : IsPullback (ψU₁ ≫ p₁) σ' σ (ψU₀ ≫ p₀) := hpbZ.paste_horiz hpbU
    have pbχY : IsPullback (χU₁ ≫ p₁) σ' σ (χU₀ ≫ p₀) := pbχU.paste_horiz hpbU
    -- the action on the new stage
    let a₀h : Over.mk ((σ ≫ fX₀) ≫ sB) ⟶ Over.mk (fX₀ ≫ sB) := Over.homMk σ (by simp)
    let b : Over.mk (((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB) ⟶ Over.mk (fX₀ ≫ sB) :=
      Over.homMk (ψU₀ ≫ p₀) (by simp)
    let g'o : Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB) ⟶ Over.mk ((σ ≫ fX₀) ≫ sB) :=
      Over.homMk (ψU₁ ≫ p₁) (by simp [reassoc_of% pbY.w])
    let σo : Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB) ⟶ Over.mk (((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB) :=
      Over.homMk σ' (by simp)
    have ha₀ : ModObj.smul (M := (Tor k (n₀ + 1)).X) (X := Over.mk ((σ ≫ fX₀) ≫ sB)) ≫ a₀h =
        (fst (Tor k n₀).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ a₀h) ≫
          ModObj.smul (M := (Tor k n₀).X) (X := Over.mk (fX₀ ≫ sB)) := by
      ext
      exact sc
    have hb₀ : ModObj.smul (M := (Tor k n₀).X) (X := Over.mk (((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB)) ≫ b =
        ((Tor k n₀).X ◁ b) ≫ ModObj.smul (M := (Tor k n₀).X) (X := Over.mk (fX₀ ≫ sB)) := by
      ext
      exact hEqψ₀
    obtain ⟨act'', e3, e4⟩ := exists_modObj_of_isPullback_equivariant
      (fst (Tor k n₀).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) a₀h b g'o σo
      (by simpa [g'o, σo, a₀h, b] using pbY) ha₀ hb₀
    have e3l := congrArg Over.Hom.left e3
    have e4l := congrArg Over.Hom.left e4
    have hts : (fst (Tor k n₀).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left ≫
        (snd (Tor k n₀).X (Over.mk (((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB))).left =
        (snd (Tor k (n₀ + 1)).X (Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB))).left ≫ σ' :=
      congrArg Over.Hom.left
        (tensorHom_snd (fst (Tor k n₀).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) σo)
    have e4l' : (ModObj.smul (M := (Tor k (n₀ + 1)).X)
        (X := Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB))).left ≫ σ' =
        (fst (Tor k n₀).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left ≫
          (ModObj.smul (M := (Tor k n₀).X)
            (X := Over.mk (((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB))).left := e4l
    have hπ₁ : (ModObj.smul (M := (Tor k (n₀ + 1)).X)
        (X := Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB))).left ≫ (σ' ≫ π₀) =
        (snd (Tor k (n₀ + 1)).X (Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB))).left ≫ (σ' ≫ π₀) := by
      rw [reassoc_of% e4l', hEqπ₀, reassoc_of% hts]
    -- the exceptional coordinate is acted on by the inverse of the coordinate of `𝔾ₘ`
    have hs'' : (ModObj.smul (M := (Tor k (n₀ + 1)).X)
          (X := Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB))).left.appTop ((ψU₁ ≫ p₁).appTop s₁) =
        (fst (Tor k (n₀ + 1)).X (Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB)) ≫
          snd (Tor k n₀).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd (Tor k (n₀ + 1)).X
            (Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB))).left.appTop ((ψU₁ ≫ p₁).appTop s₁) :=
      appTop_smul_pullback (G' := (Tor k (n₀ + 1)).X)
        (Y'' := Over.mk ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB)) (X'' := Over.mk ((σ ≫ fX₀) ≫ sB)) g'o e3
        ((snd (Tor k n₀).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) s₁ ss
    -- equivariance of the second lift
    letI instZY : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ ((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB)) := instZ
    have hCBY : IsCobordantBlowup (((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB) (K₀.comap (ψU₀ ≫ p₀)) d₀ σ'
        ((ψU₁ ≫ p₁).appTop s₁) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hCBZ₁
    let hχo : Over.mk (((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB) ⟶ Over.mk (fX₀ ≫ sB) :=
      Over.homMk (χU₀ ≫ p₀) (by simp [reassoc_of% hfib₀])
    have hh : ModObj.smul (M := (Tor k n₀).X) (X := Over.mk (((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB)) ≫ hχo =
        ((𝟙 (Tor k n₀).X) ⊗ₘ hχo) ≫ ModObj.smul (M := (Tor k n₀).X) (X := Over.mk (fX₀ ≫ sB)) := by
      rw [id_tensorHom]
      ext
      exact hEqχ₀
    let h' : Over.mk (σ' ≫ ((ψU₀ ≫ p₀) ≫ fX₀) ≫ sB) ⟶ Over.mk (σ ≫ fX₀ ≫ sB) :=
      Over.homMk (χU₁ ≫ p₁) (by simp [reassoc_of% pbχY.w, reassoc_of% hfib₀])
    have hχeq := IsCobordantBlowup.smul_comp_eq_of_comp_eq (𝟙 (Tor k n₀).X) act₀ a₀ hχo hh hσ
      act₁ sc ss hCBY act'' e4l hs'' h' (by simpa [h', hχo] using pbχY.w) hχU₁s
    -- transfer the action to the standard form of the structure morphism
    have hχl : act''.smul.left ≫ (χU₁ ≫ p₁) =
        (((Tor k n₀).X ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ◁ h' ≫
          ModObj.smul (M := (Tor k (n₀ + 1)).X) (X := Over.mk ((σ ≫ fX₀) ≫ sB))).left := by
      have := congrArg Over.Hom.left hχeq
      rw [MonoidalCategory.id_whiskerRight, id_tensorHom] at this
      exact this
    have eT : (σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB = ((ψU₁ ≫ p₁) ≫ σ ≫ fX₀) ≫ sB := by
      simp [reassoc_of% pbY.w]
    let F : ∀ c : Z₁ ⟶ Spec (.of k), ModObj (Tor k (n₀ + 1)).X (Over.mk c) → Prop :=
      fun c a => ∀ (w₁ : (ψU₁ ≫ p₁) ≫ (σ ≫ fX₀) ≫ sB = c) (w₂ : (χU₁ ≫ p₁) ≫ (σ ≫ fX₀) ≫ sB = c),
        a.smul.left ≫ (ψU₁ ≫ p₁) =
          ((Tor k (n₀ + 1)).X ◁ Over.homMk (U := Over.mk c) (V := Over.mk ((σ ≫ fX₀) ≫ sB))
            (ψU₁ ≫ p₁) w₁ ≫ act₁.smul).left ∧
        a.smul.left ≫ (χU₁ ≫ p₁) =
          ((Tor k (n₀ + 1)).X ◁ Over.homMk (U := Over.mk c) (V := Over.mk ((σ ≫ fX₀) ≫ sB))
            (χU₁ ≫ p₁) w₂ ≫ act₁.smul).left ∧
        a.smul.left ≫ (σ' ≫ π₀) = (snd (Tor k (n₀ + 1)).X (Over.mk c)).left ≫ (σ' ≫ π₀)
    have hFn : F ((σ' ≫ (ψU₀ ≫ p₀) ≫ fX₀) ≫ sB) act'' := fun w₁ w₂ => ⟨e3l, hχl, hπ₁⟩
    obtain ⟨a₁, hF⟩ := exists_modObj_cast eT act'' F hFn
    have hfibY : (χU₁ ≫ p₁) ≫ σ ≫ fX₀ = (ψU₁ ≫ p₁) ≫ σ ≫ fX₀ := by
      simp [reassoc_of% pbχY.w, reassoc_of% pbY.w, hfibU]
    obtain ⟨hψE, hχE, hπE⟩ := hF (by simp) (by simp [reassoc_of% hfibY])
    have hc₁ : p₁ ≫ σ ≫ fX₀ = σU ≫ p₀ ≫ fX₀ := by
      rw [← Category.assoc, hw, Category.assoc]
    refine ⟨XU₁, p₁, inferInstance, σU ≫ p₀ ≫ fX₀, hc₁, _, hbdU, Z₁, ψU₁, χU₁, σ' ≫ π₀, a₁,
      ?_, hψE, ⟨hfibY, hχE⟩, hπE, hls₁, σ' ≫ fZ₀,
      (DZ₀.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {ψU₁.appTop (p₁.appTop s₁)})).radical, D₁, h₁, D₁', h₁', ?_⟩
    · refine ⟨Z₀, ψU₀ ≫ p₀, χU₀ ≫ p₀, π₀, a₀, σ', (ψU₁ ≫ p₁).appTop s₁, instZY, hPred₀, ?_,
        hCBY, rfl, pbY, pbχY, rfl, hχU₁s, hψE, ⟨hfibY, hχE⟩, hπE⟩
      intro e'
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      exact hsecU e'
    · rw [← hkey]
      exact hT₁

open CategoryTheory.Limits in
/-- A section of an unramified morphism is an open immersion. -/
private theorem isOpenImmersion_of_section {A B : Scheme.{u}} (h : A ⟶ B)
    [FormallyUnramified h] [LocallyOfFiniteType h] (s : B ⟶ A) (hs : s ≫ h = 𝟙 B) :
    IsOpenImmersion s := by
  let t : A ⟶ pullback h h := pullback.lift (h ≫ s) (𝟙 A) (by simp [hs])
  have ht1 : t ≫ pullback.fst h h = h ≫ s := by simp [t]
  have ht2 : t ≫ pullback.snd h h = 𝟙 A := by simp [t]
  have hw : s ≫ pullback.diagonal h = s ≫ t := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, ht1, Category.comp_id]
      rw [← Category.assoc, hs, Category.id_comp]
    · simp [ht2]
  have key : ∀ c : PullbackCone (pullback.diagonal h) t,
      c.fst = c.snd ∧ c.fst = c.snd ≫ h ≫ s := by
    intro c
    have hc := c.condition
    have e1 := congrArg (· ≫ pullback.fst h h) hc
    have e2 := congrArg (· ≫ pullback.snd h h) hc
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id, ht1,
      ht2] at e1 e2
    exact ⟨by simpa using e2, e1⟩
  have hpb : IsPullback s s (pullback.diagonal h) t := by
    refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw (fun c => c.snd ≫ h) ?_ ?_ ?_)
    · intro c
      simp [← (key c).2]
    · intro c
      show (c.snd ≫ h) ≫ s = c.snd
      rw [Category.assoc, ← (key c).2, (key c).1]
    · intro c m h1 h2
      show m = c.snd ≫ h
      rw [← h2]
      calc m = m ≫ s ≫ h := by rw [hs, Category.comp_id]
        _ = _ := by rw [← Category.assoc, h2]
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb inferInstance

open CategoryTheory.Limits in
/-- If `s` is a lift of a closed immersion `ι : Z ⟶ U` through an étale `q : P ⟶ U`, then the
part of `q⁻¹(ι(Z))` outside `s(Z)` is closed. -/
private theorem isClosed_diff_range_section {P U Z : Scheme.{u}} (q : P ⟶ U) [Etale q]
    (ι : Z ⟶ U) [IsClosedImmersion ι] (s : Z ⟶ P) (hs : s ≫ q = ι) :
    IsClosed ((q.base ⁻¹' Set.range ι.base) \ Set.range s.base) := by
  let s' : Z ⟶ pullback q ι := pullback.lift s (𝟙 Z) (by simpa using hs)
  have hs'1 : s' ≫ pullback.snd q ι = 𝟙 Z := by simp [s']
  have hs'2 : s' ≫ pullback.fst q ι = s := by simp [s']
  haveI : Etale (pullback.snd q ι) := inferInstance
  haveI : IsOpenImmersion s' := isOpenImmersion_of_section (pullback.snd q ι) s' hs'1
  have hopen : IsOpen (Set.range s'.base) := s'.isOpenEmbedding.isOpen_range
  have hrange : Set.range (pullback.fst q ι).base = q.base ⁻¹' Set.range ι.base :=
    Scheme.Pullback.range_fst q ι
  have hemb := (pullback.fst q ι).isClosedEmbedding
  have key : (q.base ⁻¹' Set.range ι.base) \ Set.range s.base =
      (pullback.fst q ι).base '' (Set.range s'.base)ᶜ := by
    ext p
    constructor
    · rintro ⟨hp, hps⟩
      rw [← hrange] at hp
      obtain ⟨z, rfl⟩ := hp
      refine ⟨z, ?_, rfl⟩
      rintro ⟨w, rfl⟩
      apply hps
      refine ⟨w, ?_⟩
      rw [← hs'2]
      rfl
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hrange]
        exact ⟨z, rfl⟩
      · rintro ⟨w, hw⟩
        apply hz
        refine ⟨w, ?_⟩
        apply hemb.injective
        rw [← hw, ← hs'2]
        rfl
  rw [key]
  exact hemb.isClosedMap _ hopen.isClosed_compl

open CategoryTheory.Limits in
/-- A point of the closed subscheme `Z` where `ψ₁` and `ψ₂` agree lifts to a point `(z, z)` of the
gluing scheme, if `ψ₁` and `ψ₂` are étale. -/
private theorem exists_point_gluingScheme {U M : Scheme.{u}} (ψ₁ ψ₂ : U ⟶ M) [Etale ψ₁]
    [Etale ψ₂] (I : U.IdealSheafData) (h : I.subschemeι ≫ ψ₁ = I.subschemeι ≫ ψ₂) {u₀ : U}
    (hu₀ : u₀ ∈ I.support) :
    ∃ w : gluingScheme ψ₁ ψ₂ I h,
      (pullback.fst ψ₁ ψ₂).base w.1 = u₀ ∧ (pullback.snd ψ₁ ψ₂).base w.1 = u₀ := by
  let Δ : I.subscheme ⟶ pullback ψ₁ ψ₂ := pullback.lift I.subschemeι I.subschemeι h
  have hrange : Set.range I.subschemeι.base = (I.support : Set U) := I.range_subschemeι
  obtain ⟨z₀, hz₀⟩ : u₀ ∈ Set.range I.subschemeι.base := by rw [hrange]; exact hu₀
  have hΔ1 : Δ ≫ pullback.fst ψ₁ ψ₂ = I.subschemeι := pullback.lift_fst _ _ _
  have hΔ2 : Δ ≫ pullback.snd ψ₁ ψ₂ = I.subschemeι := pullback.lift_snd _ _ _
  have hR₁ := isClosed_diff_range_section (pullback.fst ψ₁ ψ₂) I.subschemeι Δ hΔ1
  have hR₂ := isClosed_diff_range_section (pullback.snd ψ₁ ψ₂) I.subschemeι Δ hΔ2
  rw [hrange] at hR₁ hR₂
  refine ⟨⟨Δ.base z₀, ?_⟩, ?_, ?_⟩
  · show Δ.base z₀ ∈ (closure _)ᶜ
    rw [(hR₁.union hR₂).closure_eq]
    rintro (⟨-, h1⟩ | ⟨-, h2⟩)
    · exact h1 ⟨z₀, rfl⟩
    · exact h2 ⟨z₀, rfl⟩
  · show (pullback.fst ψ₁ ψ₂).base (Δ.base z₀) = u₀
    exact (congrArg (fun F => F.base z₀) hΔ1).trans hz₀
  · show (pullback.snd ψ₁ ψ₂).base (Δ.base z₀) = u₀
    exact (congrArg (fun F => F.base z₀) hΔ2).trans hz₀

open CategoryTheory.Limits in
/-- The model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of a toroidal chart. -/
private noncomputable abbrev chartModel {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) : Scheme.{u} :=
  𝔸(ULift.{u} (Fin c.m); pullback
    (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))

open CategoryTheory.Limits in
/-- The projection `M ⟶ B` of the model of a toroidal chart. -/
private noncomputable abbrev chartPrV {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) : chartModel c ⟶ B :=
  (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst
    (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) ≫ c.V.ι

open CategoryTheory.Limits in
/-- The projection `M ⟶ 𝔸_Q` of the model of a toroidal chart. -/
private noncomputable abbrev chartPrQ {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) :
    chartModel c ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
  (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
    (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))

/-- The monomial `χ^q` on the model of a toroidal chart. -/
private noncomputable abbrev chartChi {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (q : c.Q) : Γ(chartModel c, ⊤) :=
  (chartPrQ c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
    (AddMonoidAlgebra.of' k c.Q q))

/-- The coordinate `z_j` on the model of a toroidal chart. -/
private noncomputable abbrev chartZ {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (j : Fin c.m) : Γ(chartModel c, ⊤) :=
  AffineSpace.coord _ ⟨j⟩

/-- Over an infinite field `k`, two non-zero vectors of a `k`-algebra field `K` pair non-trivially
with a common vector `c ∈ k^m` with `c_{j₀} = 1`. -/
private theorem exists_coeffs {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    {m : ℕ} (j₀ : Fin m) (v v' : Fin m → K) (hv : v ≠ 0) (hv' : v' ≠ 0) :
    ∃ c : Fin m → k, c j₀ = 1 ∧ ∑ i, algebraMap k K (c i) * v i ≠ 0 ∧
      ∑ i, algebraMap k K (c i) * v' i ≠ 0 := by
  classical
  let L : ∀ w : Fin m → K, (Fin m → k) →ₗ[k] K := fun w =>
    { toFun := fun c => ∑ i, algebraMap k K (c i) * w i
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.mul_sum, mul_assoc, Algebra.smul_def] }
  have hL : ∀ w : Fin m → K, w ≠ 0 → LinearMap.ker (L w) ≠ ⊤ := by
    intro w hw hker
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      exact hw (funext fun i => by simpa using fun h' => h ⟨i, h'⟩)
    have : (L w) (Pi.single i 1) = 0 := by
      have : Pi.single i (1 : k) ∈ LinearMap.ker (L w) := by rw [hker]; trivial
      exact this
    simp [L, Pi.single_apply, Finset.sum_ite_eq] at this
    exact hi this
  have h0 : LinearMap.ker (LinearMap.proj j₀ : (Fin m → k) →ₗ[k] k) ≠ ⊤ := by
    intro h
    have : (Pi.single j₀ (1 : k) : Fin m → k) ∈
        LinearMap.ker (LinearMap.proj j₀ : (Fin m → k) →ₗ[k] k) := by
      rw [h]; trivial
    simp at this
  let p : Fin 3 → Submodule k (Fin m → k) := ![LinearMap.ker (L v), LinearMap.ker (L v'),
    LinearMap.ker (LinearMap.proj j₀ : (Fin m → k) →ₗ[k] k)]
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i
    fin_cases i
    · exact hL v hv
    · exact hL v' hv'
    · exact h0
  have hcard : (Finset.univ : Finset (Fin 3)).card < ENat.card k := by
    have : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
    rw [ENat.card_eq_top_of_infinite]
    exact lt_top_iff_ne_top.2 (by simp)
  have := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p hp hcard
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Set.ssubset_univ_iff.1 this)
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_exists] at hc
  have h1 : c ∉ LinearMap.ker (L v) := hc 0
  have h2 : c ∉ LinearMap.ker (L v') := hc 1
  have h3 : c j₀ ≠ 0 := fun h => hc 2 (by
    show c ∈ LinearMap.ker (LinearMap.proj j₀ : (Fin m → k) →ₗ[k] k)
    exact LinearMap.mem_ker.2 h)
  refine ⟨(c j₀)⁻¹ • c, by simp [h3], ?_, ?_⟩
  · intro h
    apply h1
    have : (L v) ((c j₀)⁻¹ • c) = 0 := h
    rw [map_smul, smul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (inv_ne_zero h3)
    · exact h
  · intro h
    apply h2
    have : (L v') ((c j₀)⁻¹ • c) = 0 := h
    rw [map_smul, smul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (inv_ne_zero h3)
    · exact h

/-- The Jacobian matrix of the coordinate system `(x, z_i - c_i z_{j₀})` is invertible when
`v · c ≠ 0`, `v` being the derivatives of `x`. -/
private theorem det_ne_zero_of_coeffs {K : Type*} [Field K] {m : ℕ} (j₀ : Fin m) (v c : Fin m → K)
    (hc : c j₀ = 1) (hv : ∑ l, v l * c l ≠ 0) :
    (Matrix.of fun i l : Fin m =>
      if i = j₀ then v l else (if l = i then (1 : K) else 0) -
        (if l = j₀ then c i else 0)).det ≠ 0 := by
  classical
  set A : Matrix (Fin m) (Fin m) K := Matrix.of fun i l : Fin m =>
      if i = j₀ then v l else (if l = i then (1 : K) else 0) -
        (if l = j₀ then c i else 0) with hA
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have key : ∀ a : Fin m → K, A.mulVec a = 0 → a = 0 := by
    intro a ha
    have h1 : ∀ i, i ≠ j₀ → a i = c i * a j₀ := by
      intro i hi
      have := congrFun ha i
      simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply, if_neg hi, Pi.zero_apply] at this
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul] at this
      linear_combination this
    have h2 : ∀ l, a l = c l * a j₀ := by
      intro l
      by_cases hl : l = j₀
      · subst hl; simp [hc]
      · exact h1 l hl
    have h3 := congrFun ha j₀
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply, if_true, Pi.zero_apply] at h3
    have h4 : a j₀ * ∑ l, v l * c l = 0 := by
      rw [Finset.mul_sum]
      calc ∑ l, a j₀ * (v l * c l) = ∑ l, v l * a l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [h2 l]; ring
        _ = 0 := h3
    have h5 : a j₀ = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · exact absurd h hv
    funext l
    rw [h2 l, h5]; simp
  have := key (a - b) (by rw [Matrix.mulVec_sub, hab, sub_self])
  exact sub_eq_zero.1 this

private theorem jacobian_det_ne_zero {U S' : Scheme.{u}} {g : U ⟶ S'} {k : Type u} [Field k]
    {m : ℕ} (D : Fin m → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c)
    (zc : Fin m → Γ(U, ⊤))
    (hzc : ∀ l i, dd (D l) ⊤ (zc i) = if l = i then (1 : Γ(U, ⊤)) else 0)
    (κ : k →+* Γ(U, ⊤)) (hκ : ∀ l a, dd (D l) ⊤ (κ a) = 0)
    (x : U) (j₀ : Fin m) (c : Fin m → k) (hc : c j₀ = 1) (τ : Γ(U, ⊤))
    (hτ : ∑ l, U.evaluation ⊤ x trivial (dd (D l) ⊤ τ) * U.evaluation ⊤ x trivial (κ (c l)) ≠ 0) :
    (Matrix.of fun i l : Fin m => U.evaluation ⊤ x trivial
      (dd (D l) ⊤ (if i = j₀ then τ else zc i - κ (c i) * zc j₀))).det ≠ 0 := by
  classical
  let ev : Γ(U, ⊤) →+* U.residueField x := (U.evaluation ⊤ x trivial).hom
  have key := det_ne_zero_of_coeffs j₀ (fun l => ev (dd (D l) ⊤ τ)) (fun i => ev (κ (c i)))
    (by simp [hc]) hτ
  convert key using 2
  ext i l
  by_cases hi : i = j₀
  · simp only [Matrix.of_apply, if_pos hi]
    rfl
  · simp only [Matrix.of_apply, if_neg hi]
    have h1 : dd (D l) ⊤ (zc i - κ (c i) * zc j₀) =
        (if l = i then (1 : Γ(U, ⊤)) else 0) - κ (c i) * (if l = j₀ then 1 else 0) := by
      rw [map_sub, dd_mul, hκ, mul_zero, add_zero, hzc, hzc]
    show ev (dd (D l) ⊤ (zc i - κ (c i) * zc j₀)) = _
    rw [h1, map_sub, map_mul]
    by_cases hl : l = j₀ <;> by_cases hli : l = i <;> simp [hl, hli]

/-- A point of the support of `ofIdealTop (span {g})` is a zero of `g`. -/
private theorem evaluation_eq_zero_of_mem_support_ofIdealTop {X : Scheme.{u}} (g : Γ(X, ⊤))
    (x : X) (hx : x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).support) :
    X.evaluation ⊤ x trivial g = 0 := by
  have h : x ∈ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).support : Set X) := hx
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.mem_zeroLocus_iff] at h
  have := h g (Ideal.subset_span rfl)
  exact (Scheme.evaluation_eq_zero_iff_notMem_basicOpen X x (show x ∈ (⊤ : X.Opens) from trivial) g).2
    this

/-- If the pullback of an ideal sheaf along `φ` is generated by `g`, then `g` vanishes at the
points over the support. -/
private theorem evaluation_eq_zero_of_comap_eq {U' Y : Scheme.{u}} (H : Y.IdealSheafData)
    (φ : U' ⟶ Y) (g : Γ(U', ⊤))
    (hH : H.comap φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})) (z : U')
    (hz : φ.base z ∈ H.support) : U'.evaluation ⊤ z trivial g = 0 := by
  refine evaluation_eq_zero_of_mem_support_ofIdealTop g z ?_
  rw [← hH, Scheme.IdealSheafData.support_comap]
  exact hz

/-- Pulling back an `appLE`. -/
private theorem appTop_appLE_eq {X Y Z : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (h : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ U) (h' : (⊤ : X.Opens) ≤ (p ≫ g) ⁻¹ᵁ U) (a : Γ(Z, U)) :
    p.appTop (g.appLE U ⊤ h a) = (p ≫ g).appLE U ⊤ h' a := by
  have h5 := Scheme.Hom.appLE_comp_appLE p g U ⊤ ⊤ h le_top
  have e3 : Scheme.Hom.appLE p ⊤ ⊤ le_top = p.appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  rw [e3] at h5
  exact congrArg (fun F => F.hom a) h5

/-- Two maps with the same projection to `M₀` pull back every monomial `χ^q` to the same
section. -/
private theorem chartChi_eq_of_prM_eq {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) {T : Scheme.{u}} (a b : T ⟶ chartModel c)
    (h : a ≫ ParamCrit.prM c = b ≫ ParamCrit.prM c) (q : c.Q) :
    a.appTop (chartChi c q) = b.appTop (chartChi c q) := by
  have hQ : a ≫ chartPrQ c = b ≫ chartPrQ c := by
    show a ≫ (ParamCrit.prM c ≫ _) = b ≫ (ParamCrit.prM c ≫ _)
    rw [← Category.assoc, ← Category.assoc, h]
  exact congrArg (fun g : T ⟶ _ => g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
    (AddMonoidAlgebra.of' k c.Q q))) hQ

private theorem mem_of_mem_image_top {Y : Scheme.{u}} (W : Y.Opens) {z : Y} (h : z ∈ W.ι ''ᵁ ⊤) :
    z ∈ W := by
  obtain ⟨a, -, rfl⟩ := h
  exact a.2

private theorem comap_eq_ofIdealTop_span_of_ideal_eq {Y U' : Scheme.{u}} (H : Y.IdealSheafData)
    (U₁ : Y.affineOpens) (x : Γ(Y, U₁.1)) (hx : H.ideal U₁ = Ideal.span {x})
    (φ : U' ⟶ Y) (hφ : ∀ z, φ.base z ∈ U₁.1) :
    H.comap φ = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {φ.appLE U₁.1 ⊤ (fun z _ => hφ z) x}) := by
  haveI : IsAffine U₁.1.toScheme := U₁.2
  have hrange : Set.range φ.base ⊆ Set.range U₁.1.ι.base := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨φ.base z, hφ z⟩, rfl⟩
  let φ' : U' ⟶ U₁.1.toScheme := IsOpenImmersion.lift U₁.1.ι φ hrange
  have hφ' : φ' ≫ U₁.1.ι = φ := IsOpenImmersion.lift_fac U₁.1.ι φ hrange
  have h1 : H.comap U₁.1.ι = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {U₁.1.topIso.inv x}) := by
    apply Scheme.IdealSheafData.ext
    funext V
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ofIdealTop_ideal]
    have hle : U₁.1.ι ''ᵁ V.1 ≤ U₁.1 := U₁.1.ι_image_le V.1
    have := H.map_ideal (U := ⟨U₁.1.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion U₁.1.ι⟩) (V := U₁) hle
    rw [← this, hx, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    let e : Γ(Y, U₁.1.ι ''ᵁ V.1) ≃+* Γ(U₁.1.toScheme, V.1) :=
      (Scheme.Hom.appIso U₁.1.ι V.1).commRingCatIsoToRingEquiv
    have hsymm : (Scheme.Hom.appIso U₁.1.ι V.1).inv.hom = (e.symm : _ →+* _) := rfl
    rw [hsymm]
    show Ideal.comap e.symm _ = _
    rw [Ideal.comap_symm, Ideal.map_span, Set.image_singleton]
    congr 2
    show (Scheme.Hom.appIso U₁.1.ι V.1).hom _ = _
    rw [Scheme.Hom.appIso_hom']
    have h1 := Scheme.Hom.map_appLE U₁.1.ι (U := U₁.1.ι ''ᵁ V.1) (U' := U₁.1) (V := V.1)
      (by simp) (homOfLE hle).op
    have h2 := Scheme.Hom.appLE_map U₁.1.ι (U := U₁.1) (V := ⊤) (V' := V.1) (by simp)
      (homOfLE (le_top : V.1 ≤ ⊤)).op
    have h3 := congrArg (fun F => F.hom x) h1
    have h4 := congrArg (fun F => F.hom x) h2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3 h4
    refine h3.trans (h4.symm.trans ?_)
    have e0 : Scheme.Hom.appLE U₁.1.ι U₁.1 ⊤ (by simp) = U₁.1.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
    rw [e0]
  have h2 : H.comap φ = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {φ'.appTop (U₁.1.topIso.inv x)}) := by
    rw [← hφ', Scheme.IdealSheafData.comap_comp, h1,
      Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image', Set.image_singleton]
  rw [h2]
  have e1 : φ.appLE U₁.1 ⊤ (fun z _ => hφ z) x = φ'.appTop (U₁.1.topIso.inv x) := by
    have key : ∀ (g : U' ⟶ Y) (hg : φ' ≫ U₁.1.ι = g) (e : (⊤ : U'.Opens) ≤ g ⁻¹ᵁ U₁.1),
        g.appLE U₁.1 ⊤ e x = φ'.appTop (U₁.1.topIso.inv x) := by
      intro g hg e
      subst hg
      have h5 := Scheme.Hom.appLE_comp_appLE φ' U₁.1.ι U₁.1 ⊤ ⊤ (by simp) le_top
      have e0 : Scheme.Hom.appLE U₁.1.ι U₁.1 ⊤ (by simp) = U₁.1.topIso.inv := by
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
      have e3 : Scheme.Hom.appLE φ' ⊤ ⊤ le_top = φ'.appTop := by
        simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
        exact Category.comp_id _
      rw [e0, e3] at h5
      exact (congrArg (fun F => F.hom x) h5).symm
    exact key φ hφ' _
  rw [e1]

private theorem appLE_res_eq {X Y : Scheme.{u}} (φ : X ⟶ Y) {V₁ V₂ W : Y.Opens} (iU : W ⟶ V₁)
    (iV : W ⟶ V₂) (a : Γ(Y, V₁)) (b : Γ(Y, V₂))
    (hab : Y.presheaf.map iU.op a = Y.presheaf.map iV.op b)
    (hW : (⊤ : X.Opens) ≤ φ ⁻¹ᵁ W)
    (h₁ : (⊤ : X.Opens) ≤ φ ⁻¹ᵁ V₁) (h₂ : (⊤ : X.Opens) ≤ φ ⁻¹ᵁ V₂) :
    φ.appLE V₁ ⊤ h₁ a = φ.appLE V₂ ⊤ h₂ b := by
  have e1 := Scheme.Hom.map_appLE φ (U := W) (U' := V₁) (V := ⊤) hW iU.op
  have e2 := Scheme.Hom.map_appLE φ (U := W) (U' := V₂) (V := ⊤) hW iV.op
  have e3 := congrArg (fun F => F.hom a) e1
  have e4 := congrArg (fun F => F.hom b) e2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e3 e4
  rw [← e3, ← e4, hab]

set_option maxHeartbeats 1600000 in
/-- **A contact hypersurface near a point.** Let `H` be a `B`-submanifold of codimension one and
`y ∈ H`. There are a neighbourhood `W₀` of `y`, a logarithmic derivation `δ` of `𝒪_{W₀}` and a
section `s` of `𝒪_{W₀}` with `δ(s)` a unit at `y`, and a neighbourhood `W''` of `y` such that for
every morphism `φ` with image in `W''` the pullback of `H` is generated by the pullback of `s`. -/
private theorem exists_contact_nbhd {k : Type u} [Field k] [CharZero k] {B Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B} {DY : Y.IdealSheafData}
    {H : Y.IdealSheafData} (hsub : IsSubmanifoldOverBase sB DB f DY H 1) {y : Y}
    (hy : y ∈ H.support) :
    ∃ (W₀ : Y.Opens) (hw : y ∈ W₀)
      (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
      (_ : IsLogDerivation (DY.comap W₀.ι) δ) (s : Γ(W₀.toScheme, ⊤))
      (_ : IsUnit (W₀.toScheme.presheaf.germ ⊤ ⟨y, hw⟩ trivial (δ.d (X := op ⊤) s)))
      (W'' : Y.Opens) (_ : y ∈ W'') (hle : W'' ≤ W₀.ι ''ᵁ ⊤),
      ∀ {U' : Scheme.{u}} (φ : U' ⟶ Y) (hφ : ∀ z, φ.base z ∈ W''),
        H.comap φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span
          {φ.appLE (W₀.ι ''ᵁ ⊤) ⊤ (fun z _ => hle (hφ z)) ((W₀.ι.appIso ⊤).inv s)}) := by
  classical
  obtain ⟨U₁, hyU, s₁, hrel, hideal⟩ := hsub y hy
  have hrel' : IsRelativeParameters sB DB f DY ![Y.presheaf.germ U₁.1 y hyU (s₁ 0)] := by
    have : (fun i : Fin 1 => Y.presheaf.germ U₁.1 y hyU (s₁ i)) =
        ![Y.presheaf.germ U₁.1 y hyU (s₁ 0)] := funext fun i => by fin_cases i; rfl
    rw [← this]
    exact hrel
  obtain ⟨W₁, hw₁, δ, hδ, s, hs1, hs2⟩ := ParamCrit.exists_of_isRelativeParameters hrel'
  have hwO : y ∈ W₁.ι ''ᵁ ⊤ := ⟨⟨y, hw₁⟩, trivial, rfl⟩
  have h5 := ParamCrit.germ_unit_open_immersion W₁ hw₁ hwO s
  have hgerm : Y.presheaf.germ (W₁.ι ''ᵁ ⊤) y hwO ((W₁.ι.appIso ⊤).inv s) =
      Y.presheaf.germ U₁.1 y hyU (s₁ 0) :=
    ParamCrit.stalkMap_inj_of_isOpenImmersion W₁.ι ⟨y, hw₁⟩ (h5.trans hs1.symm)
  obtain ⟨W'', hyW, iU, iV, hres⟩ := TopCat.Presheaf.germ_eq Y.presheaf y hwO hyU _ _ hgerm
  refine ⟨W₁, hw₁, δ, hδ, s, hs2, W'', hyW, leOfHom iU, ?_⟩
  intro U' φ hφ
  have hφU : ∀ z, φ.base z ∈ U₁.1 := fun z => leOfHom iV (hφ z)
  have hrng : Set.range (s₁) = {s₁ 0} := Set.range_unique
  have hx : H.ideal U₁ = Ideal.span {s₁ 0} := by rw [hideal, hrng]
  rw [comap_eq_ofIdealTop_span_of_ideal_eq H U₁ (s₁ 0) hx φ hφU]
  exact (congrArg (fun t => Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}))
    (appLE_res_eq φ iV iU _ _ hres.symm (fun z _ => hφ z) _ _))

set_option maxHeartbeats 1600000 in
/-- **Replacing all coordinates of an étale chart.** Let `ψ : U ⟶ 𝔸^m_S` be étale, `∂_j`
derivations of `𝒪_U` over `S` dual to the coordinates, and `τ_1, …, τ_m` global sections such that
the matrix of the values `∂_j τ_i (x)` is invertible. Then on an open neighbourhood of `x` the map
with coordinates `τ` over `S` is étale. -/
private theorem exists_coord_change {U S : Scheme.{u}} {m : ℕ}
    (ψ : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ]
    (dz : Fin m → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation
      (ψ ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S)).c)
    (hdz : ∀ j l, dd (dz j) ⊤ (ψ.appTop (AffineSpace.coord S ⟨l⟩)) =
      if j = l then (1 : Γ(U, ⊤)) else 0)
    (x : U) (τ : Fin m → Γ(U, ⊤))
    (hdet : (Matrix.of fun i l : Fin m => U.evaluation ⊤ x trivial (dd (dz l) ⊤ (τ i))).det ≠ 0) :
    ∃ (X' : Scheme.{u}) (σ : X' ⟶ U) (_ : IsOpenImmersion σ)
      (ψ' : X' ⟶ 𝔸(ULift.{u} (Fin m); S)) (_ : Etale ψ') (x' : X'),
      σ.base x' = x ∧
      ψ' ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) = σ ≫ ψ ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ∧
      ∀ i : Fin m, ψ'.appTop (AffineSpace.coord S ⟨i⟩) = σ.appTop (τ i) := by
  classical
  obtain ⟨T, hT, fT, hfT, N0, hN0, hxN0, -, ψt, hψtet, hψt⟩ :=
    exists_affine_chart_data ψ x ⊤ trivial
  haveI := hT
  haveI := hfT
  haveI := hψtet
  haveI : IsAffine N0.toScheme := hN0
  let g : 𝔸(ULift.{u} (Fin m); T) ⟶ 𝔸(ULift.{u} (Fin m); S) := AffineSpace.map _ fT
  have hg : g ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) = (𝔸(ULift.{u} (Fin m); T) ↘ T) ≫ fT :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) fT).w
  have hcoord : ∀ k, ψt.appTop (AffineSpace.coord T k) =
      N0.ι.appTop (ψ.appTop (AffineSpace.coord S k)) := by
    intro k
    have h1 : ψt.appTop.hom (g.appTop.hom (AffineSpace.coord S k)) =
        N0.ι.appTop (ψ.appTop (AffineSpace.coord S k)) := by
      have h0 : (ψt ≫ g).appTop.hom (AffineSpace.coord S k) =
          (N0.ι ≫ ψ).appTop.hom (AffineSpace.coord S k) := by rw [hψt]
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h0
      exact h0
    rw [← h1, AffineSpace.map_appTop_coord]
  let π : 𝔸(ULift.{u} (Fin m); S) ⟶ S := 𝔸(ULift.{u} (Fin m); S) ↘ S
  let πT : 𝔸(ULift.{u} (Fin m); T) ⟶ T := 𝔸(ULift.{u} (Fin m); T) ↘ T
  have heq : (ψt ≫ πT) ≫ fT = N0.ι ≫ ψ ≫ π := by
    calc (ψt ≫ πT) ≫ fT = ψt ≫ g ≫ π := by rw [Category.assoc, ← hg]
      _ = N0.ι ≫ ψ ≫ π := by rw [← Category.assoc, hψt, Category.assoc]
  have hRex : ∀ j : Fin m, ∃ R : (PresheafOfModulesOfCommRing.unit N0.toScheme.presheaf).Derivation
      ((ψt ≫ πT) ≫ fT).c, ∀ (Y : U.Opens) (a : Γ(U, Y)),
        R.d (X := op (N0.ι ⁻¹ᵁ Y)) (N0.ι.app Y a) = N0.ι.app Y ((dz j).d (X := op Y) a) := by
    intro j
    obtain ⟨R0, hR0, -⟩ := Etale.existsUnique_derivation_extension N0.ι (ψ ≫ π) (dz j)
    obtain ⟨R, hR⟩ := exists_cast heq.symm R0
    refine ⟨R, fun Y a => ?_⟩
    rw [hR]
    exact hR0 Y a
  choose R hR using hRex
  let D : ULift.{u} (Fin m) → (PresheafOfModulesOfCommRing.unit N0.toScheme.presheaf).Derivation
      ((ψt ≫ πT) ≫ fT).c := fun l => R l.down
  have hkill : ∀ l (r : Γ(T, ⊤)), dd (D l) ⊤ ((ψt ≫ πT).appTop r) = 0 := by
    intro l r
    have := Helpers_lem_tzn1_log_derivations_chart_uniqueness.kill_pullback (𝟙 N0.toScheme)
      (ψt ≫ πT) fT ((ψt ≫ πT) ≫ fT) (by simp) (D l) ⊤ r
    exact this
  have hD : ∀ l k : ULift.{u} (Fin m), dd (D l) ⊤ (ψt.appTop (AffineSpace.coord T k)) =
      if l = k then (1 : Γ(N0.toScheme, ⊤)) else 0 := by
    intro l k
    rcases l with ⟨l⟩
    rcases k with ⟨k⟩
    rw [hcoord]
    refine (hR l ⊤ _).trans ?_
    show N0.ι.app ⊤ (dd (dz l) ⊤ _) = _
    rw [hdz l k]
    by_cases h : l = k
    · subst h
      rw [if_pos rfl, if_pos rfl, map_one]
      rfl
    · have h' : ¬ (ULift.up l = ULift.up k) := fun e => h (ULift.up.inj e)
      rw [if_neg h, if_neg h', map_zero]
      rfl
  -- the new coordinates
  let z'' : ULift.{u} (Fin m) → Γ(N0.toScheme, ⊤) := fun i => N0.ι.appTop (τ i.down)
  have hRtop : ∀ l (a : Γ(U, ⊤)), dd (R l) ⊤ (N0.ι.appTop a) = N0.ι.appTop (dd (dz l) ⊤ a) :=
    fun l a => hR l ⊤ a
  have hmat : (Matrix.of fun i l => dd (D l) ⊤ (z'' i)) =
      (N0.ι.appTop.hom.mapMatrix (Matrix.of fun i l : Fin m => dd (dz l) ⊤ (τ i))).submatrix
        Equiv.ulift Equiv.ulift := by
    ext i l
    exact hRtop l.down (τ i.down)
  let x0 : N0.toScheme := ⟨x, hxN0⟩
  have hx0 : x0 ∈ N0.toScheme.basicOpen (Matrix.of fun i l => dd (D l) ⊤ (z'' i)).det := by
    refine not_not.1 (fun hnot => ?_)
    have ht : x0 ∈ (⊤ : N0.toScheme.Opens) := trivial
    have hz : N0.toScheme.evaluation ⊤ x0 ht
        (Matrix.of fun i l => dd (D l) ⊤ (z'' i)).det = 0 :=
      (Scheme.evaluation_eq_zero_iff_notMem_basicOpen N0.toScheme x0 ht _).2 hnot
    rw [hmat, Matrix.det_submatrix_equiv_self, ← RingHom.map_det] at hz
    apply hdet
    have h3 := (evaluation_app_eq_zero_iff N0.ι (V := ⊤)
      (Matrix.of fun i l : Fin m => dd (dz l) ⊤ (τ i)).det x0 trivial).1 hz
    have h4 : (U.evaluation ⊤ x trivial).hom.mapMatrix
        (Matrix.of fun i l : Fin m => dd (dz l) ⊤ (τ i)) =
        Matrix.of fun i l : Fin m => U.evaluation ⊤ x trivial (dd (dz l) ⊤ (τ i)) := rfl
    rw [← h4, ← RingHom.map_det]
    exact h3
  obtain ⟨N, hxN, hNet⟩ :=
    exists_etale_of_derivation_matrix ψt ((ψt ≫ πT) ≫ fT) D hkill hD z'' x0 hx0
  let ψ'' : N0.toScheme ⟶ 𝔸(ULift.{u} (Fin m); T) := AffineSpace.homOfVector (ψt ≫ πT) z''
  have hψ''π : ψ'' ≫ πT = ψt ≫ πT := AffineSpace.homOfVector_over _ _
  have hψ''c : ∀ k, ψ''.appTop (AffineSpace.coord T k) = z'' k := fun k =>
    AffineSpace.homOfVector_appTop_coord _ _ _
  haveI : Etale (N.ι ≫ ψ'') := hNet
  let σ : N.toScheme ⟶ U := N.ι ≫ N0.ι
  let x' : N.toScheme := ⟨x0, hxN⟩
  refine ⟨N.toScheme, σ, inferInstance, (N.ι ≫ ψ'') ≫ g, inferInstance, x', rfl, ?_, ?_⟩
  · calc ((N.ι ≫ ψ'') ≫ g) ≫ π = N.ι ≫ ψ'' ≫ g ≫ π := by simp only [Category.assoc]
      _ = N.ι ≫ ψ'' ≫ πT ≫ fT := by rw [hg]
      _ = N.ι ≫ (ψ'' ≫ πT) ≫ fT := by simp only [Category.assoc]
      _ = N.ι ≫ (ψt ≫ πT) ≫ fT := by rw [hψ''π]
      _ = N.ι ≫ N0.ι ≫ ψ ≫ π := by rw [heq]
      _ = σ ≫ ψ ≫ π := (Category.assoc _ _ _).symm
  · intro i
    have e1 : ((N.ι ≫ ψ'') ≫ g).appTop.hom (AffineSpace.coord S ⟨i⟩) =
        N.ι.appTop.hom (ψ''.appTop.hom (g.appTop.hom (AffineSpace.coord S ⟨i⟩))) := by
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      rfl
    rw [e1, AffineSpace.map_appTop_coord, hψ''c]
    show N.ι.appTop.hom (N0.ι.appTop (τ i)) = _
    rw [Scheme.Hom.comp_appTop]
    rfl

set_option maxHeartbeats 1600000 in
/-- **Coordinate derivations with non-vanishing derivative.** Let `c` be a toroidal chart whose
source is mapped into `W₀` and `W₀'`, such that the derivations `δ_ℓ` take values in the maximal
ideal at `x`, and `δ, δ'` logarithmic derivations of `𝒪_{W₀}`, `𝒪_{W₀'}` with `δ(s)`, `δ'(s')`
units at `w`. Then, for the coordinate derivations `∂/∂z_j` of `c`, some `∂/∂z_j` does not vanish
at `x` on the pullback of `s`, and some `∂/∂z_j` does not vanish at `x` on the pullback of `s'`. -/
private theorem exists_dz_ne_zero {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (hx : c.φ.base x = w)
    (hcentred : ∀ (ℓ : (Algebra.GrothendieckAddGroup c.Q ⧸
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k)
      (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c),
      (∀ j : Fin c.m, D.d (X := op ⊤) (c.ψ.appTop.hom (AffineSpace.coord _ ⟨j⟩)) = 0) →
      (∀ q, D.d (X := op ⊤) (chiSec c q) =
        (c.φ ≫ f ≫ sB).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom
          (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)))) * chiSec c q) →
      ∀ (U₁ : c.U.Opens) (hx' : x ∈ U₁) (s : Γ(c.U, U₁)),
        c.U.evaluation U₁ x hx' (D.d (X := op U₁) s) = 0)
    (W₀ W₀' : W.Opens) (hW₀ : ∀ z : c.U, c.φ.base z ∈ W₀) (hW₀' : ∀ z : c.U, c.φ.base z ∈ W₀')
    (hw : w ∈ W₀) (hw' : w ∈ W₀')
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : IsLogDerivation (DW.comap W₀.ι) δ) (s : Γ(W₀.toScheme, ⊤))
    (hs : IsUnit (W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial (δ.d (X := op ⊤) s)))
    (δ' : (PresheafOfModulesOfCommRing.unit W₀'.toScheme.presheaf).Derivation (W₀'.ι ≫ f).c)
    (hδ' : IsLogDerivation (DW.comap W₀'.ι) δ') (s' : Γ(W₀'.toScheme, ⊤))
    (hs' : IsUnit (W₀'.toScheme.presheaf.germ ⊤ ⟨w, hw'⟩ trivial (δ'.d (X := op ⊤) s'))) :
    ∃ dz : Fin c.m → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c,
      (∀ j l, (dz j).d (X := op ⊤) (c.ψ.appTop.hom (AffineSpace.coord _ ⟨l⟩)) =
        if j = l then (1 : Γ(c.U, ⊤)) else 0) ∧
      (∀ j q, (dz j).d (X := op ⊤) (chiSec c q) = 0) ∧
      (∃ j, c.U.evaluation ⊤ x trivial ((dz j).d (X := op ⊤)
        (c.φ.appLE (W₀.ι ''ᵁ ⊤) ⊤ (fun z _ => ⟨⟨c.φ.base z, hW₀ z⟩, trivial, rfl⟩)
          ((W₀.ι.appIso ⊤).inv s))) ≠ 0) ∧
      (∃ j, c.U.evaluation ⊤ x trivial ((dz j).d (X := op ⊤)
        (c.φ.appLE (W₀'.ι ''ᵁ ⊤) ⊤ (fun z _ => ⟨⟨c.φ.base z, hW₀' z⟩, trivial, rfl⟩)
          ((W₀'.ι.appIso ⊤).inv s'))) ≠ 0) := by
  classical
  obtain ⟨_, _, dz, dℓ, h1, h2, h3, h4, hdz, hdℓ, hbasis⟩ :=
    ToroidalChartOverBase.exists_basis_pullback_logDerivations c
  haveI : Module.Finite k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k) :=
    JacobianAux.finite_dual_chart c
  let bas := Module.Free.chooseBasis k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k)
  have key : ∀ (W₀ : W.Opens) (hW₀ : ∀ z : c.U, c.φ.base z ∈ W₀) (hw : w ∈ W₀)
      (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
      (hδ : IsLogDerivation (DW.comap W₀.ι) δ) (s : Γ(W₀.toScheme, ⊤))
      (hs : IsUnit (W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial (δ.d (X := op ⊤) s))),
      ∃ j, c.U.evaluation ⊤ x trivial ((dz j).d (X := op ⊤)
        (c.φ.appLE (W₀.ι ''ᵁ ⊤) ⊤ (fun z _ => ⟨⟨c.φ.base z, hW₀ z⟩, trivial, rfl⟩)
          ((W₀.ι.appIso ⊤).inv s))) ≠ 0 := by
    intro W₀ hW₀ hw δ hδ s hs
    obtain ⟨a, e, hae⟩ := (hbasis bas).1 W₀ δ hδ
    let O : W.Opens := W₀.ι ''ᵁ ⊤
    have hO : ∀ y : c.U, c.φ.base y ∈ O := fun y => ⟨⟨c.φ.base y, hW₀ y⟩, trivial, rfl⟩
    have hwO : w ∈ O := ⟨⟨w, hw⟩, trivial, rfl⟩
    have hxO : x ∈ c.φ ⁻¹ᵁ O := hO x
    let s'' : Γ(W, O) := (W₀.ι.appIso ⊤).inv s
    have hae' := hae ⊤ s''
    have hs'inv : (W₀.ι.appIso ⊤).hom s'' = s := Iso.inv_hom_id_apply _ _
    rw [hs'inv] at hae'
    have hLne : c.U.evaluation (c.φ ⁻¹ᵁ O) x hxO
        (c.φ.app O ((W₀.ι.appIso ⊤).inv (δ.d (X := op ⊤) s))) ≠ 0 := by
      refine ParamCrit.eval_ne_zero_of_isUnit_germ c.φ x hx O hwO hxO _ ?_
      have h5 := ParamCrit.germ_unit_open_immersion W₀ hw hwO (δ.d (X := op ⊤) s)
      refine ParamCrit.isUnit_of_stalkMap W₀.ι ⟨w, hw⟩ _ ?_
      rw [h5]
      exact hs
    have hcent : ∀ i, c.U.evaluation (c.φ ⁻¹ᵁ O) x hxO
        ((dℓ (bas i)).d (X := op (c.φ ⁻¹ᵁ O)) (c.φ.app O s'')) = 0 := fun i =>
      hcentred (bas i) (dℓ (bas i)) (h4 (bas i)) (fun q => h3 (bas i) q) (c.φ ⁻¹ᵁ O) hxO _
    have key' : ∃ j : Fin c.m, c.U.evaluation (c.φ ⁻¹ᵁ O) x hxO
        ((dz j).d (X := op (c.φ ⁻¹ᵁ O)) (c.φ.app O s'')) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, ne_eq, not_not] at hcon
      apply hLne
      rw [hae']
      exact ParamCrit.eval_lincomb_zero (c.φ ⁻¹ᵁ O) x hxO _ _ _ _ hcon hcent
    obtain ⟨j, hj⟩ := key'
    have hle : (⊤ : c.U.Opens) ≤ c.φ ⁻¹ᵁ O := fun y _ => hO y
    refine ⟨j, ?_⟩
    have hτ_eq : c.φ.appLE O ⊤ hle s'' = c.U.presheaf.map (homOfLE hle).op (c.φ.app O s'') := rfl
    have h3' : (dz j).d (X := op ⊤) (c.U.presheaf.map (homOfLE hle).op (c.φ.app O s'')) =
        c.U.presheaf.map (homOfLE hle).op ((dz j).d (X := op (c.φ ⁻¹ᵁ O)) (c.φ.app O s'')) :=
      (dz j).d_map (homOfLE hle).op _
    have hx0 : x ∈ (⊤ : c.U.Opens) := trivial
    have h4' := CentredVanishing.eval_res x (c.φ ⁻¹ᵁ O) ⊤ hle hx0
      ((dz j).d (X := op (c.φ ⁻¹ᵁ O)) (c.φ.app O s''))
    show c.U.evaluation ⊤ x trivial ((dz j).d (X := op ⊤) (c.φ.appLE O ⊤ hle s'')) ≠ 0
    rw [hτ_eq, h3']
    exact fun h0 => hj (h4'.symm.trans h0)
  refine ⟨dz, fun j l => ?_, fun j q => h2 j q, key W₀ hW₀ hw δ hδ s hs,
    key W₀' hW₀' hw' δ' hδ' s' hs'⟩
  rw [h1 j l]

set_option maxHeartbeats 4000000 in
/-- **Two charts with a common set of coordinates.** Let `H₁, H₂` be maximal contacts of `𝔞`
through `y ∈ supp(ℐ, a)`. There are a toroidal chart `c` at `y`, a second étale map
`ψ₂ : c.U ⟶ M` to the model of `c`, with the same projection to `V`, the same monomials and the
same coordinates `z_j`, `j ≠ j₀`, as `c.ψ`, with the same boundary, such that `z_{j₀}` pulled
back along `c.ψ` (resp. `ψ₂`) generates the ideal of `H₁` (resp. `H₂`), and a point `u₀` of
`c.U` over `y` where the two pullbacks of `z_{j₀}` agree. -/
private theorem exists_chart_pair {k : Type u} [Field k] [CharZero k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} {𝔞 : MarkedIdeal Y}
    (hB : IsSNCBase sB DB) (hY : IsLogSmoothOver sB DB f DY) (ha : 1 ≤ 𝔞.m)
    {H₁ H₂ : Y.IdealSheafData} (hH₁ : 𝔞.IsMaximalContact sB DB f DY H₁)
    (hH₂ : 𝔞.IsMaximalContact sB DB f DY H₂) {y : Y} (hy : y ∈ 𝔞.logSupport f DY) :
    ∃ (c : ToroidalChartOverBase sB DB f DY y) (ψ₂ : c.U ⟶ chartModel c) (j₀ : Fin c.m)
      (u₀ : c.U), IsAffine c.U ∧ Etale ψ₂ ∧ c.φ.base u₀ = y ∧ ψ₂ ≫ chartPrV c = c.φ ≫ f ∧
      (∀ q, c.ψ.appTop (chartChi c q) = ψ₂.appTop (chartChi c q)) ∧
      (∀ j, j ≠ j₀ → c.ψ.appTop (chartZ c j) = ψ₂.appTop (chartZ c j)) ∧
      DY.comap c.φ = ((monoidToricBoundary k c.Q).comap (chartPrQ c)).comap ψ₂ ∧
      H₁.comap c.φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span {c.ψ.appTop (chartZ c j₀)}) ∧
      H₂.comap c.φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span {ψ₂.appTop (chartZ c j₀)}) ∧
      c.U.evaluation ⊤ u₀ trivial (c.ψ.appTop (chartZ c j₀) - ψ₂.appTop (chartZ c j₀)) = 0 := by
  classical
  have hy1 : y ∈ H₁.support := hH₁.logSupport_subset_support ha hy
  have hy2 : y ∈ H₂.support := hH₂.logSupport_subset_support ha hy
  obtain ⟨W₁, hw₁, δ₁, hδ₁, s₁, hs₁, V₁, hyV₁, hle₁, hgen₁⟩ := exists_contact_nbhd hH₁.1 hy1
  obtain ⟨W₂, hw₂, δ₂, hδ₂, s₂, hs₂, V₂, hyV₂, hle₂, hgen₂⟩ := exists_contact_nbhd hH₂.1 hy2
  -- a centred chart with image in the common neighbourhood
  obtain ⟨c₀⟩ := hY.nonempty_toroidalChartOverBase y
  obtain ⟨x₀, hx₀⟩ := c₀.mem_range
  haveI := c₀.etale_ψ
  haveI := c₀.etale_φ
  let V : Y.Opens := V₁ ⊓ V₂
  have hyV : y ∈ V := ⟨hyV₁, hyV₂⟩
  let U₁ : c₀.U.Opens := c₀.φ ⁻¹ᵁ V
  have hxU₁ : x₀ ∈ U₁ := by
    show c₀.φ.base x₀ ∈ V
    rw [hx₀]
    exact hyV
  have hψ₁ : (U₁.ι ≫ c₀.ψ) ≫ ParamCrit.prM c₀ = U₁.ι ≫ c₀.ψ ≫ ParamCrit.prM c₀ :=
    Category.assoc _ _ _
  have hx₁ : (U₁.ι ≫ c₀.φ).base ⟨x₀, hxU₁⟩ = y := hx₀
  let c₁ := ParamCrit.replaceChart c₀ U₁.ι (U₁.ι ≫ c₀.ψ) inferInstance hψ₁ ⟨x₀, hxU₁⟩ hx₁
  obtain ⟨c', x', γ, hγ, hm, hφ', hγx, hφ'x, hz, hq, hcentred⟩ :=
    ToroidalChartOverBase.exists_centred_chart c₁ ⟨x₀, hxU₁⟩ hx₁
  haveI := c'.etale_ψ
  haveI := c'.etale_φ
  have hVc' : ∀ z : c'.U, c'.φ.base z ∈ V := fun z => by
    rw [hφ']
    exact (γ.base z).2
  have hW₁ : ∀ z : c'.U, c'.φ.base z ∈ W₁ := fun z =>
    mem_of_mem_image_top W₁ (hle₁ (hVc' z).1)
  have hW₂ : ∀ z : c'.U, c'.φ.base z ∈ W₂ := fun z =>
    mem_of_mem_image_top W₂ (hle₂ (hVc' z).2)
  obtain ⟨dz, hdz1, hdz2, ⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := exists_dz_ne_zero c' x' hφ'x
    (fun ℓ D h1 h2 => hcentred ℓ D h1 h2) W₁ W₂ hW₁ hW₂ hw₁ hw₂ δ₁ hδ₁ s₁ hs₁ δ₂ hδ₂ s₂ hs₂
  -- the two generators, pulled back to the chart
  let τ₁ : Γ(c'.U, ⊤) := c'.φ.appLE (W₁.ι ''ᵁ ⊤) ⊤
    (fun z _ => ⟨⟨c'.φ.base z, hW₁ z⟩, trivial, rfl⟩) ((W₁.ι.appIso ⊤).inv s₁)
  let τ₂ : Γ(c'.U, ⊤) := c'.φ.appLE (W₂.ι ''ᵁ ⊤) ⊤
    (fun z _ => ⟨⟨c'.φ.base z, hW₂ z⟩, trivial, rfl⟩) ((W₂.ι.appIso ⊤).inv s₂)
  -- the derivations over the model
  choose dz' hdz' using fun l : Fin c'.m => exists_rebase c' (dz l) (fun q => hdz2 l q)
  have hdz'1 : ∀ j l : Fin c'.m,
      dd (dz' j) ⊤ (c'.ψ.appTop (AffineSpace.coord (chartBase c') ⟨l⟩)) =
        if j = l then (1 : Γ(c'.U, ⊤)) else 0 := fun j l =>
    (hdz' j ⊤ (c'.ψ.appTop (AffineSpace.coord (chartBase c') ⟨l⟩))).trans (hdz1 j l)
  -- the constants
  let κ : k →+* Γ(c'.U, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (c'.φ ≫ f ≫ sB).appTop).hom
  have hκ : ∀ l a, dd (dz' l) ⊤ (κ a) = 0 := fun l a =>
    (hdz' l ⊤ (κ a)).trans ((dz l).d_app (X := op ⊤) (sB.appTop ((Scheme.ΓSpecIso (.of k)).inv a)))
  letI : Algebra k (c'.U.residueField x') := ((c'.U.evaluation ⊤ x' trivial).hom.comp κ).toAlgebra
  let v₁ : Fin c'.m → c'.U.residueField x' := fun l =>
    c'.U.evaluation ⊤ x' trivial (dd (dz' l) ⊤ τ₁)
  let v₂ : Fin c'.m → c'.U.residueField x' := fun l =>
    c'.U.evaluation ⊤ x' trivial (dd (dz' l) ⊤ τ₂)
  have hv₁ : v₁ ≠ 0 := fun h => hj₁
    ((congrArg (fun a => c'.U.evaluation ⊤ x' trivial a) (hdz' j₁ ⊤ τ₁).symm).trans
      (congrFun h j₁))
  have hv₂ : v₂ ≠ 0 := fun h => hj₂
    ((congrArg (fun a => c'.U.evaluation ⊤ x' trivial a) (hdz' j₂ ⊤ τ₂).symm).trans
      (congrFun h j₂))
  obtain ⟨c, hcj, hs1, hs2⟩ := exists_coeffs (k := k) j₁ v₁ v₂ hv₁ hv₂
  have hτ₁ : ∑ l, c'.U.evaluation ⊤ x' trivial (dd (dz' l) ⊤ τ₁) *
      c'.U.evaluation ⊤ x' trivial (κ (c l)) ≠ 0 := by
    have : ∑ l, c'.U.evaluation ⊤ x' trivial (dd (dz' l) ⊤ τ₁) *
        c'.U.evaluation ⊤ x' trivial (κ (c l)) =
        ∑ i, algebraMap k (c'.U.residueField x') (c i) * v₁ i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]
    exact hs1
  have hτ₂ : ∑ l, c'.U.evaluation ⊤ x' trivial (dd (dz' l) ⊤ τ₂) *
      c'.U.evaluation ⊤ x' trivial (κ (c l)) ≠ 0 := by
    have : ∑ l, c'.U.evaluation ⊤ x' trivial (dd (dz' l) ⊤ τ₂) *
        c'.U.evaluation ⊤ x' trivial (κ (c l)) =
        ∑ i, algebraMap k (c'.U.residueField x') (c i) * v₂ i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]
    exact hs2
  let zc : Fin c'.m → Γ(c'.U, ⊤) := fun i => c'.ψ.appTop (AffineSpace.coord (chartBase c') ⟨i⟩)
  have hdet₁ := jacobian_det_ne_zero dz' zc (fun l i => hdz'1 l i) κ hκ x' j₁ c hcj τ₁ hτ₁
  have hdet₂ := jacobian_det_ne_zero dz' zc (fun l i => hdz'1 l i) κ hκ x' j₁ c hcj τ₂ hτ₂
  let t₁ : Fin c'.m → Γ(c'.U, ⊤) := fun i => if i = j₁ then τ₁ else zc i - κ (c i) * zc j₁
  let t₂ : Fin c'.m → Γ(c'.U, ⊤) := fun i => if i = j₁ then τ₂ else zc i - κ (c i) * zc j₁
  obtain ⟨X₁, σ₁, hσ₁, ψ₁', het₁, x₁', hσx₁, hπ₁, hc₁⟩ :=
    exists_coord_change c'.ψ dz' (fun j l => hdz'1 j l) x' t₁ hdet₁
  obtain ⟨X₂, σ₂, hσ₂, ψ₂', het₂, x₂', hσx₂, hπ₂, hc₂⟩ :=
    exists_coord_change c'.ψ dz' (fun j l => hdz'1 j l) x' t₂ hdet₂
  -- the common refinement
  have hpt : σ₁.base x₁' = σ₂.base x₂' := hσx₁.trans hσx₂.symm
  obtain ⟨z, hz1, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := σ₁) (g := σ₂) x₁' x₂' hpt
  obtain ⟨V', hV'aff, hzV', -⟩ := exists_isAffineOpen_mem_and_subset
    (X := CategoryTheory.Limits.pullback σ₁ σ₂) (x := z) (U := ⊤) (by simp)
  haveI : IsAffine V'.toScheme := hV'aff
  let p₁ : V'.toScheme ⟶ X₁ := V'.ι ≫ CategoryTheory.Limits.pullback.fst σ₁ σ₂
  let p₂ : V'.toScheme ⟶ X₂ := V'.ι ≫ CategoryTheory.Limits.pullback.snd σ₁ σ₂
  have hw : p₁ ≫ σ₁ = p₂ ≫ σ₂ := by
    simp only [p₁, p₂, Category.assoc, CategoryTheory.Limits.pullback.condition]
  let σ : V'.toScheme ⟶ c'.U := p₁ ≫ σ₁
  let q : V'.toScheme := ⟨z, hzV'⟩
  have hq1 : p₁.base q = x₁' := hz1
  have hqφ : (σ ≫ c'.φ).base q = y := by
    show c'.φ.base (σ₁.base (p₁.base q)) = y
    rw [hq1, hσx₁]
    exact hφ'x
  have hπ₁' : ψ₁' ≫ ParamCrit.prM c' = σ₁ ≫ c'.ψ ≫ ParamCrit.prM c' := hπ₁
  have hπ₂' : ψ₂' ≫ ParamCrit.prM c' = σ₂ ≫ c'.ψ ≫ ParamCrit.prM c' := hπ₂
  let ψA : V'.toScheme ⟶ chartModel c' := p₁ ≫ ψ₁'
  let ψB : V'.toScheme ⟶ chartModel c' := p₂ ≫ ψ₂'
  have hψA : ψA ≫ ParamCrit.prM c' = σ ≫ c'.ψ ≫ ParamCrit.prM c' := by
    simp only [ψA, σ, Category.assoc]
    rw [hπ₁']
  have hψB : ψB ≫ ParamCrit.prM c' = σ ≫ c'.ψ ≫ ParamCrit.prM c' := by
    simp only [ψB, σ, Category.assoc]
    rw [hπ₂']
    exact ((reassoc_of% hw) (c'.ψ ≫ ParamCrit.prM c')).symm
  haveI : Etale ψA := inferInstance
  haveI : Etale ψB := inferInstance
  haveI : IsOpenImmersion σ := inferInstance
  let cA := ParamCrit.replaceChart c' σ ψA inferInstance hψA q hqφ
  let cB := ParamCrit.replaceChart c' σ ψB inferInstance hψB q hqφ
  have hgenA := hgen₁ (σ ≫ c'.φ) (fun z => (hVc' (σ.base z)).1)
  have hgenB := hgen₂ (σ ≫ c'.φ) (fun z => (hVc' (σ.base z)).2)
  have eA : cA.ψ.appTop (chartZ cA j₁) = (σ ≫ c'.φ).appLE (W₁.ι ''ᵁ ⊤) ⊤
      (fun z _ => hle₁ (hVc' (σ.base z)).1) ((W₁.ι.appIso ⊤).inv s₁) := by
    have h1 : ψA.appTop (AffineSpace.coord (chartBase c') ⟨j₁⟩) = σ.appTop (t₁ j₁) :=
      congrArg p₁.appTop (hc₁ j₁)
    have h2 : t₁ j₁ = τ₁ := if_pos rfl
    exact h1.trans ((congrArg σ.appTop h2).trans (appTop_appLE_eq σ c'.φ _ _ _ _))
  have eB : cB.ψ.appTop (chartZ cA j₁) = (σ ≫ c'.φ).appLE (W₂.ι ''ᵁ ⊤) ⊤
      (fun z _ => hle₂ (hVc' (σ.base z)).2) ((W₂.ι.appIso ⊤).inv s₂) := by
    have h1 : ψB.appTop (AffineSpace.coord (chartBase c') ⟨j₁⟩) = (p₂ ≫ σ₂).appTop (t₂ j₁) :=
      congrArg p₂.appTop (hc₂ j₁)
    have h2 : t₂ j₁ = τ₂ := if_pos rfl
    have h3 : (p₂ ≫ σ₂).appTop τ₂ = σ.appTop τ₂ :=
      congrArg (fun g => g.appTop τ₂) hw.symm
    exact h1.trans ((congrArg (p₂ ≫ σ₂).appTop h2).trans
      (h3.trans (appTop_appLE_eq σ c'.φ _ _ _ _)))
  have hH₁c : H₁.comap cA.φ = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {cA.ψ.appTop (chartZ cA j₁)}) := by
    rw [eA]
    exact hgenA
  have hH₂c : H₂.comap cA.φ = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {cB.ψ.appTop (chartZ cA j₁)}) := by
    rw [eB]
    exact hgenB
  have hqy : cA.φ.base q = y := hqφ
  have e1 := evaluation_eq_zero_of_comap_eq H₁ cA.φ _ hH₁c q (by rw [hqy]; exact hy1)
  have e2 := evaluation_eq_zero_of_comap_eq H₂ cA.φ _ hH₂c q (by rw [hqy]; exact hy2)
  refine ⟨cA, cB.ψ, j₁, q, hV'aff, cB.etale_ψ, hqy, cB.pr_comp_ψ,
    fun q' => chartChi_eq_of_prM_eq c' ψA ψB (hψA.trans hψB.symm) q', ?_, cB.comap_eq,
    hH₁c, hH₂c, ?_⟩
  · intro j hj
    have eA' : ψA.appTop (AffineSpace.coord (chartBase c') ⟨j⟩) = σ.appTop (t₁ j) :=
      congrArg p₁.appTop (hc₁ j)
    have eB' : ψB.appTop (AffineSpace.coord (chartBase c') ⟨j⟩) = (p₂ ≫ σ₂).appTop (t₂ j) :=
      congrArg p₂.appTop (hc₂ j)
    have e12 : t₁ j = t₂ j := by
      have hj' : (j : Fin c'.m) ≠ j₁ := hj
      have h1 : t₁ j = zc j - κ (c j) * zc j₁ := if_neg hj'
      have h2 : t₂ j = zc j - κ (c j) * zc j₁ := if_neg hj'
      rw [h1, h2]
    exact eA'.trans ((congrArg (fun g => g.appTop (t₁ j)) hw).trans (by rw [e12]; exact eB'.symm))
  · exact (map_sub (cA.U.evaluation ⊤ q trivial).hom _ _).trans
      ((congrArg₂ (· - ·) e1 e2).trans (sub_self 0))

/-- A point where `g` vanishes lies on the zero locus of `g`. -/
private theorem mem_support_ofIdealTop_of_evaluation_eq_zero {X : Scheme.{u}} (g : Γ(X, ⊤))
    (x : X) (hx : X.evaluation ⊤ x trivial g = 0) :
    x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).support := by
  have h : x ∈ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).support : Set X) := by
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.mem_zeroLocus_iff]
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have := (Scheme.evaluation_eq_zero_iff_notMem_basicOpen X x
      (show x ∈ (⊤ : X.Opens) from trivial) g).1 hx
    simpa using fun _ => this
  exact h

/-- A function `g` on an affine scheme vanishes on the closed subscheme cut out by `g`. -/
private theorem subschemeι_appTop_eq_zero {X : Scheme.{u}} [IsAffine X] (g : Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).subschemeι.appTop g = 0 := by
  have h := Scheme.IdealSheafData.ker_subschemeι_app
    (I := Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})) ⟨⊤, isAffineOpen_top X⟩
  have h2 : g ∈ RingHom.ker
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).subschemeι.app ⊤).hom := by
    rw [h]
    simp [Scheme.IdealSheafData.ofIdealTop_ideal]
  exact h2

/-- If the pullback of `H ≤ J` along `φ` is generated by `x`, then `x` lies in the pullback
of `J`. -/
private theorem mem_ideal_of_comap_eq {U Y : Scheme.{u}} (φ : U ⟶ Y) {J H : Y.IdealSheafData}
    (hHJ : H ≤ J) {x : Γ(U, ⊤)}
    (hH : H.comap φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span {x})) (J' : U.IdealSheafData)
    (hJ' : J' = J.comap φ) :
    ∀ W₀ : U.affineOpens, U.presheaf.map (homOfLE (le_top : (W₀ : U.Opens) ≤ ⊤)).op x ∈
      J'.ideal W₀ := by
  have h1 : H.comap φ ≤ J.comap φ := Scheme.IdealSheafData.comap_mono φ hHJ
  rw [hH] at h1
  subst hJ'
  intro W₀
  refine Scheme.IdealSheafData.le_def.1 h1 W₀ ?_
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self x)

private theorem comp_appTop_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Γ(Z, ⊤)) :
    (f ≫ g).appTop a = f.appTop (g.appTop a) := rfl

private theorem appTop_eq_of_sub_eq_zero {X Z : Scheme.{u}} (ι : Z ⟶ X) (x y : Γ(X, ⊤))
    (h : ι.appTop (x - y) = 0) : ι.appTop x = ι.appTop y :=
  sub_eq_zero.1 ((map_sub ι.appTop.hom x y).symm.trans h)

/-- The two étale maps of a pair of charts agree on the closed subscheme `V(x - y)`. -/
private theorem chart_pair_agree {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) [IsAffine c.U] (ψ₂ : c.U ⟶ chartModel c)
    (j₀ : Fin c.m) (hpr₂ : ψ₂ ≫ chartPrV c = c.φ ≫ f)
    (hχ : ∀ q, c.ψ.appTop (chartChi c q) = ψ₂.appTop (chartChi c q))
    (hz : ∀ j, j ≠ j₀ → c.ψ.appTop (chartZ c j) = ψ₂.appTop (chartZ c j)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span
        {c.ψ.appTop (chartZ c j₀) - ψ₂.appTop (chartZ c j₀)})).subschemeι ≫ c.ψ =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span
        {c.ψ.appTop (chartZ c j₀) - ψ₂.appTop (chartZ c j₀)})).subschemeι ≫ ψ₂ := by
  have hpr₁ : c.ψ ≫ chartPrV c = c.φ ≫ f := c.pr_comp_ψ
  have hM : ∀ (T : Scheme.{u}) (s t : T ⟶ chartModel c), s ≫ chartPrV c = t ≫ chartPrV c →
      (∀ j, s.appTop (chartZ c j) = t.appTop (chartZ c j)) →
      (∀ q, s.appTop (chartChi c q) = t.appTop (chartChi c q)) → s = t :=
    GluingPairAux.model_hom_ext (m := c.m) sB c.u c.θ
  generalize hι : (Scheme.IdealSheafData.ofIdealTop (Ideal.span
    {c.ψ.appTop (chartZ c j₀) - ψ₂.appTop (chartZ c j₀)})).subschemeι = ι
  have hι0 : ι.appTop (c.ψ.appTop (chartZ c j₀) - ψ₂.appTop (chartZ c j₀)) = 0 := by
    rw [← hι]
    exact subschemeι_appTop_eq_zero _
  refine hM _ _ _ ?_ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (fun g => ι ≫ g) (hpr₁.trans hpr₂.symm)).trans
      (Category.assoc _ _ _).symm)
  · intro j
    by_cases hj : j = j₀
    · subst hj
      exact appTop_eq_of_sub_eq_zero ι _ _ hι0
    · exact congrArg ι.appTop (hz j hj)
  · intro q
    exact congrArg ι.appTop (hχ q)

end GluingNbhdAux

namespace MarkedIdeal

set_option maxHeartbeats 4000000 in
/-- **Gluing neighbourhoods of two maximal contacts.** Let `(Y, D_Y, f)` be a log smooth
`B`-scheme over an SNC base and a field of characteristic zero, `𝔞 = (ℐ, a)` a marked ideal with
`a ≥ 1`, `H₁, H₂` maximal contacts for `𝔞` and `y ∈ supp(ℐ, a)`. There are a log smooth
`B`-scheme `W̄` and étale `ψ, χ : W̄ ⟶ Y` with `f ψ = f χ`, `ψ⁻¹(D_Y) = χ⁻¹(D_Y)` and a point over
`y` for both, such that `ψ^*𝒳 = χ^*𝒳` for the ideal `𝒳` of `ℋ(ℐ, a)`, `ψ⁻¹(H₁) = χ⁻¹(H₂)`, and
every `𝔞`-admissible cobordant sequence on `Y` has a tower of cobordant blow-ups `W̄_k` of `W̄`
along the pulled-back centres, identified `T_k`-equivariantly with `W̄ ×_{ψ, Y} Y_k` and with
`W̄ ×_{χ, Y} Y_k`, compatibly with the blow-down maps and the exceptional coordinates. -/
@[mmp "lem_tzn1_al_gluing_neighbourhood"]
public theorem exists_etale_comap_eq_of_isMaximalContact {k : Type u} [Field k] [CharZero k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} {𝔞 : MarkedIdeal Y}
    (hB : IsSNCBase sB DB) (hY : IsLogSmoothOver sB DB f DY) (ha : 1 ≤ 𝔞.m)
    {H₁ H₂ : Y.IdealSheafData} (hH₁ : 𝔞.IsMaximalContact sB DB f DY H₁)
    (hH₂ : 𝔞.IsMaximalContact sB DB f DY H₂) {y : Y} (hy : y ∈ 𝔞.logSupport f DY) :
    ∃ (W : Scheme.{u}) (ψ χ : W ⟶ Y), Etale ψ ∧ Etale χ ∧ ψ ≫ f = χ ≫ f ∧
      DY.comap ψ = DY.comap χ ∧ IsLogSmoothOver sB DB (ψ ≫ f) (DY.comap ψ).radical ∧
      (∃ w : W, ψ.base w = y ∧ χ.base w = y) ∧
      (homogenization f DY 𝔞).I.comap ψ = (homogenization f DY 𝔞).I.comap χ ∧
      H₁.comap ψ = H₂.comap χ ∧
      ∀ {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
          (Over.mk (fX ≫ sB))}
        {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DY n X fX DX act s),
        𝔞.IsAdmissible S →
        ∃ (Z : Scheme.{u}) (ψZ χZ : Z ⟶ X) (πZ : Z ⟶ W)
          (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
            (Over.mk ((ψZ ≫ fX) ≫ sB))),
          CobordantSequence.rec
            (motive := fun n X fX _ _ _ _ ↦ (Z : Scheme.{u}) → (ψZ χZ : Z ⟶ X) → (Z ⟶ W) →
              ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
                (Over.mk ((ψZ ≫ fX) ≫ sB)) → Prop)
            (fun _ _ ψ₀ χ₀ π₀ _ ↦ IsIso π₀ ∧ ψ₀ = π₀ ≫ ψ ∧ χ₀ = π₀ ≫ χ)
            (fun {n₀ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ act₁ _ _ _ _ _ ih Z₁ ψ₁ χ₁ π₁ a₁ ↦
              ∃ (Z₀ : Scheme.{u}) (ψ₀ χ₀ : Z₀ ⟶ X₀) (π₀ : Z₀ ⟶ W)
                (a₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₀).X
                  (Over.mk ((ψ₀ ≫ fX₀) ≫ sB)))
                (σ' : Z₁ ⟶ Z₀) (s' : Γ(Z₁, ⊤))
                (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
                  (Over.mk (σ' ≫ (ψ₀ ≫ fX₀) ≫ sB))),
                ih Z₀ ψ₀ χ₀ π₀ a₀ ∧
                (∀ e : ℤ, weightedSectionIdeal (K₀.comap χ₀) d₀ e =
                  weightedSectionIdeal (K₀.comap ψ₀) d₀ e) ∧
                IsCobordantBlowup ((ψ₀ ≫ fX₀) ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
                π₁ = σ' ≫ π₀ ∧ IsPullback ψ₁ σ' σ ψ₀ ∧ IsPullback χ₁ σ' σ χ₀ ∧
                ψ₁.appTop s₁ = s' ∧ χ₁.appTop s₁ = s' ∧
                a₁.smul.left ≫ ψ₁ = (_ ◁ Over.homMk ψ₁ ≫ act₁.smul).left ∧
                (∃ h : χ₁ ≫ σ ≫ fX₀ = ψ₁ ≫ σ ≫ fX₀,
                  a₁.smul.left ≫ χ₁ = (_ ◁ Over.homMk (V := Over.mk ((σ ≫ fX₀) ≫ sB)) χ₁
                    (by simp [reassoc_of% h]) ≫ act₁.smul).left) ∧
                a₁.smul.left ≫ π₁ = (snd _ (Over.mk ((ψ₁ ≫ σ ≫ fX₀) ≫ sB))).left ≫ π₁)
            S Z ψZ χZ πZ actZ := by
  classical
  obtain ⟨c, ψ₂, j₀, u₀, hUaff, hψ₂, hφu₀, hpr₂, hχ, hz, hDc, hH₁c, hH₂c, hev⟩ :=
    GluingNbhdAux.exists_chart_pair hB hY ha hH₁ hH₂ hy
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := hψ₂
  haveI := hUaff
  haveI : IsReduced DY.subscheme := hY.isReduced
  have hrad : (DY.comap c.φ).radical = DY.comap c.φ := radical_comap_eq_comap_of_smooth' DY c.φ
  have hUls : IsLogSmoothOver sB DB (c.φ ≫ f) (DY.comap c.φ).radical := hY.comp_of_smooth c.φ
  let c₂ : ToroidalChartOverBase sB DB f DY y :=
    { c with ψ := ψ₂, etale_ψ := hψ₂, pr_comp_ψ := hpr₂, comap_eq := hDc }
  obtain ⟨dz₁, -, hlog₁, -, hv₁, hq₁, -, -⟩ := c.exists_coordDerivation_weightDerivation
  obtain ⟨dz₂, -, hlog₂, -, hv₂, hq₂, -, -⟩ := c₂.exists_coordDerivation_weightDerivation
  -- the two generators lie in the derivative ideal
  have hx₁ := GluingNbhdAux.mem_ideal_of_comap_eq c.φ hH₁.2 hH₁c
    (logDerivativeIdeal (c.φ ≫ f) (DY.comap c.φ).radical (𝔞.m - 1) (𝔞.I.comap c.φ))
    (hY.logDerivativeIdeal_comap_of_smooth c.φ 𝔞.I (𝔞.m - 1))
  have hx₂ := GluingNbhdAux.mem_ideal_of_comap_eq c.φ hH₂.2 hH₂c
    (logDerivativeIdeal (c.φ ≫ f) (DY.comap c.φ).radical (𝔞.m - 1) (𝔞.I.comap c.φ))
    (hY.logDerivativeIdeal_comap_of_smooth c.φ 𝔞.I (𝔞.m - 1))
  -- the two charts agree on the closed subscheme `V(x - y)`
  have hZ := GluingNbhdAux.chart_pair_agree c ψ₂ j₀ hpr₂ hχ hz
  have hTP := isTaylorPair_gluingScheme sB (f := c.φ ≫ f) (DW := (DY.comap c.φ).radical)
    (𝔞 := ⟨𝔞.I.comap c.φ, 𝔞.m⟩) ha c.u c.θ j₀ c.ψ ψ₂ c.pr_comp_ψ hpr₂ hχ hz
    (hrad.trans c.comap_eq) (hrad.trans hDc) hx₁ hx₂ (dz₁ j₀) (dz₂ j₀)
    (by rw [hrad]; exact hlog₁ j₀) (by rw [hrad]; exact hlog₂ j₀)
    (fun j => by rw [hv₁ j₀ j]; exact if_congr eq_comm rfl rfl)
    (fun j => by rw [hv₂ j₀ j]; exact if_congr eq_comm rfl rfl)
    (hq₁ j₀) (hq₂ j₀) hZ
  have hTP' := hTP
  rw [hrad] at hTP'
  haveI := hTP.etale_left
  haveI := hTP.etale_right
  have hhom := HomogPullbackAux.homogenization_comap_of_logDerivativeIdeal_comap
    (g := c.φ) (f := f) (DW := DY) (f' := c.φ ≫ f) (DW' := (DY.comap c.φ).radical)
    (fun a I => hY.logDerivativeIdeal_comap_of_smooth c.φ I a) 𝔞
  have hhom1 := congrArg (fun 𝔟 : MarkedIdeal c.U => 𝔟.I) hhom
  have hH := IsTaylorPair.comap_homogenization_eq hUls hTP
  rw [hhom1] at hH
  let ψ' := (gluingScheme c.ψ ψ₂ _ hZ).ι ≫ CategoryTheory.Limits.pullback.fst c.ψ ψ₂
  let χ' := (gluingScheme c.ψ ψ₂ _ hZ).ι ≫ CategoryTheory.Limits.pullback.snd c.ψ ψ₂
  haveI : Etale ψ' := hTP.etale_left
  haveI : Etale χ' := hTP.etale_right
  haveI : Smooth ((ψ' ≫ c.φ)) := inferInstance
  haveI : Smooth ((χ' ≫ c.φ)) := inferInstance
  refine ⟨(gluingScheme c.ψ ψ₂ _ hZ).toScheme, ψ' ≫ c.φ, χ' ≫ c.φ, inferInstance, inferInstance,
    ?_, ?_, hY.comp_of_smooth _, ?_, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans (hTP.comp_left.trans
      (hTP.comp_right.symm.trans (Category.assoc _ _ _).symm))
  · have e1 := radical_comap_eq_comap_of_smooth' DY (ψ' ≫ c.φ)
    have e2 := radical_comap_eq_comap_of_smooth' DY (χ' ≫ c.φ)
    rw [← e1, ← e2, Scheme.IdealSheafData.comap_comp DY ψ' c.φ,
      Scheme.IdealSheafData.comap_comp DY χ' c.φ]
    exact hTP'.radical_comap_left.trans hTP'.radical_comap_right.symm
  · obtain ⟨w, hw1, hw2⟩ := GluingNbhdAux.exists_point_gluingScheme c.ψ ψ₂ _ hZ (u₀ := u₀)
      (GluingNbhdAux.mem_support_ofIdealTop_of_evaluation_eq_zero _ _ hev)
    refine ⟨w, ?_, ?_⟩
    · show c.φ.base ((CategoryTheory.Limits.pullback.fst c.ψ ψ₂).base w.1) = y
      rw [hw1, hφu₀]
    · show c.φ.base ((CategoryTheory.Limits.pullback.snd c.ψ ψ₂).base w.1) = y
      rw [hw2, hφu₀]
  · rw [Scheme.IdealSheafData.comap_comp _ ψ' c.φ, Scheme.IdealSheafData.comap_comp _ χ' c.φ]
    exact hH
  · rw [Scheme.IdealSheafData.comap_comp H₁ ψ' c.φ, Scheme.IdealSheafData.comap_comp H₂ χ' c.φ,
      hH₁c, hH₂c]
    have e1 := comap_ofIdealTop_span_pow ψ' (c.ψ.appTop (GluingNbhdAux.chartZ c j₀)) 1
    have e2 := comap_ofIdealTop_span_pow χ' (ψ₂.appTop (GluingNbhdAux.chartZ c j₀)) 1
    simp only [pow_one] at e1 e2
    exact e1.trans ((congrArg (fun t => Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}))
      (gluingScheme_appTop_fst_eq_appTop_snd c.ψ ψ₂ _ hZ (GluingNbhdAux.chartZ c j₀))).trans
      e2.symm)
  · intro n X fX DX act s S hS
    obtain ⟨ℐ', hS'⟩ := hS
    obtain ⟨XU, p, hp, c', hc', DU, hDU, Z, ψU, χU, πZ, actZ, hPred, -⟩ :=
      GluingNbhdAux.tower_exists hB ha c.φ hUls hTP hS'
    exact ⟨Z, ψU ≫ p, χU ≫ p, πZ, actZ, hPred⟩

end MarkedIdeal

end MMP

end
