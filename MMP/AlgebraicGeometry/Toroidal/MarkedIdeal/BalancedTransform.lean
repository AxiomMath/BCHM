module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.Saturation.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.AdmissibleCleanPart
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrderPreserved
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealInvertibleMonomial
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.CobordantBlowupPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.DenseComplBoundary
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialLeMonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationMinimal
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationIsMonomial
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.DerivationStableCriterion
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CleaningLogClean
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CleaningLogClean
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeTransform
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre
import all MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.ChartStalkDerivationStable
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale

/-!
# Transforms of balanced ideal sheaves

Let `(W, D_W, f)` be a log smooth `B`-scheme over a base `(B, D_B)`, `B` lying over an
algebraically closed field `k` of characteristic zero, and let `ℐ ⊆ 𝒪_W` be a balanced ideal sheaf
(`IsBalanced`) with clean part `ℐ^cln = ℳ(ℐ)⁻¹ℐ` (`cleanPart`). Let `b ≥ a ≥ 0` and assume that
the marked ideal `(ℐ^cln, b)` has maximal order (`MarkedIdeal.HasMaximalLogOrder`). If
`σ : W_n → ⋯ → W_0 = W` is an `(ℐ^cln, b)`-admissible cobordant sequence, then it is
`(ℐ, a)`-admissible (`MarkedIdeal.IsAdmissible.of_cleanPart`), and the transform `ℐ_n` of
`(ℐ, a)` along `σ` (`MarkedIdeal.transform`) is again balanced on `(W_n, D_{W_n})`, with clean
part the transform `ℐ^cln_n` of `(ℐ^cln, b)`.

The transform factors as `ℐ_n = 𝒩_n ℐ^cln_n`, where `𝒩_n = (s_1 ⋯ s_n)^{b-a} ℳ(ℐ) 𝒪_{W_n}` is an
invertible monomial ideal. Since `(ℐ^cln_n, b)` has maximal order, `𝒟^∞(ℐ^cln_n) = 𝒪`, so
`𝒟^∞(ℐ_n) = 𝒩_n` and `ℳ(ℐ_n) = 𝒩_n`.

## Main results

* `IsBalanced.transform`: the transform `ℐ_n` of `(ℐ, a)` is balanced and its clean part is
  the transform of `(ℐ^cln, b)`.

## Implementation notes

* Abramovich, Temkin and Włodarczyk work over `ℂ`; `k` is any algebraically closed field of
  characteristic zero, the generality of `IsLogSmoothOver.monomialSaturation_le` and
  `MarkedIdeal.HasMaximalLogOrder.transform`.
* The boundary and structure morphism of `W_n` are the ones carried by the cobordant sequence,
  and log smoothness of `W` is part of the datum of a cobordant sequence.
* `(ℐ, a)`-admissibility of `σ` is not a hypothesis: it follows from `(ℐ^cln, b)`-admissibility.
* The factor `𝒩_n` is constructed by induction along the admissibility derivation. Besides being
  an invertible monomial ideal, it satisfies `V(𝒩_n) ⊆ D_{W_n}`, which is what makes its
  pull-back along the next cobordant blow-up again an effective Cartier divisor: the blown-up
  scheme is normal and the complement of its boundary is dense.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section BalancedTransformAux

open TopologicalSpace Opposite CategoryTheory.Limits

namespace BalancedTransformAux

/-- The exceptional ideal `(s^m)` of a cobordant blow-up of a log smooth scheme along a toroidal
centre is a monomial ideal of the blow-up. -/
private theorem isMonomialIdeal_exceptional_pow {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hW : IsLogSmoothOver sB DB f DW)
    (hK : IsToroidalCentre sB DB f DW K d) (m : ℕ) :
    IsMonomialIdeal sB DB (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ m})) := by
  classical
  have hd := hK.pos
  have hW' := hσ.isLogSmoothOver hW hK
  refine CleaningAux.isMonomialIdeal_of_chart fun w' => ?_
  by_cases hxK : σ w' ∈ K.support
  · obtain ⟨c, n, -, r, q, -, hJ⟩ := hK.exists_adapted _ hxK
    have hmem : w' ∈ σ.base ⁻¹' Set.range c.φ.base := c.mem_range
    obtain ⟨ι₀, hι₀, μ, ψ', -, -, -, -, -, hbase, hinj, hnu, hetφ, hsub, hsubV, hetψ, hpr, hcomap,
      hform1, hform2, hform3⟩ := hσ.exists_toroidalChart hd c n q hJ
    haveI := (isToricAddMonoid_modelMonoid c.Q q d).1
    let c' : ToroidalChartOverBase sB DB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w' :=
      @ToroidalChartOverBase.mk _ _ _ _ sB DB (σ ≫ f) _ w' c.V c.r c.u
        (hbase w' hmem) (modelMonoid c.Q q d) _ _ (ι₀.comp c.θ) hinj hnu c.m
        (pullback σ c.φ) (pullback.fst σ c.φ) hetφ (hsub hmem) hsubV ψ' hetψ hpr hcomap
    have hγ₀ : ((0 : Algebra.GrothendieckAddGroup c.Q), (-1 : ℤ)) ∈ modelMonoid c.Q q d :=
      ⟨1, one_ne_zero, by
        rw [one_smul]
        exact AddSubmonoid.subset_closure (Or.inl (Or.inr rfl))⟩
    let γ₀ : modelMonoid c.Q q d := ⟨_, hγ₀⟩
    have e1 := hform1 γ₀ 0 (map_zero _)
    have e2 : chartMono c' γ₀ = (pullback.fst σ c.φ).appTop s := by
      have e1' := e1
      change _ ^ _ * chartMono c' γ₀ =
        (pullback.snd σ c.φ).appTop (chartMono c 0) * _ ^ _ at e1'
      have h2 : ((γ₀ : Algebra.GrothendieckAddGroup c.Q × ℤ).2).toNat = 0 := rfl
      have h3 : (-((γ₀ : Algebra.GrothendieckAddGroup c.Q × ℤ).2)).toNat = 1 := rfl
      rw [h2, h3, CleaningAux.chartMono_zero, map_one, pow_zero, pow_one, one_mul, one_mul] at e1'
      exact e1'
    have hkey : chartMono c' (m • (γ₀ : c'.Q)) = (pullback.fst σ c.φ).appTop (s ^ m) := by
      have := CleaningAux.chartMono_nsmul c' m (γ₀ : c'.Q)
      rw [e2, ← map_pow] at this
      exact this
    refine ⟨c', {m • (γ₀ : c'.Q)}, ?_⟩
    show (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ m})).comap (pullback.fst σ c.φ) = _
    rw [CenterBaseChangeAux.comap_ofIdealTop_span_eq _ {s ^ m}
      {(pullback.fst σ c.φ).appTop (s ^ m)} Set.image_singleton, Finset.coe_singleton,
      Set.image_singleton, hkey]
  · obtain ⟨iso, -, hst, -⟩ := hσ.exists_iso_pullback_off_support hd DW
    have hu : IsUnit ((σ ⁻¹ᵁ K.support.compl).ι.appTop s) := isUnit_iff_exists_inv.2 ⟨_, hst⟩
    refine CleaningAux.exists_chart_of_comap_eq_top hW' (σ ⁻¹ᵁ K.support.compl) ?_ w' hxK
    rw [CenterBaseChangeAux.comap_ofIdealTop_span_eq _ {s ^ m}
      {(σ ⁻¹ᵁ K.support.compl).ι.appTop (s ^ m)} (Set.image_singleton)]
    have : Ideal.span {(σ ⁻¹ᵁ K.support.compl).ι.appTop (s ^ m)} = ⊤ := by
      rw [map_pow]
      exact Ideal.span_singleton_eq_top.2 (hu.pow m)
    rw [this, CleaningAux.ofIdealTop_top_eq]

/-- The pull-back of an effective Cartier divisor `N` along `σ : Y ⟶ X` is an effective Cartier
divisor when `Y` is a normal locally noetherian scheme and the preimage of the support of `N` lies
in a set `T` with dense complement. -/
private theorem isEffectiveCartierDivisor_comap_of_dense {X Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] (σ : Y ⟶ X) {N : X.IdealSheafData}
    (hN : Stacks.Divisors.IsEffectiveCartierDivisor N) {T : Set Y} (hT : Dense Tᶜ)
    (hsupp : ∀ y : Y, σ y ∈ N.support → y ∈ T) :
    Stacks.Divisors.IsEffectiveCartierDivisor (N.comap σ) := by
  refine isEffectiveCartierDivisor_of_stalk_regular_principal _ fun t _ => ?_
  obtain ⟨U, hU, hxU, g, hg, hgen⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor N hN (σ t)
  have hstalk : ∀ y : Y, ∀ hy : σ y ∈ U, IdealSheafData.stalk (N.comap σ) y =
      Ideal.span {(σ.stalkMap y).hom (X.presheaf.germ U (σ y) hy g)} := by
    intro y hy
    rw [stalk_comap, IdealSheafData.stalk_eq_map_germ N (σ y) ⟨U, hU⟩ hy, hgen, Ideal.map_span,
      Set.image_singleton, Ideal.map_span, Set.image_singleton]
  have hgerm : ∀ y : Y, ∀ hy : σ y ∈ U, (σ.stalkMap y).hom (X.presheaf.germ U (σ y) hy g) =
      (Y.presheaf.germ (σ ⁻¹ᵁ U) y hy) (σ.app U g) := by
    intro y hy
    exact congrArg (fun φ => φ.hom g) (Scheme.Hom.germ_stalkMap σ U y hy)
  refine ⟨(σ.stalkMap t).hom (X.presheaf.germ U (σ t) hxU g), IsRegular.of_ne_zero ?_,
    hstalk t hxU⟩
  intro h0
  rw [hgerm t hxU] at h0
  obtain ⟨W, hxW, iU, iV, hres⟩ := Y.presheaf.germ_eq t (U := σ ⁻¹ᵁ U) (V := ⊤) hxU trivial
    (σ.app U g) 0 (by rw [h0, map_zero])
  rw [map_zero] at hres
  have hWT : ∀ y ∈ (W : Set Y), y ∈ T := by
    intro y hy
    have hy' : σ y ∈ U := iU.le hy
    have hz : (σ.stalkMap y).hom (X.presheaf.germ U (σ y) hy' g) = 0 := by
      rw [hgerm y hy']
      have := Y.presheaf.germ_res_apply iU y hy ((σ.app U g))
      rw [← this]
      simp only [hres, map_zero]
    have hbot : IdealSheafData.stalk (N.comap σ) y = ⊥ := by
      rw [hstalk y hy', hz]
      exact Ideal.span_singleton_eq_bot.2 rfl
    have hns : y ∈ (N.comap σ).support := by
      by_contra hni
      have := (Stacks.Divisors.stalk_eq_top_iff_notMem_support _ y).2 hni
      rw [hbot] at this
      exact bot_ne_top this
    rw [Scheme.IdealSheafData.support_comap] at hns
    exact hsupp y hns
  obtain ⟨y, hyW, hyT⟩ := hT.inter_open_nonempty (W : Set Y) W.isOpen ⟨t, hxW⟩
  exact hyT (hWT y hyW)

/-- An invertible monomial ideal has its support in the boundary. -/
private theorem support_le_of_isMonomialIdeal_of_cartier {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW N : W.IdealSheafData}
    (hN : IsMonomialIdeal sB DB f DW N) (hc : Stacks.Divisors.IsEffectiveCartierDivisor N) :
    N.support ≤ DW.support := by
  refine support_le_of_locally_generated_by_monomials sB DB f DW N fun w hw => ?_
  obtain ⟨c, S, hS⟩ := hN w
  refine ⟨c, S, ?_, hS⟩
  by_contra hne
  have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
  subst hS0
  obtain ⟨x, hx⟩ := c.mem_range
  haveI := c.etale_φ
  obtain ⟨h, hh, hgen⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor N hc (c.φ x)
  have hreg := isRegular_of_flat _ (Flat.stalkMap c.φ x) hh
  have h1 : IdealSheafData.stalk (N.comap c.φ) x = Ideal.span {(c.φ.stalkMap x).hom h} := by
    rw [stalk_comap, hgen, Ideal.map_span, Set.image_singleton]
  have h3 : ∀ V : c.U.affineOpens, (N.comap c.φ).ideal V = ⊥ := by
    intro V
    rw [hS, Scheme.IdealSheafData.ofIdealTop_ideal]
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.map_bot]
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : c.U.Opens)) trivial
  have h2 : IdealSheafData.stalk (N.comap c.φ) x = ⊥ := by
    rw [IdealSheafData.stalk_eq_map_germ _ x ⟨U, hU⟩ hxU, h3]
    exact Ideal.map_bot
  rw [h2, eq_comm, Ideal.span_singleton_eq_bot] at h1
  rw [h1] at hreg
  exact not_isRegular_zero hreg

/-- A log smooth scheme is locally noetherian. -/
private theorem isLocallyNoetherian_of_isLogSmoothOver {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) : IsLocallyNoetherian W :=
  ⟨fun U => (hW.noetherian_and_finitePresentation U).1⟩

/-- The product of two monomial ideals is a monomial ideal. -/
private theorem isMonomialIdeal_mul {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {A C : W.IdealSheafData}
    (hA : IsMonomialIdeal sB DB f DW A) (hC : IsMonomialIdeal sB DB f DW C) :
    IsMonomialIdeal sB DB f DW (A * C) := by
  rw [hW.isMonomialIdeal_iff] at hA hC ⊢
  intro V
  letI := Mori.sectionAlgebra (f ≫ sB) V.1
  intro δ hδ x hx
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha c hc => ?_)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (Ideal.mul_mem_mul ha (hC V δ hδ c hc))
    (by rw [mul_comm c]; exact Ideal.mul_mem_mul (hA V δ hδ a ha) hc)

section Sequence

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- The last scheme of a cobordant sequence is log smooth. -/
private theorem isLogSmoothOver_last {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  induction S with
  | nil hW => exact hW
  | snoc S K d hK cK cW σ t act' hb sσ st hX' hact' ih => exact hX'

/-- The running ideal of an admissible sequence is its transform. -/
private theorem eq_transform_of_isAdmissible' {I : W.IdealSheafData} {a : ℕ}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {σ : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐ' : X.IdealSheafData} (h : σ.IsAdmissible I a ℐ') : ℐ' = σ.transform I a := by
  induction h with
  | nil hW => rfl
  | @snoc n X fX DX act s₀ S K d hK cK cW X' σ' s' act' hcb sc ss hX' hact' ℐn hS hadm ih =>
    rw [ih]
    rfl

private theorem idealColon_eq_colon' {X : Scheme.{u}} (A B : X.IdealSheafData)
    (hB : Stacks.Divisors.IsEffectiveCartierDivisor B) :
    Resolution.idealColon A B = A.colon B (fg_ideal_of_isEffectiveCartierDivisor B hB) :=
  Scheme.IdealSheafData.ofIdeals_ideal (A.colon B _)

private theorem le_monomialSaturation (I : W.IdealSheafData) :
    I ≤ monomialSaturation sB f DW I :=
  le_sInf fun J hJ V g hg => hJ V [] (fun _ h => by cases h) g hg

private theorem mem_support_comap_iff {X Y : Scheme.{u}} (σ : Y ⟶ X) (N : X.IdealSheafData)
    (y : Y) : y ∈ (N.comap σ).support ↔ σ y ∈ N.support := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

/-- Along an `(ℐ^cln, b)`-admissible cobordant sequence, the transform of `(ℐ, a)` is the product
of an invertible monomial ideal `𝒩`, supported in the boundary, and the transform of
`(ℐ^cln, b)`, for `ℐ` with invertible monomial saturation. -/
private theorem exists_factor [IsAlgClosed k] [CharZero k] {I : W.IdealSheafData} {a b : ℕ}
    (hab : a ≤ b) (hM : IsMonomialIdeal sB DB f DW (monomialSaturation sB f DW I))
    (hMc : Stacks.Divisors.IsEffectiveCartierDivisor (monomialSaturation sB f DW I))
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {𝒥 : X.IdealSheafData} (h : S.IsAdmissible (cleanPart sB f DW I) b 𝒥) :
    ∃ N : X.IdealSheafData, IsMonomialIdeal sB DB fX DX N ∧
      Stacks.Divisors.IsEffectiveCartierDivisor N ∧ N.support ≤ DX.support ∧
      S.transform I a = N * S.transform (cleanPart sB f DW I) b := by
  induction h with
  | nil hW =>
    refine ⟨monomialSaturation sB f DW I, hM, hMc,
      support_le_of_isMonomialIdeal_of_cartier hM hMc, ?_⟩
    show I = monomialSaturation sB f DW I * cleanPart sB f DW I
    unfold cleanPart
    rw [idealColon_eq_colon' _ _ hMc]
    exact (mul_colon_eq_of_isEffectiveCartierDivisor _ _ hMc (le_monomialSaturation I)).symm
  | @snoc n X fX DX act s₀ S K d hK cK cW X' σ' s' act' hcb sc ss hX' hact' ℐn hS hadm ih =>
    obtain ⟨N, hNm, hNc, hNs, hNeq⟩ := ih
    obtain ⟨inst, -, hσ⟩ := hcb
    have hlog := isLogSmoothOver_last S
    have hℐn := eq_transform_of_isAdmissible' hS
    have hE := isEffectiveCartierDivisor_ofIdealTop_span hσ
    have hle := hσ.comap_le_ofIdealTop_span_pow hadm
    have hmul := DerivTransformAux.comap_eq_pow_mul σ' s' hE ℐn b hle
    haveI hLN := isLocallyNoetherian_of_isLogSmoothOver hX'
    haveI hNorm := hX'.isNormal
    set E := Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'}) with hEdef
    set D' := (DX.comap σ' ⊓ E).radical with hD'
    have hD1 : (DX.comap σ').support ≤ D'.support := by
      rw [hD', Scheme.IdealSheafData.support_radical]
      exact Scheme.IdealSheafData.support_antitone inf_le_left
    have hD2 : E.support ≤ D'.support := by
      rw [hD', Scheme.IdealSheafData.support_radical]
      exact Scheme.IdealSheafData.support_antitone inf_le_right
    have hsupp : ∀ y : X', σ' y ∈ N.support → y ∈ (D'.support : Set X') := by
      intro y hy
      exact hD1 ((mem_support_comap_iff σ' DX y).2 (hNs hy))
    refine ⟨E ^ (b - a) * N.comap σ', ?_, ?_, ?_, ?_⟩
    · refine isMonomialIdeal_mul hX' ?_ (IsMonomialIdeal.comap_of_isCobordantBlowup hNm hσ hlog hK)
      rw [← ofIdealTop_span_pow]
      exact isMonomialIdeal_exceptional_pow hσ hlog hK (b - a)
    · exact isEffectiveCartierDivisor_mul _ _ (Stacks.Divisors.isEffectiveCartierDivisor_pow hE _)
        (isEffectiveCartierDivisor_comap_of_dense σ' hNc hX'.dense_compl_support hsupp)
    · rw [Scheme.IdealSheafData.support_mul]
      refine sup_le ?_ fun y hy => hD1 ((mem_support_comap_iff σ' DX y).2
        (hNs ((mem_support_comap_iff σ' N y).1 hy)))
      by_cases hba : b - a = 0
      · rw [hba, pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
        exact bot_le
      · rw [Scheme.IdealSheafData.support_pow _ _ hba]
        exact hD2
    · show cobordantControlledTransform σ' s' (S.transform I a) a =
        _ * cobordantControlledTransform σ' s' (S.transform (cleanPart sB f DW I) b) b
      rw [hNeq, ← hℐn]
      have hb : E ^ b = E ^ a * E ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
      have key : (N * ℐn).comap σ' = E ^ a *
          (E ^ (b - a) * N.comap σ' * cobordantControlledTransform σ' s' ℐn b) := by
        rw [Stacks.IdealSheaf.comap_mul, ← hmul, hb]
        ring
      show Resolution.idealColon ((N * ℐn).comap σ') _ = _
      rw [key, ofIdealTop_span_pow]
      exact idealColon_mul_cancel_left' _ _ (Stacks.Divisors.isEffectiveCartierDivisor_pow hE a)

end Sequence

end BalancedTransformAux

end BalancedTransformAux

/-- **Transform of a balanced ideal.** Let `ℐ` be balanced with clean part `ℐ^cln`, let `a ≤ b`,
and assume `(ℐ^cln, b)` has maximal order. If the cobordant sequence `S` is
`(ℐ^cln, b)`-admissible, then the transform `ℐ_n` of `(ℐ, a)` along `S` is balanced, and its
clean part is the transform `ℐ^cln_n` of `(ℐ^cln, b)` along `S`. -/
@[mmp "lem_tzn1_mk_balanced_transform"]
public theorem IsBalanced.transform {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {I : W.IdealSheafData} {a b : ℕ} (hI : IsBalanced sB DB f DW I) (hab : a ≤ b)
    (hmax : MarkedIdeal.HasMaximalLogOrder f DW ⟨cleanPart sB f DW I, b⟩)
    (hS : MarkedIdeal.IsAdmissible ⟨cleanPart sB f DW I, b⟩ S) :
    IsBalanced sB DB fX DX (MarkedIdeal.transform ⟨I, a⟩ S).I ∧
      cleanPart sB fX DX (MarkedIdeal.transform ⟨I, a⟩ S).I =
        (MarkedIdeal.transform ⟨cleanPart sB f DW I, b⟩ S).I := by
  obtain ⟨-, hmon, hinv⟩ := hI
  obtain ⟨ℐ', hadm⟩ := hS
  obtain ⟨N, hNm, hNc, -, hNeq⟩ := BalancedTransformAux.exists_factor hab hmon hinv hadm
  have hX := BalancedTransformAux.isLogSmoothOver_last S
  have hmax' := MarkedIdeal.HasMaximalLogOrder.transform hmax ⟨ℐ', hadm⟩
  rw [MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top] at hmax'
  show IsBalanced sB DB fX DX (S.transform I a) ∧
    cleanPart sB fX DX (S.transform I a) = S.transform (cleanPart sB f DW I) b
  set J := S.transform (cleanPart sB f DW I) b with hJ
  have hmax'' : logDerivativeIdeal fX DX b J = ⊤ := hmax'
  rw [hNeq]
  have h1 : logDerivativeIdeal fX DX b (N * J) = N := by
    rw [hNm.logDerivativeIdeal_mul hNc J b, hmax'', ← Scheme.IdealSheafData.one_eq_top, mul_one]
  have hle1 : N ≤ logDifferentialSaturation fX DX (N * J) := by
    refine h1.symm.le.trans ?_
    exact le_iSup (fun i => logDerivativeIdeal fX DX i (N * J)) b
  have hsat := logDifferentialSaturation_le_monomialSaturation sB fX DX (N * J)
  have hmin : monomialSaturation sB fX DX (N * J) ≤ N :=
    hX.monomialSaturation_le hNm (Scheme.IdealSheafData.mul_le_left _ _)
  have hMeq : monomialSaturation sB fX DX (N * J) = N := le_antisymm hmin (hle1.trans hsat)
  have hDeq : logDifferentialSaturation fX DX (N * J) = N := le_antisymm (hsat.trans hmin) hle1
  refine ⟨⟨hDeq.trans hMeq.symm, by rw [hMeq]; exact hNm, by rw [hMeq]; exact hNc⟩, ?_⟩
  unfold cleanPart
  rw [hMeq]
  exact idealColon_mul_cancel_left' N J hNc

end MMP
