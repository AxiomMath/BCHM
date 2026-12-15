module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.EtalePullbackClass
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.GluingNeighbourhood
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.EtaleCoproduct
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdealTestPullback
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdealTestPullback
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizationEquivalent

/-!
# Failure of the restricted functor does not depend on the maximal contact

Let `F'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`), and let `(Y, ℐ, a) ∈ 𝒞_n^max`: `Y` is a log smooth `B`-scheme over
an SNC base `(B, D_B)` all of whose toroidal charts have relative logarithmic dimension `≤ n`, and
`(ℐ, a)` is a marked ideal of maximal order with `a ≥ 1`. Let `𝒳` be the ideal of the
homogenization `ℋ(ℐ, a)` (`MarkedIdeal.homogenization`) and `𝒞 = 𝒞(𝒳, a)` its coefficient ideal
(`MarkedIdeal.coefficientIdeal`). If `H¹, H²` are maximal contacts for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`) and the value `F'(H¹, 𝒞 𝒪_{H¹}, a!)` is a sequence, then so is
`F'(H², 𝒞 𝒪_{H²}, a!)`.

## Main results

* `MarkedIdeal.restrictedCoefficient_ne_none_of_isMaximalContact`: if the value of `F'` on the
  restriction of `𝒞` to one maximal contact is a sequence, so is its value on the restriction to
  any other maximal contact.

## Implementation notes

* A maximal contact `H` is given by its ideal sheaf `H : Y.IdealSheafData`. As a `B`-scheme it is
  the closed subscheme `H.subscheme` with structure morphism `H.subschemeι ≫ f` and boundary
  `(D_Y ∩ H)_red = (D_Y.comap H.subschemeι).radical`, and the restricted marked ideal
  `(𝒞 𝒪_H, a!)` is `⟨𝒞.I.comap H.subschemeι, a!⟩`.
* "A sequence" is a value different from `none` (the value `fail`).
* Abramovich–Temkin–Włodarczyk work over `ℂ`; the statement here is made over any field of
  characteristic zero.
* `H²` is covered by two étale maps: the open set `H² ∖ supp(𝒞)` and one étale map out of the
  coproduct `H̄ = ∐_y H̄_y` of étale neighbourhoods of all points `y` of `supp(ℐ, a)`
  (`MarkedIdeal.logSupport`), a coproduct over the possibly infinite set `supp(ℐ, a)`
  (`IsLogSmoothOver.etale_coproduct`). So no quasi-compactness of the support is needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

private theorem radical_comap_radical_cf {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y) :
    (J.radical.comap f).radical = (J.comap f).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := J.comap f), Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_radical]

/-- The boundary of the restriction to a subscheme, pulled back along a morphism to the
subscheme. -/
private theorem boundary_comap_cf {Z Y : Scheme.{u}} (DY H : Y.IdealSheafData)
    (g : Z ⟶ H.subscheme) :
    ((DY.comap H.subschemeι).radical.comap g).radical = (DY.comap (g ≫ H.subschemeι)).radical := by
  rw [radical_comap_radical_cf, Scheme.IdealSheafData.comap_comp]

/-- The restriction to the preimage of a closed subscheme of an étale morphism is étale. -/
private theorem etale_subschemeMap_cf {T Y : Scheme.{u}} (I : Y.IdealSheafData) (g : T ⟶ Y)
    [Etale g] {J : T.IdealSheafData} (h : I.comap g = J) (hle : I ≤ J.map g) :
    Etale (Scheme.IdealSheafData.subschemeMap J I g hle) := by
  subst h
  have e : Scheme.IdealSheafData.subschemeMap (I.comap g) I g hle =
      (I.comapIso g).hom ≫ Limits.pullback.snd g I.subschemeι :=
    (Scheme.IdealSheafData.comapIso_hom_snd I g).symm
  rw [e]
  infer_instance

private theorem support_pow_le_cf {X : Scheme.{u}} (T : X.IdealSheafData) (j : ℕ) :
    (T ^ j).support ≤ T.support := by
  induction j with
  | zero =>
    rw [pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
    exact bot_le
  | succ j ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul]
    exact sup_le ih le_rfl

/-- The support of the coefficient ideal of the homogenization lies in the support of `(ℐ, a)`:
off `supp(ℐ, a)` the coefficient ideal is the unit ideal. -/
private theorem support_coefficientIdeal_subset_cf {k : Type u} [Field k] [CharZero k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} {𝔞 : MarkedIdeal Y} (hY : IsLogSmoothOver sB DB f DY)
    (ha : 1 ≤ 𝔞.m) :
    ((coefficientIdeal f DY (homogenization f DY 𝔞)).I.support : Set Y) ⊆
      𝔞.logSupport f DY := by
  classical
  rw [show 𝔞.logSupport f DY = ((logDerivativeIdeal f DY (𝔞.m - 1) 𝔞.I).support : Set Y) from
    setOf_le_logOrder_eq_support f DY 𝔞.I ha]
  set T := logDerivativeIdeal f DY (𝔞.m - 1) 𝔞.I with hT
  set 𝒳 := (homogenization f DY 𝔞).I with h𝒳
  have h1 : 𝒳.support ≤ T.support := by
    have hle : T * T ^ (𝔞.m - 1) ≤ 𝒳 := by
      have := Finset.single_le_sum (f := fun i => logDerivativeIdeal f DY i 𝔞.I *
        logDerivativeIdeal f DY (𝔞.m - 1) 𝔞.I ^ i) (s := Finset.range 𝔞.m)
        (fun _ _ => bot_le) (Finset.mem_range.2 (by omega : 𝔞.m - 1 < 𝔞.m))
      exact this
    refine (Scheme.IdealSheafData.support_antitone hle).trans ?_
    rw [Scheme.IdealSheafData.support_mul]
    exact sup_le le_rfl (support_pow_le_cf T _)
  have h2 : (coefficientIdeal f DY (homogenization f DY 𝔞)).I.support ≤ 𝒳.support := by
    let i0 : Fin 𝔞.m := ⟨0, by omega⟩
    let l : Fin 𝔞.m → ℕ := Pi.single i0 (𝔞.m - 1).factorial
    have hl : ∑ i, l i * (𝔞.m - (i : ℕ)) = 𝔞.m.factorial := by
      rw [Finset.sum_eq_single i0]
      · simp only [l, Pi.single_eq_same, i0]
        obtain ⟨c, hc⟩ : ∃ c, 𝔞.m = c + 1 := ⟨𝔞.m - 1, by omega⟩
        rw [hc]
        simp [Nat.factorial_succ, mul_comm]
      · intro i _ hi
        simp [l, Pi.single_eq_of_ne hi]
      · simp
    have hterm : (logDerivativeIdeal f DY 0 𝒳) ^ (𝔞.m - 1).factorial ≤
        (coefficientIdeal f DY (homogenization f DY 𝔞)).I := by
      show _ ≤ ⨆ (l : Fin 𝔞.m → ℕ) (_ : ∑ i, l i * (𝔞.m - (i : ℕ)) = 𝔞.m.factorial),
        ∏ i : Fin 𝔞.m, (logDerivativeIdeal f DY i 𝒳) ^ l i
      refine le_iSup₂_of_le l hl (le_of_eq ?_)
      rw [Fintype.prod_eq_single i0]
      · simp [l, i0]
      · intro i hi
        simp [l, Pi.single_eq_of_ne hi]
    refine (Scheme.IdealSheafData.support_antitone hterm).trans ?_
    refine (support_pow_le_cf _ _).trans ?_
    exact Scheme.IdealSheafData.support_antitone (HomogEquivAux.le_logDerivativeIdeal' hY 𝒳 0)
  exact fun w hw => h1 (h2 hw)

/-- A marked ideal of positive marking whose ideal has empty support has empty support. -/
private theorem logSupport_eq_empty_cf {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (𝔠 : MarkedIdeal W) (h𝔠 : 1 ≤ 𝔠.m)
    (h : ∀ w, w ∉ 𝔠.I.support) : 𝔠.logSupport f DW = ∅ := by
  rw [show 𝔠.logSupport f DW = ((logDerivativeIdeal f DW (𝔠.m - 1) 𝔠.I).support : Set W) from
    setOf_le_logOrder_eq_support f DW 𝔠.I h𝔠]
  refine Set.eq_empty_of_forall_notMem fun w hw => h w ?_
  exact Scheme.IdealSheafData.support_antitone
    (HomogEquivAux.le_logDerivativeIdeal' hW 𝔠.I (𝔠.m - 1)) hw

/-- The pullbacks of the coefficient ideal along two étale morphisms which agree on the
homogenization, the structure morphism and the boundary agree. -/
private theorem coefficientIdeal_comap_eq_cf {k : Type u} [Field k] [CharZero k]
    {B Y T : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} (hY : IsLogSmoothOver sB DB f DY) (𝔞 : MarkedIdeal Y)
    {ψ χ : T ⟶ Y} [Smooth ψ] [Smooth χ] (hf : ψ ≫ f = χ ≫ f) (hD : DY.comap ψ = DY.comap χ)
    (hhom : (homogenization f DY 𝔞).I.comap ψ = (homogenization f DY 𝔞).I.comap χ) :
    (coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap ψ =
      (coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap χ := by
  have e1 := FunctorialCoefficientAux.coefficientIdeal_comap_of_derivatives f (ψ ≫ f) DY
    (DY.comap ψ).radical ψ (fun I i ↦ hY.logDerivativeIdeal_comap_of_smooth ψ I i)
    (homogenization f DY 𝔞)
  have e2 := FunctorialCoefficientAux.coefficientIdeal_comap_of_derivatives f (χ ≫ f) DY
    (DY.comap χ).radical χ (fun I i ↦ hY.logDerivativeIdeal_comap_of_smooth χ I i)
    (homogenization f DY 𝔞)
  have e3 : coefficientIdeal (ψ ≫ f) (DY.comap ψ).radical
        ⟨(homogenization f DY 𝔞).I.comap ψ, (homogenization f DY 𝔞).m⟩ =
      coefficientIdeal (χ ≫ f) (DY.comap χ).radical
        ⟨(homogenization f DY 𝔞).I.comap χ, (homogenization f DY 𝔞).m⟩ := by
    rw [hf, hD, hhom]
  exact congrArg (fun 𝔠 : MarkedIdeal T ↦ 𝔠.I) (e1.symm.trans (e3.trans e2))

/-- Let `k` be a field of characteristic zero, `F'` an order reduction functor in relative
logarithmic dimension `≤ n - 1`, `(Y, ℐ, a) ∈ 𝒞_n^max`, `𝒳` the ideal of `ℋ(ℐ, a)` and
`𝒞 = 𝒞(𝒳, a)`. If `H¹` and `H²` are maximal contacts for `(ℐ, a)` and `F'(H¹, 𝒞 𝒪_{H¹}, a!)` is
a sequence, then `F'(H², 𝒞 𝒪_{H²}, a!)` is a sequence. -/
@[mmp "lem_tzn1_al_contact_failure"]
public theorem restrictedCoefficient_ne_none_of_isMaximalContact {k : Type u} [Field k]
    [CharZero k] {n : ℤ}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k (n - 1) false F)
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} {𝔞 : MarkedIdeal Y}
    (hB : IsSNCBase sB DB) (hY : IsLogSmoothOver sB DB f DY)
    (hdim : ∀ (y : Y) (c : ToroidalChartOverBase sB DB f DY y), (c.relativeLogDimension : ℤ) ≤ n)
    (ha : 1 ≤ 𝔞.m) (hmax : 𝔞.HasMaximalLogOrder f DY)
    {H₁ H₂ : Y.IdealSheafData} (hH₁ : 𝔞.IsMaximalContact sB DB f DY H₁)
    (hH₂ : 𝔞.IsMaximalContact sB DB f DY H₂)
    (h₁ : F sB DB (H₁.subschemeι ≫ f) (DY.comap H₁.subschemeι).radical
      ⟨(coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₁.subschemeι,
        𝔞.m.factorial⟩ ≠ none) :
    F sB DB (H₂.subschemeι ≫ f) (DY.comap H₂.subschemeι).radical
      ⟨(coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι,
        𝔞.m.factorial⟩ ≠ none := by
  classical
  have hF' := hF
  unfold IsLogOrderReductionFunctor at hF'
  obtain ⟨hOR0, -, hOR2, hOR3⟩ := hF'
  have hcl₁ := IsMaximalContact.logOrderReductionClass_coefficientIdeal_comap hB hY hdim hH₁
  have hcl₂ := IsMaximalContact.logOrderReductionClass_coefficientIdeal_comap hB hY hdim hH₂
  have or3 : ∀ (ι : Type u) [Fintype ι] (Z : ι → Scheme.{u}) (g : ∀ j, Z j ⟶ H₂.subscheme),
      (∀ j, Etale (g j)) → (∀ w : H₂.subscheme, ∃ j, ∃ z : Z j, (g j).base z = w) →
      (∀ j, F sB DB (g j ≫ H₂.subschemeι ≫ f)
        ((DY.comap H₂.subschemeι).radical.comap (g j)).radical
        ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι).comap (g j),
          𝔞.m.factorial⟩ ≠ none) →
      F sB DB (H₂.subschemeι ≫ f) (DY.comap H₂.subschemeι).radical
        ⟨(coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι,
          𝔞.m.factorial⟩ ≠ none := by
    intro ι _ Z g hg hcov hne
    let e := Fintype.equivFin ι
    refine hOR3 sB DB _ _ _ hcl₂ (Fintype.card ι) (fun j => Z (e.symm j))
      (fun j => g (e.symm j)) (fun j => hg _) ?_ (fun j => ?_) (fun j => hne _)
    · intro w
      obtain ⟨j, z, hz⟩ := hcov w
      refine ⟨e j, ?_⟩
      suffices H : ∀ j' : ι, j' = j → ∃ z' : Z j', (g j').base z' = w from
        H _ (e.symm_apply_apply j)
      intro j' h
      subst h
      exact ⟨z, hz⟩
    · haveI := hg (e.symm j)
      exact logOrderReductionClass_comap_of_etale (n - 1) false hcl₂ (g (e.symm j))
  have pt : ∀ (T : Scheme.{u}) (ψ χ : T ⟶ Y) [Etale ψ] [Etale χ], ψ ≫ f = χ ≫ f →
      DY.comap ψ = DY.comap χ →
      (homogenization f DY 𝔞).I.comap ψ = (homogenization f DY 𝔞).I.comap χ →
      H₁.comap ψ = H₂.comap χ →
      F sB DB (Scheme.IdealSheafData.subschemeMap (H₂.comap χ) H₂ χ (H₂.le_map_comap χ) ≫
          H₂.subschemeι ≫ f)
        ((DY.comap H₂.subschemeι).radical.comap
          (Scheme.IdealSheafData.subschemeMap (H₂.comap χ) H₂ χ (H₂.le_map_comap χ))).radical
        ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι).comap
          (Scheme.IdealSheafData.subschemeMap (H₂.comap χ) H₂ χ (H₂.le_map_comap χ)),
          𝔞.m.factorial⟩ ≠ none := by
    intro T ψ χ _ _ hf hD hhom hH
    have hle₁ : H₁ ≤ (H₂.comap χ).map ψ := by rw [← hH]; exact H₁.le_map_comap ψ
    set gψ := Scheme.IdealSheafData.subschemeMap (H₂.comap χ) H₁ ψ hle₁ with hgψ
    set gχ := Scheme.IdealSheafData.subschemeMap (H₂.comap χ) H₂ χ (H₂.le_map_comap χ)
      with hgχ
    haveI : Etale gψ := etale_subschemeMap_cf H₁ ψ hH hle₁
    have a1 : gψ ≫ H₁.subschemeι = (H₂.comap χ).subschemeι ≫ ψ :=
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
    have a2 : gχ ≫ H₂.subschemeι = (H₂.comap χ).subschemeι ≫ χ :=
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
    obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 h₁
    obtain ⟨m, X, fX, DX, act, s, ⟨⟨S, l⟩, hl⟩⟩ := σ
    obtain ⟨-, -, -, -, -, -, -, -, -, -, m', Z, fZ, DZ, actZ, t, S', l', hl', -, hFZ, -⟩ := hOR2 sB DB (H₁.subschemeι ≫ f)
      (DY.comap H₁.subschemeι).radical
      ⟨(coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₁.subschemeι, 𝔞.m.factorial⟩
      hcl₁ sB DB (gψ ≫ H₁.subschemeι ≫ f)
      ((DY.comap H₁.subschemeι).radical.comap gψ).radical gψ (IsTestMorphism.of_smooth gψ)
      (logOrderReductionClass_comap_of_etale (n - 1) false hcl₁ gψ) S l hl hσ
    have e1 : gψ ≫ H₁.subschemeι ≫ f = gχ ≫ H₂.subschemeι ≫ f := by
      rw [← Category.assoc, a1, ← Category.assoc, a2, Category.assoc, Category.assoc, hf]
    have e2 : ((DY.comap H₁.subschemeι).radical.comap gψ).radical =
        ((DY.comap H₂.subschemeι).radical.comap gχ).radical := by
      rw [boundary_comap_cf, boundary_comap_cf, a1, a2, Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_comp, hD]
    have e3 : ((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₁.subschemeι).comap gψ =
        ((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι).comap gχ := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, a1, a2,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      rw [coefficientIdeal_comap_eq_cf hY 𝔞 hf hD hhom]
    intro hn
    have hn' : F sB DB (gψ ≫ H₁.subschemeι ≫ f)
        ((DY.comap H₁.subschemeι).radical.comap gψ).radical
        ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₁.subschemeι).comap gψ,
          𝔞.m.factorial⟩ = none := by
      rw [e1, e2, e3]; exact hn
    have := hFZ.symm.trans hn'
    exact Option.some_ne_none _ this
  have key : ∀ y : ↥(𝔞.logSupport f DY), ∃ (T : Scheme.{u}) (ψ χ : T ⟶ Y), Etale ψ ∧ Etale χ ∧
      ψ ≫ f = χ ≫ f ∧ DY.comap ψ = DY.comap χ ∧ (∃ w : T, ψ.base w = y ∧ χ.base w = y) ∧
      (homogenization f DY 𝔞).I.comap ψ = (homogenization f DY 𝔞).I.comap χ ∧
      H₁.comap ψ = H₂.comap χ := by
    intro y
    obtain ⟨T, ψ, χ, h1, h2, h3, h4, -, h6, h7, h8, -⟩ :=
      exists_etale_comap_eq_of_isMaximalContact hB hY ha hH₁ hH₂ y.2
    exact ⟨T, ψ, χ, h1, h2, h3, h4, h6, h7, h8⟩
  choose T ψ χ hψ hχ hf hD hpt hhom hH using key
  haveI : ∀ y, Etale (ψ y) := hψ
  haveI : ∀ y, Etale (χ y) := hχ
  obtain ⟨-, -, hEtψ, -, -, -, hψχ⟩ := hY.etale_coproduct ψ
  obtain ⟨-, -, hEtχ, -, hrange, -, -⟩ := hY.etale_coproduct χ
  obtain ⟨hfc, -, hJ⟩ := hψχ hY χ hχ (fun y ↦ (hf y).symm) (fun y ↦ by rw [hD y])
  haveI := hEtψ
  haveI := hEtχ
  have hT := pt (∐ T) (Limits.Sigma.desc ψ) (Limits.Sigma.desc χ) hfc.symm (hJ DY DY hD)
    (hJ _ _ hhom) (hJ H₁ H₂ hH)
  let V : Y.Opens := ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.support : Set Y)ᶜ,
    (coefficientIdeal f DY (homogenization f DY 𝔞)).I.support.isClosed.isOpen_compl⟩
  let U : H₂.subscheme.Opens := H₂.subschemeι ⁻¹ᵁ V
  have hU : F sB DB (U.ι ≫ H₂.subschemeι ≫ f)
      ((DY.comap H₂.subschemeι).radical.comap U.ι).radical
      ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι).comap U.ι,
        𝔞.m.factorial⟩ ≠ none := by
    have hclU := logOrderReductionClass_comap_of_etale (n - 1) false hcl₂ U.ι
    have hempty := logSupport_eq_empty_cf hclU.2.1
      ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι).comap U.ι,
        𝔞.m.factorial⟩ (Nat.factorial_pos _) (by
        intro u hu
        rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at hu
        have hu2 : H₂.subschemeι (U.ι u) ∈
            ((coefficientIdeal f DY (homogenization f DY 𝔞)).I.support : Set Y) := hu
        have hu3 : H₂.subschemeι (U.ι u) ∈ V := by
          have e := Scheme.Opens.ι_apply U (show ↥U from u)
          rw [e]
          exact (show ↥U from u).2
        exact hu3 hu2)
    intro hn
    have := (hOR0 sB DB (U.ι ≫ H₂.subschemeι ≫ f)
      ((DY.comap H₂.subschemeι).radical.comap U.ι).radical
      ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι).comap U.ι,
        𝔞.m.factorial⟩ hclU hempty).symm.trans hn
    exact Option.some_ne_none _ this
  have or3' : ∀ (κ : Type u) [Fintype κ] (U : Scheme.{u}) (Zs : κ → Scheme.{u})
      (gU : U ⟶ H₂.subscheme) (gs : ∀ y, Zs y ⟶ H₂.subscheme), Etale gU → (∀ y, Etale (gs y)) →
      (∀ w : H₂.subscheme, (∃ u : U, gU.base u = w) ∨ ∃ y, ∃ z : Zs y, (gs y).base z = w) →
      F sB DB (gU ≫ H₂.subschemeι ≫ f) ((DY.comap H₂.subschemeι).radical.comap gU).radical
        ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι).comap gU,
          𝔞.m.factorial⟩ ≠ none →
      (∀ y, F sB DB (gs y ≫ H₂.subschemeι ≫ f)
        ((DY.comap H₂.subschemeι).radical.comap (gs y)).radical
        ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι).comap (gs y),
          𝔞.m.factorial⟩ ≠ none) →
      F sB DB (H₂.subschemeι ≫ f) (DY.comap H₂.subschemeι).radical
        ⟨(coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι,
          𝔞.m.factorial⟩ ≠ none := by
    intro κ _ U Zs gU gs hU hs hcov hFU hFs
    refine or3 (Option κ) (fun o ↦ Option.rec (motive := fun _ ↦ Scheme.{u}) U Zs o)
      (fun o ↦ Option.rec (motive := fun o ↦
        (Option.rec (motive := fun _ ↦ Scheme.{u}) U Zs o) ⟶ H₂.subscheme) gU gs o) ?_ ?_ ?_
    · rintro (_ | y)
      exacts [hU, hs y]
    · intro w
      rcases hcov w with ⟨u, hu⟩ | ⟨y, z, hz⟩
      · exact ⟨none, u, hu⟩
      · exact ⟨some y, z, hz⟩
    · rintro (_ | y)
      exacts [hFU, hFs y]
  refine or3' PUnit.{u + 1} (U : Scheme.{u})
    (fun _ ↦ (H₂.comap (Limits.Sigma.desc χ)).subscheme) U.ι
    (fun _ ↦ Scheme.IdealSheafData.subschemeMap (H₂.comap (Limits.Sigma.desc χ)) H₂
      (Limits.Sigma.desc χ) (H₂.le_map_comap (Limits.Sigma.desc χ))) inferInstance
    (fun _ ↦ etale_subschemeMap_cf H₂ (Limits.Sigma.desc χ) rfl _) ?_ hU (fun _ ↦ hT)
  intro w
  by_cases hw : H₂.subschemeι w ∈
      (coefficientIdeal f DY (homogenization f DY 𝔞)).I.support
  · have hy : H₂.subschemeι w ∈ 𝔞.logSupport f DY :=
      support_coefficientIdeal_subset_cf hY ha hw
    obtain ⟨t, -, ht⟩ := hpt ⟨_, hy⟩
    obtain ⟨x, hx⟩ : H₂.subschemeι w ∈ Set.range (Limits.Sigma.desc χ).base := by
      rw [hrange]
      exact Set.mem_iUnion.2 ⟨⟨_, hy⟩, t, ht⟩
    refine Or.inr ⟨PUnit.unit, ?_⟩
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := Limits.Sigma.desc χ)
      (g := H₂.subschemeι) x w hx
    refine ⟨(H₂.comapIso (Limits.Sigma.desc χ)).inv z, ?_⟩
    show (Scheme.IdealSheafData.subschemeMap (H₂.comap (Limits.Sigma.desc χ)) H₂
      (Limits.Sigma.desc χ) (H₂.le_map_comap (Limits.Sigma.desc χ)))
        ((H₂.comapIso (Limits.Sigma.desc χ)).inv z) = w
    rw [← Scheme.IdealSheafData.comapIso_hom_snd, Scheme.Hom.comp_apply]
    simp [hz]
  · exact Or.inl ⟨⟨w, hw⟩, by simp [U]⟩

end MarkedIdeal

end MMP

end
