module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackChartSmooth
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackChartBaseChange
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Sequence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Sequence

/-!
# The equivariant value on a pulled-back stage is a sequence

Let `𝓕` be an order reduction functor on `𝒞 ∈ {𝒞_n, 𝒞_n^max}` (`IsLogOrderReductionFunctor`), let
`(W_k, T)` be the last stage of a cobordant sequence (`CobordantSequence`), and let `(ℐ', b)` be a
`T`-stable marked ideal on `W_k` whose equivariant value `𝓕^T(W_k, ℐ', b)` (`equivariantValue`) is
a sequence. Let `(Y_k, T)` be the last stage of a cobordant sequence over another base, and
`g : Y_k → W_k` a `T`-equivariant test morphism (`IsTestMorphism`) such that
`(S', ι^* ρ'^* g^* ℐ', b) ∈ 𝒞` for every slice chart `ρ' : T × S' → Y_k` (`SliceChart`),
`ι : x ↦ (1, x)`. Then `g^* ℐ'` is `T`-stable, `𝓕(S', ι^* ρ'^* g^* ℐ', b)` is a sequence for every
slice chart `ρ'`, and `𝓕^T(Y_k, g^* ℐ', b)` is a sequence.

Stability follows from equivariance of `g`. A surjective slice chart `ρ : T × S → W_k` pulls back
along `g` to a surjective slice chart `ρ_P : T × P_1 → Y_k` with a test morphism `g_1 : P_1 → S`,
and the test-morphism axiom of `IsLogOrderReductionFunctor` makes the value of `𝓕` at `ρ_P` a
sequence. Overlapping `ρ_P` with an arbitrary slice chart `ρ'` and applying the test-morphism and
étale descent axioms transfers this to `ρ'`, and the equivariant value on `Y_k` is then a sequence
by `CobordantSequence.equivariantValue_ne_none`.

## Main results

* `CobordantSequence.equivariantValue_comap_ne_none_of_isTestMorphism`: the pulled-back ideal
  `g^* ℐ'` is `T`-stable, the value of `𝓕` at each of its slice restrictions is a sequence, and its
  equivariant value on `Y_k` is a sequence.

## Implementation notes

* The stages `(W_k, T)` and `(Y_k, T)` are the last schemes `X` and `Y` of cobordant sequences
  `S` and `SY` of the same length `i`, with the actions `act`, `actY` of the torus of their index.
  Equivariance of `g` is a morphism `γ` of `k`-schemes with underlying morphism `g` intertwining
  the two actions.
* `T`-stability of an ideal `ℐ` is `ℐ.comap act = ℐ.comap pr`, as in `IsLogAction`.
* "Is a sequence" is `≠ none` for the values of `𝓕` and of `equivariantValue`.
* The hypothesis on the slice charts of `Y_k` is the defining conjunction of the class `𝒞` of
  `IsLogOrderReductionFunctor` for `(S', ι^* ρ'^* g^* ℐ', b)`.
* The base field is algebraically closed of characteristic `0` rather than `ℂ`, as for the base
  changes of cobordant sequences, which the base change case of `g` uses.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

section PullbackValueAux

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

open EvIso

variable {k : Type u} [Field k] {n : ℤ} {maxOrder : Bool} {F : FT k}

/-- Along a test morphism, the value is a sequence downstairs if it is upstairs. -/
private theorem pv_or2 (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W} (hC : CCl n maxOrder sB DB f DW 𝔞)
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g) {𝔟 : MarkedIdeal Y}
    (h𝔟 : (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y) = 𝔟) (hC' : CCl n maxOrder sB' DB' fY DY 𝔟)
    (hv : F sB DB f DW 𝔞 ≠ none) : F sB' DB' fY DY 𝔟 ≠ none := by
  subst h𝔟
  obtain ⟨⟨m, X, fX, DX, act, s, ⟨⟨S, l⟩, hl⟩⟩, hx⟩ := Option.ne_none_iff_exists'.mp hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, m', Z, fZ, DZ, actZ, t, S', l', hl', -, hv', -⟩ :=
    hF.2.2.1 sB DB f DW 𝔞 hC sB' DB' fY DY g hg hC' S l hl hx
  intro h
  exact Option.some_ne_none _ (hv'.symm.trans h)

/-- Along a smooth morphism, the value of `F` is a sequence downstairs if it is upstairs, with the
data of the target up to equality. -/
private theorem pv_or2_cast (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W} (hC : CCl n maxOrder sB DB f DW 𝔞)
    (g : Y ⟶ W) [Smooth g] {fY : Y ⟶ B} {DY : Y.IdealSheafData} (hf : g ≫ f = fY)
    (hD : (DW.comap g).radical = DY) {𝔟 : MarkedIdeal Y}
    (h𝔟 : (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y) = 𝔟) (hC' : CCl n maxOrder sB DB fY DY 𝔟)
    (hv : F sB DB f DW 𝔞 ≠ none) : F sB DB fY DY 𝔟 ≠ none := by
  subst hf hD
  exact pv_or2 hF hC (IsTestMorphism.of_smooth g) h𝔟 hC' hv

/-- Along a single étale surjective morphism, the value of `F` is a sequence upstairs if it is
downstairs, with the data of the source up to equality. -/
private theorem pv_or3_cast (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B S' Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S' ⟶ B}
    {DW : S'.IdealSheafData} {𝔞 : MarkedIdeal S'} (hC : CCl n maxOrder sB DB f DW 𝔞)
    (e : Z ⟶ S') [Etale e] [Surjective e] {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    (hf : e ≫ f = fZ) (hD : (DW.comap e).radical = DZ) {𝔟 : MarkedIdeal Z}
    (h𝔟 : (⟨𝔞.I.comap e, 𝔞.m⟩ : MarkedIdeal Z) = 𝔟) (hC' : CCl n maxOrder sB DB fZ DZ 𝔟)
    (hv : F sB DB fZ DZ 𝔟 ≠ none) : F sB DB f DW 𝔞 ≠ none := by
  subst hf hD h𝔟
  refine hF.2.2.2 sB DB f DW 𝔞 hC 1 (fun _ => Z) (fun _ => e) (fun _ => inferInstance)
    (fun w => ?_) (fun _ => hC') (fun _ => hv)
  obtain ⟨z, hz⟩ := (Surjective.surj (f := e)) w
  exact ⟨0, z, hz⟩

/-- If the value of `F` at the restriction of a stable ideal to a surjective slice chart is a
sequence, so is its value at the restriction to every slice chart (given that all restrictions
lie in the class). -/
private theorem pv_transfer (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {G : Over (Spec (.of k))} [GrpObj G]
    [ModObj G (Over.mk (fY ≫ sB'))] {𝔟 : MarkedIdeal Y}
    (hJ : 𝔟.I.comap (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB'))).left =
      𝔟.I.comap (snd G (Over.mk (fY ≫ sB'))).left)
    (hρ : ∀ ρ : SliceChart G sB' DB' fY DY, CCl n maxOrder sB' DB' ρ.fS ρ.DS (IRho ρ 𝔟))
    {ρ₁ : SliceChart G sB' DB' fY DY} (hs : Surjective ρ₁.ρ.left)
    (h₁ : F sB' DB' ρ₁.fS ρ₁.DS (IRho ρ₁ 𝔟) ≠ none) (ρ₂ : SliceChart G sB' DB' fY DY) :
    F sB' DB' ρ₂.fS ρ₂.DS (IRho ρ₂ 𝔟) ≠ none := by
  obtain ⟨⟨ρF, g, g', c, etg, etg', hgf, hg'f, hρF1, hpb, hD1, hD2, hsurj⟩⟩ :=
    EqvVal.exists_ovData ρ₁ ρ₂
  haveI : Etale g.left := etg
  haveI : Etale g'.left := etg'
  haveI : Smooth g.left := inferInstance
  haveI : Surjective g'.left := hsurj hs
  have hρF2 : ρF.ρ = EqvVal.Q2 c g' ≫ ρ₂.ρ := hρF1.trans hpb.w
  have hF1 : F sB' DB' ρF.fS ρF.DS (IRho ρF 𝔟) ≠ none :=
    pv_or2_cast hF (hρ ρ₁) g.left hgf hD1.symm (EqvVal.IRho_left ρ₁ ρF g hρF1 𝔟).symm
      (hρ ρF) h₁
  exact pv_or3_cast hF (hρ ρ₂) g'.left hg'f hD2.symm
    (EqvVal.IRho_right ρ₂ ρF g' c hρF2 𝔟 hJ).symm (hρ ρF) hF1

/-- The value of `F` at every slice restriction of the pull-back `g^* ℐ'` is a sequence, given a
surjective slice chart `ρ` of the source whose restriction has a sequence as value, and a
pulled-back chart `ρ_P` of the target covering it by a test morphism `g₁`. -/
private theorem pv_value (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {G : Over (Spec (.of k))} [GrpObj G]
    [ModObj G (Over.mk (f ≫ sB))] [ModObj G (Over.mk (fY ≫ sB'))]
    {𝔞 : MarkedIdeal W} {g : Y ⟶ W}
    (hJ : (𝔞.I.comap g).comap (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB'))).left =
      (𝔞.I.comap g).comap (snd G (Over.mk (fY ≫ sB'))).left)
    {ρ : SliceChart G sB DB f DW}
    (hρ : CCl n maxOrder sB DB ρ.fS ρ.DS (IRho ρ 𝔞) ∧ F sB DB ρ.fS ρ.DS (IRho ρ 𝔞) ≠ none)
    (ρP : SliceChart G sB' DB' fY DY) (g₁ : ρP.S ⟶ ρ.S)
    (hTM : IsTestMorphism sB DB ρ.fS ρ.DS sB' DB' ρP.fS ρP.DS g₁)
    (hideal : ∀ I : W.IdealSheafData,
      ((I.comap g).comap ρP.ρ.left).comap
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρP.fS ≫ sB') ⟶ G ⊗ Over.mk (ρP.fS ≫ sB')).left =
      ((I.comap ρ.ρ.left).comap
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ Over.mk (ρ.fS ≫ sB)).left).comap g₁)
    (hsurj : Surjective ρP.ρ.left)
    (hY : ∀ ρ' : SliceChart G sB' DB' fY DY,
      CCl n maxOrder sB' DB' ρ'.fS ρ'.DS (IRho ρ' ⟨𝔞.I.comap g, 𝔞.m⟩))
    (ρ' : SliceChart G sB' DB' fY DY) :
    F sB' DB' ρ'.fS ρ'.DS (IRho ρ' ⟨𝔞.I.comap g, 𝔞.m⟩) ≠ none := by
  have hI : IRho ρP ⟨𝔞.I.comap g, 𝔞.m⟩ = ⟨(IRho ρ 𝔞).I.comap g₁, (IRho ρ 𝔞).m⟩ := by
    show (⟨_, _⟩ : MarkedIdeal _) = ⟨_, _⟩
    rw [hideal 𝔞.I]
  have hP : F sB' DB' ρP.fS ρP.DS (IRho ρP ⟨𝔞.I.comap g, 𝔞.m⟩) ≠ none :=
    pv_or2 hF hρ.1 hTM hI.symm (hY ρP) hρ.2
  exact pv_transfer (𝔟 := ⟨𝔞.I.comap g, 𝔞.m⟩) hF hJ hY (ρ₁ := ρP) hsurj hP ρ'

/-- Equivariance of a morphism of `G`-objects transports stability of ideals. -/
private theorem pv_stable {S₀ : Scheme.{u}} {G : Over S₀} [MonObj G] {A A' : Over S₀}
    (a : ModObj G A) (a' : ModObj G A') (γ : A' ⟶ A)
    (hγ : a'.smul ≫ γ = (G ◁ γ) ≫ a.smul) {I : A.left.IdealSheafData}
    (hJ : I.comap a.smul.left = I.comap (snd G A).left) :
    (I.comap γ.left).comap a'.smul.left = (I.comap γ.left).comap (snd G A').left := by
  have e1 : a'.smul.left ≫ γ.left = (G ◁ γ).left ≫ a.smul.left := by
    have := congrArg Over.Hom.left hγ
    rwa [Over.comp_left, Over.comp_left] at this
  have e2 : (G ◁ γ).left ≫ (snd G A).left = (snd G A').left ≫ γ.left := by
    rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left]
  rw [← Scheme.IdealSheafData.comap_comp, e1, Scheme.IdealSheafData.comap_comp, hJ,
    ← Scheme.IdealSheafData.comap_comp, e2, Scheme.IdealSheafData.comap_comp]

end MMP

end PullbackValueAux

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **The equivariant value on a pulled-back stage is a sequence.** Let `F` be an order reduction
functor on `𝒞_n` (`maxOrder = false`) or `𝒞_n^max` (`maxOrder = true`) over an algebraically
closed field of characteristic zero. Let `S` be a cobordant sequence of length `i` ending at
`(X, D_X, f_X)` with the action `act` of `T_i`, and `𝔞 = (ℐ', b)` a `T_i`-stable marked ideal on
`X` whose equivariant value `F^{T_i}(X, 𝔞)` is a sequence. Let `SY` be a cobordant sequence of
length `i` over `(B', D_{B'})` ending at `(Y, D_Y, f_Y)` with the action `actY` of `T_i`, and
`g : Y ⟶ X` an equivariant test morphism such that for every slice chart `ρ : T_i × S' → Y`, with
`ι : x ↦ (1, x)`, the triple `(S', ι^* ρ^* g^* ℐ', b)` lies in `𝒞`. Then `g^* ℐ'` is
`T_i`-stable, `F(S', ι^* ρ^* g^* ℐ', b)` is a sequence for every such `ρ`, and the equivariant
value `F^{T_i}(Y, g^* ℐ', b)` is a sequence. -/
@[mmp "lem_tzn1_al_equivariant_pullback_value_defined"]
public theorem CobordantSequence.equivariantValue_comap_ne_none_of_isTestMorphism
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
    -- the cobordant sequence `S` on `W`, with last stage `(W_i, T_i) = (X, act)`
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX ≫ sB))}
    {s : Fin i → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW i X fX DX act s)
    -- the `T_i`-stable marked ideal `𝔞 = (ℐ', b)` on `X`
    (𝔞 : MarkedIdeal X)
    (hJ : 𝔞.I.comap act.smul.left = 𝔞.I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    -- the equivariant value `τ = F^{T_i}(X, 𝔞)` is a sequence
    (hτ : @equivariantValue k _ n maxOrder F B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ act 𝔞 ≠
      none)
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
    -- `(S', ι^* ρ^* g^* ℐ', b) ∈ 𝒞` for every slice chart `ρ` of `Y`
    (hρ : ∀ ρ : @SliceChart k _ B' Y (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
        (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _
        sB' DB' fY actY DY,
      IsSNCBase sB' DB' ∧ IsLogSmoothOver sB' DB' ρ.fS ρ.DS ∧
        (∀ (x : ρ.S) (c : ToroidalChartOverBase sB' DB' ρ.fS ρ.DS x),
          (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ 𝔞.m ∧
        (maxOrder = true → MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
          ⟨((𝔞.I.comap g).comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB') ⟶ _ ⊗ _).left, 𝔞.m⟩)) :
    -- `g^* ℐ'` is `T_i`-stable
    (𝔞.I.comap g).comap actY.smul.left =
        (𝔞.I.comap g).comap (snd _ (Over.mk (fY ≫ sB'))).left ∧
      -- the value of `F` at every slice restriction of `g^* ℐ'` is a sequence
      (∀ ρ : @SliceChart k _ B' Y (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
          (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _
          sB' DB' fY actY DY,
        F sB' DB' ρ.fS ρ.DS
          ⟨((𝔞.I.comap g).comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB') ⟶ _ ⊗ _).left, 𝔞.m⟩ ≠
          none) ∧
      -- the equivariant value `F^{T_i}(Y, g^* ℐ', b)` is a sequence
      @equivariantValue k _ n maxOrder F B' Y sB' DB' fY DY
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ actY
          ⟨𝔞.I.comap g, 𝔞.m⟩ ≠
        none := by
  obtain ⟨γ, hγl, hγ'⟩ := hγ
  have h1 : (𝔞.I.comap g).comap actY.smul.left =
      (𝔞.I.comap g).comap (snd _ (Over.mk (fY ≫ sB'))).left := by
    have := pv_stable act actY γ hγ' hJ
    rwa [hγl] at this
  obtain ⟨ρ₀, hs⟩ := CobordantSequence.exists_sliceChart_surjective S
  have hpull : ∃ (ρP : @SliceChart k _ B' Y (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
        (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _
        sB' DB' fY actY DY) (g₁ : ρP.S ⟶ ρ₀.S),
      IsTestMorphism sB DB ρ₀.fS ρ₀.DS sB' DB' ρP.fS ρP.DS g₁ ∧
      (∀ I : X.IdealSheafData, ((I.comap g).comap ρP.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρP.fS ≫ sB') ⟶ _ ⊗ _).left =
        ((I.comap ρ₀.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ₀.fS ≫ sB) ⟶ _ ⊗ _).left).comap g₁) ∧
      Surjective ρP.ρ.left := by
    letI : GrpObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X := torusGrp k i
    haveI : Smooth (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X.hom :=
      smooth_torusMon k i
    cases hg with
    | of_smooth _ =>
      obtain ⟨ρP, g₁, -, -, -, -, hsurjP, hideal, hTM, -⟩ :=
        SliceChart.exists_pullback_of_smooth g ⟨γ, hγl, hγ'⟩ ρ₀
      exact ⟨ρP, g₁.left, hTM, hideal, hsurjP hs⟩
    | of_isNormalizedBaseChange hβ h =>
      obtain ⟨S'', g₁, fS'', DS'', hS⟩ := exists_isNormalizedBaseChange_aux ρ₀.isLogSmoothOver hβ
      obtain ⟨γ₁, hlog, ρP, hét, hequiv, hfcomp, hbdry, hγ₁l, hρPγ, hsurjP, hideal, -⟩ :=
        SliceChart.exists_comap_of_isNormalizedBaseChange hβ ⟨torusGrp k i, rfl⟩ h
          (seq_isLogAction' SY) ⟨γ, hγl, hγ'⟩ ρ₀ hS
      exact ⟨⟨S'', fS'', DS'', hlog, ρP, hét, hequiv, hfcomp, hbdry⟩, g₁,
        IsTestMorphism.of_isNormalizedBaseChange hβ hS, hideal, hsurjP hs⟩
  obtain ⟨ρP, g₁, hTM, hideal, hsP⟩ := hpull
  letI : GrpObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X := torusGrp k i
  have hρX : EvIso.CCl n maxOrder sB DB ρ₀.fS ρ₀.DS (EvIso.IRho ρ₀ 𝔞) ∧
      F sB DB ρ₀.fS ρ₀.DS (EvIso.IRho ρ₀ 𝔞) ≠ none := by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hτ
    obtain ⟨m, V, fV, DV, actV, tV, ⟨⟨τ, lτ⟩, hl⟩⟩ := x
    exact (EvIso.value_spec hx).1 ρ₀
  have h2 : ∀ ρ : @SliceChart k _ B' Y (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
          (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _
          sB' DB' fY actY DY,
        F sB' DB' ρ.fS ρ.DS
          ⟨((𝔞.I.comap g).comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB') ⟶ _ ⊗ _).left, 𝔞.m⟩ ≠
          none :=
    fun ρ => pv_value hF h1 hρX ρP g₁ hTM hideal hsP (fun ρ => hρ ρ) ρ
  exact ⟨h1, h2, CobordantSequence.equivariantValue_ne_none hF SY ⟨𝔞.I.comap g, 𝔞.m⟩ h1
    (fun ρ => ⟨hρ ρ, h2 ρ⟩)⟩

end MMP

end
