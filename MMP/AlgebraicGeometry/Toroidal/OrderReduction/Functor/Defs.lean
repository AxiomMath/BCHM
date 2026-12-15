module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Order reduction functors

Let `n ≥ -1` be an integer. The class `𝒞_n` consists of the triples `(W, ℐ, a)` where `W` is a log
smooth `B`-scheme over some SNC base `(B, D_B)` (`IsSNCBase`, `IsLogSmoothOver`) all of whose
toroidal charts have relative logarithmic dimension at most `n`
(`ToroidalChartOverBase.relativeLogDimension`) and `(ℐ, a)` is a marked ideal on `W`
(`MarkedIdeal`) with `a ≥ 1`; the subclass `𝒞_n^max ⊆ 𝒞_n` consists of the triples whose marked
ideal has maximal order (`MarkedIdeal.HasMaximalLogOrder`). For `𝒞` equal to `𝒞_n` or `𝒞_n^max`, an
*order reduction functor on `𝒞`* assigns to every `(W, ℐ, a) ∈ 𝒞` either `fail` or a labelled
cobordant sequence on `W` (`CobordantSequence.IsLabelling`), subject to conditions (OR0)–(OR3):

* (OR0) if `supp(ℐ, a) = ∅` (`MarkedIdeal.logSupport`), the value at `(W, ℐ, a)` is the empty
  sequence;
* (OR1) a value which is a sequence is an order reduction of `(ℐ, a)`
  (`MarkedIdeal.IsOrderReduction`);
* (OR2) if `g : Y ⟶ W` is a test morphism (`IsTestMorphism`) with `(Y, g^*ℐ, a) ∈ 𝒞` and the value
  `σ` at `(W, ℐ, a)` is a sequence, then the reduced pullback `g^*σ` is defined
  (`CobordantSequence.IsReducedPullback`) and the value at `(Y, g^*ℐ, a)` is a sequence equal to
  `g^*σ` as a labelled sequence;
* (OR3) if `g_1, …, g_r : Y_j ⟶ W` are étale and jointly surjective, with `(Y_j, g_j^*ℐ, a) ∈ 𝒞`,
  and every value at `(Y_j, g_j^*ℐ, a)` is a sequence, then the value at `(W, ℐ, a)` is a
  sequence.

An *order reduction functor in relative logarithmic dimension `≤ n`* is an order reduction functor
on `𝒞_n`.

## Main definitions

* `IsLogOrderReductionFunctor k n maxOrder F`: the assignment `F` is an order reduction functor on
  `𝒞_n` (if `maxOrder = false`) or on `𝒞_n^max` (if `maxOrder = true`), over the base field `k`.

## Implementation notes

* The assignment `F` is total: `F` has a value at every marked ideal on every scheme `W` with a
  morphism `f : W ⟶ B` to a `k`-scheme `B`, a divisor `D_B` on `B` and a boundary `D_W` on `W`.
  The conditions (OR0)–(OR3) only concern the values of `F` at triples in `𝒞`.
* The value `fail` is `none`, and a labelled cobordant sequence on `W` is the dependent tuple
  `⟨m, X, f_X, D_X, act, s, (S, λ)⟩` of a cobordant sequence `S` of length `m` on `W` ending at
  `(X, D_X, f_X)`, with torus action `act` and exceptional coordinates `s`, together with a
  labelling `λ` of `S`. The empty sequence is `CobordantSequence.nil`, of length `0`.
* The equality `F(Y, g^*ℐ, a) = g^*σ` of (OR2) is the equality of labelled sequences: some reduced
  pullback `(T, λ_T)` of `σ` along `g` (`CobordantSequence.IsReducedPullback`, with last morphism
  `h`) exists, and the value `(S', λ')` at `(Y, g^*ℐ, a)` is *equal to `(T, λ_T)` through* some
  `ψ`: `S'` has the length of `T`, `λ' = λ_T`, and for each `i` there is an isomorphism `ψ_i` from
  the `i`-th stage of `S'` to the `i`-th stage of `T`, compatible with `ψ_{i-1}` and the blow-up
  morphisms and matching the exceptional coordinates, with `ψ_i^* J_e(K_i, d_i) = J_e(K'_i, d'_i)`
  for the ideals of sections of the centres (`weightedSectionIdeal`). Equality through `ψ` is
  written out by the recursor of `CobordantSequence`. A reduced pullback keeps the centres
  `(K_i 𝒪_{Y^{(i)}}, d_i)` literally, while a value of `F` determines each centre `(K, d)` only up
  to the ideals of sections `J_e(K, d)` (both `(K, d)` and `(K², 2d)` may occur), so the equality
  with `g^*σ` is only asked up to ideals of sections.
* The pullback `g^*(ℐ, a)` is `(ℐ 𝒪_Y, a) = ⟨ℐ.comap g, a⟩`. In (OR3) the scheme `Y_j` is a
  `B`-scheme via `f ∘ g_j` with boundary `g_j⁻¹(D_W)_red` (`(DW.comap (g j)).radical`).
* The integer `n` is arbitrary; for `n < 0` the class `𝒞_n` contains only the empty schemes, since
  relative logarithmic dimensions are natural numbers and every point of a log smooth scheme has a
  chart. The base field `k` is an arbitrary field, not necessarily `ℂ`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- `F` is an *order reduction functor* on the class `𝒞 = 𝒞_n` of triples `(W, ℐ, a)` with `W` a
log smooth `B`-scheme over an SNC base `(B, D_B)` all of whose toroidal charts have relative
logarithmic dimension `≤ n` and `(ℐ, a)` a marked ideal on `W` with `a ≥ 1` (if
`maxOrder = false`), resp. on the subclass `𝒞 = 𝒞_n^max` of triples with `(ℐ, a)` of maximal order
(if `maxOrder = true`). The value of `F` at `(W, ℐ, a)` is `none` (`fail`) or a labelled cobordant
sequence on `W`, and:
(OR0) if `supp(ℐ, a) = ∅`, then `F(W, ℐ, a)` is the empty sequence;
(OR1) if `F(W, ℐ, a)` is a sequence, then that sequence is an order reduction of `(ℐ, a)`;
(OR2) if `g : Y ⟶ W` is a test morphism with `(Y, g^*ℐ, a) ∈ 𝒞` and `F(W, ℐ, a) = σ` is a sequence,
then a reduced pullback `g^*σ` is defined and `F(Y, g^*ℐ, a)` is a sequence equal to `g^*σ` (same
length and labels, and, through isomorphisms of the stages, the same ideals of sections of the
centres);
(OR3) if `g_j : Y_j ⟶ W` (`j < r`) are étale and jointly surjective with `(Y_j, g_j^*ℐ, a) ∈ 𝒞` and
every `F(Y_j, g_j^*ℐ, a)` is a sequence, then `F(W, ℐ, a)` is a sequence. -/
@[mmp "def_tzn1_al_order_reduction_functor"]
public def IsLogOrderReductionFunctor (k : Type u) [Field k] (n : ℤ) (maxOrder : Bool)
    (F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})) : Prop :=
  -- the class `𝒞_n`, resp. `𝒞_n^max`
  let C : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W → Prop := fun sB DB f DW 𝔞 ↦
    IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : _) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (maxOrder = true → 𝔞.HasMaximalLogOrder f DW)
  -- (OR0)
  (∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W) (h𝔞 : C sB DB f DW 𝔞),
      𝔞.logSupport f DW = ∅ →
      F sB DB f DW 𝔞 = some ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
        ⟨(.nil h𝔞.2.1, Fin.elim0), .nil h𝔞.2.1⟩⟩) ∧
  -- (OR1)
  (∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W), C sB DB f DW 𝔞 →
      ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData} {act} {s}
        (S : CobordantSequence sB DB f DW m X fX DX act s) (l : Fin m → Label)
        (hl : S.IsLabelling l),
        F sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩ → 𝔞.IsOrderReduction S) ∧
  -- (OR2)
  (∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W), C sB DB f DW 𝔞 →
      ∀ {B' Y : Scheme.{u}} (sB' : B' ⟶ Spec (.of k)) (DB' : Mori.Divisor B') (fY : Y ⟶ B')
        (DY : Y.IdealSheafData) (g : Y ⟶ W), IsTestMorphism sB DB f DW sB' DB' fY DY g →
        C sB' DB' fY DY ⟨𝔞.I.comap g, 𝔞.m⟩ →
      ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData} {act} {s}
        (S : CobordantSequence sB DB f DW m X fX DX act s) (l : Fin m → Label)
        (hl : S.IsLabelling l),
        F sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩ →
        -- a reduced pullback `(T, lT) = g^*σ`, with last morphism `h`
        ∃ (mT : ℕ) (ZT : Scheme.{u}) (fZT : ZT ⟶ B') (DZT : ZT.IdealSheafData)
          (actT : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mT).X
            (Over.mk (fZT ≫ sB')))
          (tT : Fin mT → Γ(ZT, ⊤)) (T : CobordantSequence sB' DB' fY DY mT ZT fZT DZT actT tT)
          (lT : Fin mT → Label) (h : ZT ⟶ X),
          CobordantSequence.IsReducedPullback g S l T lT h ∧
          -- the value `(S', l')` at `(Y, g^*ℐ, a)`, equal to `(T, lT)` through `ψ`
          ∃ (m' : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
            (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
              (Over.mk (fZ ≫ sB')))
            (t : Fin m' → Γ(Z, ⊤)) (S' : CobordantSequence sB' DB' fY DY m' Z fZ DZ actZ t)
            (l' : Fin m' → Label) (hl' : S'.IsLabelling l') (ψ : Z ⟶ ZT),
            F sB' DB' fY DY ⟨𝔞.I.comap g, 𝔞.m⟩ = some ⟨m', Z, fZ, DZ, actZ, t, ⟨(S', l'), hl'⟩⟩ ∧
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
              T lT m' Z fZ DZ actZ t S' l' ψ) ∧
  -- (OR3)
  (∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W), C sB DB f DW 𝔞 →
      ∀ (r : ℕ) (Y : Fin r → Scheme.{u}) (g : ∀ j, Y j ⟶ W), (∀ j, Etale (g j)) →
        (∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w) →
        (∀ j, C sB DB (g j ≫ f) (DW.comap (g j)).radical ⟨𝔞.I.comap (g j), 𝔞.m⟩) →
        (∀ j, F sB DB (g j ≫ f) (DW.comap (g j)).radical ⟨𝔞.I.comap (g j), 𝔞.m⟩ ≠ none) →
        F sB DB f DW 𝔞 ≠ none)

end MMP

end
