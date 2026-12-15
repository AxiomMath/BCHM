module
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension

/-!
# Curable order reduction functors

Fix a field $k$, an integer $n$ and a boolean `maxOrder`. Let $\mathcal{C}$ be the class of data
$(B, D_B, f : W \to B, D_W, \mathcal{I}, a)$ such that $(B, D_B)$ is a strict normal crossings
base over $k$ (`IsSNCBase`), $(W, D_W)$ is log smooth over $(B, D_B)$ via $f$ (`IsLogSmoothOver`)
with all toroidal charts of relative log dimension at most $n$, and $(\mathcal{I}, a)$ is a marked
ideal on $W$ (`MarkedIdeal`) with $a \geq 1$ and, when `maxOrder` is true, of maximal log order. An
order reduction functor $F$ on $\mathcal{C}$ (`IsLogOrderReductionFunctor`) assigns to each member
of $\mathcal{C}$ either nothing or a labelled cobordant sequence (`CobordantSequence` with a
labelling satisfying `CobordantSequence.IsLabelling`). The functor $F$ is *curable* if for every
member $(B, D_B, f, D_W, \mathcal{I}, a)$ of $\mathcal{C}$ with $W$ quasi-projective over $k$ there
is a base modification $\beta : (B'', D'') \to (B, D_B)$ (`IsBaseModification`) such that, for
every normalized base change $(W'', D_{W''})$ of $(W, D_W)$ along $\beta$
(`IsNormalizedBaseChange`) with projection $g : W'' \to W$ and morphism $f'' : W'' \to B''$, the
data $(B'', D'', f'', D_{W''}, \mathcal{I} \mathcal{O}_{W''}, a)$ lies in $\mathcal{C}$ and $F$
assigns to it a labelled cobordant sequence.

## Main definitions

* `IsCurableLogOrderReductionFunctor`: an assignment $F$ of the shape of an order reduction functor
  is curable on $\mathcal{C}$, where maximal log order is required exactly when `maxOrder` is true.

## Implementation notes

* Curability is stated for an arbitrary assignment $F$ of the shape of
  `IsLogOrderReductionFunctor`; a *curable order reduction functor* is an assignment satisfying
  both `IsLogOrderReductionFunctor` and `IsCurableLogOrderReductionFunctor` for the same class
  $\mathcal{C}$.
* The base $B$ is a scheme with a structure morphism $B \to \operatorname{Spec} k$, the divisor
  $D_B$ is a `Mori.Divisor`, the divisor $D_W$ is an ideal sheaf
  (`AlgebraicGeometry.Scheme.IdealSheafData`), and the marked ideal $(\mathcal{I}, a)$ is a
  `MarkedIdeal`.
* Quasi-projectivity of $W$ over $k$ is quasi-projectivity of the composite morphism
  $W \to B \to \operatorname{Spec} k$: a morphism of finite type with a relatively ample invertible
  sheaf. $W$ need not be a variety.
* The normalized base change is determined only up to isomorphism, so curability quantifies over
  every normalized base change of $(W, D_W)$ along $\beta$. The pulled-back marked ideal
  $(\mathcal{I} \mathcal{O}_{W''}, a)$ is the preimage of $\mathcal{I}$ along $g$ with the same
  order $a$, and $F$ assigns a labelled cobordant sequence to the pulled-back data exactly when its
  value there is defined.
* The base $B''$ is a $k$-scheme via a structure morphism $B'' \to \operatorname{Spec} k$ supplied
  together with the base modification $\beta$.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The assignment `F` is *curable* on the class `C` of data `(B, D_B, f : W ⟶ B, D_W, ℐ, a)` such
that `(B, D_B)` is an SNC base over `k`, `W` is log smooth over `(B, D_B)` via `f` with all
toroidal charts of relative log dimension at most `n`, and the marked ideal `(ℐ, a)` on `W` has
`a ≥ 1` and, if `maxOrder = true`, maximal log order: for every member `(B, D_B, f, D_W, ℐ, a)` of
`C` with `W` quasi-projective over `k` there is a base modification `β : (B'', D'') ⟶ (B, D_B)`
such that for every normalized base change `(W'', D_{W''})` of `(W, D_W)` along `β`, with
projection `g : W'' ⟶ W` and morphism `f'' : W'' ⟶ B''`, the data
`(B'', D'', f'', D_{W''}, ℐ 𝒪_{W''}, a)` lies in `C` and its value under `F` is not `none`. -/
@[mmp "def_tzn1_al_curable"]
public def IsCurableLogOrderReductionFunctor (k : Type u) [Field k] (n : ℤ) (maxOrder : Bool)
    (F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})) : Prop :=
  let C : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W → Prop := fun sB DB f DW 𝔞 ↦
    IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : _) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (maxOrder = true → 𝔞.HasMaximalLogOrder f DW)
  ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W), C sB DB f DW 𝔞 → IsQuasiProjective (f ≫ sB) →
    ∃ (B'' : Scheme.{u}) (sB'' : B'' ⟶ Spec (.of k)) (D'' : Mori.Divisor B'') (β : B'' ⟶ B),
      IsBaseModification sB sB'' DB D'' β ∧
      ∀ (W'' : Scheme.{u}) (g : W'' ⟶ W) (f'' : W'' ⟶ B'') (DW'' : W''.IdealSheafData),
        IsNormalizedBaseChange f DW β D'' g f'' DW'' →
        C sB'' D'' f'' DW'' ⟨𝔞.I.comap g, 𝔞.m⟩ ∧ F sB'' D'' f'' DW'' ⟨𝔞.I.comap g, 𝔞.m⟩ ≠ none

end MMP

end
