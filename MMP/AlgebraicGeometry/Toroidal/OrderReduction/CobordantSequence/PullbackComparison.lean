module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs

/-!
# Pullback comparisons of cobordant sequences

Let `k` be a field, `𝔾ₘ = Spec k[λ, λ⁻¹]` the multiplicative group over `k`, and `B` a `k`-scheme
with structure morphism `s_B : B → Spec k` and a divisor `D_B`. Let `(W, D_W, f)` be a log smooth
`B`-scheme (`IsLogSmoothOver`) with boundary `D_W` and structure morphism `f : W → B`, and let `S`
be a cobordant sequence (`CobordantSequence`) of length `n` on `W`: a chain of blow-ups
`X = W_n → ⋯ → W_0 = W` with tori `T_i = 𝔾ₘ^i` acting on `W_i`, ending at `(X, D_X, f_X)`. Let
`g : Y → W` be a morphism, `Y` carrying the boundary `g⁻¹(D_W)_red` and the morphism
`f ∘ g : Y → B`, and let `S'` be a cobordant sequence of length `m` on `Y` ending at
`(Z, D_Z, f_Z)`, with torus `T^Y = 𝔾ₘ^m` acting on `Z`, together with a morphism `h : Z → X`. Let
`π^Y : Z → Y` be the composite of the blow-ups of `S'`, and `P = Y ×_W X` the fibre product, with
projections `p : P → Y`, `q : P → X` and boundary `D_P = q⁻¹(D_X)_red`.

For `e : ℕ`, a *comparison with `e` free factors* is a triple `(κ, δ, α)` of monoid homomorphisms
`κ : T^Y → T_n` and `δ : 𝔾ₘ^e → T_n` such that `T^Y × 𝔾ₘ^e → T_n`, `(t, u) ↦ κ(t) δ(u)`, is an
isomorphism, and an isomorphism `α : Z × 𝔾ₘ^e ≅ P`, such that, for the first projection
`pr₁ : Z × 𝔾ₘ^e → Z` and with `·` denoting the torus actions,

* `h(t · z) = κ(t) · h(z)` on `T^Y × Z`;
* `p ∘ α = π^Y ∘ pr₁`;
* `q(α(z, u)) = δ(u) · h(z)` on `Z × 𝔾ₘ^e`;
* `α⁻¹(D_P) = pr₁⁻¹(D_Z)`.

## Main definitions

* `CobordantSequence.PullbackComparison`: the comparisons with `e` free factors between a cobordant
  sequence `S'` on `Y` with a morphism `h` to the last stage `X` of `S`, and the fibre product
  `P = Y ×_W X`.

## Implementation notes

* Products and tori are taken in `Over (Spec k)`: `𝔾ₘ^j` is the `j`-fold monoidal power of the
  monoid object `𝔾ₘ = Spec k[λ, λ⁻¹]`, so `T_n`, `T^Y` and `𝔾ₘ^e` are monoid objects, `Z × 𝔾ₘ^e`
  is `(Over.mk (f_Z ≫ s_B) ⊗ 𝔾ₘ^e).left`, and the actions are `CategoryTheory.ModObj.smul`.
  Equalities of points are equalities of morphisms.
* To view `h` as a morphism over `Spec k`, `CobordantSequence.PullbackComparison` records that `h`
  lies over `B`, `h ≫ f_X = f_Z`.
* `CobordantSequence.PullbackComparison` is defined for any cobordant sequence `S'` on `Y`, any
  `h : Z ⟶ X` and any morphism `g`; in particular `g` is not assumed to be smooth.
* The fibre product `P = Y ×_W X` is any pullback square (`CategoryTheory.IsPullback`) of the
  composite `X ⟶ W` of the blow-ups of `S` and of `g`. Closed subschemes are ideal sheaves, and
  preimages are `AlgebraicGeometry.Scheme.IdealSheafData.comap`, so `D_P` is
  `(D_X.comap q).radical`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*],
  arXiv:2007.13846
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A *comparison with `e` free factors* between the cobordant sequence `S'` on
`(Y, g⁻¹(D_W)_red, g ≫ f)`, ending at `Z` with torus `T^Y = 𝔾ₘ^m` and with a morphism
`h : Z ⟶ X` to the last stage `X = W_n` of the cobordant sequence `S` on `W`, and the fibre product
`P = Y ×_W X` (a pullback square, with projections `q : P ⟶ X`, `p : P ⟶ Y`): monoid morphisms
`κ : T^Y ⟶ T_n`, `δ : 𝔾ₘ^e ⟶ T_n` with `(t, u) ↦ κ(t) δ(u)` an isomorphism `T^Y × 𝔾ₘ^e ≅ T_n`,
and an isomorphism `α : Z × 𝔾ₘ^e ≅ P`, such that `h` is `κ`-equivariant, `p ∘ α = π^Y ∘ pr₁` for
the composite `π^Y : Z ⟶ Y` of the blow-ups of `S'`, `q (α (z, u)) = δ(u) · h(z)`, and
`α⁻¹(D_P) = pr₁⁻¹(D_Z)` for `D_P = q⁻¹(D_X)_red`. -/
@[mmp "def_tzn1_al_pullback_comparison"]
public structure CobordantSequence.PullbackComparison {k : Type u} [Field k]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (g : Y ⟶ W)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    (S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t)
    (h : Z ⟶ X) {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    (_hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g)
    (e : ℕ) : Type u where
  /-- The morphism `h` lies over `B`, so that it is a morphism of `k`-schemes. -/
  comp_fX : h ≫ fX = fZ
  /-- The homomorphism `κ : T^Y ⟶ T_n`. -/
  κ : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X ⟶
    (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
  /-- The homomorphism `δ : 𝔾ₘ^e ⟶ T_n`. -/
  δ : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⟶
    (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
  /-- The isomorphism `α : Z × 𝔾ₘ^e ≅ P`. -/
  α : (Over.mk (fZ ≫ sB) ⊗ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ≅ P
  /-- `κ` is a homomorphism. -/
  isMonHom_κ : IsMonHom κ
  /-- `δ` is a homomorphism. -/
  isMonHom_δ : IsMonHom δ
  /-- `T^Y × 𝔾ₘ^e ⟶ T_n`, `(t, u) ↦ κ(t) δ(u)`, is an isomorphism. -/
  isIso_mul : IsIso ((κ ⊗ₘ δ) ≫ MonObj.mul)
  /-- `h` is `κ`-equivariant: `h(t · z) = κ(t) · h(z)`. -/
  smul_comp_h : actZ.smul ≫ Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h
      (by simp [← comp_fX]) =
    (κ ⊗ₘ Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h
      (by simp [← comp_fX])) ≫ act.smul
  /-- `p ∘ α = π^Y ∘ pr₁`, `π^Y : Z ⟶ Y` the composite of the blow-ups of `S'`. -/
  hom_comp_p : α.hom ≫ p = (fst (Over.mk (fZ ≫ sB))
    (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ≫
    CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Y)
      (fun _ ↦ 𝟙 Y) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S'
  /-- `q (α (z, u)) = δ(u) · h(z)`. -/
  hom_comp_q : α.hom ≫ q =
    (lift (snd (Over.mk (fZ ≫ sB)) _ ≫ δ) (fst (Over.mk (fZ ≫ sB)) _ ≫
      Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h (by simp [← comp_fX])) ≫
        act.smul).left
  /-- `α⁻¹(D_P) = pr₁⁻¹(D_Z)`, with `D_P = q⁻¹(D_X)_red`. -/
  comap_boundary : (DX.comap q).radical.comap α.hom = DZ.comap (fst (Over.mk (fZ ≫ sB))
    (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left

end MMP

end
