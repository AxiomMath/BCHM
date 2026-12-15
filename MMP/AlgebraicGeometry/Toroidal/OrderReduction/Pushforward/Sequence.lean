module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforward
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs

/-!
# The pushforward of a cobordant sequence from a submanifold

Let `B` be a scheme over a field, with a divisor `D_B`. Let `(W, D_W, f)` be a log smooth
`B`-scheme (`IsLogSmoothOver`), let `H ⊆ W` be a `B`-submanifold of codimension `1`
(`IsSubmanifoldOverBase`) with inclusion `i : H → W`, boundary `D_H = (D_W ∩ H)_red` and structure
morphism `f|_H`, and let `τ = (H_k, T_k, (K^H_k)^{1/d_k}, λ_k)_{k<n}` be a labelled cobordant
sequence on `(H, D_H, f|_H)` (`CobordantSequence.IsLabelling`), with stages `H_k`, tori `T_k`
acting on them, centres `(K^H_k)^{1/d_k}` and labels `λ_k`. The *pushforward* `i_*τ` is the
labelled sequence on `W` with stages `W_k`, closed subschemes `H'_k ⊆ W_k` and isomorphisms
`H'_k ≅ H_k` built recursively: `W_0 = W`, `H'_0 = H`; the `k`-th centre is `(K_k, d_k)` with
`K_k = J_{d_k}(K', d_k)` (`weightedSectionIdeal`) for a pushforward `(K', d_k)`
(`IsCentrePushforward`) of `(K^H_k, d_k)` along `H'_k ≅ H_k`, with label `λ_k`; `W_{k+1}` is the
cobordant blow-up (`IsCobordantBlowup`) of `W_k` along it with the lifted action
(`liftedCoaction`), and `H'_{k+1}` is the strict transform of `H'_k` (`cobordantStrictTransform`),
identified with `H_{k+1}` through the isomorphism of Rees algebras over `H'_k ≅ H_k`, the
restriction of `A(K_k^{1/d_k})` to `H'_k` being `A((K^H_k)^{1/d_k})` (`weightedReesAlgebra`). The
pushforward is *defined* if at each step a pushforward `K'` exists, `K_k` and its ideals of
sections are `T_k`-stable, and `A(K_k^{1/d_k})` restricts to `A((K^H_k)^{1/d_k})` on `H'_k`.

## Main definitions

* `CobordantSequence.IsPushforward H τ S H' e`: the cobordant sequence `S` on `W` is the
  pushforward of the cobordant sequence `τ` on the closed subscheme cut out by `H`, `H'` is the
  closed subscheme of the last stage of `S` obtained from `H` by successive strict transforms, and
  `e : H' ≅ H_n` is its identification with the last stage of `τ`.

## Implementation notes

* The construction involves the choice of the pushforwards `K'` and of the cobordant blow-ups, so
  it is a relation, an inductive predicate following the constructors `nil` and `snoc` of both
  `CobordantSequence`s simultaneously. The pushforward `i_*τ` is defined exactly when
  `IsPushforward H τ S H' e` holds for some `S`, `H'` and `e`.
* The labels of `i_*τ` are those of `τ`, so the pushforward of the labelled sequence `(τ, λ)` is
  `(S, λ)`; the relation is between the underlying cobordant sequences.
* `T_k`-stability of `K_k` and of its ideals of sections, and the fact that `W_{k+1}` is the
  cobordant blow-up of `W_k` along `K_k^{1/d_k}` with the lifted action, are the fields of
  `CobordantSequence.snoc` for `S`.
* The restriction of the Rees algebra `A(K_k^{1/d_k}) = ⨁_m J_m(K_k, d_k) s^{-m}`, with `s` the
  exceptional coordinate, to `H'_k` is the graded algebra `⨁_m J_m(K_k, d_k) 𝒪_{H'_k} s^{-m}`, so
  the condition that it is `A((K^H_k)^{1/d_k})` transported along `e : H'_k ≅ H_k` is the equality
  of ideal sheaves `J_m(K_k, d_k) 𝒪_{H'_k} = e^* J_m(K^H_k, d_k)` for every `m ∈ ℤ`.
* The identification `e' : H'_{k+1} ≅ H_{k+1}` induced by the isomorphism of Rees algebras is
  recorded by its two defining properties: it lies over `e : H'_k ≅ H_k`, through the restriction
  `g : H'_{k+1} → H'_k` of the blow-up `W_{k+1} → W_k`, and it matches the exceptional
  coordinates `s` of the two blow-ups. That `e'` is an isomorphism of log smooth `B`-schemes,
  boundaries included, and that it is equivariant, are not part of the definition.
* The relation is defined for any closed subscheme `H ⊆ W`; it does not assume that `H` is a
  `B`-submanifold of codimension `1`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The cobordant sequence `S` on `(W, D_W, f)` is the *pushforward* `i_*τ` of the cobordant
sequence `τ` on the closed subscheme `(H, (D_W ∩ H)_red, f|_H)` cut out by `H`, with inclusion
`i : H → W`, with `H'` the closed subscheme of the last stage of `S` obtained from `H` by
successive strict transforms and `e : H' ≅ H_n` its identification with the last stage of `τ`. At
each step the centre of `S` is `K_k = J_{d_k}(K', d_k)` for a pushforward `(K', d_k)` of the centre
`(K^H_k, d_k)` of `τ` along `H'_k ≅ H_k`, the Rees algebra of `K_k^{1/d_k}` restricts to that of
`(K^H_k)^{1/d_k}`, and `H'_{k+1}` is identified with `H_{k+1}` over `H'_k ≅ H_k`, compatibly with
the exceptional coordinates. The pushforward of a labelled sequence `(τ, λ)` is `(S, λ)`. -/
@[mmp "def_tzn1_al_pushforward_sequence"]
public inductive CobordantSequence.IsPushforward {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (H : W.IdealSheafData) :
    {n : ℕ} → {X : Scheme.{u}} → {fX : X ⟶ B} → {DX : X.IdealSheafData} →
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))} →
    {sX : Fin n → Γ(X, ⊤)} →
    CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX actX sX →
    {Y : Scheme.{u}} → {fY : Y ⟶ B} → {DY : Y.IdealSheafData} →
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))} →
    {sY : Fin n → Γ(Y, ⊤)} →
    CobordantSequence sB DB f DW n Y fY DY actY sY →
    (H' : Y.IdealSheafData) → (H'.subscheme ≅ X) → Prop
  /-- The empty sequence on `W` is the pushforward of the empty sequence on `H`, with `H'_0 = H`
  identified with itself. -/
  | nil (hH : IsLogSmoothOver sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical)
      (hW : IsLogSmoothOver sB DB f DW) :
      IsPushforward H (.nil hH) (.nil hW) H (Iso.refl _)
  /-- If `S` is the pushforward of `τ`, with `e : H' ≅ H_n`, and `τ` is extended by the cobordant
  blow-up `σ_H : X' ⟶ X` along `(K^H)^{1/d}`, then `S` extended by the cobordant blow-up
  `σ_W : Y' ⟶ Y` along `J_d(K', d)^{1/d}`, for a pushforward `(K', d)` of `(e^* K^H, d)` whose
  Rees algebra restricts to that of `(K^H)^{1/d}`, is the pushforward of the extended `τ`, with the
  strict transform of `H'` identified with `X'` by an isomorphism `e'` lying over `e` and matching
  the exceptional coordinates. -/
  | snoc {n X fX DX actX sX τ Y fY DY actY sY S H' e}
      (h : IsPushforward (n := n) (X := X) (fX := fX) (DX := DX) (actX := actX) (sX := sX)
        (Y := Y) (fY := fY) (DY := DY) (actY := actY) (sY := sY) H τ S H' e)
      {KH : X.IdealSheafData} {d : ℕ} {hKH comapKH comapJH} {X' : Scheme.{u}} {σH : X' ⟶ X}
      {sH : Γ(X', ⊤)} {actX' hcbH smulσH smulsH hX' hactX'}
      (K' : Y.IdealSheafData) (hK' : IsCentrePushforward sB DB fY DY H' (KH.comap e.hom) K' d)
      {hK comapK comapJ} {Y' : Scheme.{u}} {σW : Y' ⟶ Y} {sW : Γ(Y', ⊤)}
      {actY' hcbW smulσW smulsW hY' hactY'}
      (restrict : ∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
        H'.subschemeι = (weightedSectionIdeal KH d i).comap e.hom)
      (e' : (cobordantStrictTransform σW sW H').subscheme ≅ X')
      (g : (cobordantStrictTransform σW sW H').subscheme ⟶ H'.subscheme)
      (hg : g ≫ H'.subschemeι = (cobordantStrictTransform σW sW H').subschemeι ≫ σW)
      (he' : e'.hom ≫ σH = g ≫ e.hom)
      (hs : e'.hom.appTop sH = (cobordantStrictTransform σW sW H').subschemeι.appTop sW) :
      IsPushforward H
        (τ.snoc KH d hKH comapKH comapJH σH sH actX' hcbH smulσH smulsH hX' hactX')
        (S.snoc (weightedSectionIdeal K' d d) d hK comapK comapJ σW sW actY' hcbW
          smulσW smulsW hY' hactY')
        (cobordantStrictTransform σW sW H') e'

end MMP

end
