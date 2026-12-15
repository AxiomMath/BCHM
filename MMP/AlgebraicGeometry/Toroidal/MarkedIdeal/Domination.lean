module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support

/-!
# Domination of marked ideals

Let `B` be a scheme over a field `k` with a divisor `D_B`, let `(W, D_W, f)` be a log smooth
`B`-scheme over `(B, D_B)` (`IsLogSmoothOver`), and let `𝔞 = (ℐ, a)`, `𝔟 = (𝒥, b)` be marked ideals
on `W` (`MarkedIdeal`). For a smooth morphism `g : W̃ → W`, the scheme `W̃` is a log smooth
`B`-scheme with structure morphism `f ∘ g` and boundary `g⁻¹(D_W)_red`, and `g^*𝒥 = 𝒥 𝒪_{W̃}`. One
writes `𝔞 ≼ 𝔟` if for every smooth `g : W̃ → W` and every `(g^*𝒥, b)`-admissible cobordant sequence
`σ` over `(B, D_B)` on `W̃` (`CobordantSequence`, `MarkedIdeal.IsAdmissible`), the sequence `σ` is
also `(g^*ℐ, a)`-admissible and `supp(σ^c(g^*ℐ, a)) ⊆ supp(σ^c(g^*𝒥, b))` (`MarkedIdeal.transform`,
`MarkedIdeal.logSupport`), the supports being taken on the last scheme of `σ`.

## Main definitions

* `MarkedIdeal.IsDominatedBy`: the relation `𝔞 ≼ 𝔟` between marked ideals on the `B`-scheme
  `(W, D_W, f)`.

## Implementation notes

* The pullback `g^*𝒥 = 𝒥 𝒪_{W̃}` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`, and the
  reduced preimage `g⁻¹(D_W)_red` of the boundary is the radical
  (`AlgebraicGeometry.Scheme.IdealSheafData.radical`) of the pullback of `D_W`. The pulled-back
  marked ideal keeps its marking.
* The test schemes `W̃` range over schemes in the same universe as `W`.
* Log smoothness of `(W, D_W, f)` is not part of the definition; a cobordant sequence on `W̃`
  already records that its first scheme is log smooth.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5.1
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.2
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- The marked ideal `𝔞 = (ℐ, a)` is *dominated* by `𝔟 = (𝒥, b)` on the `B`-scheme
`(W, D_W, f)`, written `𝔞 ≼ 𝔟`: for every smooth `g : W̃ ⟶ W` and every cobordant sequence `S`
on `(W̃, g⁻¹(D_W)_red, f ∘ g)` which is `(g^*𝒥, b)`-admissible, `S` is `(g^*ℐ, a)`-admissible and
the support of `S^c(g^*ℐ, a)` is contained in the support of `S^c(g^*𝒥, b)`. -/
@[mmp "def_tzn1_mk_domination"]
public def IsDominatedBy {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (𝔞 𝔟 : MarkedIdeal W) : Prop :=
  ∀ ⦃W' : Scheme.{u}⦄ (g : W' ⟶ W) [Smooth g] ⦃n : ℕ⦄ ⦃X : Scheme.{u}⦄ ⦃fX : X ⟶ B⦄
    ⦃DX : X.IdealSheafData⦄
    ⦃act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))⦄
    ⦃s : Fin n → Γ(X, ⊤)⦄
    (S : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical n X fX DX act s),
    IsAdmissible (⟨𝔟.I.comap g, 𝔟.m⟩ : MarkedIdeal W') S →
      IsAdmissible (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal W') S ∧
        (transform ⟨𝔞.I.comap g, 𝔞.m⟩ S).logSupport fX DX ⊆
          (transform ⟨𝔟.I.comap g, 𝔟.m⟩ S).logSupport fX DX

end MarkedIdeal

end MMP

end
