module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.GoodQuotient.Defs
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificBlowup
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificFamily
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.UntouchedLocus
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective

/-!
# Coarse data of a cobordant sequence

Let `(W_n, T_n) → ⋯ → (W_0, 1)` be a cobordant sequence (`CobordantSequence`) on a log smooth
`B`-scheme `(W_0, D_{W_0}, f_0)`, with composite `σ_{n,0} : W_n → W_0` of its blow-ups, structure
morphism `f = f_0 ∘ σ_{n,0}` of `W_n` and untouched locus `U ⊆ W_0`
(`CobordantSequence.untouchedLocus`). Let `Z ⊆ W_n` be a `T_n`-stable closed subscheme, with
inclusion `j : Z → W_n` and boundary `D_Z = (D_{W_n} ∩ Z)_red`. A *coarse datum* for `Z` is

1. a good quotient `π_n : W_n → Y_n` by `T_n` (`IsGoodQuotient`) and a projective morphism
   `ρ_n : Y_n → W_0` (`IsGrothendieckProjective`) with `ρ_n ∘ π_n = σ_{n,0}`, which is an
   isomorphism over `U`;
2. a closed immersion `ι : Y_Z → Y_n` and a good quotient `π_Z : Z → Y_Z` by `T_n` with
   `ι ∘ π_Z = π_n ∘ j`;
3. a torific family `l` for `Z` (`IsTorificFamily`), defining the torific blow-up
   `b : (Z^tor, D^tor, f ∘ j ∘ b) → Z` of `(Z, D_Z, f ∘ j)` for `π_Z` and `l` (`normalizedBlowUp`,
   `torificIdeal`, `torificBoundary`), together with an action of `T_n` on `Z^tor` for which `b` is
   equivariant;
4. a good quotient `π^tor : Z^tor → Y^tor` by `T_n` with `Y^tor` integral, and a projective
   morphism `p : Y^tor → Y_Z` with `p ∘ π^tor = π_Z ∘ b` which is an isomorphism over a dense open
   subset of `Y_Z`.

## Main definitions

* `CobordantSequence.CoarseDatum S M φ H`: the coarse data for the `T_n`-stable closed subscheme of
  `W_n` with ideal sheaf `H`, where `S` is the cobordant sequence and the torus `T_n` is identified
  with `Spec k[M]` by `φ`.

## Implementation notes

* Good quotients and torific families are notions for an action of a diagonalizable group
  `Spec k[M]`, while the torus `T_n` of a cobordant sequence is the iterated product `𝔾ₘ^n` of
  monoid objects of `Over (Spec k)`. The definition therefore takes an isomorphism of monoid
  objects `φ : Spec k[M] ≅ T_n` and the action of `Spec k[M]` on `W_n` obtained from that of `T_n`
  through `φ`.
* The closed subscheme `Z` is given by its ideal sheaf `H`, so that `Z = H.subscheme` and
  `j = H.subschemeι`. That `Z` is `T_n`-stable is recorded by an action of `Spec k[M]` on `Z` for
  which `j` is equivariant (`CategoryTheory.IsModHom`); as `j` is a monomorphism, this action is
  the restriction of the action on `W_n`. The boundary of `Z` is `D_Z = (D_{W_n}.comap j).radical`
  and its structure morphism is `j ≫ f`.
* The composite `σ_{n,0}` is computed by recursion on the sequence. "`ρ_n` is an isomorphism over
  `U`" is stated as: for every open `V ⊆ W_0` contained in `U`, the restriction `ρ_n⁻¹(V) → V` is
  an isomorphism; `U` is open, so this is the same.
* The torific family is a family `Fin m → M`; repetitions are allowed. The scheme `Z^tor` and the
  morphism `b` are those of `normalizedBlowUp` along `torificIdeal`, whose normalization needs
  every quasi-compact open of the blow-up to have finitely many irreducible components; this is the
  field `CobordantSequence.CoarseDatum.finite_irreducibleComponents`. The boundary `D^tor` and the
  structure morphism `b ≫ j ≫ f` of the torific blow-up are then determined, and `D^tor` is
  `torificBoundary` applied to `D_Z`.
* The definition does not assume that `W_0` is quasi-projective, nor that `Z` is an irreducible
  `B`-submanifold (`IsSubmanifoldOverBase`) on a dense open subset of which `T_n` acts freely.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*]
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A *coarse datum* for the `T_n`-stable closed subscheme `Z = H.subscheme` of the last scheme
`W_n = X` of the cobordant sequence `S` on `W`, where `T_n` is identified with `Spec k[M]` by `φ`,
`Spec k[M]` acts on `X` through `φ` and on `Z` compatibly with the inclusion `j = H.subschemeι`.
It consists of good quotients `π_n : X → Y_n` and `π_Z : Z → Y_Z`, a projective `ρ_n : Y_n → W`
with `π_n ≫ ρ_n = σ_{n,0}` which is an isomorphism over the untouched locus, a closed immersion
`ι : Y_Z → Y_n` with `π_Z ≫ ι = j ≫ π_n`, a torific family `l` for `Z` with an action of
`Spec k[M]` on the torific blow-up `b : Z^tor → Z` for which `b` is equivariant, a good quotient
`π^tor : Z^tor → Y^tor` with `Y^tor` integral, and a projective `p : Y^tor → Y_Z` with
`π^tor ≫ p = b ≫ π_Z` which is an isomorphism over a dense open subset of `Y_Z`. -/
@[mmp "def_tzn1_qt_coarse_datum"]
public structure CobordantSequence.CoarseDatum {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (M : Type u) [AddCommGroup M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul)
    (H : X.IdealSheafData)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))] : Type (u + 1) where
  /-- The quotient `Y_n` of `W_n`. -/
  Yn : Scheme.{u}
  /-- The good quotient `π_n : W_n → Y_n`. -/
  πn : X ⟶ Yn
  /-- The projective morphism `ρ_n : Y_n → W_0`. -/
  ρn : Yn ⟶ W
  /-- `π_n` is a good quotient of `W_n` by `T_n`. -/
  isGoodQuotient_πn : IsGoodQuotient (X := Over.mk (fX ≫ sB)) M πn
  /-- `ρ_n` is projective. -/
  isGrothendieckProjective_ρn : IsGrothendieckProjective ρn
  /-- `ρ_n ∘ π_n = σ_{n,0}`. -/
  πn_comp_ρn : πn ≫ ρn = CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
  /-- `ρ_n` is an isomorphism over every open subset of the untouched locus. -/
  isIso_ρn_restrict : ∀ V : W.Opens, (V : Set W) ⊆ S.untouchedLocus → IsIso (ρn ∣_ V)
  /-- The quotient `Y_Z` of `Z`. -/
  YZ : Scheme.{u}
  /-- The closed immersion `ι : Y_Z → Y_n`. -/
  ι : YZ ⟶ Yn
  /-- `ι` is a closed immersion. -/
  isClosedImmersion_ι : IsClosedImmersion ι
  /-- The good quotient `π_Z : Z → Y_Z`. -/
  πZ : H.subscheme ⟶ YZ
  /-- `π_Z` is a good quotient of `Z` by `T_n`. -/
  isGoodQuotient_πZ : IsGoodQuotient (X := Over.mk (H.subschemeι ≫ fX ≫ sB)) M πZ
  /-- `ι ∘ π_Z = π_n ∘ j`. -/
  πZ_comp_ι : πZ ≫ ι = H.subschemeι ≫ πn
  /-- The length of the torific family. -/
  m : ℕ
  /-- The torific family `l = (l_1, …, l_m)`. -/
  l : Fin m → M
  /-- `l` is a torific family for `Z`. -/
  isTorificFamily : IsTorificFamily (Over.mk (H.subschemeι ≫ fX ≫ sB)) l
  /-- The blow-up along the torific ideal can be normalized. -/
  finite_irreducibleComponents :
    ∀ U : (blowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) πZ l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) πZ l))) →
        (irreducibleComponents U).Finite
  /-- The action of `T_n` on `Z^tor`. -/
  actTor : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (Over.mk (normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) πZ l)
      finite_irreducibleComponents ≫ H.subschemeι ≫ fX ≫ sB))
  /-- The torific blow-up `b : Z^tor → Z` is equivariant. -/
  isModHom_b : letI := actTor
    IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) πZ l)
          finite_irreducibleComponents) rfl :
        Over.mk (normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) πZ l)
          finite_irreducibleComponents ≫ H.subschemeι ≫ fX ≫ sB) ⟶
          Over.mk (H.subschemeι ≫ fX ≫ sB))
  /-- The quotient `Y^tor` of `Z^tor`. -/
  Ytor : Scheme.{u}
  /-- The good quotient `π^tor : Z^tor → Y^tor`. -/
  πtor : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
    (blowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) πZ l))
    finite_irreducibleComponents ⟶ Ytor
  /-- `π^tor` is a good quotient of `Z^tor` by `T_n`. -/
  isGoodQuotient_πtor : letI := actTor
    IsGoodQuotient (X := Over.mk (normalizedBlowUp
      (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) πZ l)
        finite_irreducibleComponents ≫ H.subschemeι ≫ fX ≫ sB)) M πtor
  /-- `Y^tor` is integral. -/
  isIntegral_Ytor : IsIntegral Ytor
  /-- The projective morphism `p : Y^tor → Y_Z`. -/
  p : Ytor ⟶ YZ
  /-- `p` is projective. -/
  isGrothendieckProjective_p : IsGrothendieckProjective p
  /-- `p ∘ π^tor = π_Z ∘ b`. -/
  πtor_comp_p : πtor ≫ p = normalizedBlowUp
    (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) πZ l) finite_irreducibleComponents ≫ πZ
  /-- `p` is an isomorphism over a dense open subset of `Y_Z`. -/
  exists_isIso_p_restrict : ∃ O : YZ.Opens, Dense (O : Set YZ) ∧ IsIso (p ∣_ O)

end MMP

end
