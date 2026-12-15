module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebra
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesVertexIdeal

/-!
# Cobordant blow-ups

Let `k` be a field and `W` a `k`-scheme. The *cobordant blow-up* of `W` along a weighted ideal
sheaf `J` on `W` is the `k`-scheme `W'` with an action of the multiplicative group `𝔾ₘ` over `k`
obtained from the relative spectrum `Spec_W A(J)` of the `ℤ`-graded Rees algebra `A(J)` of `J` by
removing the vertex `V_+(J)`, the closed subscheme cut out by the elements of positive degree of
`A(J)`.

Concretely, let `p : W ⟶ Spec k` be the structure morphism of `W`, let `K ⊆ 𝒪_W` be an ideal sheaf
and `d` a natural number, and write `J = K^{1/d}`. For `e ∈ ℤ` let `J_e ⊆ 𝒪_W` be the ideal sheaf
of sections `g` with `g^d` integral over `K^e`, the sections of weight `e` of `J`
(`weightedSectionIdeal`). Let `s` be an indeterminate of degree `-1`. The Rees algebra of `J` is
the `ℤ`-graded algebra `A(J) = ⨁_{e ∈ ℤ} J_e s^{-e} ⊆ 𝒪_W[s, s⁻¹]` (`weightedReesAlgebra`), and the
vertex of `J` is `V_+(J) = V(A(J)_{>0} · A(J)) ⊆ Spec_W A(J)` (`weightedReesVertexIdeal`). The
cobordant blow-up of `W` along `J` is the open subscheme `W' = Spec_W A(J) ∖ V_+(J)`, with the
projection `σ : W' → W`, the section `s` of `𝒪_{W'}` (the *exceptional coordinate*) and the action
of `𝔾ₘ = Spec k[T, T⁻¹]` given by the grading of `A(J)`, under which the component of degree `e`
has weight `e`; in particular `s` has weight `-1`.

## Main definitions

* `IsCobordantBlowup p K d σ s`: the morphism `σ : W' ⟶ W`, the global section `s` of `W'` and an
  action of `𝔾ₘ` on `W'` over `k` form the cobordant blow-up of `W` along `J = K^{1/d}`, with
  exceptional coordinate `s`.

## Implementation notes

* `A(J)` is given by its sections `A(J)(U)` over the affine opens `U` of `W`, so `W'` is
  described by its pieces `σ⁻¹(U)`: each is identified, over `U ≅ Spec 𝒪_W(U)`, with the open
  subscheme `Spec A(J)(U) ∖ V((A(J)_{>0} · A(J))(U))` of `Spec A(J)(U)`, compatibly with `s`
  and with the action. Since `s` is a non-zero-divisor of `A(J)(U) ⊆ 𝒪_W(U)[s, s⁻¹]`, an
  automorphism of such a piece over `U` fixing `s` is the identity, so these identifications glue
  and the data `(W', σ, s)` together with the action are unique up to unique isomorphism.
  `IsCobordantBlowup` is a property of the data, as `IsLocalization` is; it does not require `A(J)`
  to be a quasi-coherent `𝒪_W`-algebra, which `Spec_W A(J)` needs in order to exist.
* `A(J)(U)` is a subalgebra of `𝒪_W(U)[s, s⁻¹]` (`J_e J_f ⊆ J_{e+f}`); its ring structure is
  taken from the subalgebra `Algebra.adjoin 𝒪_W(U) A(J)(U)` it generates, which is `A(J)(U)`
  itself. The Laurent variable is `T = s`, and an element of degree `e` is `g s^{-e}`.
* The action is an action `a : 𝔾ₘ × W' → W'` over `k` (a `CategoryTheory.ModObj` structure on
  `W'` viewed over `Spec k` through `p ∘ σ`), with `𝔾ₘ` the group scheme of the Hopf algebra
  `k[T, T⁻¹]`, whose coordinate is `λ = T`. With `pr : 𝔾ₘ × W' → W'` the projection, it is the
  action given by the grading: `σ ∘ a = σ ∘ pr`, and `a^*(x) = λ^e · pr^*(x)` for every section
  `x = g s^{-e}` of degree `e` of `A(J)(U)`. These conditions determine `a`, since a morphism into
  `σ⁻¹(U)` over `U` is determined by the pullbacks of the homogeneous elements of `A(J)(U)`.
* When `W` is log smooth over a base (`IsLogSmoothOver`) and `J` is a toroidal centre
  (`IsToroidalCentre`), `W'` is regarded over the base through `σ` and given the boundary formed by
  the reduced union of the preimage under `σ` of the boundary of `W` and the zero locus of `s`.
  Both are determined by `σ` and `s`, and neither hypothesis is needed to form the cobordant
  blow-up, so `IsCobordantBlowup` assumes neither.

## References

* [J. Włodarczyk, *Cobordant resolution of singularities*](https://arxiv.org/abs/2203.03090),
  Definition 5.1.2
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- `σ : W' ⟶ W`, with the global section `s` of `W'` and the given action of
`𝔾ₘ = Spec k[T, T⁻¹]` on the `k`-scheme `W'` (over `Spec k` through `p ∘ σ`), is the *cobordant
blow-up* `W' = Spec_W A(J) ∖ V_+(J)` of `W` along `J = K^{1/d}`, with exceptional coordinate `s`:
`σ` is invariant under the action, and over every affine open `U` of `W` there is an open
immersion `j` of `σ⁻¹(U)` into `Spec A(J)(U)`, over `U`, with image the complement of the vertex
`V((A(J)_{>0} · A(J))(U))`, pulling `s = T` back to `s` and the homogeneous elements `g s^{-e}` of
degree `e` back to sections `x` with `a^*(x) = λ^e · pr^*(x)`, where `a, pr : 𝔾ₘ × W' → W'` are the
action and the projection, and `λ = T` is the coordinate of `𝔾ₘ`. -/
@[mmp "def_tzn1_cb_blowup"]
public structure IsCobordantBlowup {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) (K : W.IdealSheafData) (d : ℕ) (σ : W' ⟶ W) (s : Γ(W', ⊤))
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))] : Prop where
  /-- The projection is invariant under the action: `σ ∘ a = σ ∘ pr`. -/
  smul_comp : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (X := Over.mk (σ ≫ p))).left ≫ σ =
    (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left ≫ σ
  /-- Over an affine open `U`, `σ⁻¹(U)` is `Spec A(J)(U) ∖ V_+(J)`, over `U`, compatibly with the
  exceptional coordinate `s` and with the action given by the grading. -/
  exists_chart (U : W.affineOpens) :
    let A := Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹])
    ∃ (j : (σ ⁻¹ᵁ U).toScheme ⟶ Spec (.of A)) (_ : IsOpenImmersion j),
      (j.opensRange : Set (Spec (.of A))) = ((Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv '' {x | ↑x ∈ weightedReesVertexIdeal K d U}))ᶜ ∧
      σ ∣_ U ≫ U.2.isoSpec.hom = j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A)) ∧
      (∃ x : A, (x : Γ(W, U)[T;T⁻¹]) = T 1 ∧
        j.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = (σ ⁻¹ᵁ U).ι.appTop s) ∧
      ∀ (e : ℤ) (g : Γ(W, U)) (x : A), (x : Γ(W, U)[T;T⁻¹]) = C g * T (-e) →
        let a := (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ p))).left
        let pr := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left
        let χ := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))
        let y := (σ ⁻¹ᵁ U).topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A)).inv x))
        let O := a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U)
        (a.app _ y |_ O) = (χ |_ O) * (pr.app _ y |_ O)

end MMP

end
