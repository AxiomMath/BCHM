module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.LinearAlgebra.LatticePairing
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism

/-!
# Toroidal charts

Fix a field `k`, a variety `B` over `k` with a divisor `D_B`, a scheme `X` with a divisor `D_X`, a
morphism `f : X → B` and a point `x ∈ X`. A *toroidal chart* of `f` with respect to `(D_X, D_B)` at
`x` consists of

* a scheme `V` with an étale morphism `q : V → B`, a point `b' ∈ V`, functions `z = (z_1, …, z_n)`
  on `V` and labels `i` of the `z_j` by prime components of `D_B` through `f(x)`, such that
  `(q, b', z, i)` is an snc chart of `(B, D_B)` at `f(x)` (`IsSNCChart`);
* a lattice `N`, a rational polyhedral strictly convex cone `σ ⊆ N_ℝ = ℝ ⊗ N` and a homomorphism
  `φ : N → ℤ^n` such that `φ_ℝ = φ ⊗ ℝ` maps `σ` into the orthant `ℝ^n_{≥0}` and `φ ⊗ ℚ` is
  surjective;
* a variety `W`, an étale morphism `p : W → X ×_B V` and a point `w ∈ W` with `pr_X(p(w)) = x` and
  `pr_V(p(w)) = b'`, where `pr_X` and `pr_V` are the projections of `X ×_B V`;
* an étale morphism `c : W → X_σ ×_{𝔸^n} V` of `V`-schemes, where `X_σ` is the affine toric
  variety of `σ` and the fibre product is formed with the toric morphism `X_σ → X_{ℝ^n_{≥0}} = 𝔸^n`
  induced by `φ` and with `z : V → 𝔸^n`, and `𝔸^n` is affine `n`-space over `k`,

such that `(pr_X ∘ p)⁻¹(Supp D_X) = c⁻¹(∂X_σ ×_{𝔸^n} V)` as closed subsets of `W`, where `∂X_σ` is
the toric boundary of `X_σ`. The pair `(σ, φ)` is the *cone* of the chart.

## Main definitions

* `ToroidalChart`: the type of toroidal charts of `f : X ⟶ B` with respect to `(DX, DB)` at `x`,
  for a structure morphism `sB : B ⟶ Spec k` of `B`.

## Implementation notes

* The coordinates are indexed by `Fin n`, `ℤ^n` is `Fin n → ℤ`, and the dual lattice of a lattice
  `L` is `Module.Dual ℤ L` with the evaluation pairing `LinearMap.id`, so the dual map of `φ` is
  `φ^* = LinearMap.dualMap φ`. The real and rational extensions of `φ` are
  `LinearMap.baseChange ℝ φ` and `LinearMap.baseChange ℚ φ`.
* The lattice `N` lies in `Type`, the universe of `ℤ^n = Fin n → ℤ`, because `toricMorphism` needs
  the character lattices of source and target in one universe; every lattice is isomorphic to some
  `Fin r → ℤ`, so no generality is lost. Its structure of a free `ℤ`-module of finite rank is
  carried by instance fields of `ToroidalChart`.
* The orthant `ℝ^n_{≥0} ⊆ ℝ ⊗[ℤ] ℤ^n` is the set of `u` with `0 ≤ ⟨u, e_j*⟩` for every coordinate
  functional `e_j* = LinearMap.proj j`. Its affine toric variety `X_{ℝ^n_{≥0}}` is the spectrum of
  the monoid algebra over `k` of the lattice points of the dual orthant, which contain the
  characters `e_j*`; write `χ^m` for the element of the monoid algebra given by a lattice point
  `m`. This spectrum is identified with `𝔸^n = 𝔸(ULift (Fin n); Spec k)` by the isomorphism
  `AlgebraicGeometry.AffineSpace.homOfVector` taking the `j`-th coordinate to `χ^{e_j*}`. The
  morphism `X_σ → 𝔸^n` in the fibre product defining the codomain of `c` is `toricMorphism` of `φ`
  followed by this isomorphism, so that `χ^{e_j*}` pulls back to `χ^{φ^* e_j*}`.
* The fibre products are Mathlib's `CategoryTheory.Limits.pullback`, with projections
  `CategoryTheory.Limits.pullback.fst` and `CategoryTheory.Limits.pullback.snd`. The scheme `W`
  is a `V`-scheme through `pr_V ∘ p`, and `c` is a morphism of `V`-schemes when its composite with
  the projection `X_σ ×_{𝔸^n} V → V` is `pr_V ∘ p`. The scheme `W` is a variety over `k` through
  the composite `W → V → B → Spec k`.
* The closed subset `∂X_σ ×_{𝔸^n} V` of `X_σ ×_{𝔸^n} V` is the preimage of the support of
  `toricBoundary` under the first projection.
* The condition that `c(w)` lies over `0 ∈ 𝔸^n` is not a field of `ToroidalChart`: it follows from
  `ToroidalChart.c_snd`, `ToroidalChart.snd_apply` and `ToroidalChart.isSNCChart`, since `c(w)`
  lies over `pr_V(p(w)) = b'` and `z(b') = 0`.
* `ToroidalChart` is stated for an arbitrary scheme `X`, divisors `D_B` and `D_X` and point
  `x ∈ X`: it assumes neither that `(B, D_B)` is an snc pair, nor that `X` is normal, nor that
  `D_X` is reduced, nor that `x` is a closed point.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), arXiv:alg-geom/9707012.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- A *toroidal chart* of `f : X ⟶ B` with respect to `(D_X, D_B)` at `x`: an snc chart
`(q, b', z, i)` of `(B, D_B)` at `f x` with `n` coordinates, a lattice `N` with a cone
`σ ⊆ N_ℝ` and a homomorphism `φ : N → ℤ^n` with `φ_ℝ(σ) ⊆ ℝ^n_{≥0}` and `φ ⊗ ℚ` surjective,
a variety `W` with an étale morphism `p : W ⟶ X ×_B V` and a point `w` over `(x, b')`, and an
étale morphism `c : W ⟶ X_σ ×_{𝔸^n} V` of `V`-schemes, such that the preimage of `Supp D_X`
in `W` is the preimage of `∂X_σ ×_{𝔸^n} V`. The pair `(σ, φ)` is the cone of the chart. -/
@[mmp "def_tsr_toroidal_chart"]
public structure ToroidalChart {k : Type u} [Field k] {X B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Divisor B) (f : X ⟶ B) (DX : Divisor X) (x : X) where
  /-- The source of the snc chart. -/
  V : Scheme.{u}
  /-- The étale morphism of the snc chart. -/
  q : V ⟶ B
  /-- The base point of the snc chart, over `f x`. -/
  b' : V
  /-- The number of coordinates of the snc chart. -/
  n : ℕ
  /-- The coordinates of the snc chart. -/
  z : Fin n → Γ(V, ⊤)
  /-- The labelling of the snc chart. -/
  i : Fin n → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧ f.base x ∈ E.support}
  /-- `(q, b', z, i)` is an snc chart of `(B, D_B)` at `f x`. -/
  isSNCChart : IsSNCChart sB DB (f.base x) q b' z i
  /-- The lattice of the cone. -/
  N : Type
  [addCommGroup : AddCommGroup N]
  [free : Module.Free ℤ N]
  [finite : Module.Finite ℤ N]
  /-- The cone `σ ⊆ N_ℝ`. -/
  σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)
  /-- `σ` is rational polyhedral. -/
  isRationalPolyhedral : PointedCone.IsRationalPolyhedral σ
  /-- `σ` is strictly convex. -/
  salient : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient
  /-- The homomorphism `φ : N → ℤ^n`. -/
  φ : N →ₗ[ℤ] (Fin n → ℤ)
  /-- `φ_ℝ(σ) ⊆ ℝ^n_{≥0}`. -/
  mapsTo : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
    {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
      (1 ⊗ₜ LinearMap.proj j)}
  /-- `φ ⊗ ℚ` is surjective. -/
  surjective : Function.Surjective (φ.baseChange ℚ)
  /-- The étale neighbourhood `W`. -/
  W : Scheme.{u}
  /-- The étale morphism `p : W ⟶ X ×_B V`. -/
  p : W ⟶ pullback f q
  /-- `p` is étale. -/
  etale_p : Etale p
  /-- The base point of `W`. -/
  w : W
  /-- `pr_X (p w) = x`. -/
  fst_apply : (p ≫ pullback.fst f q).base w = x
  /-- `pr_V (p w) = b'`. -/
  snd_apply : (p ≫ pullback.snd f q).base w = b'
  /-- `W` is a variety. -/
  isVariety : AlgebraicGeometry.IsVariety k (p ≫ pullback.snd f q ≫ q ≫ sB)
  /-- The étale morphism `c : W ⟶ X_σ ×_{𝔸^n} V`. -/
  c : W ⟶ pullback
    (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) mapsTo ≫
      AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) =>
          (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            rw [AddMonoidAlgebra.coeff_single]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j.down⟩))
    (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down)
  /-- `c` is étale. -/
  etale_c : Etale c
  /-- `c` is a morphism of `V`-schemes. -/
  c_snd : c ≫ pullback.snd _ _ = p ≫ pullback.snd f q
  /-- The preimage of `Supp D_X` in `W` is the preimage of `∂X_σ ×_{𝔸^n} V`. -/
  preimage_supp : (p ≫ pullback.fst f q).base ⁻¹' (DX.supp : Set X) =
    (c ≫ pullback.fst _ _).base ⁻¹'
      ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
        Set _)

end MMP
