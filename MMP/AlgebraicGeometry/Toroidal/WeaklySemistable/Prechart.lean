module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs

/-!
# Weakly semistable precharts

For an snc pair `(B, D_B)` over a field `k` (`IsSNCPair`), a morphism `f : X → B` from a variety
`X` and a closed point `x ∈ X`, a *weakly semistable prechart* (*ws prechart*) of `f` at `x`
consists of

* an snc chart `(q : V → B, b', z, i)` of `(B, D_B)` at `f(x)` with `k` coordinates (`IsSNCChart`);
* a weakly semistable cone `(σ, φ : N → ℤ^k)` (`PointedCone.IsWeaklySemistable`), with `σ` a
  strictly convex rational polyhedral cone and `φ_ℝ(σ) ⊆ ℝ^k_{≥0}`;
* a variety `W`, an étale morphism `p : W → X ×_B V` and a point `w ∈ W` with `pr_X(p(w)) = x`
  and `pr_V(p(w)) = b'`;
* an étale morphism `c : W → X_σ ×_{𝔸^k} V` of `V`-schemes, the fibre product being formed with
  the toric morphism `X_σ → X_{ℝ^k_{≥0}} = 𝔸^k` induced by `φ` and with `z : V → 𝔸^k`, such that
  `c(w)` lies over `0 ∈ 𝔸^k`.

## Main definitions

* `WeaklySemistablePrechart sB D_B f x`: the type of ws precharts of `f` at `x`.

## Implementation notes

* The number `k` of coordinates is `WeaklySemistablePrechart.n`, and the coordinates are indexed by
  `Fin n`; `ℤ^k` is `Fin n → ℤ`, the dual lattice of a lattice `L` is `Module.Dual ℤ L` with the
  evaluation pairing `LinearMap.id`, the dual map of `φ` is `φ.dualMap`, and the lattice `N` lies
  in `Type`. The morphism `X_σ → 𝔸^k` is `toricMorphism` of `φ` followed by the identification
  `X_{ℝ^k_{≥0}} ≅ 𝔸(ULift (Fin n); Spec k)` through the coordinates `χ^{e_j*}`.
* A ws cone `(σ, φ)` is in particular vertical in the sense of `PointedCone.IsVertical`: `σ` is a
  salient rational polyhedral cone with `φ_ℝ(σ) ⊆ ℝ^k_{≥0}`. The fields
  `WeaklySemistablePrechart.isRationalPolyhedral`, `WeaklySemistablePrechart.salient` and
  `WeaklySemistablePrechart.mapsTo` record separately that `σ` is rational polyhedral, that `σ` is
  salient and that `φ_ℝ(σ) ⊆ ℝ^k_{≥0}`, and the toric morphism `X_σ → 𝔸^k` is formed from
  `WeaklySemistablePrechart.mapsTo`.
* That `c(w)` lies over `0 ∈ 𝔸^k` is not recorded in `WeaklySemistablePrechart`, since it follows
  from `WeaklySemistablePrechart.c_snd`, `WeaklySemistablePrechart.snd_apply` and
  `WeaklySemistablePrechart.isSNCChart`: as `c` is a morphism of `V`-schemes, `c(w)` lies over
  `pr_V(p(w)) = b'`, and its image in `𝔸^k` is `z(b')`, which is `0` because every coordinate
  `z_j` vanishes at `b'` (`IsSNCChart.mem_zeroLocus`).
* `WeaklySemistablePrechart` does not assume that `(B, D_B)` is an snc pair, that `X` is a variety
  or that `x` is a closed point.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- A *ws prechart* of `f : X ⟶ B` at `x` relative to `(B, D_B)`: an snc chart `(q, b', z, i)`
of `(B, D_B)` at `f x` with `n` coordinates, a weakly semistable cone `(σ, φ : N → ℤ^n)` with
`σ ⊆ N_ℝ` salient rational polyhedral and `φ_ℝ(σ) ⊆ ℝ^n_{≥0}`, a variety `W` with an étale
morphism `p : W ⟶ X ×_B V` and a point `w` over `(x, b')`, and an étale morphism
`c : W ⟶ X_σ ×_{𝔸^n} V` of `V`-schemes. (The point `c w` then lies over `0 ∈ 𝔸^n`.) -/
@[mmp "def_tsr_ws_prechart"]
public structure WeaklySemistablePrechart {k : Type u} [Field k] {X B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Divisor B) (f : X ⟶ B) (x : X) where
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
  /-- `(σ, φ)` is a weakly semistable cone. -/
  isWeaklySemistable :
    PointedCone.IsWeaklySemistable (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ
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

end MMP
