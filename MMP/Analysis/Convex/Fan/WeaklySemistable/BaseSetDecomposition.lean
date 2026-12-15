module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BaseSet
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Height
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.HeightAdd
public import MMP.Analysis.Convex.Fan.WeaklySemistable.ToricMonoidHeight

/-!
# Decomposition of the monoid of a weakly semistable cone

Let `(σ, φ : N → ℤ^k)` be a weakly semistable cone (`PointedCone.IsWeaklySemistable`) with height
`μ : M → ℤ^k` (`PointedCone.height`), monoid `P_σ = σ^∨ ∩ M` (`toricMonoid`) and base set
`B_σ = {m ∈ P_σ : μ(m) = 0}` (`PointedCone.baseSet`). Since `μ(m + φ^* a) = μ(m) + a` and
`m ∈ P_σ ↔ μ(m) ≥ 0`, the maps `(b, a) ↦ b + φ^* a` and `q ↦ (q - φ^* μ(q), μ(q))` are mutually
inverse bijections `B_σ × ℕ^k ≃ P_σ`.

## Main results

* `PointedCone.IsWeaklySemistable.exists_equiv_baseSet_prod`: for a weakly semistable cone `(σ, φ)`
  with `σ` salient and rational polyhedral, there is an equivalence `B_σ × ℕ^k ≃ P_σ` sending
  `(b, a)` to `b + φ^* a`, whose inverse sends `q` to `(q - φ^* μ(q), μ(q))`.

## Implementation notes

The field `ℝ` is replaced by an arbitrary linearly ordered field `𝕜`, and the lattices are encoded
by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` finite and free. The coordinates of `ℤ^k` are
a finite index type `ι`. The pullback `φ^* : ℤ^k → M` is any map `φstar` with
`⟨φstar a, v⟩ = φ(v) ⬝ᵥ a` for all `v ∈ N`; for the evaluation pairing `p = LinearMap.id` on
`Module.Dual ℤ N` it is `a ↦ φ.dualMap (· ⬝ᵥ a)`. A cone in the sense of Abramovich–Karu is
strictly convex and rational polyhedral, which is recorded by the hypotheses
`PointedCone.IsRationalPolyhedral σ` and salience of `σ`. The statement that the two maps are well
defined and mutually inverse is the existence of an equivalence whose forward map and inverse map
are given by the two formulas.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

public section

namespace MMP

/-- Let `(σ, φ)` be a weakly semistable cone with `σ ⊆ 𝕜 ⊗[ℤ] N` salient and rational polyhedral,
height `μ = PointedCone.height p σ φ`, and let `φstar : (ι → ℤ) → M` be a pullback `φ^*`, i.e.
`⟨φstar a, v⟩ = φ v ⬝ᵥ a`. Then `(b, a) ↦ b + φ^* a` is a bijection from the product of the base
set `PointedCone.baseSet p σ φ` and `ι → ℕ` onto the monoid `toricMonoid 𝕜 p σ`, with inverse
`q ↦ (q - φ^* μ(q), μ(q))`. -/
@[mmp "lem_tsr_ws_decomposition"]
public theorem PointedCone.IsWeaklySemistable.exists_equiv_baseSet_prod
    {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι]
    [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {φstar : (ι → ℤ) → M} (hφstar : ∀ a v, p (φstar a) v = φ v ⬝ᵥ a) :
    ∃ e : ↥(PointedCone.baseSet p σ φ) × (ι → ℕ) ≃
        ↥(toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      (∀ x, (e x : M) = (x.1 : M) + φstar (fun j => (x.2 j : ℤ))) ∧
      ∀ q, ((e.symm q).1 : M) = (q : M) - φstar (PointedCone.height p σ φ q) ∧
        ∀ j, ((e.symm q).2 j : ℤ) = PointedCone.height p σ φ q j := by
  have hnn : ∀ {m : M}, m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ↔
      0 ≤ PointedCone.height p σ φ m := fun {_} =>
    hws.mem_toricMonoid_iff_height_nonneg hσ hσs
  have hshift : ∀ (m : M) (a : ι → ℤ), PointedCone.height p σ φ (m + φstar a) =
      PointedCone.height p σ φ m + a := fun m a => hws.height_add hσ m a (hφstar a)
  have hbase : ∀ q : M, PointedCone.height p σ φ (q - φstar (PointedCone.height p σ φ q)) = 0 := by
    intro q
    have h := hshift (q - φstar (PointedCone.height p σ φ q)) (PointedCone.height p σ φ q)
    rw [sub_add_cancel] at h
    have h2 : PointedCone.height p σ φ (q - φstar (PointedCone.height p σ φ q)) +
        PointedCone.height p σ φ q = 0 + PointedCone.height p σ φ q := by
      rw [← h, zero_add]
    exact add_right_cancel h2
  have hnat : ∀ q : M, 0 ≤ PointedCone.height p σ φ q → ∀ j,
      (((PointedCone.height p σ φ q j).toNat : ℕ) : ℤ) = PointedCone.height p σ φ q j := by
    intro q hq j
    exact Int.toNat_of_nonneg (hq j)
  refine ⟨
    { toFun := fun x => ⟨(x.1 : M) + φstar (fun j => (x.2 j : ℤ)), ?_⟩
      invFun := fun q => ⟨⟨(q : M) - φstar (PointedCone.height p σ φ q), ?_⟩,
        fun j => (PointedCone.height p σ φ q j).toNat⟩
      left_inv := ?_
      right_inv := ?_ }, ?_, ?_⟩
  · rw [hnn, hshift, x.1.2.2, zero_add]
    intro j
    exact Int.natCast_nonneg _
  · exact ⟨hnn.2 (hbase _).ge, hbase _⟩
  · rintro ⟨⟨b, hb⟩, a⟩
    have hz := hb.2
    have hsh : PointedCone.height p σ φ (b + φstar (fun j => (a j : ℤ))) =
        fun j => (a j : ℤ) := by
      rw [hshift, hz, zero_add]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (b + φstar (fun j => (a j : ℤ))) -
        φstar (PointedCone.height p σ φ (b + φstar (fun j => (a j : ℤ)))) = b
      rw [hsh]
      exact add_sub_cancel_right _ _
    · funext j
      show (PointedCone.height p σ φ (b + φstar (fun j => (a j : ℤ))) j).toNat = a j
      rw [hsh]
      exact Int.toNat_natCast _
  · intro q
    apply Subtype.ext
    show (q : M) - φstar (PointedCone.height p σ φ q) +
      φstar (fun j => (((PointedCone.height p σ φ q j).toNat : ℕ) : ℤ)) = q
    rw [show (fun j => (((PointedCone.height p σ φ q j).toNat : ℕ) : ℤ)) =
      PointedCone.height p σ φ q from funext (hnat q (hnn.1 q.2)), sub_add_cancel]
  · intro x
    rfl
  · intro q
    exact ⟨rfl, fun j => hnat q (hnn.1 q.2) j⟩

end MMP

end
