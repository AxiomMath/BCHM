module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutCone
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutMonoid
public import MMP.Analysis.Convex.RationalCone.DualRationalPolyhedral
public import MMP.Analysis.Convex.RationalCone.Duality

/-!
# The pushout cone is the dual of the pushout monoid

Let `M` and `N` be lattices with a perfect pairing `p : M × N → ℤ`, let `𝕜` be a linearly ordered
field, and write `N_𝕜 = 𝕜 ⊗ N`. Let `σ ⊆ N_𝕜` be a rational polyhedral cone, and let
`P_σ = {m ∈ M : p(m, w) ≥ 0 for all w ∈ σ}` (`toricMonoid`) be its monoid of dual lattice points,
where `p` is extended `𝕜`-linearly in its second argument. For `k, k' ∈ ℕ`, let `φ : N → ℤ^k` be a
homomorphism, with dual `φ^* : ℤ^k → M` given by `p(φ^* a, n) = ∑_j a_j φ(n)_j`, and let
`h = (h_{jl})` be a `k × k'` integer matrix, with `h(a)_l = ∑_j a_j h_{jl}` for `a ∈ ℤ^k` and
`(h c)_j = ∑_l h_{jl} c_l` for `c ∈ ℤ^{k'}`.

The pushout lattice `M_h = (M ⊕ ℤ^{k'}) / {(φ^* a, -h(a)) : a ∈ ℤ^k}` (`pushoutLattice`), in which
`[m, c']` is the class of `(m, c')`, pairs with the pushout dual
`N_h = {(n, c) ∈ N ⊕ ℤ^{k'} : φ(n) = h c}` (`pushoutDual`) by
`q([m, c'], (n, c)) = p(m, n) + ∑_l c'_l c_l`. Let `π_N : 𝕜 ⊗ N_h → N_𝕜` and
`π_c : 𝕜 ⊗ N_h → 𝕜^{k'}` be the `𝕜`-linear extensions of `(n, c) ↦ n` and `(n, c) ↦ c`. The pushout
cone `σ_h = {u ∈ 𝕜 ⊗ N_h : π_N(u) ∈ σ, π_c(u) ≥ 0}` (`pushoutCone`) is the dual of the pushout
monoid `P_h = {[m, c] : m ∈ P_σ, c ∈ ℕ^{k'}}` (`pushoutMonoid`): a vector `u ∈ 𝕜 ⊗ N_h` lies in
`σ_h` exactly when `q(x, u) ≥ 0` for every `x ∈ P_h`, where `q` is extended `𝕜`-linearly in its
second argument.

## Main results

* `PointedCone.IsRationalPolyhedral.mem_pushoutCone_iff`: for a rational polyhedral cone `σ`,
  `u ∈ pushoutCone σ φ h` if and only if `0 ≤ pairingBaseChange 𝕜 q (1 ⊗ₜ x) u` for every
  `x ∈ pushoutMonoid 𝕜 p σ φ h`.

## Implementation notes

In Lean `ℤ^k` is `ι → ℤ` and `ℤ^{k'}` is `κ → ℤ`, for finite types `ι` and `κ` with `k` and `k'`
elements, and `h` is a `Matrix ι κ ℤ`. The pairing `q` is an argument of
`PointedCone.IsRationalPolyhedral.mem_pushoutCone_iff`, characterised on classes by its hypothesis
`hq : q [m, c'] (n, c) = p m n + ∑_l c'_l c_l`. A pairing `q` satisfying `hq` exists for every `φ`
and `h`, since `p(φ^* a, n) - ∑_l h(a)_l c_l = 0` whenever `φ(n) = h c`, and `hq` determines `q`,
since the classes `[m, c']` exhaust `M_h`. When `φ` is surjective, `q` is an isomorphism
`M_h ≃ Hom(N_h, ℤ)` by `exists_linearEquiv_pushoutLattice_dual_pushoutDual`, but in general `q`
need not be perfect. The `𝕜`-bilinear extension of `q` is `pairingBaseChange 𝕜 q`, and `x ∈ M_h`
acts on `𝕜 ⊗[ℤ] N_h` through `1 ⊗ₜ x`.

The statement holds over any linearly ordered field `𝕜`, for every homomorphism `φ` and every
integer matrix `h`. In particular `(σ, φ)` need not be weakly semistable
(`PointedCone.IsWeaklySemistable`), and the entries of `h` may be negative. Deducing membership in
`σ_h` from nonnegativity on `P_h` uses only that `σ` is rational polyhedral, which gives
`σ = {w ∈ N_𝕜 : p(m, w) ≥ 0 for all m ∈ P_σ}`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open TensorProduct

public section

namespace MMP

private lemma pairingBaseChange_flip_aux {R 𝕜 L L' : Type*} [CommRing R] [CommRing 𝕜]
    [Algebra R 𝕜] [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (p : L' →ₗ[R] L →ₗ[R] R) :
    pairingBaseChange 𝕜 p.flip = (pairingBaseChange 𝕜 p).flip := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  ext l l'
  simp

private lemma pairingBaseChange_q_apply {𝕜 M N ι κ : Type*} [CommRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] [Fintype κ] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (q : pushoutLattice p φ h →ₗ[ℤ] pushoutDual φ h →ₗ[ℤ] ℤ)
    (hq : ∀ m c' x, q (Submodule.Quotient.mk (m, c')) x = p m x.1.1 + ∑ l, c' l * x.1.2 l)
    (m : M) (c' : κ → ℤ) (u : 𝕜 ⊗[ℤ] pushoutDual φ h) :
    pairingBaseChange 𝕜 q ((1 : 𝕜) ⊗ₜ[ℤ] (Submodule.Quotient.mk (m, c') : pushoutLattice p φ h)) u =
      pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] m)
          ((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜 u) +
        ∑ l, (c' l : 𝕜) * pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip
          ((LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜 u)
          ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ)) := by
  let F : (𝕜 ⊗[ℤ] pushoutDual φ h) →ₗ[𝕜] 𝕜 :=
    (pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] m)) ∘ₗ
        ((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜) +
      ∑ l, (c' l : 𝕜) • ((pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip).flip
          ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ)) ∘ₗ
        ((LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜))
  have hF : pairingBaseChange 𝕜 q ((1 : 𝕜) ⊗ₜ[ℤ] (Submodule.Quotient.mk (m, c') :
      pushoutLattice p φ h)) = F := by
    ext x
    simp [F, hq, Finset.mul_sum]
  simpa [F] using LinearMap.congr_fun hF u

/-- A vector lies in the pushout cone iff its projection to `𝕜 ⊗[ℤ] N` lies in `σ` and its
projection to `𝕜 ⊗[ℤ] (κ → ℤ)` has nonnegative coordinates. -/
public lemma mem_pushoutCone_iff_fst_snd
    {𝕜 N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup N]
    [Fintype κ] (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (w : 𝕜 ⊗[ℤ] pushoutDual φ h) :
    w ∈ pushoutCone σ φ h ↔
      (((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜) w ∈ σ ∧
      ∀ l, 0 ≤ pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip
          ((LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜 w)
          ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ))) := by
  refine and_congr Iff.rfl ?_
  change _ ∈ PointedCone.dual _ _ ↔ _
  rw [PointedCone.mem_dual]
  simp

/-- **The pushout cone is the dual of the pushout monoid.** Let `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` be a
perfect pairing, `σ` a rational polyhedral cone in `𝕜 ⊗[ℤ] N`, `φ : N →ₗ[ℤ] (ι → ℤ)` and
`h : Matrix ι κ ℤ`, and let `q` be a pairing of `pushoutLattice p φ h` with `pushoutDual φ h` such
that `q [m, c'] (n, c) = p m n + ∑_l c'_l c_l` on classes. Then `u : 𝕜 ⊗[ℤ] pushoutDual φ h` lies
in `pushoutCone σ φ h` if and only if `0 ≤ pairingBaseChange 𝕜 q (1 ⊗ₜ x) u` for every
`x ∈ pushoutMonoid 𝕜 p σ φ h`. -/
@[mmp "lem_tsr_ws_pushout_cone_dual"]
public theorem PointedCone.IsRationalPolyhedral.mem_pushoutCone_iff
    {𝕜 M N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι] [Fintype κ]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (q : pushoutLattice p φ h →ₗ[ℤ] pushoutDual φ h →ₗ[ℤ] ℤ)
    (hq : ∀ m c' x, q (Submodule.Quotient.mk (m, c')) x = p m x.1.1 + ∑ l, c' l * x.1.2 l)
    (u : 𝕜 ⊗[ℤ] pushoutDual φ h) :
    u ∈ pushoutCone σ φ h ↔
      ∀ x ∈ pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h,
        0 ≤ pairingBaseChange 𝕜 q ((1 : 𝕜) ⊗ₜ[ℤ] x) u := by
  classical
  have hMfin : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  have hmem : ∀ m : M, m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ↔
      ∀ w ∈ σ, 0 ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] m) w := by
    intro m
    rw [AddSubmonoid.mem_comap]
    change (1 : 𝕜) ⊗ₜ[ℤ] m ∈ PointedCone.dual (pairingBaseChange 𝕜 p.flip) _ ↔ _
    rw [PointedCone.mem_dual, pairingBaseChange_flip_aux]
    rfl
  constructor
  · intro hu x hx
    obtain ⟨⟨m, c'⟩, hmc, rfl⟩ := hx
    obtain ⟨hm, hc⟩ := AddSubmonoid.mem_prod.1 hmc
    obtain ⟨h1, h2⟩ := (mem_pushoutCone_iff_fst_snd σ φ h u).1 hu
    rw [Submodule.mkQ_apply, pairingBaseChange_q_apply p φ h q hq]
    refine add_nonneg ((hmem m).1 hm _ h1) (Finset.sum_nonneg fun l _ => mul_nonneg ?_ (h2 l))
    exact_mod_cast AddSubmonoid.mem_nonneg.1 hc l
  · intro hx
    rw [mem_pushoutCone_iff_fst_snd]
    have hl : ∀ l, 0 ≤ pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip
          ((LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜 u)
          ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ)) := by
      intro l
      have := hx (Submodule.mkQ _ ((0 : M), Pi.single l (1 : ℤ))) ⟨(0, Pi.single l 1),
        AddSubmonoid.mem_prod.2 ⟨AddSubmonoid.zero_mem _, ?_⟩, rfl⟩
      · rw [Submodule.mkQ_apply, pairingBaseChange_q_apply p φ h q hq] at this
        simpa [Pi.single_apply] using this
      · exact AddSubmonoid.mem_nonneg.2 fun j => by
          by_cases hj : j = l <;> simp [Pi.single_apply, hj]
    refine ⟨?_, hl⟩
    obtain ⟨S, hS⟩ := PointedCone.IsRationalPolyhedral.dualConeBaseChange hσ p.flip
    have hdd := PointedCone.IsRationalPolyhedral.dualConeBaseChange_dualConeBaseChange_flip p hσ
    rw [← hdd]
    change _ ∈ PointedCone.dual _ _
    rw [hS, PointedCone.dual_hull, PointedCone.mem_dual]
    rintro _ ⟨s, hs, rfl⟩
    have hsP : s ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := by
      rw [AddSubmonoid.mem_comap]
      change (1 : 𝕜) ⊗ₜ[ℤ] s ∈ MMP.dualConeBaseChange 𝕜 p.flip _
      rw [hS]
      exact Submodule.subset_span ⟨s, hs, rfl⟩
    have := hx (Submodule.mkQ _ (s, (0 : κ → ℤ))) ⟨(s, 0),
      AddSubmonoid.mem_prod.2 ⟨hsP, AddSubmonoid.zero_mem _⟩, rfl⟩
    rw [Submodule.mkQ_apply, pairingBaseChange_q_apply p φ h q hq] at this
    simpa using this

end MMP

end
