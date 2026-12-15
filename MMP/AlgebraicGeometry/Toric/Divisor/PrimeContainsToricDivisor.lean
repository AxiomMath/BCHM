module
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import MMP.Analysis.Convex.RationalCone.ToricMonoidFace
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays

/-!
# Primes containing an interior monomial contain a toric divisor ideal

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational
polyhedral cone with monoid `P_σ = σ^∨ ∩ M`. If `𝔮` is a prime ideal of `k[P_σ]` containing a
character `χ^{m₀}`, then `𝔮` contains the orbit ideal `𝔭_{σ,ρ}` of some ray `ρ ∈ σ(1)`.
Geometrically, `V(χ^{m₀})` is covered by the toric divisors `D_ρ = V(𝔭_{σ,ρ})`. In particular,
for a lattice point `m₀ ∈ P_σ` with `⟨m₀, v_ρ⟩ ≥ 1` for every ray, `V(χ^{m₀})` is the toric
boundary of `Spec k[P_σ]`, which is therefore covered by the toric divisors.

The proof considers `F = {p ∈ P_σ | χ^p ∉ 𝔮}`, a face of the monoid `P_σ`, hence of the form
`P_σ ∩ τ^⊥` with `τ = σ ∩ m^⊥` for some `m ∈ F`. Since `m₀ ∉ F`, the face `τ` is nonzero, so it
contains the primitive generator `v_ρ ∈ N` of some ray `ρ`, and every `χ^p` with `⟨p, v_ρ⟩ ≠ 0`
lies in `𝔮`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_isRayOf_orbitIdeal_le`: for a salient rational
  polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N`, every prime ideal `𝔮` of `k[P_σ]` containing a character
  `χ^{m₀}` contains `orbitIdeal k 𝕜 p σ ρ` for some ray `ρ` of `σ`.

## Implementation notes

The lattices are encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite
rank, `N_ℝ = ℝ ⊗[ℤ] N` is generalized to `𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`, and `ℂ`
to an arbitrary commutative ring `k`. The algebra `k[P_σ]` is
`supportedSubalgebra k (toricMonoid 𝕜 p σ)`, a subalgebra of `k[M]`, and the condition `χ^{m₀} ∈ 𝔮`
is that some element of `𝔮` has image `AddMonoidAlgebra.of' k M m₀` in `k[M]`. This already forces
`m₀ ∈ P_σ`, since `𝔮` being prime makes `k` nontrivial.

No hypothesis `⟨m₀, v_ρ⟩ ≥ 1` on the rays `ρ ∈ σ(1)` is imposed: the proof only needs `χ^{m₀} ∈ 𝔮`,
which gives `m₀ ∉ F`. So the statement holds for every character, and in particular for a lattice
point `m₀ ∈ P_σ` with `⟨m₀, v_ρ⟩ ≥ 1` for every ray.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct

public section

namespace MMP

private lemma of'_mem_supportedSubalgebra {k M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) {x : M} (hx : x ∈ P) :
    AddMonoidAlgebra.of' k M x ∈ supportedSubalgebra k P := by
  rw [AddMonoidAlgebra.of'_apply]
  change _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
  rw [AddMonoidAlgebra.mem_supported]
  intro n hn
  by_contra hnP
  have hne : n ≠ x := fun h => hnP (h ▸ hx)
  have := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hn)
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne.symm] at this

/-- The character `χ^x ∈ k[P]` of a point `x ∈ P`. -/
private noncomputable def chi (k : Type*) {M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) (x : M) (hx : x ∈ P) : supportedSubalgebra k P :=
  ⟨AddMonoidAlgebra.of' k M x, of'_mem_supportedSubalgebra P hx⟩

private lemma chi_zero (k : Type*) {M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) : chi k P 0 P.zero_mem = 1 :=
  Subtype.ext (by simp [chi, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def])

private lemma chi_add (k : Type*) {M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) {x y : M} (hx : x ∈ P) (hy : y ∈ P) :
    chi k P (x + y) (P.add_mem hx hy) = chi k P x hx * chi k P y hy :=
  Subtype.ext (by simp [chi, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single])

/-- Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a strictly convex rational polyhedral cone, with `M` and `N` dual
lattices via a perfect pairing `p`. Then every prime ideal `𝔮` of `k[P_σ]` containing a
character `χ^{m₀}` contains the orbit ideal `𝔭_{σ,ρ}` of some ray `ρ ∈ σ(1)`. -/
@[mmp "lem_tsr_toric_prime_contains_divisor"]
public theorem PointedCone.IsRationalPolyhedral.exists_isRayOf_orbitIdeal_le
    {k 𝕜 M N : Type*} [CommRing k] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {m₀ : M}
    {q : Ideal (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))} [q.IsPrime]
    (hq : ∃ x ∈ q, (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M m₀) :
    ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
      orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) ≤ q := by
  classical
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  obtain ⟨x₀, hx₀q, hx₀⟩ := hq
  let P : AddSubmonoid M := toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))
  have hq1 : (1 : supportedSubalgebra k P) ∉ q := fun h =>
    (Ideal.IsPrime.ne_top ‹q.IsPrime›) ((Ideal.eq_top_iff_one q).2 h)
  haveI : Nontrivial k := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply hq1
    have : (1 : supportedSubalgebra k P) = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [this]; exact q.zero_mem
  have hm₀P : m₀ ∈ P := by
    have h : (x₀ : AddMonoidAlgebra k M) ∈ AddMonoidAlgebra.supported k k (P : Set M) := x₀.2
    rw [hx₀, AddMonoidAlgebra.mem_supported] at h
    apply h
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single]
  let F : AddSubmonoid M :=
    { carrier := {x | ∃ hx : x ∈ P, chi k P x hx ∉ q}
      zero_mem' := ⟨P.zero_mem, by rw [chi_zero]; exact hq1⟩
      add_mem' := by
        rintro x y ⟨hx, hxq⟩ ⟨hy, hyq⟩
        refine ⟨P.add_mem hx hy, ?_⟩
        rw [chi_add k P hx hy]
        intro h
        rcases (Ideal.IsPrime.mem_or_mem ‹q.IsPrime› h) with h | h
        exacts [hxq h, hyq h] }
  have hFP : F ≤ P := fun x hx => hx.1
  have hF : ∀ ⦃x y : M⦄, x ∈ P → y ∈ P → x + y ∈ F → x ∈ F := by
    rintro x y hx hy ⟨hxy, hq'⟩
    refine ⟨hx, fun h => hq' ?_⟩
    rw [chi_add k P hx hy]
    exact q.mul_mem_right _ h
  obtain ⟨m, hmF, hFeq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_coe_eq_toricMonoid_inter_orthogonal hσ p hFP hF
  have hm₀F : m₀ ∉ F := by
    rintro ⟨h, hn⟩
    apply hn
    have : chi k P m₀ h = x₀ := Subtype.ext hx₀.symm
    rw [this]; exact hx₀q
  have hm₀' : ¬ (∀ u ∈ (σ : Set (𝕜 ⊗[ℤ] N)) ∩
      {u | pairingBaseChange 𝕜 p.flip u (1 ⊗ₜ m) = 0},
      pairingBaseChange 𝕜 p.flip u (1 ⊗ₜ m₀) = 0) := by
    intro h
    apply hm₀F
    have : m₀ ∈ (F : Set M) := by rw [hFeq]; exact ⟨hm₀P, h⟩
    exact this
  push Not at hm₀'
  obtain ⟨u, ⟨huσ, hum⟩, hu0⟩ := hm₀'
  have hgen := PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hσ hσs
  set G : Set (𝕜 ⊗[ℤ] N) := (fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) ''
      {v | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}} with hG
  set ℓ : (𝕜 ⊗[ℤ] N) →ₗ[𝕜] 𝕜 := (pairingBaseChange 𝕜 p.flip).flip ((1 : 𝕜) ⊗ₜ[ℤ] m) with hℓ
  have hmP : m ∈ P := hFP hmF
  have hℓnn : ∀ x ∈ _root_.PointedCone.hull 𝕜 G, 0 ≤ ℓ x := by
    intro x hx
    rw [← hgen] at hx
    exact PointedCone.mem_dual.mp hmP hx
  have hface := PointedCone.hull_inter_ker_eq_hull G ℓ hℓnn
  have huσ' : u ∈ (_root_.PointedCone.hull 𝕜 G : Set (𝕜 ⊗[ℤ] N)) := by
    rw [← hgen]; exact huσ
  have hu' : u ∈ (_root_.PointedCone.hull 𝕜 {g ∈ G | ℓ g = 0} : Set (𝕜 ⊗[ℤ] N)) := by
    rw [← hface]; exact ⟨huσ', hum⟩
  have hne : ({g ∈ G | ℓ g = 0} : Set (𝕜 ⊗[ℤ] N)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hu'
    have : u = 0 := by simpa [_root_.PointedCone.hull] using hu'
    exact hu0 (by simp [this])
  obtain ⟨g, hgG, hgℓ⟩ := hne
  obtain ⟨v, ⟨ρ, hρray, hρgen, hρeq⟩, rfl⟩ := hgG
  refine ⟨ρ, hρray, ?_⟩
  have hρsub : ∀ w ∈ (ρ : Set (𝕜 ⊗[ℤ] N)), w ∈ (σ : Set (𝕜 ⊗[ℤ] N)) ∧
      pairingBaseChange 𝕜 p.flip w (1 ⊗ₜ m) = 0 := by
    intro w hw
    have hw' : w ∈ (_root_.PointedCone.hull 𝕜 {g ∈ G | ℓ g = 0} : Set (𝕜 ⊗[ℤ] N)) := by
      have hle : ρ ≤ _root_.PointedCone.hull 𝕜 {g ∈ G | ℓ g = 0} := by
        rw [hρeq]
        exact Submodule.span_mono (Set.singleton_subset_iff.2
          ⟨⟨v, ⟨ρ, hρray, hρgen, hρeq⟩, rfl⟩, hgℓ⟩)
      exact hle hw
    rw [← hface] at hw'
    refine ⟨?_, hw'.2⟩
    have := hw'.1
    rw [← hgen] at this
    exact this
  refine Ideal.span_le.2 ?_
  rintro y ⟨x, ⟨hxP, w, hwρ, hw⟩, hxy⟩
  by_contra hyq
  have hyx : y = chi k P x hxP := Subtype.ext hxy.symm
  have hxF : x ∈ (F : Set M) := ⟨hxP, hyx ▸ hyq⟩
  rw [hFeq] at hxF
  exact hw (hxF.2 w (hρsub w hwρ))

end MMP

end
