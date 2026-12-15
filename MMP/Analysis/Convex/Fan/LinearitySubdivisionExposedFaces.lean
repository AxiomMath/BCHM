module
public import MMP.Analysis.Convex.RationalCone.FiniteRays
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.Analysis.Convex.RationalCone.ToricMonoidRays
public import MMP.Analysis.Convex.Fan.LinearityConeInequalities

/-!
# Linearity subdivisions cut out by rational linear forms

Let `N` and `M` be dual lattices, `N_ℝ = ℝ ⊗[ℤ] N` and `M_ℚ = ℚ ⊗[ℤ] M`, and write `⟨·, ·⟩` for the
induced pairing. Let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral cone, let `P_σ ⊆ M` be the
monoid of lattice points of its dual cone (`toricMonoid`), and let `ℓ_1, …, ℓ_s ∈ M_ℚ` (`s ≥ 1`) be
rational linear forms. Put `κ_i = {u ∈ σ : ⟨ℓ_i, u⟩ ≤ ⟨ℓ_j, u⟩ for all j}`. Then there is a finite
nonempty set `A ⊆ P_σ` whose linearity subdivision `Σ_A` (`linearitySubdivision`) is exactly the
set of faces of the cones `κ_1, …, κ_s`. One may take `A = {a_1, …, a_s}` with
`a_i = k ℓ_i + c m₀`, where `k ≥ 1` is an integer with `k ℓ_i ∈ M` for all `i`, `m₀ ∈ P_σ` is a
lattice point with `⟨m₀, v⟩ ≥ 1` for the primitive generator `v` of every ray of `σ`, and `c` is an
integer with `c ≥ |⟨k ℓ_i, v⟩|` for every `i` and every such `v`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_eq_setOf_isExposedFaceOf`: for a
  salient rational polyhedral cone `σ` and a nonempty finite family of rational forms `ℓ i` with
  `κ i = {u ∈ σ | ∀ j, ⟨ℓ i, u⟩ ≤ ⟨ℓ j, u⟩}`, there is a nonempty finite `A ⊆ P_σ` whose linearity
  subdivision is the set of exposed faces (`PointedCone.IsExposedFaceOf`) of the `κ i`.

## Implementation notes

The lattices `N` and `M` are encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free
of finite rank, and `N_ℝ` is generalized to `𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`. The
pairing `⟨x, u⟩` of `x : 𝕜 ⊗[ℤ] M` and `u : 𝕜 ⊗[ℤ] N` is `pairingBaseChange 𝕜 p x u`.

A rational form `ℓ ∈ M_ℚ` is recorded through its image in `M_𝕜 = 𝕜 ⊗[ℤ] M`: an element `ℓ` such
that `k • ℓ = 1 ⊗ₜ m` for some integer `k ≥ 1` and some `m ∈ M`. Since `M` is free, `M_ℚ → M_𝕜` is
injective, so these are exactly the elements of `M_ℚ`.

The forms are indexed by an arbitrary nonempty finite type `ι` rather than by `{1, …, s}`; the
hypothesis `s ≥ 1` is `Nonempty ι`. The `κ i` are given as pointed cones whose underlying sets are
`{u ∈ σ | ∀ j, ⟨ℓ i, u⟩ ≤ ⟨ℓ j, u⟩}`; that they are strictly convex rational polyhedral cones
contained in `σ` follows from this description, so it is not assumed. Salience of `σ` cannot be
dropped: for `M = N = ℤ` with `p` the multiplication pairing, `σ` the whole line `𝕜 ⊗[ℤ] ℤ`,
`ℓ_1 = 0` and `ℓ_2 = 1`, the `κ_i` are the two half-lines, while `P_σ = {0}` and the only linearity
subdivision is `{σ}`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

/-- A finite family of elements of `𝕜 ⊗[ℤ] M`, each having a positive integer multiple of the form
`1 ⊗ₜ m`, has a common such integer multiple. -/
public theorem exists_natCast_smul_eq_tmul_of_forall {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M]
    [Finite ι] (ℓ : ι → 𝕜 ⊗[ℤ] M)
    (hℓ : ∀ i, ∃ k : ℕ, k ≠ 0 ∧ ∃ m : M, (k : 𝕜) • ℓ i = (1 : 𝕜) ⊗ₜ[ℤ] m) :
    ∃ K : ℕ, K ≠ 0 ∧ ∀ i, ∃ m : M, (K : 𝕜) • ℓ i = (1 : 𝕜) ⊗ₜ[ℤ] m := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  choose k hk0 mm hmm using hℓ
  refine ⟨∏ i, k i, Finset.prod_ne_zero_iff.2 (fun i _ => hk0 i), fun i => ?_⟩
  refine ⟨(∏ j ∈ Finset.univ.erase i, k j) • mm i, ?_⟩
  have hKeq : ∏ j, k j = (∏ j ∈ Finset.univ.erase i, k j) * k i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [TensorProduct.tmul_smul, ← hmm i, ← Nat.cast_smul_eq_nsmul 𝕜 (∏ j ∈ Finset.univ.erase i, k j),
    hKeq, Nat.cast_mul, mul_smul]

/-- For a salient rational polyhedral cone `σ` and a finite family `m : ι → M`, there is a natural
number `c` with `-⟨m i, v⟩ ≤ c` for the primitive generator `v` of every ray of `σ`. -/
public theorem PointedCone.IsRationalPolyhedral.exists_forall_neg_pairing_le_natCast
    {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Finite ι]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (m : ι → M) :
    ∃ c : ℕ, ∀ i ρ, PointedCone.IsRayOf p ρ σ → ∀ v : N,
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → -(p (m i) v) ≤ (c : ℤ) := by
  classical
  have hfin := PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf (R := ℤ) hσ p
  set V : Set N := {v | ∃ ρ, PointedCone.IsRayOf p ρ σ ∧
    TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}
  have hV : V.Finite := by
    refine (hfin.biUnion (t := fun ρ => {v : N |
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}) ?_).subset ?_
    · exact fun ρ hρ => Set.Subsingleton.finite fun x hx y hy =>
        (PointedCone.IsRayOf.existsUnique_primitive_generator hσ hσs hρ).unique hx hy
    · exact fun v ⟨ρ, hρ, h1, h2⟩ => Set.mem_biUnion hρ ⟨h1, h2⟩
  haveI : Finite V := hV.to_subtype
  obtain ⟨B, hB⟩ := (Set.finite_range (fun x : ι × V => -(p (m x.1) x.2))).bddAbove
  exact ⟨B.toNat, fun i ρ hρ v hlat hhull =>
    (hB ⟨(i, ⟨v, ρ, hρ, hlat, hhull⟩), rfl⟩).trans (Int.self_le_toNat B)⟩

/-- Let `𝕜` be a linearly ordered field, let `M` and `N` be abelian groups with `N` free of finite
rank, let `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` be a perfect pairing, and write `⟨x, u⟩` for
`pairingBaseChange 𝕜 p x u`. Let `σ` be a salient rational polyhedral cone in `𝕜 ⊗[ℤ] N`, let
`ℓ : ι → 𝕜 ⊗[ℤ] M` be a family indexed by a nonempty finite type `ι` such that each `ℓ i` has a
positive integer multiple of the form `1 ⊗ₜ m` with `m : M`, and let `κ i` be the pointed cone
`{u ∈ σ | ∀ j, ⟨ℓ i, u⟩ ≤ ⟨ℓ j, u⟩}`. Then there is a finite set `A : Finset M` with
`hA : A.Nonempty` and `A ⊆ toricMonoid 𝕜 p σ` whose linearity subdivision
`linearitySubdivision 𝕜 p σ A hA` is the set of exposed faces of the cones `κ i`. -/
@[mmp "lem_tsr_res_projective_criterion"]
public theorem PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_eq_setOf_isExposedFaceOf
    {𝕜 M N ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] [Finite ι] [Nonempty ι]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (ℓ : ι → 𝕜 ⊗[ℤ] M) (hℓ : ∀ i, ∃ k : ℕ, k ≠ 0 ∧ ∃ m : M, (k : 𝕜) • ℓ i = (1 : 𝕜) ⊗ₜ[ℤ] m)
    (κ : ι → _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (hκ : ∀ i, (κ i : Set (𝕜 ⊗[ℤ] N)) =
      {u | u ∈ σ ∧ ∀ j, pairingBaseChange 𝕜 p (ℓ i) u ≤ pairingBaseChange 𝕜 p (ℓ j) u}) :
    ∃ (A : Finset M) (hA : A.Nonempty), (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ∧
      linearitySubdivision 𝕜 p σ A hA = {τ | ∃ i, PointedCone.IsExposedFaceOf p τ (κ i)} := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨K, hK0, hKm⟩ := exists_natCast_smul_eq_tmul_of_forall ℓ hℓ
  have hKpos : (0 : 𝕜) < (K : 𝕜) := by exact_mod_cast Nat.pos_of_ne_zero hK0
  choose m hm using hKm
  obtain ⟨m₀, hm₀mem, hm₀⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  obtain ⟨c, hcB⟩ := PointedCone.IsRationalPolyhedral.exists_forall_neg_pairing_le_natCast p hσ hσs m
  set a : ι → M := fun i => m i + c • m₀ with hadef
  have hamem : ∀ i, a i ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := by
    intro i
    have h := PointedCone.IsRationalPolyhedral.coe_toricMonoid_eq_setOf_isRayOf p hσ hσs
    have : a i ∈ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) : Set M) := by
      rw [h]
      intro ρ hρ v hlat hhull
      have : p (a i) v = p (m i) v + (c : ℤ) * p m₀ v := by
        simp [hadef]
      rw [this]
      nlinarith [hm₀ ρ hρ v hhull, hcB i ρ hρ v hlat hhull, Int.natCast_nonneg c]
    exact this
  have hdiff : ∀ i j, a j - a i = m j - m i := by
    intro i j
    simp only [hadef]
    abel
  have hpair : ∀ i j u, pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (a j - a i)) u =
      (K : 𝕜) * (pairingBaseChange 𝕜 p (ℓ j) u - pairingBaseChange 𝕜 p (ℓ i) u) := by
    intro i j u
    rw [hdiff, TensorProduct.tmul_sub, ← hm i, ← hm j]
    simp [mul_sub]
  have hA : (Finset.univ.image a).Nonempty := Finset.univ_nonempty.image _
  have hcarrier : ∀ i, {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (a i)) u =
      orderFunction 𝕜 p (Finset.univ.image a) hA u} = (κ i : Set (𝕜 ⊗[ℤ] N)) := by
    intro i
    rw [setOf_mem_and_pairingBaseChange_eq_orderFunction p σ _ hA
      (Finset.mem_image_of_mem a (Finset.mem_univ i)), hκ i]
    ext u
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    rw [hpair, mul_nonneg_iff_of_pos_left hKpos, sub_nonneg]
  refine ⟨Finset.univ.image a, hA, ?_, ?_⟩
  · rintro _ hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hamem i
  · ext τ
    constructor
    · rintro ⟨_, ha, σa, hσa, hτ⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      have : σa = κ i := SetLike.coe_injective (by rw [hσa, hcarrier i])
      subst this
      exact ⟨i, hτ⟩
    · rintro ⟨i, hτ⟩
      exact ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i), κ i, (hcarrier i).symm, hτ⟩

end MMP

end
