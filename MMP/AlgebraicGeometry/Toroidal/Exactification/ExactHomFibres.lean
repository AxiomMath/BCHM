module
public import MMP.Algebra.Monoid.ToricMonoidHalfspaces
public import MMP.Analysis.Convex.Polyhedron.MinkowskiWeylPolyhedron
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.FaceGroupSplittingAux

/-!
# Fibres of an exact homomorphism over the saturated base lattice

Let `Q` be a toric monoid (`IsToricAddMonoid`) and `θ : ℕ^r → Q` a homomorphism whose group
completion `θᵍᵖ : ℤ^r → Qᵍᵖ` is injective and which is exact, `Q ∩ θᵍᵖ(ℤ^r) = θ(ℕ^r)`. Let
`L = {x ∈ Qᵍᵖ | n • x ∈ θᵍᵖ(ℤ^r) for some n ≥ 1}` be the saturation of `θᵍᵖ(ℤ^r)` in `Qᵍᵖ`.
Then for every `q₀ ∈ Q` the fibre `Q ∩ (q₀ + L)` is a finite union of translates
`q_l + θ(ℕ^r)` with `q_l ∈ Q`.

## Main results

* `IsToricAddMonoid.exists_finset_eq_biUnion_range_add_of_exact`: the fibre `Q ∩ (q₀ + L)` is a
  finite union of translates of `θ(ℕ^r)`.

## Implementation notes

* `Qᵍᵖ` is `Algebra.GrothendieckAddGroup Q` and `θᵍᵖ` is
  `Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of ∘ θ)`, with `ℕ^r = ι →₀ ℕ`
  for an arbitrary index type `ι` (it is finite as soon as `θᵍᵖ` is injective, `Qᵍᵖ` being finitely
  generated). Exactness is stated as the nontrivial inclusion `Q ∩ θᵍᵖ(ℤ^r) ⊆ θ(ℕ^r)`.
* An element `q ∈ Q` lies in `q₀ + L` exactly when `n • (q - q₀) ∈ θᵍᵖ(ℤ^r)` in `Qᵍᵖ` for some
  `n ≠ 0`; the fibre is stated as this subset of `Q`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

namespace MMP

open Algebra

/-- The inclusion `ℕ^ι → ℤ^ι`. -/
private noncomputable def ncast (ι : Type*) : (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

private theorem ncast_apply {ι : Type*} (r : ι →₀ ℕ) (i : ι) : ncast ι r i = (r i : ℤ) := rfl

/-- A rational vector satisfying integral inequalities whose integral solutions are nonnegative has
nonnegative coordinates. -/
private theorem nonneg_of_nonneg_int_forms {n N : ℕ} (c : Fin N → Fin n → ℤ)
    (hint : ∀ z : Fin n → ℤ, (∀ k, 0 ≤ ∑ i, c k i * z i) → ∀ i, 0 ≤ z i)
    (u : Fin n → ℚ) (hu : ∀ k, 0 ≤ ∑ i, (c k i : ℝ) * (u i : ℝ)) (i : Fin n) :
    0 ≤ (u i : ℝ) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) u
  choose z hz using hb
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hzq : ∀ i, ((b : ℤ) * z i : ℝ) = ((b : ℤ) : ℝ) ^ 2 * (u i : ℝ) := by
    intro i
    have h1 := hz i
    simp only [algebraMap_int_eq, eq_intCast, Algebra.smul_def] at h1
    have h2 : ((z i : ℤ) : ℚ) = ((b : ℤ) : ℚ) * u i := by
      simpa using h1
    have h3 : ((z i : ℤ) : ℝ) = ((b : ℤ) : ℝ) * (u i : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h2
      simpa using this
    rw [h3]
    push_cast
    ring
  have hpos : (0 : ℝ) < ((b : ℤ) : ℝ) ^ 2 := by
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
    positivity
  have := hint (fun i => (b : ℤ) * z i) (fun k => by
    have hk := hu k
    have : ((∑ i, c k i * ((b : ℤ) * z i) : ℤ) : ℝ) = ((b : ℤ) : ℝ) ^ 2 *
        ∑ i, (c k i : ℝ) * (u i : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hzq i
      push_cast at this
      calc (c k i : ℝ) * ((b : ℤ) * z i) = (c k i : ℝ) * (((b : ℤ) : ℝ) ^ 2 * u i) := by
            rw [this]
        _ = _ := by ring
    have h0 : (0 : ℝ) ≤ ((∑ i, c k i * ((b : ℤ) * z i) : ℤ) : ℝ) := by
      rw [this]
      exact mul_nonneg hpos.le hk
    exact_mod_cast h0) i
  have h5 : (0 : ℝ) ≤ ((b : ℤ) * z i : ℤ) := by exact_mod_cast this
  have h6 := hzq i
  push_cast at h5 h6
  rw [h6] at h5
  exact nonneg_of_mul_nonneg_right h5 hpos

/-- A cone given by integral inequalities whose integral points are nonnegative lies in the
nonnegative orthant. -/
private theorem orthant_of_recession {n N : ℕ} (c : Fin N → Fin n → ℤ)
    (hint : ∀ z : Fin n → ℤ, (∀ k, 0 ≤ ∑ i, c k i * z i) → ∀ i, 0 ≤ z i)
    (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ ∑ i, (c k i : ℝ) * x i) : ∀ i, 0 ≤ x i := by
  obtain ⟨m, v, hv⟩ := (MMP.exists_ratCone_eq_iff_exists_intForms
    {x : Fin n → ℝ | ∀ k, 0 ≤ ∑ i, (c k i : ℝ) * x i}).2 ⟨N, c, rfl⟩
  have hxC : x ∈ {x : Fin n → ℝ | ∀ k, 0 ≤ ∑ i, (c k i : ℝ) * x i} := hx
  have hvj : ∀ j i, 0 ≤ (v j i : ℝ) := by
    intro j i
    refine nonneg_of_nonneg_int_forms c hint (v j) (fun k => ?_) i
    have hmem : (fun i => (v j i : ℝ)) ∈
        {x : Fin n → ℝ | ∀ k, 0 ≤ ∑ i, (c k i : ℝ) * x i} := by
      rw [hv]
      refine ⟨Pi.single j 1, fun j' => by by_cases h : j' = j <;> simp [h], ?_⟩
      funext i'
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Pi.single_apply, hb]
      · simp
    exact hmem k
  rw [hv] at hxC
  obtain ⟨μ, hμ, rfl⟩ := hxC
  intro i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hμ j) (hvj j i)

/-- A rational polyhedron with recession cone in the nonnegative orthant is bounded below in each
coordinate. -/
private theorem exists_int_lower_bound {n N : ℕ} (c : Fin N → Fin n → ℤ) (a : Fin N → ℚ)
    (hint : ∀ z : Fin n → ℤ, (∀ k, 0 ≤ ∑ i, c k i * z i) → ∀ i, 0 ≤ z i) :
    ∃ B : Fin n → ℤ, ∀ x : Fin n → ℝ, (∀ k, (a k : ℝ) ≤ ∑ j, (c k j : ℝ) * x j) →
      ∀ j, (B j : ℝ) ≤ x j := by
  classical
  obtain ⟨P, hP⟩ := MMP.exists_finset_rat_eq_convexHull_add_of_intForms c a
  have hB : ∀ j, ∃ B : ℤ, ∀ p ∈ P, (B : ℝ) ≤ (p j : ℝ) := by
    intro j
    obtain ⟨M, hM⟩ := Finset.exists_le (P.image (fun p => -((p j : ℚ) : ℝ)))
    refine ⟨⌊-M⌋, fun p hp => ?_⟩
    have h1 := hM _ (Finset.mem_image_of_mem _ hp)
    have h2 := Int.floor_le (-M)
    linarith
  choose B hB using hB
  refine ⟨B, fun x hx j => ?_⟩
  have hx' : x ∈ {x : Fin n → ℝ | ∀ k, (a k : ℝ) ≤ ∑ j, (c k j : ℝ) * x j} := hx
  rw [hP] at hx'
  obtain ⟨p, hp, w, hw, rfl⟩ := Set.mem_add.1 hx'
  have hw0 := orthant_of_recession c hint w hw j
  have hconv : Convex ℝ {x : Fin n → ℝ | (B j : ℝ) ≤ x j} :=
    (convex_Ici (B j : ℝ)).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)
  have hsub : ((fun p : Fin n → ℚ => fun j => (p j : ℝ)) '' (P : Set (Fin n → ℚ))) ⊆
      {x : Fin n → ℝ | (B j : ℝ) ≤ x j} := by
    rintro _ ⟨p', hp', rfl⟩
    exact hB j p' hp'
  have := convexHull_min hsub hconv hp
  simp only [Set.mem_setOf_eq] at this
  simp only [Pi.add_apply]
  linarith

/-- Dickson's lemma: an up-closed subset of `ℕ^ι` is a finite union of translates of `ℕ^ι`. -/
private theorem dickson_aux {ι : Type*} [Finite ι] (S : Set (ι →₀ ℕ))
    (hS : ∀ p ∈ S, ∀ r : ι →₀ ℕ, p + r ∈ S) :
    ∃ M : Finset (ι →₀ ℕ), S = ⋃ m ∈ M, {p | ∃ r, p = m + r} := by
  classical
  let Mn : Set (ι →₀ ℕ) := {m | m ∈ S ∧ ∀ p ∈ S, ¬ p < m}
  have hanti : IsAntichain (· ≤ ·) Mn := by
    rw [isAntichain_iff_forall_not_lt]
    intro a ha b hb hab
    exact hb.2 a ha.1 hab
  have hfin : Mn.Finite := hanti.finite_of_wellQuasiOrdered (wellQuasiOrdered_le)
  refine ⟨hfin.toFinset, ?_⟩
  ext p
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.Finite.mem_toFinset, exists_prop]
  constructor
  · intro hp
    obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := ι →₀ ℕ)).has_min {x | x ∈ S ∧ x ≤ p} ⟨p, hp, le_rfl⟩
    refine ⟨m, ⟨hm.1, fun x hx hxm => hmin x ⟨hx, hxm.le.trans hm.2⟩ hxm⟩, p - m, ?_⟩
    ext i
    have := hm.2 i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    omega
  · rintro ⟨m, hm, r, rfl⟩
    exact hS m hm.1 r

/-- An up-closed subset of `ℤ^ι` which is bounded below is a finite union of translates of
`ℕ^ι`. -/
private theorem exists_finset_eq_biUnion_of_bddBelow {ι : Type*} [Finite ι] (S : Set (ι →₀ ℤ))
    (b : ι →₀ ℤ) (hb : ∀ y ∈ S, b ≤ y) (hS : ∀ y ∈ S, ∀ r : ι →₀ ℕ, y + ncast ι r ∈ S) :
    ∃ T : Finset (ι →₀ ℤ), S = ⋃ t ∈ T, {y | ∃ r : ι →₀ ℕ, y = t + ncast ι r} := by
  classical
  obtain ⟨M, hM⟩ := dickson_aux {p : ι →₀ ℕ | b + ncast ι p ∈ S} (fun p hp r => by
    simpa [map_add, add_assoc] using hS _ hp r)
  refine ⟨M.image (fun m => b + ncast ι m), ?_⟩
  ext y
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_image, exists_prop]
  constructor
  · intro hy
    have hyb := hb y hy
    set p : ι →₀ ℕ := Finsupp.mapRange Int.toNat rfl (y - b) with hp
    have hpy : b + ncast ι p = y := by
      ext i
      have := hyb i
      simp [ncast_apply, hp]
      omega
    have : p ∈ {p : ι →₀ ℕ | b + ncast ι p ∈ S} := by
      rw [Set.mem_setOf_eq, hpy]
      exact hy
    rw [hM] at this
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] at this
    obtain ⟨m, hm, r, hr⟩ := this
    refine ⟨b + ncast ι m, ⟨m, hm, rfl⟩, r, ?_⟩
    rw [← hpy, hr, map_add]
    abel
  · rintro ⟨_, ⟨m, hm, rfl⟩, r, rfl⟩
    have : m ∈ {p : ι →₀ ℕ | b + ncast ι p ∈ S} := by
      rw [hM]
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      exact ⟨m, hm, 0, by simp⟩
    exact hS _ this r

private theorem map_eq_sum_mul {ι G : Type*} [Fintype ι] [AddCommGroup G] (Ψ : (ι →₀ ℤ) →+ G)
    (ℓ : G →+ ℤ) (y : ι →₀ ℤ) :
    ℓ (Ψ y) = ∑ i, y i * ℓ (Ψ (Finsupp.single i 1)) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single y, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, smul_eq_mul]

/-- Adding an element of `ℕ^ι` preserves the nonnegativity of finitely many forms which are
nonnegative on the basis. -/
private theorem add_ncast_mem_of_forms_nonneg {ι G : Type*} [AddCommGroup G]
    (Ψ : (ι →₀ ℤ) →+ G) (s : Finset (G →+ ℤ))
    (hpos : ∀ i, ∀ ℓ ∈ s, 0 ≤ ℓ (Ψ (Finsupp.single i 1))) (g : G) :
    ∀ y ∈ {y : ι →₀ ℤ | ∀ ℓ ∈ s, 0 ≤ ℓ (g + Ψ y)}, ∀ r : ι →₀ ℕ,
      y + ncast ι r ∈ {y : ι →₀ ℤ | ∀ ℓ ∈ s, 0 ≤ ℓ (g + Ψ y)} := by
  classical
  intro y hy r ℓ hℓ
  have hr : 0 ≤ ℓ (Ψ (ncast ι r)) := by
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add f h hf hh =>
      rw [map_add, map_add, map_add]
      exact add_nonneg hf hh
    | single i m =>
      have : ncast ι (Finsupp.single i m) = (m : ℤ) • Finsupp.single i (1 : ℤ) := by
        ext j
        simp [ncast_apply, Finsupp.single_apply]
      rw [this, map_zsmul, map_zsmul, smul_eq_mul]
      exact mul_nonneg (by positivity) (hpos i ℓ hℓ)
  have := hy ℓ hℓ
  simp only [map_add] at this hr ⊢
  linarith

/-- The lattice points of `g + ℤ^ι` on which finitely many forms are nonnegative are bounded below,
provided the only elements of `ℤ^ι` on which the forms are all nonnegative lie in `ℕ^ι`. -/
private theorem exists_lower_bound_of_forms_nonneg {ι G : Type*} [Finite ι] [AddCommGroup G]
    (Ψ : (ι →₀ ℤ) →+ G) (s : Finset (G →+ ℤ))
    (hrec : ∀ y, (∀ ℓ ∈ s, 0 ≤ ℓ (Ψ y)) → ∀ i, 0 ≤ y i) (g : G) :
    ∃ b : ι →₀ ℤ, ∀ y ∈ {y : ι →₀ ℤ | ∀ ℓ ∈ s, 0 ≤ ℓ (g + Ψ y)}, b ≤ y := by
  classical
  haveI := Fintype.ofFinite ι
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let eN : s ≃ Fin s.card := s.equivFin
  let f : Fin s.card → (G →+ ℤ) := fun k => (eN.symm k).1
  have hf : ∀ k, f k ∈ s := fun k => (eN.symm k).2
  have hf' : ∀ ℓ ∈ s, ∃ k, f k = ℓ := fun ℓ hℓ => ⟨eN ⟨ℓ, hℓ⟩, by simp [f]⟩
  let c : Fin s.card → Fin n → ℤ := fun k j => f k (Ψ (Finsupp.single (e.symm j) 1))
  have hK : ∀ k (y : ι →₀ ℤ), f k (Ψ y) = ∑ j, c k j * y (e.symm j) := by
    intro k y
    rw [map_eq_sum_mul, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ => by simp only [c]; ring
  have hint : ∀ z : Fin n → ℤ, (∀ k, 0 ≤ ∑ i, c k i * z i) → ∀ i, 0 ≤ z i := by
    intro z hz i
    let y : ι →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => z (e i))
    have hy : ∀ ℓ ∈ s, 0 ≤ ℓ (Ψ y) := by
      intro ℓ hℓ
      obtain ⟨k, rfl⟩ := hf' ℓ hℓ
      rw [hK]
      simpa [y] using hz k
    have := hrec y hy (e.symm i)
    simpa [y] using this
  obtain ⟨B, hB⟩ := exists_int_lower_bound c (fun k => ((-(f k g) : ℤ) : ℚ)) hint
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => B (e i)), fun y hy i => ?_⟩
  have hx := hB (fun j => (y (e.symm j) : ℝ)) (fun k => by
    have h1 := hy (f k) (hf k)
    rw [map_add, hK] at h1
    have h2 : -(f k g) ≤ ∑ j, c k j * y (e.symm j) := by linarith
    have h3 : (((-(f k g) : ℤ) : ℚ) : ℝ) ≤ ((∑ j, c k j * y (e.symm j) : ℤ) : ℝ) := by
      push_cast; exact_mod_cast h2
    simpa using h3) (e i)
  have : B (e i) ≤ y i := by
    have : (B (e i) : ℝ) ≤ (y i : ℝ) := by simpa using hx
    exact_mod_cast this
  simpa using this

/-- The lattice points of `g + ℤ^ι` on which finitely many forms are nonnegative form a finite
union of translates of `ℕ^ι`, provided the forms are nonnegative on the basis and the only
elements of `ℤ^ι` on which they are all nonnegative lie in `ℕ^ι`. -/
private theorem exists_finset_eq_biUnion_core {ι G : Type*} [Finite ι] [AddCommGroup G]
    (Ψ : (ι →₀ ℤ) →+ G) (s : Finset (G →+ ℤ))
    (hpos : ∀ i, ∀ ℓ ∈ s, 0 ≤ ℓ (Ψ (Finsupp.single i 1)))
    (hrec : ∀ y, (∀ ℓ ∈ s, 0 ≤ ℓ (Ψ y)) → ∀ i, 0 ≤ y i) (g : G) :
    ∃ T : Finset (ι →₀ ℤ), {y | ∀ ℓ ∈ s, 0 ≤ ℓ (g + Ψ y)} =
      ⋃ t ∈ T, {y | ∃ r : ι →₀ ℕ, y = t + ncast ι r} := by
  obtain ⟨b, hb⟩ := exists_lower_bound_of_forms_nonneg Ψ s hrec g
  exact exists_finset_eq_biUnion_of_bddBelow _ b hb (add_ncast_mem_of_forms_nonneg Ψ s hpos g)

/-- The torsion of the quotient of a finitely generated abelian group by a subgroup is finite:
there are finitely many cosets of `Λ` in the saturation of `Λ`. -/
private theorem exists_finset_torsion_reps {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (Λ : AddSubgroup G) :
    ∃ R : Finset G, (∀ r ∈ R, ∃ n : ℕ, n ≠ 0 ∧ n • r ∈ Λ) ∧
      ∀ x : G, (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Λ) → ∃ r ∈ R, x - r ∈ Λ := by
  classical
  haveI : Module.Finite ℤ (G ⧸ Λ) := Module.Finite.of_surjective
    (QuotientAddGroup.mk' Λ).toIntLinearMap (QuotientAddGroup.mk'_surjective Λ)
  have hfin : Finite (Submodule.torsion ℤ (G ⧸ Λ)) :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ (G ⧸ Λ)) (Submodule.torsion_isTorsion)
  have hT : ((Submodule.torsion ℤ (G ⧸ Λ) : Submodule ℤ (G ⧸ Λ)) : Set (G ⧸ Λ)).Finite :=
    Set.finite_coe_iff.1 hfin
  have hmem : ∀ m : G ⧸ Λ, m ∈ Submodule.torsion ℤ (G ⧸ Λ) ↔ ∃ n : ℕ, n ≠ 0 ∧ n • m = 0 := by
    intro m
    rw [Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, h⟩
      refine ⟨a.natAbs, Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero ha), ?_⟩
      rcases Int.natAbs_eq a with h' | h'
      · rw [← natCast_zsmul, ← h']; exact h
      · rw [← natCast_zsmul, show ((a.natAbs : ℕ) : ℤ) = -a by omega, neg_smul]
        have : a • m = 0 := h
        rw [this, neg_zero]
    · rintro ⟨n, hn, h⟩
      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩, ?_⟩
      show (n : ℤ) • m = 0
      rw [natCast_zsmul]; exact h
  have hR : ((fun m : G ⧸ Λ => Quotient.out m) ''
      ((Submodule.torsion ℤ (G ⧸ Λ) : Submodule ℤ (G ⧸ Λ)) : Set (G ⧸ Λ))).Finite := hT.image _
  refine ⟨hR.toFinset, ?_, ?_⟩
  · intro r hr
    rw [Set.Finite.mem_toFinset] at hr
    obtain ⟨m, hm, rfl⟩ := hr
    obtain ⟨n, hn, h⟩ := (hmem m).1 hm
    refine ⟨n, hn, ?_⟩
    rw [← QuotientAddGroup.eq_zero_iff]
    have : (QuotientAddGroup.mk (Quotient.out m) : G ⧸ Λ) = m := Quotient.out_eq' m
    rw [QuotientAddGroup.mk_nsmul, this]; exact h
  · rintro x ⟨n, hn, h⟩
    have hx : (QuotientAddGroup.mk x : G ⧸ Λ) ∈ Submodule.torsion ℤ (G ⧸ Λ) := by
      rw [hmem]
      refine ⟨n, hn, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).2 h
    refine ⟨Quotient.out (QuotientAddGroup.mk x : G ⧸ Λ), ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]; exact ⟨_, hx, rfl⟩
    · rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact (Quotient.out_eq' _).symm

/-- The group completion `ℤ^ι → Qᵍᵖ` of `θ`, defined on `ι →₀ ℤ`. -/
private noncomputable def psi {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) :
    (ι →₀ ℤ) →+ GrothendieckAddGroup Q :=
  Finsupp.liftAddHom fun i => zmultiplesHom _ (GrothendieckAddGroup.of (θ (Finsupp.single i 1)))

private theorem psi_ncast {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) (r : ι →₀ ℕ) :
    psi θ (ncast ι r) = GrothendieckAddGroup.of (θ r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => rw [map_add, map_add, hf, hh, map_add, map_add]
  | single i m =>
    have : ncast ι (Finsupp.single i m) = Finsupp.single i (m : ℤ) := by
      ext j
      by_cases h : i = j <;> simp [ncast_apply, Finsupp.single_apply, h]
    rw [this, psi, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, natCast_zsmul,
      ← map_nsmul, ← map_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem exists_ncast_sub {ι : Type*} (y : ι →₀ ℤ) :
    ∃ a b : ι →₀ ℕ, y = ncast ι a - ncast ι b := by
  refine ⟨Finsupp.mapRange Int.toNat rfl y, Finsupp.mapRange (fun z => (-z).toNat) (by simp) y, ?_⟩
  ext i
  simp only [Finsupp.coe_sub, Pi.sub_apply, ncast_apply, Finsupp.mapRange_apply]
  omega

private theorem psi_sub {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) (a b : ι →₀ ℕ) :
    psi θ (ncast ι a - ncast ι b) = GrothendieckAddGroup.lift
      ((GrothendieckAddGroup.of (M := Q)).comp θ)
        (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) := by
  rw [map_sub, map_sub, psi_ncast, psi_ncast, Helpers_lem_tzn1_or_face_splitting.lift_of',
    Helpers_lem_tzn1_or_face_splitting.lift_of']
  rfl

private theorem range_lift_eq_range_psi {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) :
    Set.range (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) =
      Set.range (psi θ) := by
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨a, b, rfl⟩ := Helpers_lem_tzn1_or_face_splitting.exists_of_sub d
    exact ⟨_, psi_sub θ a b⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨a, b, rfl⟩ := exists_ncast_sub y
    exact ⟨_, (psi_sub θ a b).symm⟩

private theorem psi_injective {Q ι : Type*} [AddCommMonoid Q] [IsCancelAdd Q] (θ : (ι →₀ ℕ) →+ Q)
    (hinj : Function.Injective
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ))) :
    Function.Injective (psi θ) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨a, b, rfl⟩ := exists_ncast_sub y
  rw [psi_sub, ← map_zero
    (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ))] at hy
  have := hinj hy
  rw [sub_eq_zero] at this
  have h2 := GrothendieckAddGroup.of_injective this
  rw [h2, sub_self]

private theorem nonneg_of_mem_range_of {Q : Type*} [AddCommMonoid Q]
    {s : Finset (GrothendieckAddGroup Q →+ ℤ)}
    (hs : Set.range (GrothendieckAddGroup.of (M := Q)) = {x | ∀ ℓ ∈ s, 0 ≤ ℓ x}) (x : Q) :
    ∀ ℓ ∈ s, 0 ≤ ℓ (GrothendieckAddGroup.of x) := by
  intro ℓ hℓ
  have : GrothendieckAddGroup.of x ∈ Set.range (GrothendieckAddGroup.of (M := Q)) := ⟨x, rfl⟩
  rw [hs] at this
  exact this ℓ hℓ

private theorem psi_single_nonneg {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q)
    {s : Finset (GrothendieckAddGroup Q →+ ℤ)}
    (hs : Set.range (GrothendieckAddGroup.of (M := Q)) = {x | ∀ ℓ ∈ s, 0 ≤ ℓ x}) :
    ∀ i, ∀ ℓ ∈ s, 0 ≤ ℓ (psi θ (Finsupp.single i 1)) := by
  intro i ℓ hℓ
  have : psi θ (Finsupp.single i 1) = GrothendieckAddGroup.of (θ (Finsupp.single i 1)) := by
    rw [psi, Finsupp.liftAddHom_apply_single]
    simp
  rw [this]
  exact nonneg_of_mem_range_of hs _ ℓ hℓ

private theorem nonneg_of_forms_nonneg {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q)
    {s : Finset (GrothendieckAddGroup Q →+ ℤ)}
    (hs : Set.range (GrothendieckAddGroup.of (M := Q)) = {x | ∀ ℓ ∈ s, 0 ≤ ℓ x})
    (hexact : ∀ q : Q, GrothendieckAddGroup.of q ∈
      Set.range (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) →
        q ∈ Set.range θ)
    (hΨ : Function.Injective (psi θ)) :
    ∀ y, (∀ ℓ ∈ s, 0 ≤ ℓ (psi θ y)) → ∀ i, 0 ≤ y i := by
  intro y hy i
  have h1 : psi θ y ∈ Set.range (GrothendieckAddGroup.of (M := Q)) := by
    rw [hs]
    exact hy
  obtain ⟨q, hq⟩ := h1
  obtain ⟨p, hp⟩ := hexact q (by rw [range_lift_eq_range_psi θ]; exact ⟨y, hq.symm⟩)
  have h2 : psi θ y = psi θ (ncast ι p) := by rw [psi_ncast, hp, hq]
  rw [hΨ h2, ncast_apply]
  positivity

/-- The fibre of `Q → Qᵍᵖ` over a coset `g + θᵍᵖ(ℤ^ι)` is a finite union of translates of
`θ(ℕ^ι)`. -/
private theorem exists_finset_fibre_eq_biUnion {Q ι : Type*} [AddCommMonoid Q] [IsCancelAdd Q]
    [Finite ι] (θ : (ι →₀ ℕ) →+ Q) {s : Finset (GrothendieckAddGroup Q →+ ℤ)}
    (hs : Set.range (GrothendieckAddGroup.of (M := Q)) = {x | ∀ ℓ ∈ s, 0 ≤ ℓ x})
    (hrec : ∀ y, (∀ ℓ ∈ s, 0 ≤ ℓ (psi θ y)) → ∀ i, 0 ≤ y i) (g : GrothendieckAddGroup Q) :
    ∃ t : Finset Q, {q : Q | ∃ y, GrothendieckAddGroup.of q = g + psi θ y} =
      ⋃ q' ∈ t, Set.range fun p ↦ q' + θ p := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_eq_biUnion_core (psi θ) s (psi_single_nonneg θ hs) hrec g
  have hq : ∀ t : ι →₀ ℤ, ∃ q : Q, t ∈ T → GrothendieckAddGroup.of q = g + psi θ t := by
    intro t
    by_cases ht : t ∈ T
    · have h1 : t ∈ {y : ι →₀ ℤ | ∀ ℓ ∈ s, 0 ≤ ℓ (g + psi θ y)} := by
        rw [hT]
        exact Set.mem_iUnion₂.2 ⟨t, ht, 0, by simp⟩
      have h2 : g + psi θ t ∈ Set.range (GrothendieckAddGroup.of (M := Q)) := by
        rw [hs]
        exact h1
      obtain ⟨q, hq⟩ := h2
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose qf hqf using hq
  refine ⟨T.image qf, ?_⟩
  ext q
  constructor
  · rintro ⟨y, hy⟩
    have h1 : y ∈ {y : ι →₀ ℤ | ∀ ℓ ∈ s, 0 ≤ ℓ (g + psi θ y)} := by
      intro ℓ hℓ
      rw [← hy]
      exact nonneg_of_mem_range_of hs q ℓ hℓ
    rw [hT] at h1
    obtain ⟨t, ht, r, rfl⟩ := Set.mem_iUnion₂.1 h1
    refine Set.mem_iUnion₂.2 ⟨qf t, Finset.mem_image_of_mem _ ht, r, ?_⟩
    apply GrothendieckAddGroup.of_injective
    rw [hy, map_add, hqf t ht, map_add, psi_ncast, add_assoc]
  · intro hqm
    obtain ⟨q', hq', p, rfl⟩ := Set.mem_iUnion₂.1 hqm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq'
    refine ⟨t + ncast ι p, ?_⟩
    rw [map_add, map_add, hqf t ht, psi_ncast, add_assoc]

/-- The set of `q ∈ Q` with `q - q₀` in the saturation of `θᵍᵖ(ℤ^ι)` is a finite union of
translates of `θ(ℕ^ι)`, once each coset of `θᵍᵖ(ℤ^ι)` has such a description and the saturation
has finitely many cosets. -/
private theorem exists_finset_saturation_fibre_eq_biUnion {Q ι : Type*} [AddCommMonoid Q]
    (θ : (ι →₀ ℕ) →+ Q) (q₀ : Q) (sf : GrothendieckAddGroup Q → Finset Q)
    (hsf : ∀ g, {q : Q | ∃ y, GrothendieckAddGroup.of q = g + psi θ y} =
      ⋃ q' ∈ sf g, Set.range fun p ↦ q' + θ p)
    (R : Finset (GrothendieckAddGroup Q))
    (hR1 : ∀ r ∈ R, ∃ n : ℕ, n ≠ 0 ∧ n • r ∈ (psi θ).range)
    (hR2 : ∀ x : GrothendieckAddGroup Q, (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ (psi θ).range) →
      ∃ r ∈ R, x - r ∈ (psi θ).range) :
    ∃ s : Finset Q,
      {q : Q | ∃ n : ℕ, n ≠ 0 ∧
        n • (GrothendieckAddGroup.of q - GrothendieckAddGroup.of q₀) ∈
          Set.range (GrothendieckAddGroup.lift
            ((GrothendieckAddGroup.of (M := Q)).comp θ))} =
        ⋃ q' ∈ s, Set.range fun p ↦ q' + θ p := by
  classical
  have hrange := range_lift_eq_range_psi θ
  refine ⟨R.biUnion fun r => sf (GrothendieckAddGroup.of q₀ + r), ?_⟩
  ext q
  constructor
  · rintro ⟨n, hn, hmem⟩
    rw [hrange] at hmem
    obtain ⟨y, hy⟩ := hmem
    obtain ⟨r, hrR, hr⟩ := hR2 (GrothendieckAddGroup.of q - GrothendieckAddGroup.of q₀)
      ⟨n, hn, AddMonoidHom.mem_range.2 ⟨y, hy⟩⟩
    obtain ⟨y', hy'⟩ := AddMonoidHom.mem_range.1 hr
    have hq : q ∈ ⋃ q' ∈ sf (GrothendieckAddGroup.of q₀ + r), Set.range fun p ↦ q' + θ p := by
      rw [← hsf]
      refine ⟨y', ?_⟩
      rw [add_assoc, hy']
      abel
    obtain ⟨q', hq', hq''⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_iUnion₂.2 ⟨q', Finset.mem_biUnion.2 ⟨r, hrR, hq'⟩, hq''⟩
  · intro hq
    obtain ⟨q', hq', hq''⟩ := Set.mem_iUnion₂.1 hq
    obtain ⟨r, hrR, hq'⟩ := Finset.mem_biUnion.1 hq'
    have hq3 : q ∈ ⋃ q' ∈ sf (GrothendieckAddGroup.of q₀ + r), Set.range fun p ↦ q' + θ p :=
      Set.mem_iUnion₂.2 ⟨q', hq', hq''⟩
    rw [← hsf] at hq3
    obtain ⟨y, hy⟩ := hq3
    obtain ⟨n, hn, hnr⟩ := hR1 r hrR
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.1 hnr
    refine ⟨n, hn, ?_⟩
    rw [hrange]
    refine ⟨z + n • y, ?_⟩
    have : GrothendieckAddGroup.of q - GrothendieckAddGroup.of q₀ = r + psi θ y := by
      rw [hy]
      abel
    rw [map_add, map_nsmul, hz, this, smul_add]

/-- Let `Q` be a toric monoid and `θ : ℕ^ι → Q` a homomorphism whose group completion is
injective and which is exact (`Q ∩ θᵍᵖ(ℤ^ι) = θ(ℕ^ι)`). Then for every `q₀ ∈ Q` the set of
`q ∈ Q` with `q - q₀` in the saturation `L = {x | ∃ n ≠ 0, n • x ∈ θᵍᵖ(ℤ^ι)}` of `θᵍᵖ(ℤ^ι)`
is a finite union of translates `q' + θ(ℕ^ι)`. -/
@[mmp "lem_tzn1_or_exact_fibres"]
public theorem IsToricAddMonoid.exists_finset_eq_biUnion_range_add_of_exact {Q ι : Type*}
    [AddCommMonoid Q] [IsToricAddMonoid Q] (θ : (ι →₀ ℕ) →+ Q)
    (hinj : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)))
    (hexact : ∀ q : Q, Algebra.GrothendieckAddGroup.of q ∈
      Set.range (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)) → q ∈ Set.range θ)
    (q₀ : Q) :
    ∃ s : Finset Q,
      {q : Q | ∃ n : ℕ, n ≠ 0 ∧
        n • (Algebra.GrothendieckAddGroup.of q - Algebra.GrothendieckAddGroup.of q₀) ∈
          Set.range (Algebra.GrothendieckAddGroup.lift
            ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ))} =
        ⋃ q' ∈ s, Set.range fun p ↦ q' + θ p := by
  obtain ⟨s, hs⟩ := IsToricAddMonoid.exists_finset_range_of_eq_setOf_nonneg Q
  haveI : Module.Finite ℤ (GrothendieckAddGroup Q) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 inferInstance)
  have hΨ := psi_injective θ hinj
  haveI : Finite ι := by
    haveI : Module.Finite ℤ (ι →₀ ℤ) :=
      Module.Finite.of_injective (psi θ).toIntLinearMap hΨ
    exact Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ι ℤ (ι →₀ ℤ))
  choose sf hsf using
    exists_finset_fibre_eq_biUnion θ hs (nonneg_of_forms_nonneg θ hs hexact hΨ)
  obtain ⟨R, hR1, hR2⟩ := exists_finset_torsion_reps (psi θ).range
  exact exists_finset_saturation_fibre_eq_biUnion θ q₀ sf hsf R hR1 hR2

end MMP