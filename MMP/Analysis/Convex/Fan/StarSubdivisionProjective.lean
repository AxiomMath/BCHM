module
public import MMP.Analysis.Convex.Fan.StarSubdivision
public import MMP.Analysis.Convex.Fan.LinearitySubdivisionIsFan
public import MMP.Analysis.Convex.Fan.LinearitySubdivisionExposedFaces
public import MMP.Analysis.Convex.Fan.FanNestedFaces
public import MMP.Analysis.Convex.RationalCone.ToricMonoidDualPresentation

/-!
# Star subdivisions of projective subdivisions are projective

Let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral cone, `A ⊆ M` a finite nonempty set and
`v ∈ σ ∩ N` a nonzero lattice point. The linearity subdivision `Σ_A` of `σ` is a fan with support
`σ`, and its star subdivision `Σ_A^*(v)` at `v` is again a linearity subdivision `Σ_{A'}` of `σ`,
for a finite nonempty set `A' ⊆ P_σ = σ^∨ ∩ M` of lattice points of the dual cone. Calling a
subdivision of `σ` projective when it is a linearity subdivision `Σ_A` with `A ⊆ P_σ`, star
subdivisions of projective subdivisions are therefore projective.

The cones of `Σ_A^*(v)` are the faces of the linearity cones `σ_a` with `v ∉ σ_a` and of the cones
`κ_{a,j} = cone(F_{a,j}, v)`, where `F_{a,j}` runs over the facets of `σ_a ∋ v` cut out by the
generators `m_{a,j}` of `σ_a^∨` that are positive on `v`. Perturbing `a` by a small rational
multiple of `m_{a,j} / ⟨m_{a,j}, v⟩` gives rational forms whose minimum loci are exactly these
cones, and `PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_eq_setOf_isExposedFaceOf`
turns such forms into a set `A' ⊆ P_σ`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_starSubdivision_linearitySubdivision_eq`: for a salient
  rational polyhedral cone `σ`, a nonempty finite `A ⊆ M` and a nonzero `v ∈ N` with `1 ⊗ₜ v ∈ σ`,
  there is a nonempty finite `A' ⊆ toricMonoid 𝕜 p σ` with
  `starSubdivision (linearitySubdivision 𝕜 p σ A hA) (1 ⊗ₜ v) = linearitySubdivision 𝕜 p σ A' hA'`.

## Implementation notes

The lattice `N` is a finite free `ℤ`-module, paired with `M` by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and `N_ℝ` is generalized to the base change `𝕜 ⊗[ℤ] N` for a linearly
ordered field `𝕜`; the lattice point `v ∈ N` is the vector `(1 : 𝕜) ⊗ₜ v`. The theorem does
not assume `A ⊆ P_σ`, which the construction does not use; the set `A'` it produces still
satisfies `A' ⊆ P_σ`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

section Abstract

variable {𝕜 W ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup W]
  [Module 𝕜 W]

/-- `F + 𝕜≥0 • V`. -/
private def coneJoin (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] {W : Type*} [AddCommGroup W]
    [Module 𝕜 W] (F : Set W) (V : W) : Set W :=
  {u | ∃ x ∈ F, ∃ c : 𝕜, 0 ≤ c ∧ u = x + c • V}

private theorem subset_coneJoin (F : Set W) (V : W) : F ⊆ coneJoin 𝕜 F V :=
  fun x hx => ⟨x, hx, 0, le_rfl, by simp⟩

private theorem step1a {f : ι → W →ₗ[𝕜] 𝕜} {D : Finset ι} {X : Set W} {V : W}
    (hX : ∀ u, u ∈ X ↔ ∀ m ∈ D, 0 ≤ f m u) (hV : V ∈ X) {u : W} (hu : u ∈ X) {c : 𝕜} :
    u - c • V ∈ X ↔ ∀ m ∈ D, 0 < f m V → c ≤ f m u / f m V := by
  rw [hX]
  refine forall₂_congr fun m hm => ?_
  have hVm : 0 ≤ f m V := (hX V).1 hV m hm
  have hum : 0 ≤ f m u := (hX u).1 hu m hm
  rw [map_sub, map_smul, smul_eq_mul]
  rcases hVm.eq_or_lt with h | h
  · rw [← h]; simp [hum]
  · rw [le_div_iff₀ h, sub_nonneg]
    exact ⟨fun h1 _ => h1, fun h1 => h1 h⟩

private theorem coneJoin_subset {f : ι → W →ₗ[𝕜] 𝕜} {D : Finset ι} {X F : Set W} {V : W}
    (hX : ∀ u, u ∈ X ↔ ∀ m ∈ D, 0 ≤ f m u) (hV : V ∈ X) (hF : F ⊆ X) :
    coneJoin 𝕜 F V ⊆ X := by
  rintro _ ⟨x, hx, c, hc, rfl⟩
  have hx' := (hX x).1 (hF hx)
  have hV' := (hX V).1 hV
  rw [hX]
  intro m hm
  rw [map_add, map_smul, smul_eq_mul]
  exact add_nonneg (hx' m hm) (mul_nonneg hc (hV' m hm))

private theorem step1b {f : ι → W →ₗ[𝕜] 𝕜} {D : Finset ι} {X : Set W} {V : W}
    (hX : ∀ u, u ∈ X ↔ ∀ m ∈ D, 0 ≤ f m u) (hV : V ∈ X) {m : ι} (hm : m ∈ D)
    (hmV : 0 < f m V) {u : W} :
    u ∈ coneJoin 𝕜 (X ∩ {y | f m y = 0}) V ↔
      u ∈ X ∧ ∀ m' ∈ D, 0 < f m' V → f m u / f m V ≤ f m' u / f m' V := by
  constructor
  · rintro ⟨x, ⟨hx, hfx⟩, c, hc, rfl⟩
    have hmem : x + c • V ∈ X :=
      coneJoin_subset hX hV Set.inter_subset_left ⟨x, ⟨hx, hfx⟩, c, hc, rfl⟩
    refine ⟨hmem, fun m' hm' hm'V => ?_⟩
    have hfx' : f m x = 0 := hfx
    have h1 : f m (x + c • V) / f m V = c := by
      rw [map_add, map_smul, smul_eq_mul, hfx', zero_add]
      field_simp
    rw [h1, le_div_iff₀ hm'V, map_add, map_smul, smul_eq_mul]
    nlinarith [(hX x).1 hx m' hm']
  · rintro ⟨hu, hmin⟩
    have hc : 0 ≤ f m u / f m V := div_nonneg ((hX u).1 hu m hm) hmV.le
    have hx : u - (f m u / f m V) • V ∈ X :=
      (step1a hX hV hu).2 fun m' hm' h' => hmin m' hm' h'
    refine ⟨u - (f m u / f m V) • V, ⟨hx, ?_⟩, f m u / f m V, hc, by simp⟩
    show f m (u - (f m u / f m V) • V) = 0
    rw [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring

private theorem exists_mem_coneJoin {f : ι → W →ₗ[𝕜] 𝕜} {D : Finset ι} {X : Set W} {V : W}
    (hX : ∀ u, u ∈ X ↔ ∀ m ∈ D, 0 ≤ f m u) (hV : V ∈ X) {u : W} (hu : u ∈ X)
    (hJ : ∃ m ∈ D, 0 < f m V) :
    ∃ m ∈ D, 0 < f m V ∧ u ∈ coneJoin 𝕜 (X ∩ {y | f m y = 0}) V := by
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (D.filter fun m => 0 < f m V)
    (fun m => f m u / f m V)
    (by obtain ⟨m, hm, h⟩ := hJ; exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
  rw [Finset.mem_filter] at hm
  exact ⟨m, hm.1, hm.2, (step1b hX hV hm.1 hm.2).2
    ⟨hu, fun m' hm' h' => hmin m' (Finset.mem_filter.2 ⟨hm', h'⟩)⟩⟩

private theorem coneJoin_inter_eq_of_pos {F : Set W} {V : W} {g : W →ₗ[𝕜] 𝕜}
    (hg : ∀ x ∈ coneJoin 𝕜 F V, 0 ≤ g x) (hgV : 0 < g V) :
    coneJoin 𝕜 F V ∩ {u | g u = 0} = F ∩ {u | g u = 0} := by
  ext u
  constructor
  · rintro ⟨⟨x, hx, c, hc, rfl⟩, h0⟩
    have hx0 : 0 ≤ g x := hg x (subset_coneJoin F V hx)
    have h0' : g x + c * g V = 0 := by
      simpa only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] using h0
    have hc0 : c = 0 := by
      by_contra hne
      have : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
      nlinarith [mul_pos this hgV]
    subst hc0
    simp only [zero_smul, add_zero]
    exact ⟨hx, by simpa using h0'⟩
  · rintro ⟨hx, h0⟩
    exact ⟨subset_coneJoin F V hx, h0⟩

private theorem coneJoin_inter_eq_of_zero {F : Set W} {V : W} {g : W →ₗ[𝕜] 𝕜}
    (hg : ∀ x ∈ coneJoin 𝕜 F V, 0 ≤ g x) (hgV : g V = 0) :
    coneJoin 𝕜 F V ∩ {u | g u = 0} = coneJoin 𝕜 (F ∩ {u | g u = 0}) V := by
  ext u
  constructor
  · rintro ⟨⟨x, hx, c, hc, rfl⟩, h0⟩
    have h0' : g x + c * g V = 0 := by
      simpa only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] using h0
    rw [hgV, mul_zero, add_zero] at h0'
    exact ⟨x, ⟨hx, h0'⟩, c, hc, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, c, hc, rfl⟩
    refine ⟨⟨x, hx, c, hc, rfl⟩, ?_⟩
    have h0' : g x = 0 := h0
    simp [map_add, map_smul, h0', hgV]

private theorem exists_of_mem_hull {f : ι → W →ₗ[𝕜] 𝕜} {D : Finset ι} {X : Set W} (V : W)
    (hX : ∀ u, u ∈ X ↔ ∀ m ∈ D, 0 ≤ f m u) {g : W →ₗ[𝕜] 𝕜}
    (hg : g ∈ PointedCone.hull 𝕜 (f '' (D : Set ι))) :
    (∀ u ∈ X, 0 ≤ g u) ∧ (0 < g V → ∃ m ∈ D, 0 < f m V ∧ ∀ u ∈ X, g u = 0 → f m u = 0) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, hm, rfl⟩ := hg
    exact ⟨fun u hu => (hX u).1 hu m hm, fun h => ⟨m, hm, h, fun u _ h0 => h0⟩⟩
  | zero => exact ⟨fun u _ => le_rfl, fun h => absurd h (by simp)⟩
  | add g1 g2 _ _ ih1 ih2 =>
    refine ⟨fun u hu => by simpa using add_nonneg (ih1.1 u hu) (ih2.1 u hu), fun h => ?_⟩
    simp only [LinearMap.add_apply] at h
    rcases lt_or_ge 0 (g1 V) with h1 | h1
    · obtain ⟨m, hm, hmV, hmu⟩ := ih1.2 h1
      refine ⟨m, hm, hmV, fun u hu h0 => hmu u hu ?_⟩
      have := ih1.1 u hu
      have := ih2.1 u hu
      simp only [LinearMap.add_apply] at h0
      linarith
    · have h2 : 0 < g2 V := by linarith
      obtain ⟨m, hm, hmV, hmu⟩ := ih2.2 h2
      refine ⟨m, hm, hmV, fun u hu h0 => hmu u hu ?_⟩
      have := ih1.1 u hu
      have := ih2.1 u hu
      simp only [LinearMap.add_apply] at h0
      linarith
  | smul c g _ ih =>
    have hsm : ∀ u, (c • g) u = (c : 𝕜) * g u := by
      intro u
      have : c • g = (c : 𝕜) • g := by simp
      rw [this, LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun u hu => ?_, fun h => ?_⟩
    · rw [hsm]
      exact mul_nonneg c.2 (ih.1 u hu)
    · have h' : 0 < (c : 𝕜) * g V := by rwa [hsm] at h
      have hg : 0 < g V := by
        by_contra hle
        have hle : g V ≤ 0 := not_lt.1 hle
        nlinarith [mul_nonneg c.2 (neg_nonneg.2 hle)]
      obtain ⟨m, hm, hmV, hmu⟩ := ih.2 hg
      refine ⟨m, hm, hmV, fun u hu h0 => hmu u hu ?_⟩
      have hcpos : (c : 𝕜) ≠ 0 := by
        rintro h0'
        rw [h0'] at h'
        simp at h'
      have h0' : (c : 𝕜) * g u = 0 := by rwa [hsm] at h0
      exact (mul_eq_zero.1 h0').resolve_left hcpos

private theorem exists_kappa_face {f : ι → W →ₗ[𝕜] 𝕜} {D : Finset ι} {X : Set W} {V : W}
    (hX : ∀ u, u ∈ X ↔ ∀ m ∈ D, 0 ≤ f m u) (hV : V ∈ X)
    (Q : Submodule 𝕜 (W →ₗ[𝕜] 𝕜)) (hfQ : ∀ m, f m ∈ Q) {g : W →ₗ[𝕜] 𝕜} (hgQ : g ∈ Q)
    (hg : g ∈ PointedCone.hull 𝕜 (f '' (D : Set ι))) (hgV : 0 < g V) :
    ∃ m ∈ D, 0 < f m V ∧
      X ∩ {u | g u = 0} = coneJoin 𝕜 (X ∩ {y | f m y = 0}) V ∩ {u | g u = 0} ∧
      ∃ g' ∈ Q, (∀ x ∈ coneJoin 𝕜 (X ∩ {y | f m y = 0}) V, 0 ≤ g' x) ∧
        coneJoin 𝕜 (X ∩ {u | g u = 0}) V =
          coneJoin 𝕜 (X ∩ {y | f m y = 0}) V ∩ {u | g' u = 0} := by
  obtain ⟨hgX, hex⟩ := exists_of_mem_hull V hX hg
  obtain ⟨m, hm, hmV, hmu⟩ := hex hgV
  have key : ∀ (x : W) (c : 𝕜), f m x = 0 →
      (g - (g V / f m V) • f m) (x + c • V) = g x := by
    intro x c hfx
    have hne : f m V ≠ 0 := hmV.ne'
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, hfx]
    field_simp
    ring
  refine ⟨m, hm, hmV, ?_, g - (g V / f m V) • f m, Q.sub_mem hgQ (Q.smul_mem _ (hfQ m)), ?_, ?_⟩
  · ext u
    constructor
    · rintro ⟨hu, h0⟩
      exact ⟨⟨u, ⟨hu, hmu u hu h0⟩, 0, le_rfl, by simp⟩, h0⟩
    · rintro ⟨hu, h0⟩
      exact ⟨coneJoin_subset hX hV Set.inter_subset_left hu, h0⟩
  · rintro _ ⟨x, ⟨hx, hfx⟩, c, hc, rfl⟩
    rw [key x c hfx]
    exact hgX x hx
  · ext u
    constructor
    · rintro ⟨x, ⟨hx, hgx⟩, c, hc, rfl⟩
      have hfx := hmu x hx hgx
      refine ⟨⟨x, ⟨hx, hfx⟩, c, hc, rfl⟩, ?_⟩
      show (g - (g V / f m V) • f m) (x + c • V) = 0
      rw [key x c hfx]
      exact hgx
    · rintro ⟨⟨x, ⟨hx, hfx⟩, c, hc, rfl⟩, h0⟩
      have h0' : (g - (g V / f m V) • f m) (x + c • V) = 0 := h0
      rw [key x c hfx] at h0'
      exact ⟨x, ⟨hx, h0'⟩, c, hc, rfl⟩

private theorem coe_hull_insert (F : PointedCone 𝕜 W) (V : W) :
    (PointedCone.hull 𝕜 (insert V (F : Set W)) : Set W) = coneJoin 𝕜 (F : Set W) V := by
  ext u
  rw [SetLike.mem_coe, PointedCone.hull, Submodule.span_insert, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨z, ?_, c, c.2, ?_⟩
    · simpa using hz
    · rw [add_comm]; simp
  · rintro ⟨x, hx, c, hc, rfl⟩
    refine ⟨(⟨c, hc⟩ : Nonneg 𝕜) • V, Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, rfl⟩, x, ?_, by
      rw [add_comm]; rfl⟩
    exact Submodule.subset_span hx

private theorem coneJoin_hull (S : Set W) (V : W) :
    coneJoin 𝕜 (PointedCone.hull 𝕜 S : Set W) V = (PointedCone.hull 𝕜 (insert V S) : Set W) := by
  rw [← coe_hull_insert]
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset ?_ ?_)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact fun x hx => Submodule.span_mono (Set.subset_insert _ _) hx
  · exact Submodule.span_mono (Set.insert_subset_insert Submodule.subset_span)

private theorem forall_le_iff_mem_of_hull {ι : Type*} {σ' : Set W} (ℓ : ι → W →ₗ[𝕜] 𝕜) (T Gen : ι → Set W)
    (hT : ∀ i, T i = (PointedCone.hull 𝕜 (Gen i) : Set W))
    (hcov : ∀ u ∈ σ', ∃ i, u ∈ T i)
    (hgen : ∀ i j, ∀ w ∈ Gen j, 0 ≤ ℓ i w - ℓ j w ∧ (ℓ i w - ℓ j w = 0 → w ∈ T i)) :
    ∀ i, ∀ u ∈ σ', ((∀ j, ℓ i u ≤ ℓ j u) ↔ u ∈ T i) := by
  have ext_cone : ∀ i j, ∀ u ∈ T j, 0 ≤ ℓ i u - ℓ j u ∧ (ℓ i u - ℓ j u = 0 → u ∈ T i) := by
    intro i j u hu
    rw [hT j] at hu
    have hu' : u ∈ PointedCone.hull 𝕜 (Gen j) := hu
    clear hu
    induction hu' using Submodule.span_induction with
    | mem x hx => exact hgen i j x hx
    | zero =>
      refine ⟨by simp, fun _ => ?_⟩
      rw [hT i]
      exact (PointedCone.hull 𝕜 (Gen i)).zero_mem
    | add x y _ _ hx hy =>
      have e1 : ℓ i (x + y) - ℓ j (x + y) = (ℓ i x - ℓ j x) + (ℓ i y - ℓ j y) := by
        simp only [map_add]; ring
      rw [e1]
      refine ⟨add_nonneg hx.1 hy.1, fun h0 => ?_⟩
      have hx0 : ℓ i x - ℓ j x = 0 := by linarith [hx.1, hy.1]
      have hy0 : ℓ i y - ℓ j y = 0 := by linarith [hx.1, hy.1]
      have h1 := hx.2 hx0
      have h2 := hy.2 hy0
      rw [hT i] at h1 h2 ⊢
      exact add_mem h1 h2
    | smul c x _ hx =>
      have e0 : (c • x : W) = (c : 𝕜) • x := by simp
      have e1 : ℓ i (c • x) - ℓ j (c • x) = (c : 𝕜) * (ℓ i x - ℓ j x) := by
        rw [e0, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [e1]
      refine ⟨mul_nonneg c.2 hx.1, fun h0 => ?_⟩
      rcases eq_or_ne (c : 𝕜) 0 with hc | hc
      · have : c = 0 := Subtype.ext hc
        rw [this, zero_smul, hT i]
        exact (PointedCone.hull 𝕜 (Gen i)).zero_mem
      · have h1 := hx.2 ((mul_eq_zero.1 h0).resolve_left hc)
        rw [hT i] at h1 ⊢
        exact Submodule.smul_mem _ c h1
  intro i u hu
  constructor
  · intro hmin
    obtain ⟨j, hj⟩ := hcov u hu
    obtain ⟨h1, h2⟩ := ext_cone i j u hj
    exact h2 (le_antisymm (sub_nonpos.2 (hmin j)) h1)
  · intro hui j
    exact sub_nonneg.1 (ext_cone j i u hui).1

end Abstract

section Main

variable {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
  [AddCommGroup N]

private theorem pbc_flip (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : 𝕜 ⊗[ℤ] N) (w : 𝕜 ⊗[ℤ] M) :
    pairingBaseChange 𝕜 p.flip u w = pairingBaseChange 𝕜 p w u := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c m =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul d n => simp; ring
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The linear form `⟨1 ⊗ₜ m, ·⟩` on `𝕜 ⊗[ℤ] N`. -/
private noncomputable abbrev ff (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (m : M) : 𝕜 ⊗[ℤ] N →ₗ[𝕜] 𝕜 :=
  pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] m)

private theorem ff_tmul (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (m : M) (n : N) :
    ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] n) = ((p m n : ℤ) : 𝕜) := by
  show pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] m) ((1 : 𝕜) ⊗ₜ[ℤ] n) = _
  simp

/-- The linearity cone `σ_a` as a set. -/
private def lc (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (A : Finset M)
    (hA : A.Nonempty) (a : M) : Set (𝕜 ⊗[ℤ] N) :=
  {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) u = orderFunction 𝕜 p A hA u}

private theorem isExposedFaceOf_iff (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (τ σ' : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
    PointedCone.IsExposedFaceOf p τ σ' ↔
      ∃ w : 𝕜 ⊗[ℤ] M, (∀ x ∈ (σ' : Set (𝕜 ⊗[ℤ] N)), 0 ≤ pairingBaseChange 𝕜 p w x) ∧
        (τ : Set (𝕜 ⊗[ℤ] N)) =
          (σ' : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p w u = 0} := by
  unfold PointedCone.IsExposedFaceOf
  refine exists_congr fun w => ?_
  rw [_root_.PointedCone.mem_dual]
  simp only [pbc_flip]

private theorem lc_sub_mem (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (A : Finset M)
    (hA : A.Nonempty) {a b : M} {V u : 𝕜 ⊗[ℤ] N} {c : 𝕜}
    (hVa : V ∈ lc p σ A hA a) (hVb : V ∈ lc p σ A hA b) (hua : u ∈ lc p σ A hA a)
    (hub : u ∈ lc p σ A hA b) (h : u - c • V ∈ lc p σ A hA b) : u - c • V ∈ lc p σ A hA a := by
  obtain ⟨-, hVa⟩ := hVa
  obtain ⟨-, hVb⟩ := hVb
  obtain ⟨-, hua⟩ := hua
  obtain ⟨-, hub⟩ := hub
  obtain ⟨hσ, hb⟩ := h
  refine ⟨hσ, ?_⟩
  rw [map_sub, map_smul, hub, hVb, smul_eq_mul] at hb
  rw [map_sub, map_smul, hua, hVa, smul_eq_mul]
  exact hb

private theorem lc_smul_eq_zero (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (A : Finset M) (hA : A.Nonempty) {a b : M} {V u : 𝕜 ⊗[ℤ] N} {c : 𝕜} (hb : b ∈ A)
    (hVσ : V ∈ σ) (hVa : V ∈ lc p σ A hA a) (hVb : V ∉ lc p σ A hA b)
    (hua : u ∈ lc p σ A hA a) (hub : u ∈ lc p σ A hA b) (hc : 0 ≤ c)
    (h : u - c • V ∈ lc p σ A hA a) : c = 0 := by
  by_contra hne
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
  obtain ⟨-, hVa⟩ := hVa
  obtain ⟨-, hua⟩ := hua
  obtain ⟨-, hub⟩ := hub
  obtain ⟨-, ha⟩ := h
  have hle := Finset.inf'_le (fun a => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) (u - c • V)) hb
  have hle' : orderFunction 𝕜 p A hA (u - c • V) ≤
      pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] b) (u - c • V) := hle
  rw [← ha, map_sub, map_sub, map_smul, map_smul, hua, hub, hVa, smul_eq_mul, smul_eq_mul] at hle'
  have h1 : pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] b) V ≤ orderFunction 𝕜 p A hA V := by
    nlinarith
  have h2 : orderFunction 𝕜 p A hA V ≤ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] b) V :=
    Finset.inf'_le (fun a => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) V) hb
  exact hVb ⟨hVσ, le_antisymm h1 h2⟩

private theorem gap_cases (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (A : Finset M) (hA : A.Nonempty) {a : M}
    (ha : a ∈ A) (n : N) :
    ff 𝕜 p a ((1 : 𝕜) ⊗ₜ[ℤ] n) - orderFunction 𝕜 p A hA ((1 : 𝕜) ⊗ₜ[ℤ] n) = 0 ∨
      1 ≤ ff 𝕜 p a ((1 : 𝕜) ⊗ₜ[ℤ] n) - orderFunction 𝕜 p A hA ((1 : 𝕜) ⊗ₜ[ℤ] n) := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_mem_eq_inf' hA
    (fun a => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) ((1 : 𝕜) ⊗ₜ[ℤ] n))
  have hψ : orderFunction 𝕜 p A hA ((1 : 𝕜) ⊗ₜ[ℤ] n) = ((p b n : ℤ) : 𝕜) := by
    show A.inf' hA (fun a => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) ((1 : 𝕜) ⊗ₜ[ℤ] n)) = _
    rw [hmin]
    exact ff_tmul p b n
  have hle : orderFunction 𝕜 p A hA ((1 : 𝕜) ⊗ₜ[ℤ] n) ≤ ff 𝕜 p a ((1 : 𝕜) ⊗ₜ[ℤ] n) :=
    Finset.inf'_le (fun a => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) ((1 : 𝕜) ⊗ₜ[ℤ] n)) ha
  rw [ff_tmul, hψ] at *
  have hz : p b n ≤ p a n := by exact_mod_cast hle
  have : (p a n - p b n : ℤ) = 0 ∨ 1 ≤ p a n - p b n := by omega
  rcases this with h | h
  · left
    have : p a n = p b n := by omega
    rw [this]; simp
  · right
    have : ((1 : ℤ) : 𝕜) ≤ ((p a n - p b n : ℤ) : 𝕜) := by exact_mod_cast h
    simpa using this

private theorem exists_ff_ne_zero (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {v : N} (hv : v ≠ 0) :
    ∃ m : M, ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v) ≠ 0 := by
  by_contra h
  push Not at h
  apply hv
  apply (LinearMap.IsPerfPair.bijective_right p).1
  ext m
  have := h m
  rw [ff_tmul] at this
  simpa using this

/-- The coordinate `μ_{a,m}(u) = ⟨m, u⟩ / ⟨m, v⟩` (and `0` for the empty choice). -/
private noncomputable def muO (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (v : N) : Option M → 𝕜 ⊗[ℤ] N → 𝕜
  | none, _ => 0
  | some m, u => ff 𝕜 p m u / ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v)

/-- The target cone of an index. -/
private def tgt (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (A : Finset M)
    (hA : A.Nonempty) (v : N) : M → Option M → Set (𝕜 ⊗[ℤ] N)
  | a, none => lc p σ A hA a
  | a, some m =>
    coneJoin 𝕜 (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ((1 : 𝕜) ⊗ₜ[ℤ] v)

/-- Admissible indices. -/
private def IdxOK (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (A : Finset M)
    (hA : A.Nonempty) (v : N) (D : M → Finset M) : M → Option M → Prop
  | a, none => a ∈ A ∧ (1 : 𝕜) ⊗ₜ[ℤ] v ∉ lc p σ A hA a
  | a, some m => a ∈ A ∧ (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a ∧ m ∈ D a ∧
      0 < ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v)

private structure Pres (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (A : Finset M)
    (hA : A.Nonempty) (D : M → Finset M) : Prop where
  hX : ∀ a ∈ A, ∀ u, u ∈ lc p σ A hA a ↔ ∀ m ∈ D a, 0 ≤ ff 𝕜 p m u
  hdual : ∀ a ∈ A, ∀ w : 𝕜 ⊗[ℤ] M, (∀ x ∈ lc p σ A hA a, 0 ≤ pairingBaseChange 𝕜 p w x) →
    pairingBaseChange 𝕜 p w ∈ PointedCone.hull 𝕜 (ff 𝕜 p '' (D a : Set M))

private theorem muO_sub_nonneg_and_mem_tgt {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {A : Finset M}
    {hA : A.Nonempty} {D : M → Finset M} (hP : Pres p σ A hA D) {v : N}
    (hVσ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ) {a b : M} {o o' : Option M}
    (ha : IdxOK p σ A hA v D a o) (hb : IdxOK p σ A hA v D b o') {w : 𝕜 ⊗[ℤ] N}
    (hw : w ∈ tgt p σ A hA v b o') (hwa : w ∈ lc p σ A hA a) :
    0 ≤ muO 𝕜 p v o w - muO 𝕜 p v o' w ∧
      (muO 𝕜 p v o w - muO 𝕜 p v o' w = 0 → w ∈ tgt p σ A hA v a o) := by
  rcases o' with _ | m'
  · rcases o with _ | m
    · exact ⟨by simp [muO], fun _ => hwa⟩
    · obtain ⟨haA, hVa, hm, hmV⟩ := ha
      have hX := hP.hX a haA
      refine ⟨by simpa [muO] using div_nonneg ((hX w).1 hwa m hm) hmV.le, fun h0 => ?_⟩
      refine (step1b (f := ff 𝕜 p) hX hVa hm hmV).2 ⟨hwa, fun m'' hm'' h'' => ?_⟩
      have h0' : ff 𝕜 p m w / ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v) = 0 := by simpa [muO] using h0
      rw [h0']
      exact div_nonneg ((hX w).1 hwa m'' hm'') h''.le
  · obtain ⟨hbA, hVb, hm', hm'V⟩ := hb
    have hXb := hP.hX b hbA
    obtain ⟨hwb, hmin⟩ := (step1b (f := ff 𝕜 p) hXb hVb hm' hm'V).1 hw
    have hμ'0 : 0 ≤ ff 𝕜 p m' w / ff 𝕜 p m' ((1 : 𝕜) ⊗ₜ[ℤ] v) :=
      div_nonneg ((hXb w).1 hwb m' hm') hm'V.le
    have hx : w - (ff 𝕜 p m' w / ff 𝕜 p m' ((1 : 𝕜) ⊗ₜ[ℤ] v)) • ((1 : 𝕜) ⊗ₜ[ℤ] v) ∈
        lc p σ A hA b :=
      (step1a (f := ff 𝕜 p) hXb hVb hwb).2 fun m'' hm'' h'' => hmin m'' hm'' h''
    rcases o with _ | m
    · obtain ⟨haA, hVa⟩ := ha
      have hz := lc_smul_eq_zero p σ A hA (a := b) (b := a) haA hVσ hVb hVa hwb hwa hμ'0 hx
      refine ⟨by simp only [muO, hz, sub_zero, le_refl], fun _ => hwa⟩
    · obtain ⟨haA, hVa, hm, hmV⟩ := ha
      have hXa := hP.hX a haA
      have hxa := lc_sub_mem p σ A hA hVa hVb hwa hwb hx
      have hle := (step1a (f := ff 𝕜 p) hXa hVa hwa).1 hxa
      refine ⟨?_, fun h0 => ?_⟩
      · simpa [muO] using hle m hm hmV
      · refine (step1b (f := ff 𝕜 p) hXa hVa hm hmV).2 ⟨hwa, fun m'' hm'' h'' => ?_⟩
        have h0' : ff 𝕜 p m w / ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v) =
            ff 𝕜 p m' w / ff 𝕜 p m' ((1 : 𝕜) ⊗ₜ[ℤ] v) := sub_eq_zero.1 (by simpa [muO] using h0)
        rw [h0']
        exact hle m'' hm'' h''

private theorem exists_pos_of_mem {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {A : Finset M} {hA : A.Nonempty} {D : M → Finset M} (hP : Pres p σ A hA D)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {V : 𝕜 ⊗[ℤ] N} (hVσ : V ∈ σ) (hV0 : V ≠ 0)
    {a : M} (ha : a ∈ A) (hVa : V ∈ lc p σ A hA a) : ∃ m ∈ D a, 0 < ff 𝕜 p m V := by
  by_contra hcon
  push Not at hcon
  have hX := hP.hX a ha
  have hneg : -V ∈ lc p σ A hA a := by
    rw [hX]
    intro m hm
    have h1 := (hX V).1 hVa m hm
    have h2 := hcon m hm
    rw [map_neg]
    linarith
  exact hσs V hVσ hV0 (hneg.1)

private theorem exists_idx_cover {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {A : Finset M} {hA : A.Nonempty} {D : M → Finset M} (hP : Pres p σ A hA D) {v : N}
    (hJ : ∀ a ∈ A, (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a → ∃ m ∈ D a, 0 < ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v))
    (hVσ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ) {u : 𝕜 ⊗[ℤ] N} (hu : u ∈ σ) :
    ∃ a o, IdxOK p σ A hA v D a o ∧ u ∈ tgt p σ A hA v a o := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hA
    (fun a => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) u)
  have hua : u ∈ lc p σ A hA a := ⟨hu, hmin.symm⟩
  by_cases hVa : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a
  · obtain ⟨m, hm, hmV, hum⟩ := exists_mem_coneJoin (f := ff 𝕜 p) (hP.hX a ha) hVa hua
      (hJ a ha hVa)
    exact ⟨a, some m, ⟨ha, hVa, hm, hmV⟩, hum⟩
  · exact ⟨a, none, ⟨ha, hVa⟩, hua⟩

private theorem exists_pres [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (A : Finset M) (hA : A.Nonempty) :
    ∃ (D : M → Finset M) (G : M → Finset N), Pres p σ A hA D ∧
      ∀ a ∈ A, lc p σ A hA a =
        (PointedCone.hull 𝕜 ((fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) '' (G a : Set N)) :
          Set (𝕜 ⊗[ℤ] N)) := by
  classical
  have h : ∀ a : M, ∃ (D : Finset M) (G : Finset N), a ∈ A →
      ((∀ u, u ∈ lc p σ A hA a ↔ ∀ m ∈ D, 0 ≤ ff 𝕜 p m u) ∧
        (∀ w : 𝕜 ⊗[ℤ] M, (∀ x ∈ lc p σ A hA a, 0 ≤ pairingBaseChange 𝕜 p w x) →
          pairingBaseChange 𝕜 p w ∈ PointedCone.hull 𝕜 (ff 𝕜 p '' (D : Set M))) ∧
        lc p σ A hA a = (PointedCone.hull 𝕜 ((fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) '' (G : Set N)) :
          Set (𝕜 ⊗[ℤ] N))) := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨σa, hcar, hrp, -⟩ :=
        PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA ha
      have hcar' : (σa : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a := hcar
      obtain ⟨D, -, hdual, hσaD⟩ :=
        PointedCone.IsRationalPolyhedral.exists_finset_subset_toricMonoid_dual_eq_hull p hrp
      obtain ⟨G, hG⟩ := hrp
      have hmem : ∀ u, u ∈ lc p σ A hA a ↔ u ∈ σa := fun u => by rw [← hcar']; rfl
      refine ⟨D, G, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro u
        rw [hmem, hσaD, _root_.PointedCone.mem_dual]
        simp only [Set.forall_mem_image, Finset.mem_coe]
      · intro w hw
        have hwmem : w ∈ dualConeBaseChange 𝕜 p.flip (σa : Set (𝕜 ⊗[ℤ] N)) := by
          rw [_root_.PointedCone.mem_dual]
          intro x hx
          have hx' : x ∈ lc p σ A hA a := by rw [← hcar']; exact hx
          show 0 ≤ pairingBaseChange 𝕜 p.flip x w
          rw [pbc_flip]
          exact hw x hx'
        rw [hdual] at hwmem
        clear hw
        induction hwmem using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨m, hm, rfl⟩ := hx
          exact Submodule.subset_span ⟨m, hm, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add]
          exact add_mem hx hy
        | smul c x _ hx =>
          have e1 : (c • x : 𝕜 ⊗[ℤ] M) = (c : 𝕜) • x := by simp
          rw [e1, map_smul]
          have e2 : ((c : 𝕜) • pairingBaseChange 𝕜 p x) = c • pairingBaseChange 𝕜 p x := by simp
          rw [e2]
          exact Submodule.smul_mem _ c hx
      · rw [← hcar', hG]
    · exact ⟨∅, ∅, fun h => absurd h ha⟩
  choose D G hDG using h
  exact ⟨D, G, ⟨fun a ha => (hDG a ha).1, fun a ha => (hDG a ha).2.1⟩,
    fun a ha => (hDG a ha).2.2⟩

/-- Lattice generators of the target cone of an index. -/
private def gen (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (G : M → Finset N) (v : N) : M → Option M → Set (𝕜 ⊗[ℤ] N)
  | a, none => (fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) '' (G a : Set N)
  | a, some m => (fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) ''
      (insert v {n ∈ (G a : Set N) | ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] n) = 0})

private theorem tgt_eq_hull_gen {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {A : Finset M} {hA : A.Nonempty} {D : M → Finset M} {G : M → Finset N}
    (hP : Pres p σ A hA D)
    (hG : ∀ a ∈ A, lc p σ A hA a = (PointedCone.hull 𝕜
      ((fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) '' (G a : Set N)) : Set (𝕜 ⊗[ℤ] N))) {v : N} {a : M}
    {o : Option M} (h : IdxOK p σ A hA v D a o) :
    tgt p σ A hA v a o = (PointedCone.hull 𝕜 (gen 𝕜 p G v a o) : Set (𝕜 ⊗[ℤ] N)) := by
  rcases o with _ | m
  · exact hG a h.1
  · obtain ⟨haA, hVa, hm, hmV⟩ := h
    have hXa := hP.hX a haA
    have hw : (1 : 𝕜) ⊗ₜ[ℤ] m ∈ dualConeBaseChange 𝕜 p.flip
        (PointedCone.hull 𝕜 ((fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) '' (G a : Set N)) :
          Set (𝕜 ⊗[ℤ] N)) := by
      rw [_root_.PointedCone.mem_dual]
      intro x hx
      show 0 ≤ pairingBaseChange 𝕜 p.flip x ((1 : 𝕜) ⊗ₜ[ℤ] m)
      rw [pbc_flip]
      have : x ∈ lc p σ A hA a := by rw [hG a haA]; exact hx
      exact (hXa x).1 this m hm
    have hface := PointedCone.hull_image_tmul_inter_perp_eq_hull p (G a : Set N) hw
    simp only [pbc_flip] at hface
    have hF : lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0} = (PointedCone.hull 𝕜
        ((fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) ''
          {n ∈ (G a : Set N) | ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] n) = 0}) : Set (𝕜 ⊗[ℤ] N)) := by
      rw [hG a haA]
      exact hface
    show coneJoin 𝕜 (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ((1 : 𝕜) ⊗ₜ[ℤ] v) = _
    rw [hF, coneJoin_hull]
    simp only [gen, Set.image_insert_eq]

private theorem tgt_subset_lc {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {A : Finset M} {hA : A.Nonempty} {D : M → Finset M} (hP : Pres p σ A hA D) {v : N} {a : M}
    {o : Option M} (h : IdxOK p σ A hA v D a o) :
    tgt p σ A hA v a o ⊆ lc p σ A hA a := by
  rcases o with _ | m
  · exact fun _ hu => hu
  · obtain ⟨haA, hVa, hm, hmV⟩ := h
    exact coneJoin_subset (f := ff 𝕜 p) (hP.hX a haA) hVa Set.inter_subset_left

/-- The rational forms `ℓ_{a,o}`. -/
private noncomputable def lform (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (v : N) (K : ℕ) (a : M) : Option M → 𝕜 ⊗[ℤ] M
  | none => (K : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] a)
  | some m => (K : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] a) +
      (ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v))⁻¹ • ((1 : 𝕜) ⊗ₜ[ℤ] m)

private theorem lform_apply (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (v : N) (K : ℕ) (a : M) (o : Option M)
    (u : 𝕜 ⊗[ℤ] N) :
    pairingBaseChange 𝕜 p (lform 𝕜 p v K a o) u = K * ff 𝕜 p a u + muO 𝕜 p v o u := by
  rcases o with _ | m
  · simp only [lform, muO, map_smul, LinearMap.smul_apply, smul_eq_mul, add_zero]
  · simp only [lform, muO, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, div_eq_inv_mul]

private theorem abs_intCast_le {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B) : |((z : ℤ) : 𝕜)| ≤ B := by
  have h1 : |z| ≤ (B : ℤ) := by rw [abs_le]; omega
  have h2 : ((|z| : ℤ) : 𝕜) ≤ ((B : ℤ) : 𝕜) := Int.cast_le.2 h1
  simpa using h2

private theorem abs_muO_le {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {A : Finset M} {hA : A.Nonempty} {D : M → Finset M} {v : N} {B : ℕ} {a : M}
    {o : Option M} (ha : IdxOK p σ A hA v D a o) {n : N}
    (hn : ∀ m ∈ D a, |((p m n : ℤ) : 𝕜)| ≤ B) :
    |muO 𝕜 p v o ((1 : 𝕜) ⊗ₜ[ℤ] n)| ≤ B := by
  rcases o with _ | m
  · simp [muO]
  · obtain ⟨haA, hVa, hm, hmV⟩ := ha
    rw [ff_tmul] at hmV
    have hpos : 0 < p m v := by exact_mod_cast hmV
    have h1 : (1 : 𝕜) ≤ ((p m v : ℤ) : 𝕜) := by exact_mod_cast hpos
    simp only [muO, ff_tmul]
    rw [abs_div, abs_of_pos hmV]
    exact (div_le_self (abs_nonneg _) h1).trans (hn m hm)

private theorem exists_bound (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (A : Finset M) (D : M → Finset M)
    (G : M → Finset N) (v : N) :
    ∃ B : ℕ, ∀ a ∈ A, ∀ m ∈ D a, ∀ b ∈ A, ∀ n : N, (n = v ∨ n ∈ G b) →
      (p m n).natAbs ≤ B := by
  classical
  refine ⟨A.sup fun a => (D a).sup fun m => A.sup fun b =>
    (insert v (G b)).sup fun n => (p m n).natAbs, fun a ha m hm b hb n hn => ?_⟩
  have hn' : n ∈ insert v (G b) := by
    rcases hn with rfl | hn
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hn
  calc (p m n).natAbs
      ≤ (insert v (G b)).sup (fun n => (p m n).natAbs) :=
        Finset.le_sup (f := fun n => (p m n).natAbs) hn'
    _ ≤ A.sup (fun b => (insert v (G b)).sup fun n => (p m n).natAbs) :=
        Finset.le_sup (f := fun b => (insert v (G b)).sup fun n => (p m n).natAbs) hb
    _ ≤ (D a).sup (fun m => A.sup fun b => (insert v (G b)).sup fun n => (p m n).natAbs) :=
        Finset.le_sup (f := fun m => A.sup fun b => (insert v (G b)).sup fun n => (p m n).natAbs) hm
    _ ≤ _ := Finset.le_sup (f := fun a => (D a).sup fun m => A.sup fun b =>
          (insert v (G b)).sup fun n => (p m n).natAbs) ha

private theorem hgen_aux {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {A : Finset M}
    {hA : A.Nonempty} {D : M → Finset M} {G : M → Finset N} (hP : Pres p σ A hA D)
    (hG : ∀ a ∈ A, lc p σ A hA a = (PointedCone.hull 𝕜
      ((fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) '' (G a : Set N)) : Set (𝕜 ⊗[ℤ] N)))
    {v : N} (hVσ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ) {B K : ℕ} (hK : K = 2 * B + 1)
    (hB : ∀ a ∈ A, ∀ m ∈ D a, ∀ b ∈ A, ∀ n : N, (n = v ∨ n ∈ G b) →
      |((p m n : ℤ) : 𝕜)| ≤ B)
    {a b : M} {o o' : Option M} (ha : IdxOK p σ A hA v D a o) (hb : IdxOK p σ A hA v D b o')
    {w : 𝕜 ⊗[ℤ] N} (hw : w ∈ gen 𝕜 p G v b o') :
    0 ≤ pairingBaseChange 𝕜 p (lform 𝕜 p v K a o) w -
        pairingBaseChange 𝕜 p (lform 𝕜 p v K b o') w ∧
      (pairingBaseChange 𝕜 p (lform 𝕜 p v K a o) w -
          pairingBaseChange 𝕜 p (lform 𝕜 p v K b o') w = 0 → w ∈ tgt p σ A hA v a o) := by
  have haA : a ∈ A := by rcases o with _ | m <;> exact ha.1
  have hbA : b ∈ A := by rcases o' with _ | m <;> exact hb.1
  have hwT : w ∈ tgt p σ A hA v b o' := by
    rw [tgt_eq_hull_gen hP hG hb]
    exact PointedCone.subset_hull hw
  have hwb : w ∈ lc p σ A hA b := tgt_subset_lc hP hb hwT
  obtain ⟨n, hn, rfl⟩ : ∃ n : N, (n = v ∨ n ∈ G b) ∧ w = (1 : 𝕜) ⊗ₜ[ℤ] n := by
    rcases o' with _ | m'
    · obtain ⟨n, hn, rfl⟩ := hw
      exact ⟨n, Or.inr hn, rfl⟩
    · obtain ⟨n, hn, rfl⟩ := hw
      rcases hn with rfl | ⟨hn, -⟩
      · exact ⟨n, Or.inl rfl, rfl⟩
      · exact ⟨n, Or.inr hn, rfl⟩
  rw [lform_apply, lform_apply]
  by_cases hwa : (1 : 𝕜) ⊗ₜ[ℤ] n ∈ lc p σ A hA a
  · have heq : ff 𝕜 p a ((1 : 𝕜) ⊗ₜ[ℤ] n) = ff 𝕜 p b ((1 : 𝕜) ⊗ₜ[ℤ] n) := hwa.2.trans hwb.2.symm
    have hrw : (K : 𝕜) * ff 𝕜 p a ((1 : 𝕜) ⊗ₜ[ℤ] n) + muO 𝕜 p v o ((1 : 𝕜) ⊗ₜ[ℤ] n) -
        ((K : 𝕜) * ff 𝕜 p b ((1 : 𝕜) ⊗ₜ[ℤ] n) + muO 𝕜 p v o' ((1 : 𝕜) ⊗ₜ[ℤ] n)) =
        muO 𝕜 p v o ((1 : 𝕜) ⊗ₜ[ℤ] n) - muO 𝕜 p v o' ((1 : 𝕜) ⊗ₜ[ℤ] n) := by
      rw [heq]; ring
    rw [hrw]
    exact muO_sub_nonneg_and_mem_tgt hP hVσ ha hb hwT hwa
  · have hgap := gap_cases (𝕜 := 𝕜) p A hA haA n
    have hψb : orderFunction 𝕜 p A hA ((1 : 𝕜) ⊗ₜ[ℤ] n) = ff 𝕜 p b ((1 : 𝕜) ⊗ₜ[ℤ] n) :=
      hwb.2.symm
    have hne : ff 𝕜 p a ((1 : 𝕜) ⊗ₜ[ℤ] n) - orderFunction 𝕜 p A hA ((1 : 𝕜) ⊗ₜ[ℤ] n) ≠ 0 := by
      intro h
      exact hwa ⟨hwb.1, sub_eq_zero.1 h⟩
    have h1 : 1 ≤ ff 𝕜 p a ((1 : 𝕜) ⊗ₜ[ℤ] n) - ff 𝕜 p b ((1 : 𝕜) ⊗ₜ[ℤ] n) := by
      rw [← hψb]; exact hgap.resolve_left hne
    have hbd1 := abs_muO_le ha (n := n) (B := B) (fun m hm => hB a haA m hm b hbA n hn)
    have hbd2 := abs_muO_le hb (n := n) (B := B) (fun m hm => hB b hbA m hm b hbA n hn)
    have hKc : (K : 𝕜) = 2 * B + 1 := by rw [hK]; push_cast; ring
    have hB0 : (0 : 𝕜) ≤ B := Nat.cast_nonneg B
    have hpos : 0 < (K : 𝕜) * ff 𝕜 p a ((1 : 𝕜) ⊗ₜ[ℤ] n) + muO 𝕜 p v o ((1 : 𝕜) ⊗ₜ[ℤ] n) -
        ((K : 𝕜) * ff 𝕜 p b ((1 : 𝕜) ⊗ₜ[ℤ] n) + muO 𝕜 p v o' ((1 : 𝕜) ⊗ₜ[ℤ] n)) := by
      have := abs_le.1 hbd1
      have := abs_le.1 hbd2
      rw [hKc] at *
      nlinarith
    exact ⟨hpos.le, fun h0 => absurd h0 hpos.ne'⟩

/-- A face of a set `X`: an intersection with the kernel of a form nonnegative on `X`. -/
private def FaceOfSet (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (τ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (X : Set (𝕜 ⊗[ℤ] N)) : Prop :=
  ∃ w : 𝕜 ⊗[ℤ] M, (∀ x ∈ X, 0 ≤ pairingBaseChange 𝕜 p w x) ∧
    (τ : Set (𝕜 ⊗[ℤ] N)) = X ∩ {u | pairingBaseChange 𝕜 p w u = 0}

private theorem isExposedFaceOf_iff_faceOfSet (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (τ σ' : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
    PointedCone.IsExposedFaceOf p τ σ' ↔ FaceOfSet p τ (σ' : Set (𝕜 ⊗[ℤ] N)) :=
  isExposedFaceOf_iff p τ σ'

/-- The face `X ∩ g^⊥` of a pointed cone, as a pointed cone. -/
private def conePerp (X : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (g : 𝕜 ⊗[ℤ] N →ₗ[𝕜] 𝕜) :
    PointedCone 𝕜 (𝕜 ⊗[ℤ] N) where
  carrier := (X : Set (𝕜 ⊗[ℤ] N)) ∩ {u | g u = 0}
  zero_mem' := ⟨X.zero_mem, by simp⟩
  add_mem' := fun {x y} hx hy => ⟨X.add_mem hx.1 hy.1, by
    have h1 : g x = 0 := hx.2
    have h2 : g y = 0 := hy.2
    show g (x + y) = 0
    rw [map_add, h1, h2, add_zero]⟩
  smul_mem' := fun c x hx => ⟨Submodule.smul_mem X c hx.1, by
    have h1 : g x = 0 := hx.2
    show g ((c : 𝕜) • x) = 0
    rw [map_smul, h1, smul_zero]⟩

private theorem coe_conePerp (X : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (g : 𝕜 ⊗[ℤ] N →ₗ[𝕜] 𝕜) :
    (conePerp X g : Set (𝕜 ⊗[ℤ] N)) = (X : Set (𝕜 ⊗[ℤ] N)) ∩ {u | g u = 0} := rfl

private theorem exists_cone_of_mem (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (A : Finset M) (hA : A.Nonempty) {a : M}
    (ha : a ∈ A) :
    ∃ σa : PointedCone 𝕜 (𝕜 ⊗[ℤ] N), (σa : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a ∧
      PointedCone.IsRationalPolyhedral σa := by
  obtain ⟨σa, hcar, hrp, -⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA ha
  exact ⟨σa, hcar, hrp⟩

private theorem mem_lin_iff (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (A : Finset M) (hA : A.Nonempty)
    (τ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
    τ ∈ linearitySubdivision 𝕜 p σ A hA ↔ ∃ a ∈ A, FaceOfSet p τ (lc p σ A hA a) := by
  constructor
  · rintro ⟨a, ha, σa, hcar, hface⟩
    refine ⟨a, ha, ?_⟩
    have := (isExposedFaceOf_iff_faceOfSet p τ σa).1 hface
    have hcar' : (σa : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a := hcar
    rwa [hcar'] at this
  · rintro ⟨a, ha, hf⟩
    obtain ⟨σa, hcar, -⟩ := exists_cone_of_mem p hσ hσs A hA ha
    refine ⟨a, ha, σa, hcar, ?_⟩
    rw [isExposedFaceOf_iff_faceOfSet, hcar]
    exact hf

private theorem face_to_kappa {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {A : Finset M} {hA : A.Nonempty} {D : M → Finset M} (hP : Pres p σ A hA D) {a : M}
    (ha : a ∈ A) {v : N} (hVa : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a)
    {F : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {w : 𝕜 ⊗[ℤ] M}
    (hw : ∀ x ∈ lc p σ A hA a, 0 ≤ pairingBaseChange 𝕜 p w x)
    (hF : (F : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a ∩ {u | pairingBaseChange 𝕜 p w u = 0})
    (hVF : (1 : 𝕜) ⊗ₜ[ℤ] v ∉ F) :
    ∃ m, IdxOK p σ A hA v D a (some m) ∧ FaceOfSet p F (tgt p σ A hA v a (some m)) ∧
      FaceOfSet p (PointedCone.hull 𝕜 (insert ((1 : 𝕜) ⊗ₜ[ℤ] v) (F : Set (𝕜 ⊗[ℤ] N))))
        (tgt p σ A hA v a (some m)) := by
  have hgV : 0 < pairingBaseChange 𝕜 p w ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
    refine lt_of_le_of_ne (hw _ hVa) fun h0 => hVF ?_
    have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (F : Set (𝕜 ⊗[ℤ] N)) := by
      rw [hF]; exact ⟨hVa, h0.symm⟩
    exact this
  obtain ⟨m, hm, hmV, hset1, g', hg'Q, hg'nn, hset2⟩ :=
    exists_kappa_face (f := ff 𝕜 p) (hP.hX a ha) hVa (LinearMap.range (pairingBaseChange 𝕜 p))
      (fun m => LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ w)
      (hP.hdual a ha w hw) hgV
  obtain ⟨w', rfl⟩ := hg'Q
  refine ⟨m, ⟨ha, hVa, hm, hmV⟩, ⟨w, ?_, ?_⟩, ⟨w', ?_, ?_⟩⟩
  · intro x hx
    exact hw x (coneJoin_subset (f := ff 𝕜 p) (hP.hX a ha) hVa Set.inter_subset_left hx)
  · rw [hF]; exact hset1
  · intro x hx
    exact hg'nn x hx
  · rw [coe_hull_insert, hF]
    exact hset2

private theorem star_subset {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {A : Finset M} {hA : A.Nonempty}
    {D : M → Finset M} (hP : Pres p σ A hA D) {v : N} {τ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hτ : τ ∈ starSubdivision (linearitySubdivision 𝕜 p σ A hA) ((1 : 𝕜) ⊗ₜ[ℤ] v)) :
    ∃ a o, IdxOK p σ A hA v D a o ∧ FaceOfSet p τ (tgt p σ A hA v a o) := by
  rcases hτ with ⟨hτS, hVτ⟩ | ⟨F, hFS, hVF, ⟨T, hTS, hVT, hFT⟩, rfl⟩
  · obtain ⟨a, ha, w, hw, hτw⟩ := (mem_lin_iff p hσ hσs A hA τ).1 hτS
    by_cases hVa : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a
    · obtain ⟨m, hidx, hf, -⟩ := face_to_kappa hP ha hVa hw hτw hVτ
      exact ⟨a, some m, hidx, hf⟩
    · exact ⟨a, none, ⟨ha, hVa⟩, w, hw, hτw⟩
  · have hfan := (PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision_and_biUnion_eq
      p hσ hσs A hA).1
    have hFTface := IsFan.isExposedFaceOf_of_le hfan hFS hTS hFT
    obtain ⟨a, ha, σa, hcar, hfaceT⟩ := hTS
    obtain ⟨σa', hcar', hrp⟩ := exists_cone_of_mem p hσ hσs A hA ha
    have hcar0 : (σa : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a := hcar
    have hσaeq : σa = σa' := SetLike.coe_injective (hcar0.trans hcar'.symm)
    rw [← hσaeq] at hrp
    have hFface := PointedCone.IsExposedFaceOf.trans hFTface hfaceT hrp
    obtain ⟨w, hw, hFw⟩ := (isExposedFaceOf_iff p F σa).1 hFface
    rw [hcar0] at hw hFw
    obtain ⟨w2, hw2, hT2⟩ := (isExposedFaceOf_iff p T σa).1 hfaceT
    have hVa : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a := by
      have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (T : Set (𝕜 ⊗[ℤ] N)) := hVT
      rw [hT2, hcar0] at this
      exact this.1
    obtain ⟨m, hidx, -, hf⟩ := face_to_kappa hP ha hVa hw hFw hVF
    exact ⟨a, some m, hidx, hf⟩

private theorem star_superset_of_pairing_zero {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {A : Finset M} {hA : A.Nonempty} {v : N}
    {a m : M} (haA : a ∈ A) (hVa : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a)
    {σa Fm τ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hcar : (σa : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a)
    (hrp : PointedCone.IsRationalPolyhedral σa)
    (hFm_carrier : (Fm : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0})
    (hFm_face : PointedCone.IsExposedFaceOf p Fm σa) (hVnFm : (1 : 𝕜) ⊗ₜ[ℤ] v ∉ Fm)
    {w : 𝕜 ⊗[ℤ] M}
    (hw : ∀ x ∈ coneJoin 𝕜 (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ((1 : 𝕜) ⊗ₜ[ℤ] v),
      0 ≤ pairingBaseChange 𝕜 p w x)
    (hwFm : ∀ x ∈ (Fm : Set (𝕜 ⊗[ℤ] N)), 0 ≤ pairingBaseChange 𝕜 p w x)
    (h0 : pairingBaseChange 𝕜 p w ((1 : 𝕜) ⊗ₜ[ℤ] v) = 0)
    (hτw : (τ : Set (𝕜 ⊗[ℤ] N)) =
      coneJoin 𝕜 (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ((1 : 𝕜) ⊗ₜ[ℤ] v) ∩
        {u | pairingBaseChange 𝕜 p w u = 0}) :
    τ ∈ starSubdivision (linearitySubdivision 𝕜 p σ A hA) ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
  have hset := coneJoin_inter_eq_of_zero (g := pairingBaseChange 𝕜 p w) hw h0
  set F' := conePerp Fm (pairingBaseChange 𝕜 p w) with hF'def
  have hF'carrier : (F' : Set (𝕜 ⊗[ℤ] N)) =
      (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ∩ {u | pairingBaseChange 𝕜 p w u = 0} := by
    rw [hF'def, coe_conePerp, hFm_carrier]
  have hF'Fm : PointedCone.IsExposedFaceOf p F' Fm := by
    rw [isExposedFaceOf_iff]
    exact ⟨w, hwFm, rfl⟩
  have hF'σa := PointedCone.IsExposedFaceOf.trans hF'Fm hFm_face hrp
  have hF'S : F' ∈ linearitySubdivision 𝕜 p σ A hA := by
    rw [mem_lin_iff p hσ hσs A hA]
    refine ⟨a, haA, ?_⟩
    have := (isExposedFaceOf_iff_faceOfSet p F' σa).1 hF'σa
    rwa [show (σa : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a from hcar] at this
  have hσaS : σa ∈ linearitySubdivision 𝕜 p σ A hA := by
    rw [mem_lin_iff p hσ hσs A hA]
    refine ⟨a, haA, 0, fun x _ => by simp, ?_⟩
    rw [hcar]
    ext u
    simp
  have hVσa : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σa := by
    have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a := hVa
    rw [← hcar] at this
    exact this
  have hVF' : (1 : 𝕜) ⊗ₜ[ℤ] v ∉ F' := fun hV => hVnFm hV.1
  have hF'σ : ∀ x ∈ F', x ∈ σa := fun x hx => by
    have h1 : x ∈ (Fm : Set (𝕜 ⊗[ℤ] N)) := hx.1
    rw [hFm_carrier, ← hcar] at h1
    exact h1.1
  right
  refine ⟨F', hF'S, hVF', ⟨σa, hσaS, hVσa, hF'σ⟩, ?_⟩
  apply SetLike.coe_injective
  rw [coe_hull_insert, hτw, hset, hF'carrier]

private theorem star_superset_of_pairing_pos {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {A : Finset M} {hA : A.Nonempty} {v : N}
    {a m : M} (haA : a ∈ A) (hmV : 0 < ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v))
    {σa Fm τ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hcar : (σa : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a)
    (hrp : PointedCone.IsRationalPolyhedral σa)
    (hFm_carrier : (Fm : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0})
    (hFm_face : PointedCone.IsExposedFaceOf p Fm σa) {w : 𝕜 ⊗[ℤ] M}
    (hw : ∀ x ∈ coneJoin 𝕜 (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ((1 : 𝕜) ⊗ₜ[ℤ] v),
      0 ≤ pairingBaseChange 𝕜 p w x)
    (hwFm : ∀ x ∈ (Fm : Set (𝕜 ⊗[ℤ] N)), 0 ≤ pairingBaseChange 𝕜 p w x)
    (hpos : 0 < pairingBaseChange 𝕜 p w ((1 : 𝕜) ⊗ₜ[ℤ] v))
    (hτw : (τ : Set (𝕜 ⊗[ℤ] N)) =
      coneJoin 𝕜 (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ((1 : 𝕜) ⊗ₜ[ℤ] v) ∩
        {u | pairingBaseChange 𝕜 p w u = 0}) :
    τ ∈ starSubdivision (linearitySubdivision 𝕜 p σ A hA) ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
  have hset := coneJoin_inter_eq_of_pos (g := pairingBaseChange 𝕜 p w) hw hpos
  have hτFm : PointedCone.IsExposedFaceOf p τ Fm := by
    rw [isExposedFaceOf_iff]
    refine ⟨w, hwFm, ?_⟩
    rw [hτw, hset, hFm_carrier]
  have hτσa := PointedCone.IsExposedFaceOf.trans hτFm hFm_face hrp
  left
  refine ⟨?_, fun hVτ => ?_⟩
  · rw [mem_lin_iff p hσ hσs A hA]
    refine ⟨a, haA, ?_⟩
    have := (isExposedFaceOf_iff_faceOfSet p τ σa).1 hτσa
    rwa [show (σa : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a from hcar] at this
  · have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (τ : Set (𝕜 ⊗[ℤ] N)) := hVτ
    rw [hτw, hset] at this
    exact hmV.ne' this.1.2

private theorem star_superset {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {A : Finset M} {hA : A.Nonempty}
    {D : M → Finset M} (hP : Pres p σ A hA D) {v : N} {a : M} {o : Option M}
    (h : IdxOK p σ A hA v D a o) {τ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hτ : FaceOfSet p τ (tgt p σ A hA v a o)) :
    τ ∈ starSubdivision (linearitySubdivision 𝕜 p σ A hA) ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
  rcases o with _ | m
  · obtain ⟨haA, hVa⟩ := h
    left
    refine ⟨(mem_lin_iff p hσ hσs A hA τ).2 ⟨a, haA, hτ⟩, fun hVτ => hVa ?_⟩
    obtain ⟨w, hw, hτw⟩ := hτ
    have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (τ : Set (𝕜 ⊗[ℤ] N)) := hVτ
    rw [hτw] at this
    exact this.1
  · obtain ⟨haA, hVa, hm, hmV⟩ := h
    have hXa := hP.hX a haA
    obtain ⟨σa, hcar, hrp⟩ := exists_cone_of_mem p hσ hσs A hA haA
    obtain ⟨w, hw, hτw⟩ := hτ
    have htgt : tgt p σ A hA v a (some m) =
        coneJoin 𝕜 (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ((1 : 𝕜) ⊗ₜ[ℤ] v) := rfl
    rw [htgt] at hw hτw
    have h0mem : (0 : 𝕜 ⊗[ℤ] N) ∈ lc p σ A hA a := (hXa 0).2 fun _ _ => by simp
    have hVκ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈
        coneJoin 𝕜 (lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0}) ((1 : 𝕜) ⊗ₜ[ℤ] v) :=
      ⟨0, ⟨h0mem, by simp⟩, 1, zero_le_one, by simp⟩
    have hgV := hw _ hVκ
    set Fm := conePerp σa (ff 𝕜 p m) with hFmdef
    have hFm_carrier : (Fm : Set (𝕜 ⊗[ℤ] N)) = lc p σ A hA a ∩ {y | ff 𝕜 p m y = 0} := by
      rw [hFmdef, coe_conePerp, hcar]
    have hFm_face : PointedCone.IsExposedFaceOf p Fm σa := by
      rw [isExposedFaceOf_iff]
      refine ⟨(1 : 𝕜) ⊗ₜ[ℤ] m, fun x hx => ?_, rfl⟩
      have hx' : x ∈ lc p σ A hA a := by rw [← hcar]; exact hx
      exact (hXa x).1 hx' m hm
    have hVnFm : (1 : 𝕜) ⊗ₜ[ℤ] v ∉ Fm := by
      intro hV
      have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (Fm : Set (𝕜 ⊗[ℤ] N)) := hV
      rw [hFm_carrier] at this
      exact hmV.ne' this.2
    have hwFm : ∀ x ∈ (Fm : Set (𝕜 ⊗[ℤ] N)), 0 ≤ pairingBaseChange 𝕜 p w x := fun x hx =>
      hw x (subset_coneJoin _ _ (hFm_carrier ▸ hx))
    rcases hgV.eq_or_lt with h0 | hpos
    · exact star_superset_of_pairing_zero hσ hσs haA hVa hcar hrp hFm_carrier hFm_face hVnFm hw
        hwFm h0.symm hτw
    · exact star_superset_of_pairing_pos hσ hσs haA hmV hcar hrp hFm_carrier hFm_face hw hwFm
        hpos hτw

private theorem finite_idxOK (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (A : Finset M) (hA : A.Nonempty) (v : N) (D : M → Finset M) :
    {x : M × Option M | IdxOK p σ A hA v D x.1 x.2}.Finite := by
  classical
  refine (Finset.finite_toSet (A ×ˢ (insert none ((A.biUnion D).image some)))).subset ?_
  rintro ⟨a, o⟩ h
  rcases o with _ | m
  · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h.1, Finset.mem_insert_self _ _⟩)
  · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h.1, Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨m, Finset.mem_biUnion.2 ⟨a, h.1, h.2.2.1⟩, rfl⟩)⟩)

private theorem nonempty_idxOK (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (A : Finset M) (hA : A.Nonempty) (v : N) (D : M → Finset M)
    (hJ : ∀ a ∈ A, (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a →
      ∃ m ∈ D a, 0 < ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v)) :
    ∃ x : M × Option M, IdxOK p σ A hA v D x.1 x.2 := by
  obtain ⟨a, ha⟩ := id hA
  by_cases hVa : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a
  · obtain ⟨m, hm, hmV⟩ := hJ a ha hVa
    exact ⟨(a, some m), ha, hVa, hm, hmV⟩
  · exact ⟨(a, none), ha, hVa⟩

private theorem exists_smul_lform_eq (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (A : Finset M) (hA : A.Nonempty) (D : M → Finset M) (K : ℕ) {v : N} {a : M} {o : Option M}
    (h : IdxOK p σ A hA v D a o) :
    ∃ k : ℕ, k ≠ 0 ∧ ∃ m' : M, (k : 𝕜) • lform 𝕜 p v K a o = (1 : 𝕜) ⊗ₜ[ℤ] m' := by
  rcases o with _ | m
  · refine ⟨1, one_ne_zero, K • a, ?_⟩
    simp [lform, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
  · obtain ⟨haA, hVa, hm, hmV⟩ := h
    have hmV' : 0 < p m v := by
      rw [ff_tmul] at hmV
      exact_mod_cast hmV
    have hcast : (((p m v).toNat : ℕ) : 𝕜) = ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v) := by
      rw [ff_tmul]
      exact_mod_cast Int.toNat_of_nonneg hmV'.le
    have hk : (((p m v).toNat : ℕ) : 𝕜) ≠ 0 := by
      rw [hcast]; exact hmV.ne'
    refine ⟨(p m v).toNat, by omega, (p m v).toNat • K • a + m, ?_⟩
    show (((p m v).toNat : ℕ) : 𝕜) • ((K : 𝕜) • ((1 : 𝕜) ⊗ₜ[ℤ] a) +
      (ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v))⁻¹ • ((1 : 𝕜) ⊗ₜ[ℤ] m)) = _
    rw [← hcast, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      mul_smul, Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_smul_eq_nsmul 𝕜]

private theorem hull_gen_eq_minLocus {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {A : Finset M} {hA : A.Nonempty} {D : M → Finset M} {G : M → Finset N}
    (hP : Pres p σ A hA D)
    (hG : ∀ a ∈ A, lc p σ A hA a = (PointedCone.hull 𝕜
      ((fun n => (1 : 𝕜) ⊗ₜ[ℤ] n) '' (G a : Set N)) : Set (𝕜 ⊗[ℤ] N)))
    {v : N} (hvσ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ)
    (hJ : ∀ a ∈ A, (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a →
      ∃ m ∈ D a, 0 < ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v))
    {B K : ℕ} (hKdef : K = 2 * B + 1)
    (hB : ∀ a ∈ A, ∀ m ∈ D a, ∀ b ∈ A, ∀ n : N, (n = v ∨ n ∈ G b) →
      |((p m n : ℤ) : 𝕜)| ≤ B)
    (i : ↥{x : M × Option M | IdxOK p σ A hA v D x.1 x.2}) :
    ((PointedCone.hull 𝕜 (gen 𝕜 p G v i.1.1 i.1.2) : PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) :
      Set (𝕜 ⊗[ℤ] N)) = {u | u ∈ σ ∧ ∀ j : ↥{x : M × Option M | IdxOK p σ A hA v D x.1 x.2},
        pairingBaseChange 𝕜 p (lform 𝕜 p v K i.1.1 i.1.2) u ≤
          pairingBaseChange 𝕜 p (lform 𝕜 p v K j.1.1 j.1.2) u} := by
  let ι : Type _ := ↥{x : M × Option M | IdxOK p σ A hA v D x.1 x.2}
  have hT : ∀ i : ι, tgt p σ A hA v i.1.1 i.1.2 =
      (PointedCone.hull 𝕜 (gen 𝕜 p G v i.1.1 i.1.2) : Set (𝕜 ⊗[ℤ] N)) :=
    fun i => tgt_eq_hull_gen hP hG i.2
  have hK := forall_le_iff_mem_of_hull (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
    (fun i : ι => pairingBaseChange 𝕜 p (lform 𝕜 p v K i.1.1 i.1.2))
    (fun i => tgt p σ A hA v i.1.1 i.1.2) (fun i => gen 𝕜 p G v i.1.1 i.1.2) hT
    (fun u hu => by
      obtain ⟨a, o, h, hu'⟩ := exists_idx_cover hP hJ hvσ hu
      exact ⟨⟨(a, o), h⟩, hu'⟩)
    (fun i j w hw => hgen_aux hP hG hvσ hKdef hB i.2 j.2 hw)
  ext u
  refine ⟨fun hu => ?_, ?_⟩
  · rw [← hT i] at hu
    have huσ : u ∈ σ := (tgt_subset_lc hP i.2 hu).1
    exact ⟨huσ, (hK i u huσ).2 hu⟩
  · rintro ⟨huσ, hall⟩
    rw [← hT i]
    exact (hK i u huσ).1 hall

end Main

/-- **KKMS I.2.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational polyhedral cone, `A ⊆ M` a nonempty
finite set and `v ∈ N` a nonzero lattice point with `1 ⊗ₜ v ∈ σ`. Then the star subdivision at
`1 ⊗ₜ v` of the linearity subdivision `Σ_A` of `σ` is the linearity subdivision `Σ_{A'}` of `σ`
for some nonempty finite set `A'` of lattice points of the dual cone, `A' ⊆ P_σ`. -/
@[mmp "lem_tsr_star_subdivision_projective"]
public theorem PointedCone.IsRationalPolyhedral.exists_starSubdivision_linearitySubdivision_eq
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty) {v : N} (hv : v ≠ 0) (hvσ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ) :
    ∃ (A' : Finset M) (hA' : A'.Nonempty),
      (A' : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ∧
        starSubdivision (linearitySubdivision 𝕜 p σ A hA) ((1 : 𝕜) ⊗ₜ[ℤ] v) =
          linearitySubdivision 𝕜 p σ A' hA' := by
  classical
  obtain ⟨D, G, hP, hG⟩ := exists_pres p hσ hσs A hA
  have hV0 : (1 : 𝕜) ⊗ₜ[ℤ] v ≠ 0 := by
    obtain ⟨m, hm⟩ := exists_ff_ne_zero (𝕜 := 𝕜) p hv
    exact fun h => hm (by rw [h, map_zero])
  have hJ : ∀ a ∈ A, (1 : 𝕜) ⊗ₜ[ℤ] v ∈ lc p σ A hA a →
      ∃ m ∈ D a, 0 < ff 𝕜 p m ((1 : 𝕜) ⊗ₜ[ℤ] v) := fun a ha hVa =>
    exists_pos_of_mem hP hσs hvσ hV0 ha hVa
  obtain ⟨B, hBn⟩ := exists_bound p A D G v
  have hB : ∀ a ∈ A, ∀ m ∈ D a, ∀ b ∈ A, ∀ n : N, (n = v ∨ n ∈ G b) →
      |((p m n : ℤ) : 𝕜)| ≤ B := fun a ha m hm b hb n hn =>
    abs_intCast_le (hBn a ha m hm b hb n hn)
  let ι : Type _ := ↥{x : M × Option M | IdxOK p σ A hA v D x.1 x.2}
  haveI : Finite ι := (finite_idxOK p σ A hA v D).to_subtype
  obtain ⟨x₀, hx₀⟩ := nonempty_idxOK p σ A hA v D hJ
  haveI : Nonempty ι := ⟨⟨x₀, hx₀⟩⟩
  set K : ℕ := 2 * B + 1 with hKdef
  have hℓ : ∀ i : ι, ∃ k : ℕ, k ≠ 0 ∧ ∃ m' : M,
      (k : 𝕜) • lform 𝕜 p v K i.1.1 i.1.2 = (1 : 𝕜) ⊗ₜ[ℤ] m' :=
    fun i => exists_smul_lform_eq p σ A hA D K i.2
  have hT : ∀ i : ι, tgt p σ A hA v i.1.1 i.1.2 =
      (PointedCone.hull 𝕜 (gen 𝕜 p G v i.1.1 i.1.2) : Set (𝕜 ⊗[ℤ] N)) :=
    fun i => tgt_eq_hull_gen hP hG i.2
  obtain ⟨A', hA', hA'sub, hA'eq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_eq_setOf_isExposedFaceOf
      (ι := ι) p hσ hσs (fun i => lform 𝕜 p v K i.1.1 i.1.2) hℓ
      (fun i => PointedCone.hull 𝕜 (gen 𝕜 p G v i.1.1 i.1.2))
      (fun i => hull_gen_eq_minLocus hP hG hvσ hJ hKdef hB i)
  refine ⟨A', hA', hA'sub, ?_⟩
  rw [hA'eq]
  ext τ
  refine ⟨fun hτ => ?_, ?_⟩
  · obtain ⟨a, o, h, hf⟩ := star_subset hσ hσs hP hτ
    refine ⟨⟨(a, o), h⟩, ?_⟩
    rwa [isExposedFaceOf_iff_faceOfSet, ← hT ⟨(a, o), h⟩]
  · rintro ⟨i, hi⟩
    rw [isExposedFaceOf_iff_faceOfSet, ← hT i] at hi
    exact star_superset hσ hσs hP i.2 hi

end MMP

end
