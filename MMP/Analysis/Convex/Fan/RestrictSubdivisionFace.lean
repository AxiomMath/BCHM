module
public import MMP.Analysis.Convex.Fan.LinearitySubdivisionPullback
public import MMP.Analysis.Convex.Fan.LinearitySubdivisionIsFan

/-!
# Restricting a linearity subdivision to a coordinate face

Let `i : J → I` be an injective map of finite sets and `ι : ℤ^J → ℤ^I` the lattice map
`e_j ↦ e_{i(j)}`, with dual map `ι^* : (ℤ^I)^* → (ℤ^J)^*`. For a finite nonempty set `A` of
lattice points of `(ℤ^I)^*`, the linearity subdivision `Σ_{ι^*A}` of the orthant `𝕜^J_{≥0}` is
the restriction of the linearity subdivision `Σ_A` of the orthant `𝕜^I_{≥0}` to the coordinate
subspace `ι_𝕜(𝕜^J)`: every cone of `Σ_{ι^*A}` is `ι_𝕜⁻¹(τ₀)` for a cone `τ₀ ∈ Σ_A` contained in
`ι_𝕜(𝕜^J)`.

## Main results

* `exists_eq_preimage_of_mem_linearitySubdivision_orthant_image_dualMap`: every cone `G` of
  `linearitySubdivision 𝕜 LinearMap.id 𝕜^J_{≥0} (A.image ι.dualMap) _` is `ι.baseChange 𝕜 ⁻¹' τ₀`
  for some `τ₀ ∈ linearitySubdivision 𝕜 LinearMap.id 𝕜^I_{≥0} A hA` with
  `τ₀ ⊆ Set.range (ι.baseChange 𝕜)`.

## Implementation notes

The lattice `ℤ^J` is `J → ℤ` with dual lattice `Module.Dual ℤ (J → ℤ)` and the evaluation pairing
`LinearMap.id`. The orthant `𝕜^J_{≥0}` is the dual cone of the coordinate functionals
`1 ⊗ₜ LinearMap.proj j`, `j ∈ J`. The map `ι` is any linear map with
`ι (Pi.single j 1) = Pi.single (i j) 1` for all `j`, which determines it; `ι^* A` is
`A.image ι.dualMap` and `ι_𝕜` is `ι.baseChange 𝕜`. The reals are generalized to a linearly
ordered field `𝕜`. The hypothesis `A ⊆ ℕ^I` made by Abramovich and Karu is not imposed.
Equalities and inclusions of cones are those of their underlying sets.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], §4
-/

open TensorProduct

public section

namespace MMP

section Orthant

variable {𝕜 κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The orthant `𝕜^κ_{≥0}` in `𝕜 ⊗[ℤ] (κ → ℤ)`. -/
private noncomputable abbrev orthantCone (𝕜 κ : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] (κ → ℤ)) :=
  dualConeBaseChange 𝕜
    (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
    (Set.range fun j : κ => (1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj j : (κ → ℤ) →ₗ[ℤ] ℤ))

/-- The `j`-th coordinate of a vector of `𝕜 ⊗[ℤ] (κ → ℤ)`. -/
private noncomputable def coord (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {κ : Type*} (j : κ) : 𝕜 ⊗[ℤ] (κ → ℤ) →ₗ[𝕜] 𝕜 :=
  pairingBaseChange 𝕜
    (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
    ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj j : (κ → ℤ) →ₗ[ℤ] ℤ))

private lemma coord_tmul (j : κ) (c : 𝕜) (n : κ → ℤ) :
    coord 𝕜 j (c ⊗ₜ[ℤ] n) = c * (n j : 𝕜) := by
  simp [coord, mul_comm]

private lemma mem_orthantCone_iff (u : 𝕜 ⊗[ℤ] (κ → ℤ)) :
    u ∈ orthantCone 𝕜 κ ↔ ∀ j, 0 ≤ coord 𝕜 j u := by
  simp only [PointedCone.mem_dual, Set.forall_mem_range]
  rfl

private lemma eq_sum_coord [Fintype κ] [DecidableEq κ] (u : 𝕜 ⊗[ℤ] (κ → ℤ)) :
    u = ∑ j, coord 𝕜 j u • ((1 : 𝕜) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ) : κ → ℤ)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp [map_add, add_smul, Finset.sum_add_distrib]
  | tmul c n =>
    conv_lhs => rw [← Finset.univ_sum_single n]
    simp only [TensorProduct.tmul_sum, coord_tmul, smul_tmul']
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (Pi.single j (n j) : κ → ℤ) = n j • Pi.single j 1 := by
      ext; simp [Pi.single_apply]
    rw [h, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one, zsmul_eq_mul, mul_comm]

private lemma coord_single [DecidableEq κ] (j j' : κ) :
    coord 𝕜 j' ((1 : 𝕜) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ) : κ → ℤ)) = if j = j' then 1 else 0 := by
  rw [coord_tmul]
  by_cases h : j = j'
  · subst h; simp
  · simp [Pi.single_apply, Ne.symm h, h]

private lemma ext_coord [Fintype κ] [DecidableEq κ] {u u' : 𝕜 ⊗[ℤ] (κ → ℤ)}
    (h : ∀ l, coord 𝕜 l u = coord 𝕜 l u') : u = u' := by
  rw [eq_sum_coord u, eq_sum_coord u']
  simp only [h]

private lemma exists_coord_eq [Fintype κ] [DecidableEq κ] (f : κ → 𝕜) :
    ∃ v : 𝕜 ⊗[ℤ] (κ → ℤ), ∀ j, coord 𝕜 j v = f j := by
  refine ⟨∑ j, f j • ((1 : 𝕜) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ) : κ → ℤ)), fun j' => ?_⟩
  simp [map_sum, coord_single]

private lemma isRationalPolyhedral_orthantCone [Fintype κ] [DecidableEq κ] :
    PointedCone.IsRationalPolyhedral (orthantCone 𝕜 κ) := by
  refine ⟨Finset.univ.image fun j : κ => (Pi.single j (1 : ℤ) : κ → ℤ), ?_⟩
  apply le_antisymm
  · intro u hu
    rw [mem_orthantCone_iff] at hu
    rw [eq_sum_coord u]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine Submodule.smul_mem _ (⟨coord 𝕜 j u, hu j⟩ : {c : 𝕜 // 0 ≤ c}) ?_
    exact Submodule.subset_span ⟨Pi.single j 1, by simp, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨_, hx, rfl⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    rw [SetLike.mem_coe, mem_orthantCone_iff]
    intro j'
    rw [coord_single]
    split_ifs <;> simp

private lemma salient_orthantCone [Fintype κ] [DecidableEq κ] :
    ((orthantCone 𝕜 κ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] (κ → ℤ))) :
      ConvexCone 𝕜 (𝕜 ⊗[ℤ] (κ → ℤ))).Salient := by
  intro x hx hx0 hnx
  apply hx0
  have h1 := (mem_orthantCone_iff x).1 hx
  have h2 := (mem_orthantCone_iff (-x)).1 hnx
  refine ext_coord fun l => ?_
  have := h1 l
  have := h2 l
  rw [map_neg] at this
  rw [map_zero]
  linarith

private lemma pairing_flip_eq_sum_coord_mul [Fintype κ] [DecidableEq κ]
    (w : 𝕜 ⊗[ℤ] Module.Dual ℤ (κ → ℤ)) (c : κ → 𝕜)
    (hc : ∀ j, c j = pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip
      ((1 : 𝕜) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ) : κ → ℤ)) w)
    (u : 𝕜 ⊗[ℤ] (κ → ℤ)) :
    pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip u w =
        ∑ j, coord 𝕜 j u * c j := by
  conv_lhs => rw [eq_sum_coord u]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hc]

/-- If `∑ xⱼ cⱼ = 0` with `x, c ≥ 0`, and `eⱼ` vanishes whenever `cⱼ` does, then
`∑ eⱼ xⱼ = 0`. -/
lemma sum_mul_eq_zero_of_forall_eq_zero_imp [Fintype κ] {x c e : κ → 𝕜} (hx : ∀ j, 0 ≤ x j)
    (hc : ∀ j, 0 ≤ c j) (he : ∀ j, c j = 0 → e j = 0) (h : ∑ j, x j * c j = 0) :
    ∑ j, e j * x j = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hx j) (hc j)).1 h
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hcj : c j = 0
  · rw [he j hcj, zero_mul]
  · rcases mul_eq_zero.1 (hz j (Finset.mem_univ j)) with h | h
    · rw [h, mul_zero]
    · exact absurd h hcj

/-- If `∑ eⱼ xⱼ = 0` with `x, e ≥ 0`, and `eⱼ = 1` whenever `cⱼ ≠ 0`, then `∑ xⱼ cⱼ = 0`. -/
lemma sum_mul_eq_zero_of_forall_ne_zero_imp [Fintype κ] {x c e : κ → 𝕜} (hx : ∀ j, 0 ≤ x j)
    (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, c j ≠ 0 → e j = 1) (h : ∑ j, e j * x j = 0) :
    ∑ j, x j * c j = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (he0 j) (hx j)).1 h
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hcj : c j = 0
  · rw [hcj, mul_zero]
  · have := hz j (Finset.mem_univ j)
    rw [he1 j hcj, one_mul] at this
    rw [this, zero_mul]

end Orthant

section Iota

variable {𝕜 J I : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype J]
  [DecidableEq J] [DecidableEq I] {i : J → I} {ι : (J → ℤ) →ₗ[ℤ] (I → ℤ)}

private lemma iota_apply (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1) (n : J → ℤ) (l : I) :
    ι n l = ∑ j, if i j = l then n j else 0 := by
  conv_lhs => rw [← Finset.univ_sum_single n]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Pi.single j (n j) : J → ℤ) = n j • Pi.single j 1 := by
    ext; simp [Pi.single_apply]
  rw [h, map_zsmul, hι]
  by_cases hl : i j = l
  · subst hl; simp
  · simp [Pi.single_apply, hl, Ne.symm hl]

private lemma iota_apply_of_eq (hi : Function.Injective i)
    (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1) (n : J → ℤ) (j : J) :
    ι n (i j) = n j := by
  rw [iota_apply hι]
  simp [hi.eq_iff]

private lemma iota_apply_of_notMem (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1) (n : J → ℤ)
    {l : I} (hl : l ∉ Set.range i) : ι n l = 0 := by
  rw [iota_apply hι]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  rintro rfl
  exact hl ⟨j, rfl⟩

private lemma coord_baseChange_of_eq (hi : Function.Injective i)
    (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1) (u : 𝕜 ⊗[ℤ] (J → ℤ)) (j : J) :
    coord 𝕜 (i j) (ι.baseChange 𝕜 u) = coord 𝕜 j u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul c n => simp [coord_tmul, iota_apply_of_eq hi hι]

private lemma coord_baseChange_of_notMem
    (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1) (u : 𝕜 ⊗[ℤ] (J → ℤ))
    {l : I} (hl : l ∉ Set.range i) :
    coord 𝕜 l (ι.baseChange 𝕜 u) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul c n => simp [coord_tmul, iota_apply_of_notMem hι n hl]

private lemma mapsTo_orthantCone_baseChange (hi : Function.Injective i)
    (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1) :
    Set.MapsTo (ι.baseChange 𝕜) (orthantCone 𝕜 J : Set (𝕜 ⊗[ℤ] (J → ℤ)))
      (orthantCone 𝕜 I : Set (𝕜 ⊗[ℤ] (I → ℤ))) := by
  intro u hu
  rw [SetLike.mem_coe, mem_orthantCone_iff] at hu ⊢
  intro l
  by_cases h : l ∈ Set.range i
  · obtain ⟨j, rfl⟩ := h
    rw [coord_baseChange_of_eq hi hι]
    exact hu j
  · rw [coord_baseChange_of_notMem hι u h]

private lemma exists_weight_of_injective (hi : Function.Injective i) (c : J → 𝕜) :
    ∃ d : I → 𝕜, (∀ l, 0 ≤ d l) ∧ (∀ j, c j = 0 → d (i j) = 0) ∧
      (∀ j, c j ≠ 0 → d (i j) = 1) ∧ ∀ l, l ∉ Set.range i → d l = 1 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : I → 𝕜, ∀ l, d l = if ∃ j, i j = l ∧ c j = 0 then 0 else 1 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro l
    rw [hd]
    split_ifs <;> simp
  · intro j hj
    rw [hd, if_pos ⟨j, rfl, hj⟩]
  · intro j hj
    rw [hd, if_neg]
    rintro ⟨j', hj', hc'⟩
    have := hi hj'
    subst this
    exact hj hc'
  · intro l hl
    rw [hd, if_neg]
    rintro ⟨j, rfl, _⟩
    exact hl ⟨j, rfl⟩

private lemma exists_baseChange_eq_of_mul_coord_eq_zero [Fintype I]
    (hi : Function.Injective i) (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1)
    {d : I → 𝕜} (hd_out : ∀ l, l ∉ Set.range i → d l = 1) {u : 𝕜 ⊗[ℤ] (I → ℤ)}
    (hz : ∀ l, d l * coord 𝕜 l u = 0) : ∃ v, ι.baseChange 𝕜 v = u := by
  obtain ⟨v, hv⟩ := exists_coord_eq (𝕜 := 𝕜) (fun j => coord 𝕜 (i j) u)
  refine ⟨v, ext_coord fun l => ?_⟩
  by_cases h : l ∈ Set.range i
  · obtain ⟨j, rfl⟩ := h
    rw [coord_baseChange_of_eq hi hι, hv]
  · rw [coord_baseChange_of_notMem hι v h]
    have := hz l
    rw [hd_out l h, one_mul] at this
    exact this.symm

private lemma pairing_baseChange_eq_sum [Fintype I]
    (hi : Function.Injective i) (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1)
    (d : I → 𝕜) (m' : 𝕜 ⊗[ℤ] Module.Dual ℤ (I → ℤ))
    (hm' : ∀ v, pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ)).flip v m' =
        ∑ l, d l * coord 𝕜 l v) (u : 𝕜 ⊗[ℤ] (J → ℤ)) :
    pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ)).flip
      (ι.baseChange 𝕜 u) m' = ∑ j, d (i j) * coord 𝕜 j u := by
  rw [hm']
  symm
  refine Fintype.sum_of_injective i hi (fun j => d (i j) * coord 𝕜 j u) _ ?_ ?_
  · intro l hl
    rw [coord_baseChange_of_notMem hι u hl, mul_zero]
  · intro j
    simp only [coord_baseChange_of_eq hi hι]

end Iota

section Face

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N]

private lemma pairingBaseChange_flip_apply' (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (u : 𝕜 ⊗[ℤ] N)
    (m : 𝕜 ⊗[ℤ] M) :
    pairingBaseChange 𝕜 p.flip u m = pairingBaseChange 𝕜 p m u := by
  have : pairingBaseChange 𝕜 p.flip = (pairingBaseChange 𝕜 p).flip := by
    apply TensorProduct.AlgebraTensorModule.curry_injective
    ext l l'
    simp
  rw [this]
  rfl

private lemma exists_pointedCone_coe_eq_inter_ker'
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (X : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (m : 𝕜 ⊗[ℤ] M) :
    ∃ F : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), (F : Set (𝕜 ⊗[ℤ] N)) =
      (X : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u m = 0} := by
  refine ⟨X ⊓ dualConeBaseChange 𝕜 p {m, -m}, ?_⟩
  ext u
  simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq,
    PointedCone.mem_dual, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    map_neg, LinearMap.neg_apply, pairingBaseChange_flip_apply']
  constructor
  · rintro ⟨hu, h1, h2⟩
    exact ⟨hu, le_antisymm (by linarith) h1⟩
  · rintro ⟨hu, h⟩
    exact ⟨hu, h.ge, by rw [h]; simp⟩

private lemma exists_dual_pairing_eq_sum_coord {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : κ → 𝕜) :
    ∃ m' : 𝕜 ⊗[ℤ] Module.Dual ℤ (κ → ℤ), ∀ v, pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip v m' =
        ∑ l, d l * coord 𝕜 l v := by
  refine ⟨∑ l, d l • ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ)), fun v => ?_⟩
  simp only [map_sum, map_smul, pairingBaseChange_flip_apply', smul_eq_mul]
  rfl

end Face

/-- Restricting a linearity subdivision to a coordinate face: let `i : J → I` be injective and
`ι : ℤ^J → ℤ^I` the map `e_j ↦ e_{i(j)}`, and let `A ⊆ (ℤ^I)^*` be finite and nonempty. Then every
cone `G` of the linearity subdivision `Σ_{ι^*A}` of the orthant `𝕜^J_{≥0}` is `ι_𝕜⁻¹(τ₀)` for a
cone `τ₀ ∈ Σ_A` of the linearity subdivision of the orthant `𝕜^I_{≥0}` with
`τ₀ ⊆ ι_𝕜(𝕜^J)`. -/
@[mmp "lem_tsr_ak_restricted_subdivision"]
public theorem exists_eq_preimage_of_mem_linearitySubdivision_orthant_image_dualMap
    {𝕜 J I : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Finite J] [Finite I] [DecidableEq J] [DecidableEq I]
    [DecidableEq (Module.Dual ℤ (J → ℤ))]
    {i : J → I} (hi : Function.Injective i) {ι : (J → ℤ) →ₗ[ℤ] (I → ℤ)}
    (hι : ∀ j, ι (Pi.single j 1) = Pi.single (i j) 1)
    {A : Finset (Module.Dual ℤ (I → ℤ))} (hA : A.Nonempty)
    {G : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] (J → ℤ))}
    (hG : G ∈ linearitySubdivision 𝕜
      (LinearMap.id : Module.Dual ℤ (J → ℤ) →ₗ[ℤ] Module.Dual ℤ (J → ℤ))
      (dualConeBaseChange 𝕜
        (LinearMap.id : Module.Dual ℤ (J → ℤ) →ₗ[ℤ] Module.Dual ℤ (J → ℤ))
        (Set.range fun j : J => (1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj j : (J → ℤ) →ₗ[ℤ] ℤ)))
      (A.image ι.dualMap) (hA.image ι.dualMap)) :
    ∃ τ₀ ∈ linearitySubdivision 𝕜
        (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ))
        (dualConeBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ))
          (Set.range fun l : I => (1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (I → ℤ) →ₗ[ℤ] ℤ)))
        A hA,
      (τ₀ : Set (𝕜 ⊗[ℤ] (I → ℤ))) ⊆ Set.range (ι.baseChange 𝕜) ∧
        (G : Set (𝕜 ⊗[ℤ] (J → ℤ))) = ι.baseChange 𝕜 ⁻¹' (τ₀ : Set (𝕜 ⊗[ℤ] (I → ℤ))) := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite I
  have hrpI := isRationalPolyhedral_orthantCone (𝕜 := 𝕜) (κ := I)
  have hsI := salient_orthantCone (𝕜 := 𝕜) (κ := I)
  have hrpJ := isRationalPolyhedral_orthantCone (𝕜 := 𝕜) (κ := J)
  have hmaps := mapsTo_orthantCone_baseChange (𝕜 := 𝕜) hi hι
  obtain ⟨F, ⟨w, hw, hFw⟩, τ, hτ, hGeq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_eq_inter_preimage_of_mem_linearitySubdivision_image
      (p := (LinearMap.id : Module.Dual ℤ (J → ℤ) →ₗ[ℤ] Module.Dual ℤ (J → ℤ)))
      (p' := (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ)))
      (φ := ι) (ψ := ι.dualMap) (fun m' u => rfl) hrpJ hrpI hsI hmaps hA hG
  have hfan := (PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision_and_biUnion_eq
    (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ)) hrpI hsI A hA).1
  have hτsub : ∀ u ∈ (τ : Set (𝕜 ⊗[ℤ] (I → ℤ))), u ∈ orthantCone 𝕜 I := by
    obtain ⟨a, ha, σa, hσa, w', hw', hτw⟩ := hτ
    intro u hu
    rw [hτw] at hu
    have := hu.1
    rw [hσa] at this
    exact this.1
  obtain ⟨c, hc⟩ : ∃ c : J → 𝕜, ∀ j, c j = pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (J → ℤ) →ₗ[ℤ] Module.Dual ℤ (J → ℤ)).flip
      ((1 : 𝕜) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ) : J → ℤ)) w := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ j, 0 ≤ c j := by
    intro j
    rw [hc]
    refine PointedCone.mem_dual.1 hw ?_
    refine (mem_orthantCone_iff _).2 fun j' => ?_
    rw [coord_single]
    split_ifs <;> simp
  have hPw := pairing_flip_eq_sum_coord_mul w c hc
  obtain ⟨d, hd0, hd_i0, hd_i1, hd_out⟩ := exists_weight_of_injective hi c
  obtain ⟨m', hm'⟩ := exists_dual_pairing_eq_sum_coord (𝕜 := 𝕜) d
  have hm'dual : m' ∈ dualConeBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ)).flip
      (τ : Set (𝕜 ⊗[ℤ] (I → ℤ))) := by
    rw [PointedCone.mem_dual]
    intro u hu
    rw [hm']
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hd0 l) ((mem_orthantCone_iff u).1 (hτsub u hu) l)
  obtain ⟨τ₀, hτ₀⟩ := exists_pointedCone_coe_eq_inter_ker' (𝕜 := 𝕜)
    (LinearMap.id : Module.Dual ℤ (I → ℤ) →ₗ[ℤ] Module.Dual ℤ (I → ℤ)) τ m'
  have hτ₀mem := hfan.mem_of_isExposedFaceOf τ hτ τ₀ ⟨m', hm'dual, hτ₀⟩
  refine ⟨τ₀, hτ₀mem, ?_, ?_⟩
  · intro u hu
    rw [hτ₀] at hu
    obtain ⟨huτ, hu0⟩ := hu
    have hnn := (mem_orthantCone_iff u).1 (hτsub u huτ)
    simp only [Set.mem_setOf_eq] at hu0
    rw [hm'] at hu0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      fun l _ => mul_nonneg (hd0 l) (hnn l)).1 hu0
    exact exists_baseChange_eq_of_mul_coord_eq_zero hi hι hd_out fun l => hz l (Finset.mem_univ l)
  · have hT := pairing_baseChange_eq_sum hi hι d m' hm'
    have hnnu : ∀ u : 𝕜 ⊗[ℤ] (J → ℤ), ι.baseChange 𝕜 u ∈ (τ : Set (𝕜 ⊗[ℤ] (I → ℤ))) →
        ∀ j, 0 ≤ coord 𝕜 j u := by
      intro u hu j
      have := (mem_orthantCone_iff _).1 (hτsub _ hu) (i j)
      rwa [coord_baseChange_of_eq hi hι] at this
    rw [hGeq, hFw, hτ₀]
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨_, hw0⟩, hτu⟩
      rw [hPw] at hw0
      rw [hT]
      exact ⟨hτu, sum_mul_eq_zero_of_forall_eq_zero_imp (hnnu u hτu) hc0
        (fun j hj => hd_i0 j hj) hw0⟩
    · rintro ⟨hτu, hT0⟩
      have hnn := hnnu u hτu
      rw [hT] at hT0
      refine ⟨⟨(mem_orthantCone_iff u).2 hnn, ?_⟩, hτu⟩
      rw [hPw]
      exact sum_mul_eq_zero_of_forall_ne_zero_imp hnn (fun j => hd0 _) hd_i1 hT0

end MMP

end
