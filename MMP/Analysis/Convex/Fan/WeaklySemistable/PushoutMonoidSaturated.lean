module
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.Analysis.Convex.RationalCone.SaturationEqToricMonoid
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutConeDual
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutLatticeDual
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutMembership

/-!
# The pushout monoid is saturated

Let `(σ, φ : N → ℤ^k)` be a weakly semistable cone, with `σ` a strictly convex rational polyhedral
cone, and let `h` be a `k × k'` matrix of nonnegative integers. The pushout lattice
`M_h = (M ⊕ ℤ^{k'}) / {(φ^* a, -h(a))}` is dual to the pushout dual
`N_h = {(n, c) : φ(n) = h^T(c)}` through the pairing `⟨[m, c'], (n, c)⟩ = ⟨m, n⟩ + ∑_l c'_l c_l`.
Under this identification the pushout monoid `P_h = {[p, c] : p ∈ P_σ, c ∈ ℕ^{k'}}` is the monoid
`P_{σ_h} = σ_h^∨ ∩ M_h` of lattice points of the dual of the pushout cone `σ_h`.

The monoid `P_h` is finitely generated and generates `M_h` as a group, so its saturation is
`P_{σ_S}` for the dual cone `σ_S` of `S = P_h`, and `σ_S = σ_h`. It is saturated: by the
membership criterion `[m, c] ∈ P_h ↔ c + h(μ(m)) ≥ 0` and the homogeneity of the height `μ`.

## Main results

* `PointedCone.IsWeaklySemistable.pushoutMonoid_eq_toricMonoid`: `P_h = P_{σ_h}`, for the pairing
  `⟨[m, c'], (n, c)⟩ = ⟨m, n⟩ + ∑_l c'_l c_l` of `M_h` with `N_h`.

## Implementation notes

The identification `M_h ≅ Hom(N_h, ℤ)` enters as a bilinear map
`q : M_h →ₗ[ℤ] N_h →ₗ[ℤ] ℤ` with the defining formula on classes `[m, c']`; the formula
determines `q`, and `exists_linearEquiv_pushoutLattice_dual_pushoutDual` provides it (its linear
equivalence, as a linear map). The monoid `P_{σ_h}` is `toricMonoid 𝕜 q σ_h`. As in
`PointedCone.IsWeaklySemistable.mk_mem_pushoutMonoid_iff`, the real numbers are replaced by a
linearly ordered field `𝕜`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

public section

namespace MMP

/-- The primitive generators of the rays of `σ` whose `φ`-image is `e_j`. -/
private def satGenSet {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ))
    (j : ι) : Set N :=
  {v | ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)),
    PointedCone.IsRayOf p ρ σ ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
      φ v = Pi.single j 1}

private lemma satHeight_apply {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) (m : M)
    (j : ι) : PointedCone.height p σ φ m j = sInf (p m '' satGenSet p σ φ j) := by
  unfold PointedCone.height satGenSet
  congr 1
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨ρ, v, h1, h2, h3, h4, h5⟩
    exact ⟨v, ⟨ρ, h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨v, ⟨ρ, h1, h2, h3, h4⟩, h5⟩
    exact ⟨ρ, v, h1, h2, h3, h4, h5⟩

private lemma satGenSet_finite {𝕜 M N ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (j : ι) : (satGenSet p σ φ j).Finite := by
  have hR := PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf (R := ℤ) hσ p
  refine (hR.biUnion (t := fun ρ => {v : N |
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
      φ v = Pi.single j 1}) ?_).subset ?_
  · intro ρ _
    apply Set.Subsingleton.finite
    rintro v ⟨h1, h2, h3⟩ w ⟨h1', h2', h3'⟩
    have hw : (1 : 𝕜) ⊗ₜ[ℤ] w ∈ ρ := by
      rw [h2']; exact Submodule.subset_span (Set.mem_singleton _)
    have : w ∈ TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) := hw
    rw [h1] at this
    obtain ⟨k, hk⟩ := this
    have e : φ w = k • φ v := by rw [← hk]; simp
    rw [h3, h3'] at e
    have := congrFun e j
    simp at this
    have hk1 : k = 1 := by exact_mod_cast this.symm
    subst hk1
    simpa using hk
  · rintro v ⟨ρ, h1, h2, h3, h4⟩
    exact Set.mem_biUnion h1 ⟨h2, h3, h4⟩

private lemma satGenSet_nonempty {𝕜 M N ι : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (j : ι) : (satGenSet p σ φ j).Nonempty := by
  obtain ⟨ρ, v, h1, h2, h3, c, hc, h4⟩ := hws.1.2 j
  obtain ⟨j', h5⟩ := hws.2 ρ h1 v h2 h3
  have hj : j' = j := by
    by_contra hne
    have := congrFun (h4.symm.trans h5) j
    simp [Pi.single_apply, Ne.symm hne] at this
    omega
  subst hj
  exact ⟨v, ρ, h1, h2, h3, h5⟩

/-- The height is homogeneous: `μ(k m) = k μ(m)`, since each coordinate is a minimum of the
finitely many values `⟨m, v_ρ⟩`. -/
private lemma height_nsmul {𝕜 M N ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (k : ℕ) (hk : 0 < k) (m : M) :
    PointedCone.height p σ φ (k • m) = (k : ℤ) • PointedCone.height p σ φ m := by
  funext j
  rw [satHeight_apply, Pi.smul_apply, satHeight_apply]
  have hfin := (satGenSet_finite p hσ φ j).image (p m)
  have hne := (satGenSet_nonempty hws j).image (p m)
  have himg : p (k • m) '' satGenSet p σ φ j =
      (fun a : ℤ => (k : ℤ) * a) '' (p m '' satGenSet p σ φ j) := by
    rw [Set.image_image]
    refine Set.image_congr fun v _ => ?_
    simp
  rw [himg, smul_eq_mul]
  have hfin' := hfin.image (fun a : ℤ => (k : ℤ) * a)
  have hne' := hne.image (fun a : ℤ => (k : ℤ) * a)
  apply le_antisymm
  · exact csInf_le hfin'.bddBelow ⟨_, hne.csInf_mem hfin, rfl⟩
  · obtain ⟨t, ht, ht'⟩ := hne'.csInf_mem hfin'
    have := csInf_le hfin.bddBelow ht
    rw [← ht']
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_left this hk'.le

/-- A submodule of `N × ℤ^κ` is a reflexive `ℤ`-module when `N` is free of finite rank. -/
private lemma isReflexive_submodule_prod {N κ : Type*} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [Fintype κ] (V : Submodule ℤ (N × (κ → ℤ))) : Module.IsReflexive ℤ V := by
  haveI : Module.Finite ℤ V := inferInstance
  haveI : Module.Free ℤ V := Module.free_of_finite_type_torsion_free'
  infer_instance

/-- The orthant `ℕ^κ ⊆ ℤ^κ` is a finitely generated monoid. -/
private lemma fg_nonneg_pi (κ : Type*) [Fintype κ] : (AddSubmonoid.nonneg (κ → ℤ)).FG := by
  classical
  rw [AddSubmonoid.fg_iff]
  refine ⟨Set.range (fun l : κ => (Pi.single l 1 : κ → ℤ)), ?_, Set.finite_range _⟩
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    rintro x ⟨l, rfl⟩
    exact AddSubmonoid.mem_nonneg.2 fun j => by
      by_cases hj : j = l <;> simp [Pi.single_apply, hj]
  · intro x hx
    have hx0 := AddSubmonoid.mem_nonneg.1 hx
    have hxs : x = ∑ l, (x l).toNat • (Pi.single l 1 : κ → ℤ) := by
      ext i
      have := hx0 i
      simp [Finset.sum_apply, Pi.single_apply]
      omega
    rw [hxs]
    exact AddSubmonoid.sum_mem _ fun l _ => AddSubmonoid.nsmul_mem _
      (AddSubmonoid.subset_closure (Set.mem_range_self l)) _

/-- The map `φ` of a weakly semistable cone is surjective. -/
public lemma PointedCone.IsWeaklySemistable.surjective {𝕜 M N ι : Type*} [CommRing 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ) :
    Function.Surjective φ := by
  have hv : ∀ j : ι, ∃ v : N, φ v = Pi.single j 1 := fun j => by
    obtain ⟨v, ρ, -, -, -, h⟩ := satGenSet_nonempty hws j
    exact ⟨v, h⟩
  intro a
  choose v hv using hv
  refine ⟨∑ j, a j • v j, ?_⟩
  ext i
  simp [map_sum, hv, Finset.sum_apply, Pi.single_apply]

/-- A bilinear map on `M_h × N_h` given by `[m, c'], (n, c) ↦ ⟨m, n⟩ + ∑_l c'_l c_l` is a perfect
pairing when `φ` is surjective. -/
public lemma isPerfPair_pushoutLattice_of_surjective {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι] [Fintype κ]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hφ : Function.Surjective φ) {h : Matrix ι κ ℤ}
    (q : pushoutLattice p φ h →ₗ[ℤ] pushoutDual φ h →ₗ[ℤ] ℤ)
    (hq : ∀ m c' x, q (Submodule.Quotient.mk (m, c')) x = p m x.1.1 + ∑ l, c' l * x.1.2 l) :
    q.IsPerfPair := by
  obtain ⟨e, he⟩ := exists_linearEquiv_pushoutLattice_dual_pushoutDual (p := p) hφ h
  have hqe : q = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨m, c'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply LinearMap.ext
    intro y
    rw [hq, LinearEquiv.coe_coe, he]
  haveI := isReflexive_submodule_prod (N := N) (pushoutDual φ h)
  refine ⟨?_, ?_⟩
  · rw [hqe]
    exact e.bijective
  · have : q.flip = e.dualMap.toLinearMap ∘ₗ (Module.Dual.eval ℤ (pushoutDual φ h)) := by
      rw [hqe]
      exact LinearMap.ext fun y => LinearMap.ext fun x => rfl
    rw [this]
    exact e.dualMap.bijective.comp (Module.bijective_dual_eval ℤ _)

/-- The dual of the image of the pushout monoid in `𝕜 ⊗[ℤ] M_h` is the pushout cone. -/
public lemma dualConeBaseChange_image_pushoutMonoid
    {𝕜 M N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι] [Fintype κ]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (q : pushoutLattice p φ h →ₗ[ℤ] pushoutDual φ h →ₗ[ℤ] ℤ)
    (hq : ∀ m c' x, q (Submodule.Quotient.mk (m, c')) x = p m x.1.1 + ∑ l, c' l * x.1.2 l) :
    dualConeBaseChange 𝕜 q (TensorProduct.mk ℤ 𝕜 (pushoutLattice p φ h) 1 ''
      (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h : Set (pushoutLattice p φ h))) =
      pushoutCone σ φ h := by
  ext u
  change u ∈ PointedCone.dual _ _ ↔ _
  rw [PointedCone.mem_dual, PointedCone.IsRationalPolyhedral.mem_pushoutCone_iff hσ φ h q hq]
  exact ⟨fun H x hx => H ⟨x, hx, rfl⟩, by rintro H _ ⟨x, hx, rfl⟩; exact H x hx⟩

/-- The pushout monoid is saturated. -/
public lemma PointedCone.IsWeaklySemistable.pushoutMonoid_eq_nsmulSaturation
    {𝕜 M N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {h : Matrix ι κ ℤ} (hh : ∀ j l, 0 ≤ h j l) :
    pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h =
      AddSubmonoid.nsmulSaturation (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h) := by
  refine le_antisymm (fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩) ?_
  rintro x ⟨k, hk, hkx⟩
  obtain ⟨⟨m, c⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hkx' : (Submodule.Quotient.mk (k • m, k • c) : pushoutLattice p φ h) ∈
      pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h := by
    have : k • (Submodule.Quotient.mk (m, c) : pushoutLattice p φ h) =
        Submodule.Quotient.mk (k • m, k • c) := by
      rw [← Submodule.Quotient.mk_smul]; rfl
    rwa [← this]
  rw [hws.mk_mem_pushoutMonoid_iff hσ hσs hh] at hkx' ⊢
  rw [height_nsmul hws hσ k (Nat.pos_of_ne_zero hk)] at hkx'
  intro l
  have := hkx' l
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
    Matrix.smul_vecMul, Pi.mul_apply, Pi.natCast_apply] at this ⊢
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast Nat.pos_of_ne_zero hk : (0 : ℤ) < k)).1 (by linarith)

/-- Let `(σ, φ)` be a weakly semistable cone with `σ ⊆ 𝕜 ⊗[ℤ] N` salient and rational polyhedral,
and let `h : Matrix ι κ ℤ` have nonnegative entries. Pair the pushout lattice `M_h` with the
pushout dual `N_h` by `q [m, c'] (n, c) = ⟨m, n⟩ + ∑_l c'_l c_l`. Then the pushout monoid `P_h`
equals the monoid `P_{σ_h}` of lattice points of the dual of the pushout cone
`σ_h = pushoutCone σ φ h`; in particular `P_h` is saturated. -/
@[mmp "lem_tsr_ws_pushout_saturated"]
public theorem PointedCone.IsWeaklySemistable.pushoutMonoid_eq_toricMonoid
    {𝕜 M N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι]
    [Fintype κ] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {h : Matrix ι κ ℤ} (hh : ∀ j l, 0 ≤ h j l)
    (q : pushoutLattice p φ h →ₗ[ℤ] pushoutDual φ h →ₗ[ℤ] ℤ)
    (hq : ∀ m c' x, q (Submodule.Quotient.mk (m, c')) x = p m x.1.1 + ∑ l, c' l * x.1.2 l) :
    pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h =
      toricMonoid 𝕜 q (pushoutCone σ φ h : Set (𝕜 ⊗[ℤ] pushoutDual φ h)) := by
  classical
  obtain ⟨hfree, hfin, -⟩ := pushoutLattice_free_finite_finrank (p := p) hws.surjective h
  haveI := isPerfPair_pushoutLattice_of_surjective hws.surjective q hq
  have hMfin : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  have hFG : (pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h).FG :=
    AddSubmonoid.FG.map ((fg_toricMonoid p hσ).prod (fg_nonneg_pi κ))
      (Submodule.mkQ _ : M × (κ → ℤ) →ₗ[ℤ] pushoutLattice p φ h).toAddMonoidHom
  have hsat := AddSubmonoid.nsmulSaturation_eq_toricMonoid (𝕜 := 𝕜) q hFG
  rw [dualConeBaseChange_image_pushoutMonoid hσ φ h q hq] at hsat
  exact (hws.pushoutMonoid_eq_nsmulSaturation hσ hσs hh).trans hsat

end MMP

end
