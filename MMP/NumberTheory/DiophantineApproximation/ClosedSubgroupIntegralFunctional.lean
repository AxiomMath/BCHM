module
public import MMP.NumberTheory.DiophantineApproximation.ClosedSubgroupDiscrete
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# An integral linear form on a proper closed subgroup of a real coordinate space

A closed additive subgroup of a real coordinate space over a finite index type which contains
every integer vector and is not the whole space admits a nonzero integer vector whose dot product
with every element of the subgroup is an integer.

## Main results

* `BCHM.AddSubgroup.exists_ne_zero_forall_dotProduct_mem_range_intCast`: a proper closed
  additive subgroup of `ι → ℝ` containing all integer vectors is annihilated modulo `ℤ` by a
  nonzero integral linear form.

## Implementation notes

The dot product of `a : ι → ℤ` with `h : ι → ℝ` is `dotProduct (fun i ↦ (a i : ℝ)) h`, and
integrality is membership in the range of `Int.cast`.

## References

* [BCHM] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*, §3.7.
-/

namespace MMP.BCHM.AddSubgroup

/-- For an additive subgroup `H`, the subspace `V` of vectors whose real line lies in `H` has a
complementary subspace `V'` and a projection `p` onto it carrying `H` into `H`. -/
public theorem exists_projection_forall_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : AddSubgroup E) :
    ∃ (V V' : Submodule ℝ E) (p : E →ₗ[ℝ] V'),
      (∀ x, x ∈ V ↔ ∀ s : ℝ, s • x ∈ H) ∧ (∀ x ∈ V, x ∈ H) ∧ (∀ w : V', p (w : E) = w) ∧
      (∀ x, p x = 0 ↔ x ∈ V) ∧ ∀ h ∈ H, ((p h : V') : E) ∈ H := by
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ E, ∀ x, x ∈ V ↔ ∀ s : ℝ, s • x ∈ H := by
    refine ⟨{ carrier := {x | ∀ s : ℝ, s • x ∈ H}
              add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun x => Iff.rfl⟩
    · intro x y hx hy s
      simpa [smul_add] using H.add_mem (hx s) (hy s)
    · intro s; simp
    · intro c x hx s
      simpa [smul_smul] using hx (s * c)
  have hVH : ∀ x ∈ V, x ∈ H := fun x hx => by simpa using (hV x).1 hx 1
  obtain ⟨V', hc⟩ := Submodule.exists_isCompl V
  obtain ⟨p, hpl, hpV⟩ : ∃ p : E →ₗ[ℝ] V',
      (∀ w : V', p (w : E) = w) ∧ ∀ x, p x = 0 ↔ x ∈ V :=
    ⟨V'.projectionOnto V hc.symm, Submodule.projectionOnto_apply_left hc.symm,
      fun x => by rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]⟩
  have hsub : ∀ x, x - ((p x : V') : E) ∈ V := fun x => by
    rw [← hpV, map_sub, hpl, sub_self]
  exact ⟨V, V', p, hV, hVH, hpl, hpV, fun h hh => by simpa using H.sub_mem hh (hVH _ (hsub h))⟩

/-- An additive subgroup of a real normed space whose nonzero elements have norm at least `ε > 0`
is discrete when viewed as a `ℤ`-submodule. -/
public theorem discreteTopology_toIntSubmodule_of_forall_le_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Lg : AddSubgroup E) {ε : ℝ} (hε : 0 < ε)
    (hεL : ∀ w ∈ Lg, w ≠ 0 → ε ≤ ‖w‖) : DiscreteTopology Lg.toIntSubmodule := by
  apply discreteTopology_of_isOpen_singleton_zero
  have : ({0} : Set Lg.toIntSubmodule) = {x : Lg.toIntSubmodule | ‖(x : E)‖ < ε} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
    refine ⟨?_, fun hx => ?_⟩
    · rintro rfl; simpa using hε
    · by_contra hx0
      exact absurd hx (not_lt.2 (hεL _ x.2 fun h => hx0 (Subtype.ext h)))
  rw [this]
  exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

/-- Every real vector is the combination of the integer unit vectors with its own coordinates. -/
public theorem eq_sum_smul_intCast_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    x = ∑ j, x j • fun i => ((Pi.single j (1 : ℤ) : ι → ℤ) i : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- A `ℤ`-submodule of a real normed space containing the image of a spanning family under a
surjective linear map spans the space over `ℝ`. -/
public theorem isZLattice_of_forall_map_mem {ι V' : Type*} [Fintype ι] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (L : Submodule ℤ V') [DiscreteTopology L] (p : (ι → ℝ) →ₗ[ℝ] V')
    (e : ι → ι → ℝ)
    (hx : ∀ x, x = ∑ j, x j • e j) (hpe : ∀ j, p (e j) ∈ L) (hp : ∀ w : V', ∃ x, p x = w) :
    IsZLattice ℝ L := by
  refine ⟨?_⟩
  rw [eq_top_iff]
  intro w _
  obtain ⟨x, rfl⟩ := hp w
  rw [hx x, map_sum]
  exact Submodule.sum_mem _ fun j _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hpe j))

/-- The coordinates of an element of a lattice in a `ℤ`-basis are integers. -/
public theorem exists_intCast_coord_ofZLatticeBasis {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis ι ℤ L) (i : ι) (w : L) :
    ∃ n : ℤ, (Module.Basis.ofZLatticeBasis ℝ L b).coord i (w : E) = n :=
  ⟨b.repr w i, by simp [Module.Basis.coord_apply]⟩

/-- If a real linear form takes integer values on `H` and the value `1` somewhere, and `H`
contains the integer vectors, then some nonzero integer vector has integer dot products with
`H`. -/
public theorem exists_ne_zero_forall_dotProduct_mem_range_intCast_of_linearMap {ι : Type*}
    [Fintype ι] [DecidableEq ι] (H : AddSubgroup (ι → ℝ))
    (hZ : ∀ z : ι → ℤ, (fun i ↦ (z i : ℝ)) ∈ H) (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ H, ∃ n : ℤ, ℓ x = n) (h1 : ∃ x, ℓ x = 1) :
    ∃ a : ι → ℤ, a ≠ 0 ∧
      ∀ h ∈ H, (fun i ↦ (a i : ℝ)) ⬝ᵥ h ∈ Set.range ((↑) : ℤ → ℝ) := by
  let e : ι → (ι → ℝ) := fun j i => ((Pi.single j (1 : ℤ) : ι → ℤ) i : ℝ)
  have hℓ : ∀ x, ℓ x = ∑ j, x j * ℓ (e j) := fun x => by
    conv_lhs => rw [eq_sum_smul_intCast_single x]
    simp [map_sum, map_smul, e]
  choose a ha using fun j => hint (e j) (hZ _)
  refine ⟨a, fun h0 => ?_, fun h hh => ?_⟩
  · obtain ⟨x, hx⟩ := h1
    exact one_ne_zero (hx.symm.trans ((hℓ x).trans
      (Finset.sum_eq_zero fun j _ => by rw [ha j, h0]; simp)))
  · obtain ⟨n, hn⟩ := hint h hh
    refine ⟨n, ?_⟩
    rw [← hn, hℓ h, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ha j, mul_comm]

/-- A proper closed additive subgroup `H` of `ι → ℝ` containing every integer vector admits a
nonzero `a : ι → ℤ` whose dot product with every `h ∈ H` is an integer. -/
@[mmp "lem_bcv_conv_closed_subgroup_functional"]
public theorem exists_ne_zero_forall_dotProduct_mem_range_intCast {ι : Type*} [Fintype ι]
    (H : AddSubgroup (ι → ℝ)) (hH : IsClosed (H : Set (ι → ℝ)))
    (hZ : ∀ z : ι → ℤ, (fun i ↦ (z i : ℝ)) ∈ H) (hne : H ≠ ⊤) :
    ∃ a : ι → ℤ, a ≠ 0 ∧
      ∀ h ∈ H, (fun i ↦ (a i : ℝ)) ⬝ᵥ h ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  obtain ⟨V, V', p, hV, hVH, hpl, hpV, hpH⟩ := exists_projection_forall_smul_mem H
  obtain ⟨Lg, hLg⟩ : ∃ Lg : AddSubgroup V', ∀ w : V', w ∈ Lg ↔ (w : ι → ℝ) ∈ H :=
    ⟨H.comap V'.subtype.toAddMonoidHom, fun w => Iff.rfl⟩
  have hLgc : IsClosed (Lg : Set V') := by
    rw [show (Lg : Set V') = Subtype.val ⁻¹' (H : Set (ι → ℝ)) from Set.ext hLg]
    exact hH.preimage continuous_subtype_val
  have hline : ∀ u : V', (∀ s : ℝ, s • u ∈ Lg) → u = 0 := by
    intro u hu
    have := (hpV u).2 ((hV u).2 fun s => (hLg (s • u)).1 (hu s))
    rwa [hpl] at this
  obtain ⟨ε, hε, hεL⟩ := _root_.AddSubgroup.exists_pos_forall_le_norm_of_isClosed Lg hLgc hline
  let L : Submodule ℤ V' := Lg.toIntSubmodule
  have hLmem : ∀ w : V', w ∈ L ↔ (w : ι → ℝ) ∈ H := hLg
  haveI : DiscreteTopology L := discreteTopology_toIntSubmodule_of_forall_le_norm Lg hε hεL
  haveI : ProperSpace V' := FiniteDimensional.proper_real V'
  let e : ι → (ι → ℝ) := fun j i => ((Pi.single j (1 : ℤ) : ι → ℤ) i : ℝ)
  have hpe : ∀ j, p (e j) ∈ L := fun j => (hLmem _).2 (hpH _ (hZ _))
  haveI : IsZLattice ℝ L :=
    isZLattice_of_forall_map_mem L p e eq_sum_smul_intCast_single hpe fun w => ⟨w, hpl w⟩
  let b := Module.Free.chooseBasis ℤ L
  let b' := Module.Basis.ofZLatticeBasis ℝ L b
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
    by_contra! hcon
    exact hne ((AddSubgroup.eq_top_iff' H).2 hcon)
  have hVnt : Nontrivial V' := nontrivial_of_ne (p x) 0 fun h => hx (hVH _ ((hpV x).1 h))
  obtain ⟨i0⟩ := b'.index_nonempty
  let ℓ : (ι → ℝ) →ₗ[ℝ] ℝ := (b'.coord i0).comp p
  have h1 : ℓ ((b' i0 : V') : ι → ℝ) = 1 := by
    simp [ℓ, hpl, Module.Basis.coord_apply]
  exact exists_ne_zero_forall_dotProduct_mem_range_intCast_of_linearMap H hZ ℓ
    (fun y hy => exists_intCast_coord_ofZLatticeBasis L b i0 ⟨p y, (hLmem _).2 (hpH y hy)⟩)
    ⟨_, h1⟩

end MMP.BCHM.AddSubgroup
