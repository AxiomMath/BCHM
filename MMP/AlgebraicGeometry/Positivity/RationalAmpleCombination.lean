module

public import Mathlib
public import MMP.AlgebraicGeometry.Divisor.LinearSystem

/-!
# Positive rational solutions and tensor products of ample sheaves

Two facts used to show that a positive real combination of ample Cartier divisors whose sum has
rational coefficients is, up to a positive multiple, a positive integral combination of them, and
hence ample.

The first is linear algebra over `ℚ ⊆ ℝ`. A system of linear equations `∑ⱼ rⱼ aₚⱼ = dₚ` with
rational coefficients `aₚⱼ` and right hand sides `dₚ` which has a solution `r` in positive reals
has a solution in positive rationals. Indeed, the `rⱼ` and `1` span a finite-dimensional
`ℚ`-subspace `W` of `ℝ`, and the `ℚ`-linear forms `ψ : W → ℚ` with `ψ(1) > 0` and every
`ψ(rⱼ) > 0` form a nonempty set: the coordinates of `ψ` in a basis may be chosen rational and
arbitrarily close to the real coordinates of the inclusion `W ⊆ ℝ`. Then `ψ(rⱼ) / ψ(1)` is a
positive rational solution.

The second is that the tensor product of two ample invertible sheaves is ample: at a point `x`,
a section of `L^{⊗ n}` and a section of `M^{⊗ m}` which do not vanish at `x` raise to sections of
`L^{⊗ nm}` and `M^{⊗ nm}`, whose tensor product is a section of `(L ⊗ M)^{⊗ nm}` with
nonvanishing locus the intersection of the two loci, an affine open neighbourhood of `x`.

## Main results

* `MMP.exists_pos_rat_solution_of_pos_real_solution`: a rational linear system with a positive
  real solution has a positive rational solution.
* `Stacks.Ample.IsAmple.tensorModules`: the tensor product of two ample invertible sheaves is
  ample.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

section RationalApproximation

/-- Finitely many positive elements of a finite-dimensional `ℚ`-subspace `W ⊆ ℝ` are positive
under some `ℚ`-linear form `ψ : W → ℚ`. -/
private theorem exists_linearMap_pos {W : Submodule ℚ ℝ} [FiniteDimensional ℚ W] {ι : Type*}
    [Finite ι] (w : ι → W) (hw : ∀ j, 0 < (w j : ℝ)) : ∃ ψ : W →ₗ[ℚ] ℚ, ∀ j, 0 < ψ (w j) := by
  set b := Module.finBasis ℚ W
  set s := Module.finrank ℚ W
  let φ : (Fin s → ℝ) → W → ℝ := fun c x => ∑ i, (b.repr x i : ℝ) * c i
  have hφc : ∀ x, Continuous fun c => φ c x := fun x => by
    simp only [φ]; fun_prop
  set cstar : Fin s → ℝ := fun i => (b i : ℝ)
  have hstar : ∀ x, φ cstar x = x := by
    intro x
    conv_rhs => rw [← b.sum_repr x]
    simp only [φ, cstar, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]
  set U : Set (Fin s → ℝ) := ⋂ j, {c | 0 < φ c (w j)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hφc _)
  have hcU : cstar ∈ U := Set.mem_iInter.2 fun j => by simp [hstar, hw j]
  obtain ⟨c, hc⟩ :=
    (DenseRange.piMap (fun _ => Rat.denseRange_cast)).exists_mem_open hU ⟨cstar, hcU⟩
  refine ⟨∑ i, c i • b.coord i, fun j => ?_⟩
  have := Set.mem_iInter.1 hc j
  simp only [Set.mem_setOf_eq, φ, Pi.map_apply] at this
  have h2 : ((∑ i, c i • b.coord i) (w j) : ℝ) = ∑ i, (b.repr (w j) i : ℝ) * (c i : ℝ) := by
    simp [mul_comm]
  exact_mod_cast h2 ▸ this

/-- A system of linear equations `∑ⱼ rⱼ aₚⱼ = dₚ` with rational coefficients and right hand sides
which has a positive real solution `r` has a positive rational solution. -/
theorem MMP.exists_pos_rat_solution_of_pos_real_solution {ι κ : Type*} [Fintype ι]
    (a : κ → ι → ℚ) (d : κ → ℚ) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (h : ∀ P, (d P : ℝ) = ∑ j, r j * a P j) :
    ∃ q : ι → ℚ, (∀ j, 0 < q j) ∧ ∀ P, d P = ∑ j, q j * a P j := by
  set W := Submodule.span ℚ (insert (1 : ℝ) (Set.range r))
  have : FiniteDimensional ℚ W :=
    FiniteDimensional.span_of_finite ℚ ((Set.finite_range r).insert 1)
  let one : W := ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
  let rr : ι → W := fun j => ⟨r j, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)⟩
  obtain ⟨ψ, hψ⟩ := exists_linearMap_pos (W := W) (fun o : Option ι => o.elim one rr)
    (fun o => by cases o <;> simp [one, rr, hr])
  have h1 : 0 < ψ one := hψ none
  refine ⟨fun j => ψ (rr j) / ψ one, fun j => div_pos (hψ (some j)) h1, fun P => ?_⟩
  have hW : d P • one = ∑ j, a P j • rr j := by
    apply Subtype.ext
    simp only [one, rr, Submodule.coe_smul_of_tower, Submodule.coe_sum, Rat.smul_def]
    rw [mul_one, h P]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have := congrArg ψ hW
  simp only [map_smul, map_sum, smul_eq_mul] at this
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h1.ne', this]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end RationalApproximation

section AmpleTensor

universe u

open Stacks.Ample Stacks.RelativeVeryAmple

/-- The tensor product of two ample invertible sheaves is ample. -/
theorem Stacks.Ample.IsAmple.tensorModules {W : Scheme.{u}} {L M : W.Modules}
    [IsInvertibleModule W L] [IsInvertibleModule W M] (hL : IsAmple W L) (hM : IsAmple W M) :
    haveI := Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules W L M
    IsAmple W (Stacks.RelativeVeryAmple.tensorModules W L M) := by
  haveI := Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules W L M
  haveI : CompactSpace W := hL.1
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨n, hn, s, U, hU, hxU, hUaff⟩ := hL.2 x
  obtain ⟨m, hm, t, V, hV, hxV, -⟩ := hM.2 x
  obtain ⟨s', hs'⟩ :=
    Stacks.AmpleExternalTensor.exists_globalSection_tensorPowModule_mul W L n s m hm
  obtain ⟨t₀, ht₀⟩ :=
    Stacks.AmpleExternalTensor.exists_globalSection_tensorPowModule_mul W M m t n hn
  set t' := (tensorPowModuleCongr W M
    (show ((m * n : ℕ) : ℤ) = ((n * m : ℕ) : ℤ) by push_cast; ring)).hom.app ⊤ t₀ with ht'def
  have ht' : nonvanishingLocus (tensorPowModule W M ((n * m : ℕ) : ℤ)) t' =
      nonvanishingLocus (tensorPowModule W M (m : ℤ)) t := by
    rw [ht'def, nonvanishingLocus_congr, ht₀]
  obtain ⟨c, hc⟩ := Stacks.AmpleExternalTensor.exists_tensorGlobalSection W
    (tensorPowModule W L ((n * m : ℕ) : ℤ)) (tensorPowModule W M ((n * m : ℕ) : ℤ)) s' t'
  have hVo : V = Stacks.NonvanishingOpen.nonvanishingOpen W (tensorPowModule W M (m : ℤ)) t :=
    TopologicalSpace.Opens.ext hV
  refine ⟨n * m, by simpa using Nat.mul_le_mul hn hm,
    (Stacks.AmplePullbackPart1.tensorPowModuleTensorIso W L M (n * m)).symm.hom.app ⊤ c,
    U ⊓ V, ?_, ⟨hxU, hxV⟩, ?_⟩
  · rw [nonvanishingLocus_congr, hc, hs', ht', ← hU, ← hV]
    rfl
  · rw [hVo]
    exact Stacks.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen _ t hUaff

end AmpleTensor
