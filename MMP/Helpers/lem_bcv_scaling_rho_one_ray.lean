module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.Intersection.PairingSeparation
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive

/-!
Helpers of card `lem_bcv_scaling_rho_one_ray`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_rho_one_ray` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_rho_one_ray

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





section Helpers

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {f : X ⟶ Y}

/-- The degree of an invertible sheaf on a `1`-cycle only depends on its isomorphism class. -/
theorem oneCycle_degree_eq_of_iso {L L' : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L'] (e : L ≅ L') :
    OneCycle.degree ℝ sX L = OneCycle.degree ℝ sX L' := by
  refine LinearMap.ext fun Z => ?_
  rw [OneCycle.degree_apply, OneCycle.degree_apply]
  refine Finsupp.sum_congr fun C _ => ?_
  rw [show C.degree k L = C.degree k L' from degreeOn_eq_of_iso k sX C.ι C.dim_le e]

/-- On an integral scheme, the degree of an invertible sheaf on `1`-cycles is that of a Cartier
divisor. -/
theorem exists_cartierDegree_eq [IsIntegral X] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    ∃ E : X.CartierDivisor, OneCycle.degree ℝ sX L = OneCycle.cartierDegree (sX := sX) E := by
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf L
  exact ⟨E, oneCycle_degree_eq_of_iso e⟩





/-- If a continuous linear form `ψ` on `N₁(X/Y)` is positive on the classes of the contracted
curves and vanishes only at `0`, then `NE̅(X/Y)` is the ray spanned by the class of any contracted
curve. -/
theorem coe_relativeClosedConeOfCurves_eq_of_forall_pos
    (ψ : RelativeNumericalCurveClasses sX f →ₗ[ℝ] ℝ) (hψc : Continuous ψ)
    (hψpos : ∀ (C : ProperCurve sX) (hC : C.IsContractedBy f), 0 < ψ (C.relativeClass f hC))
    (hψinj : ∀ z, ψ z = 0 → z = 0) {C₀ : ProperCurve sX} (hC₀ : C₀.IsContractedBy f) :
    (relativeClosedConeOfCurves sX f : Set (RelativeNumericalCurveClasses sX f)) =
      {w | ∃ c : ℝ, 0 ≤ c ∧ c • C₀.relativeClass f hC₀ = w} := by
  set v := C₀.relativeClass f hC₀ with hv
  have hvpos : 0 < ψ v := hψpos C₀ hC₀
  have hspan : ∀ z, z = (ψ z / ψ v) • v := fun z => by
    have : ψ (z - (ψ z / ψ v) • v) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hvpos.ne', sub_self]
    exact sub_eq_zero.mp (hψinj _ this)
  have hR : ∀ w, (∃ c : ℝ, 0 ≤ c ∧ c • v = w) ↔ 0 ≤ ψ w := fun w => by
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg hc hvpos.le
    · intro hw
      exact ⟨ψ w / ψ v, div_nonneg hw hvpos.le, (hspan w).symm⟩
  have hNE : ∀ z ∈ relativeConeOfCurves sX f, 0 ≤ ψ z := by
    intro z hz
    unfold relativeConeOfCurves PointedCone.hull at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨C, hC⟩, rfl⟩ := hx
      exact (hψpos C hC).le
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
    | smul a x _ hx =>
      have : a • x = (a : ℝ) • x := rfl
      rw [this, map_smul, smul_eq_mul]
      exact mul_nonneg a.2 hx
  have hclosed : IsClosed {w : RelativeNumericalCurveClasses sX f | 0 ≤ ψ w} :=
    isClosed_le continuous_const hψc
  have hvmem : v ∈ relativeConeOfCurves sX f := relativeClass_mem_relativeConeOfCurves hC₀
  rw [coe_relativeClosedConeOfCurves]
  ext w
  rw [Set.mem_setOf_eq, hR]
  constructor
  · intro hw
    exact (closure_minimal (fun z hz => hNE z hz) hclosed) hw
  · intro hw
    obtain ⟨c, hc, rfl⟩ := (hR w).mpr hw
    exact subset_closure ((relativeConeOfCurves sX f).smul_mem hc hvmem)


end Helpers

end Helpers_lem_bcv_scaling_rho_one_ray
