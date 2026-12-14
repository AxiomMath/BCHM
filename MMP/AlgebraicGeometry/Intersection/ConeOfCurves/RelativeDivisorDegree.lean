module

public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Basic
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity

/-!
# Degrees of Cartier divisors on relative curve classes

Let `f : Y ⟶ X` be a morphism of `k`-schemes. The classes `[C]` of the curves `C` contracted by
`f` span `N₁(Y/X)`, so a linear form on `N₁(Y/X)` is determined by its values on them. When `Y` is
normal, locally noetherian and quasi-compact, a Cartier divisor `M` on `Y` defines the linear form
`z ↦ (z · 𝒪_Y(M))` on `N₁(Y/X)`, whose value on `[C]` is the degree `deg_C 𝒪_Y(M)`, and a
presentation `∑ⱼ rⱼ Lⱼ` of an `ℝ`-Cartier divisor by Cartier divisors `Lⱼ` defines the form
`z ↦ ∑ⱼ rⱼ (z · 𝒪_Y(Lⱼ))`.

If `f` is a projective morphism of varieties over an algebraically closed field of characteristic
zero, the relative Kleiman criterion shows that the form of an `f`-ample Cartier divisor is
positive on `NE̅(Y/X) ∖ 0`. Finally, the pull-back of an ample Cartier divisor along a morphism
`f : Y ⟶ Z` to a projective variety has nonnegative degree on every proper curve of `Y`, and degree
at least one on every proper curve that `f` does not contract.

## Main definitions

* `MMP.Mori.RelativeNumericalCurveClasses.divisorDegree`: the form `z ↦ (z · 𝒪_Y(M))`.
* `MMP.Mori.RelativeNumericalCurveClasses.presentationDegree`: the form
  `z ↦ ∑ⱼ rⱼ (z · 𝒪_Y(Lⱼ))`.

## Main results

* `MMP.Mori.RelativeNumericalCurveClasses.linearMap_ext`: linear maps on `N₁(Y/X)` agreeing on
  the classes of the contracted curves are equal.
* `MMP.Mori.RelativeNumericalCurveClasses.divisorDegree_relativeClass`,
  `MMP.Mori.RelativeNumericalCurveClasses.presentationDegree_relativeClass`: the values on `[C]`.
* On an integral `Y`, the form of `M` is the pairing with a Cartier divisor `E` with
  `𝒪_Y(E) ≅ 𝒪_Y(M)`:
  `MMP.Mori.RelativeNumericalCurveClasses.exists_cartierDivisor_intersectionNumber_eq_divisorDegree`
* `MMP.Mori.RelativeNumericalCurveClasses.divisorDegree_pos_of_isRelativelyAmpleCartier`: the form
  of an `f`-ample Cartier divisor is positive on `NE̅(Y/X) ∖ 0`.
* `MMP.Mori.ProperCurve.degree_pullback_nonneg`,
  `MMP.Mori.ProperCurve.one_le_degree_pullback_of_not_isContractedBy`: degrees of the pull-back
  of an ample Cartier divisor.

## Implementation notes

The form of a Cartier divisor `M` is `MMP.Mori.RelativeNumericalCurveClasses.degree` of its
divisorial sheaf `𝒪_Y(M)`, which is invertible since `Y` is normal, locally noetherian and
quasi-compact. The positivity statement is made for `k : Type` and `Scheme.{0}`, the setting of the
relative Kleiman criterion
`MMP.Mori.isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

open MMP.Flips

section Forms

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- Linear maps on `N₁(Y/X)` which agree on the classes of the curves contracted by `f` are
equal. -/
theorem RelativeNumericalCurveClasses.linearMap_ext {sY : Y ⟶ Spec (.of k)} {f : Y ⟶ X}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {φ ψ : RelativeNumericalCurveClasses sY f →ₗ[ℝ] V}
    (h : ∀ (C : ProperCurve sY) (hC : C.IsContractedBy f),
      φ (C.relativeClass f hC) = ψ (C.relativeClass f hC)) : φ = ψ := by
  have hsp : relativeOneCycles sY f = Submodule.span ℝ
      ((fun C => Finsupp.single C (1 : ℝ)) '' {C : ProperCurve sY | C.IsContractedBy f}) := by
    rw [relativeOneCycles, Finsupp.supported_eq_span_single]
  have key : ∀ (x : OneCycle ℝ sY) (hx : x ∈ Submodule.span ℝ
      ((fun C => Finsupp.single C (1 : ℝ)) '' {C : ProperCurve sY | C.IsContractedBy f})),
      φ (relativeNumericalClass sY f ⟨x, hsp ▸ hx⟩) =
        ψ (relativeNumericalClass sY f ⟨x, hsp ▸ hx⟩) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C, hC, rfl⟩ := hx
      exact h C hC
    | zero =>
      have : (⟨0, hsp ▸ Submodule.zero_mem _⟩ : relativeOneCycles sY f) = 0 := rfl
      rw [this, map_zero, map_zero, map_zero]
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hsp ▸ Submodule.add_mem _ hx hy⟩ : relativeOneCycles sY f) =
          ⟨x, hsp ▸ hx⟩ + ⟨y, hsp ▸ hy⟩ := rfl
      rw [this, map_add, map_add, map_add, ihx, ihy]
    | smul c x hx ih =>
      have : (⟨c • x, hsp ▸ Submodule.smul_mem _ c hx⟩ : relativeOneCycles sY f) =
          c • ⟨x, hsp ▸ hx⟩ := rfl
      rw [this, map_smul, map_smul, map_smul, ih]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun Z => ?_)
  obtain ⟨Z, hZ⟩ := Z
  exact key Z (hsp ▸ hZ)

/-- The degree of an invertible sheaf `L` on the class `[C] ∈ N₁(Y/X)` of a contracted curve is
`deg_C L`. -/
theorem RelativeNumericalCurveClasses.degree_relativeClass {sY : Y ⟶ Spec (.of k)} {f : Y ⟶ X}
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (C : ProperCurve sY) (hC : C.IsContractedBy f) :
    degree sY f L (C.relativeClass f hC) = C.degree k L :=
  OneCycle.degree_cycle ℝ L C

variable (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X) [QuasiCompact sY] [IsLocallyNoetherian Y]
  [IsNormal Y]

/-- The linear form `z ↦ (z · 𝒪_Y(M))` on `N₁(Y/X)` of a Cartier divisor `M`. -/
noncomputable def RelativeNumericalCurveClasses.divisorDegree (M : Divisor Y) (hM : M.IsCartier) :
    RelativeNumericalCurveClasses sY f →ₗ[ℝ] ℝ :=
  haveI := QuasiCompact.compactSpace_of_compactSpace sY
  haveI := hM.isInvertibleModule_divisorialSheaf
  degree sY f M.divisorialSheaf

/-- On the class of a contracted curve `C`, the form of a Cartier divisor `M` is
`deg_C 𝒪_Y(M)`. -/
theorem RelativeNumericalCurveClasses.divisorDegree_relativeClass (M : Divisor Y)
    (hM : M.IsCartier) (C : ProperCurve sY) (hC : C.IsContractedBy f) :
    divisorDegree sY f M hM (C.relativeClass f hC) = (M.degreeOn k sY C.ι C.dim_le hM : ℝ) := by
  have := QuasiCompact.compactSpace_of_compactSpace sY
  have := hM.isInvertibleModule_divisorialSheaf
  exact OneCycle.degree_cycle ℝ _ C

/-- The form of a Cartier divisor is continuous on `N₁(Y/X)`. -/
theorem RelativeNumericalCurveClasses.continuous_divisorDegree (M : Divisor Y)
    (hM : M.IsCartier) : Continuous (divisorDegree sY f M hM) :=
  haveI := QuasiCompact.compactSpace_of_compactSpace sY
  haveI := hM.isInvertibleModule_divisorialSheaf
  continuous_degree sY f _

/-- The linear form `z ↦ ∑ⱼ rⱼ (z · 𝒪_Y(Lⱼ))` on `N₁(Y/X)` of a presentation `∑ⱼ rⱼ Lⱼ` of an
`ℝ`-Cartier divisor by Cartier divisors `Lⱼ`. -/
noncomputable def RelativeNumericalCurveClasses.presentationDegree {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier) :
    RelativeNumericalCurveClasses sY f →ₗ[ℝ] ℝ :=
  ∑ j, r j • divisorDegree sY f (L j) (hL j)

/-- The form of a presentation `∑ⱼ rⱼ Lⱼ` is `∑ⱼ rⱼ` times the forms of the `Lⱼ`. -/
theorem RelativeNumericalCurveClasses.presentationDegree_apply {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier) (z : RelativeNumericalCurveClasses sY f) :
    presentationDegree sY f r L hL z = ∑ j, r j * divisorDegree sY f (L j) (hL j) z := by
  simp [presentationDegree]

/-- On the class of a contracted curve `C`, the form of a presentation `∑ⱼ rⱼ Lⱼ` is
`∑ⱼ rⱼ deg_C 𝒪_Y(Lⱼ)`. -/
theorem RelativeNumericalCurveClasses.presentationDegree_relativeClass {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier) (C : ProperCurve sY)
    (hC : C.IsContractedBy f) :
    presentationDegree sY f r L hL (C.relativeClass f hC) =
      ∑ j, r j * ((L j).degreeOn k sY C.ι C.dim_le (hL j) : ℝ) := by
  simp [presentationDegree_apply, divisorDegree_relativeClass]

/-- The form of a presentation is continuous on `N₁(Y/X)`. -/
theorem RelativeNumericalCurveClasses.continuous_presentationDegree {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier) :
    Continuous (presentationDegree sY f r L hL) := by
  have : ⇑(presentationDegree sY f r L hL) =
      fun z => ∑ j, r j * divisorDegree sY f (L j) (hL j) z :=
    funext (presentationDegree_apply sY f r L hL)
  rw [this]
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_divisorDegree ..)

/-- On an integral `Y`, a Cartier divisor `W` has `𝒪_Y(W) ≅ 𝒪_Y(E)` for a Cartier divisor `E`
whose pairing with `N₁(Y/X)` is the form of `W`. -/
theorem RelativeNumericalCurveClasses.exists_cartierDivisor_intersectionNumber_eq_divisorDegree
    [IsIntegral Y] (W : Divisor Y) (hW : W.IsCartier) :
    ∃ E : Y.CartierDivisor,
      Nonempty (W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) ∧
      intersectionNumber (KCartierDivisor.ofCartier ℝ E) = divisorDegree sY f W hW := by
  have := QuasiCompact.compactSpace_of_compactSpace sY
  have := hW.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf W.divisorialSheaf
  refine ⟨E, ⟨e⟩, linearMap_ext fun C hC => ?_⟩
  rw [divisorDegree_relativeClass]
  change (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ E) = _
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast (degreeOn_eq_of_iso k sY C.ι C.dim_le e).symm

end Forms

section Positivity

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
  (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X) [QuasiCompact sY]

/-- If `𝒪_Y(W) ≅ 𝒪_Y(E)` and `W` is `f`-ample, then `𝒪_Y(E)` is `f`-ample. -/
private theorem isRelativelyAmple_sheaf_of_iso [CompactSpace Y] {f : Y ⟶ X} {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier f W)
    {E : Y.CartierDivisor} (e : W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) :
    MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E) := by
  have := hW.1.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, hamp⟩ := hW.isRelativelyAmple y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso e)).mp
      hamp⟩

variable [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX]
  [AlgebraicGeometry.IsVariety k sY] (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- For a projective morphism `f` of varieties, the form of an `f`-ample Cartier divisor is
positive on `NE̅(Y/X) ∖ 0`. -/
theorem RelativeNumericalCurveClasses.divisorDegree_pos_of_isRelativelyAmpleCartier
    [CompactSpace Y] {W : Divisor Y} (hW : IsRelativelyAmpleCartier f W) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < divisorDegree sY f W hW.1 z := by
  have : IsIntegral Y := (inferInstance : AlgebraicGeometry.IsVariety k sY).toIsIntegral
  obtain ⟨E, ⟨e⟩, hE⟩ := exists_cartierDivisor_intersectionNumber_eq_divisorDegree sY f W hW.1
  intro z hz hz0
  rw [← hE]
  exact (isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos sX sY f
    hfp hfs E).mp (isRelativelyAmple_sheaf_of_iso hW e) z hz hz0

end Positivity

section Pullback

variable {k : Type u} [Field k] {Y Z : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
  {sZ : Z ⟶ Spec (.of k)} [AlgebraicGeometry.IsProjectiveVariety k sZ] {f : Y ⟶ Z}

/-- The pull-back of an ample Cartier divisor `A` on a projective variety `Z` along a morphism
`f : Y ⟶ Z` over `k` has nonnegative degree on every proper curve of `Y`. -/
theorem ProperCurve.degree_pullback_nonneg (hf : f ≫ sZ = sY) (A : Z.CartierDivisor)
    (hA : Stacks.Ample.IsAmple Z (MMP.CartierDivisor.sheaf A)) (T : ProperCurve sY) :
    0 ≤ T.degree k ((Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A)) := by
  rw [ProperCurve.degree_pullback f hf T]
  split_ifs with h
  · exact mul_nonneg (Nat.cast_nonneg _)
      (MMP.Threefold.Mori.degreeOn_cartierSheaf_pos_of_isAmple inferInstance A hA _).le
  · exact le_rfl

/-- The pull-back of an ample Cartier divisor `A` on a projective variety `Z` along a morphism
`f : Y ⟶ Z` over `k` has degree at least one on every proper curve of `Y` not contracted by
`f`. -/
theorem ProperCurve.one_le_degree_pullback_of_not_isContractedBy (hf : f ≫ sZ = sY)
    (A : Z.CartierDivisor) (hA : Stacks.Ample.IsAmple Z (MMP.CartierDivisor.sheaf A))
    {T : ProperCurve sY} (hT : ¬ T.IsContractedBy f) :
    1 ≤ T.degree k ((Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A)) := by
  have hne : T.degree k ((Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A)) ≠ 0 :=
    fun h0 => hT (MMP.ProgramBaseChange.isContractedBy_of_degree_pullback_eq_zero f hf _
      ((Stacks.AmpleBridge.isAmple_iff_isAmple Z _).mp hA) T h0)
  have := T.degree_pullback_nonneg hf A hA
  omega

end Pullback

end MMP.Mori
