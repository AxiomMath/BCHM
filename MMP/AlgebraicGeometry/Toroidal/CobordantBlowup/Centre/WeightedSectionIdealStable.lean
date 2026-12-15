module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Ideals of sections of a stable ideal sheaf are stable

Let a group scheme `G` over a scheme `S` act on an `S`-scheme `X`, write `act, pr : G × X ⟶ X` for
the action and the projection, and call an ideal sheaf `𝒥 ⊆ 𝒪_X` `G`-stable if
`act* 𝒥 · 𝒪_{G × X} = pr* 𝒥 · 𝒪_{G × X}`. If `G` is smooth over `S`, `K` is a `G`-stable ideal
sheaf and `d ≥ 1`, then for every `e ∈ ℤ` the ideal of sections `J_e(K, d)` of weight `e` of
`K^{1/d}` (`weightedSectionIdeal`) is `G`-stable.

Both `pr` (a base change of `G ⟶ S`) and `act` (the composite of `pr` with the shearing
automorphism `(g, x) ↦ (g, g x)` of `G × X`) are smooth, and the ideals `J_e` commute with smooth
pullback (`weightedSectionIdeal_comap_of_smooth`); hence
`act* J_e(K, d) = J_e(act* K, d) = J_e(pr* K, d) = pr* J_e(K, d)`.

## Main results

* `comap_smul_weightedSectionIdeal_eq_comap_snd`: for a smooth group scheme `G` over `S` acting on
  `X` over `S`, a `G`-stable ideal sheaf `K` on `X` and `d ≥ 1`, every `J_e(K, d)` is `G`-stable.

## Implementation notes

* As in `IsLogAction`, the action is a `CategoryTheory.ModObj G X` structure in `Over S`, the
  product `G × X` is the tensor product `G ⊗ X` (the fibre product over `S`), `act` is
  `ModObj.smul` and `pr` is `CartesianMonoidalCategory.snd`; `G`-stability of `𝒥` is
  `𝒥.comap act = 𝒥.comap pr`.
* The statement is for an arbitrary smooth group scheme `G` over an arbitrary base scheme `S`, an
  arbitrary `G`-stable ideal sheaf `K` and `0 < d`, rather than for a torus and a centre `(K, d)`
  in the sense of `IsToroidalCentre`.

## References

* J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section Shear

attribute [local instance] Hom.group

/-- The shearing morphism `(g, x) ↦ (g, g • x)` of `G ⊗ X` is an isomorphism for a group object
`G` acting on `X`, with inverse `(g, x) ↦ (g, g⁻¹ • x)`. -/
private theorem isIso_lift_fst_smul {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G X : C) [GrpObj G] [ModObj G X] :
    IsIso (lift (fst G X) (ModObj.smul (M := G) (X := X))) := by
  have key3 : ∀ {Y Z : C} (f : Z ⟶ Y) (g : Y ⟶ G) (y : Y ⟶ X),
      f ≫ (g • y) = (f ≫ g) • (f ≫ y) := by
    intro Y Z f g y
    rw [Hom.smul_def, Hom.smul_def, ← Category.assoc, comp_lift]
  have hs : ModObj.smul (M := G) (X := X) = fst G X • snd G X := by
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  refine ⟨lift (fst G X) ((fst G X)⁻¹ • snd G X), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, key3, Category.id_comp, GrpObj.comp_inv, lift_fst, lift_snd,
        hs]
      exact inv_smul_smul _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.id_comp, ← Hom.smul_def]
      exact smul_inv_smul _ _

end Shear

/-- **Ideals of sections of a stable ideal are stable.** Let a smooth group scheme `G` over `S` act
on the `S`-scheme `X`, with action `act` and projection `pr : G × X ⟶ X`. If the ideal sheaf `K` on
`X` is `G`-stable, `act* K = pr* K`, and `d ≥ 1`, then each ideal of sections `J_e(K, d)` is
`G`-stable: `act* J_e(K, d) = pr* J_e(K, d)` for all `e ∈ ℤ`. -/
@[mmp "lem_tzn1_cb_sections_stable"]
public theorem comap_smul_weightedSectionIdeal_eq_comap_snd {S : Scheme.{u}} (G : Over S)
    [GrpObj G] [Smooth G.hom] (X : Over S) [ModObj G X] {K : X.left.IdealSheafData}
    (hK : K.comap (ModObj.smul (M := G) (X := X)).left = K.comap (snd G X).left)
    {d : ℕ} (hd : 0 < d) (e : ℤ) :
    (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := X)).left =
      (weightedSectionIdeal K d e).comap (snd G X).left := by
  have hsnd : Smooth (snd G X).left := by
    change Smooth (Limits.pullback.snd G.hom X.hom)
    infer_instance
  have hsmul : Smooth (ModObj.smul (M := G) (X := X)).left := by
    haveI := isIso_lift_fst_smul G X
    have h : (ModObj.smul (M := G) (X := X)) =
        lift (fst G X) (ModObj.smul (M := G) (X := X)) ≫ snd G X := by simp
    rw [h, Over.comp_left]
    haveI : IsIso (lift (fst G X) (ModObj.smul (M := G) (X := X))).left :=
      inferInstance
    infer_instance
  rw [← weightedSectionIdeal_comap_of_smooth _ K hd e,
    ← weightedSectionIdeal_comap_of_smooth _ K hd e, hK]

end MMP

end
