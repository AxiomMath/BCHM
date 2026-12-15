module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.BaseChangeSelfOverlap
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.Centre
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.FaithfullyFlatDescent
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# Descent of a stable centre along an étale base change

Let `p : W̃ ⟶ W` be a surjective étale morphism, `q₁, q₂ : Y ⟶ W̃` the projections of
`Y = W̃ ×_W W̃`, and let `c : X̃ ⟶ V`, `π̃ : X̃ ⟶ W̃`, `π_V : V ⟶ W` form a fibre square, so that
`X̃ = V ×_W W̃` and `c` is the base change of `p`. Let a monoid `k`-scheme `T` act on `X̃` and on
the log smooth `B`-scheme `(V, D_V, f_V)`, with `c` equivariant, and give `X̃` the boundary
`c⁻¹(D_V)_red` and the structure morphism `f_V ∘ c`. Let `(K̃, d)` be a centre on `X̃`
(`IsToroidalCentre`) with `K̃ ≠ 𝒪_{X̃}` and all ideals of sections `J_e(K̃, d)`
(`weightedSectionIdeal`) `T`-stable. Suppose that the two pullbacks of `K̃` to `X̃ ×_{W̃} Y` along
`q₁` and `q₂` are identified: for `k = 1, 2` let `Z_k` be a fibre product of `π̃` and `q_k` with
projections `h_k : Z_k ⟶ X̃`, `π_k : Z_k ⟶ Y`, and let `φ : Z₂ ⟶ Z₁` satisfy `π₁ ∘ φ = π₂`,
`c ∘ h₁ ∘ φ = c ∘ h₂` and `φ^* J_e(K̃ 𝒪_{Z₁}, d) = J_e(K̃ 𝒪_{Z₂}, d)` for all `e`.

Then `J_d(K̃, d)` descends to an ideal `K ⊆ 𝒪_V`, `K 𝒪_{X̃} = J_d(K̃, d) ≠ 𝒪_{X̃}`, with the same
ideals of sections as `K̃` after pullback, and `(K, d)` is a centre on `V` with `K ≠ 𝒪_V` and
`K` and all `J_e(K, d)` `T`-stable.

## Main results

* `IsToroidalCentre.exists_comap_eq_weightedSectionIdeal_of_etale`: descent of a stable
  centre along the base change `c` of a surjective étale morphism.

## Implementation notes

* `K 𝒪_{X̃}` is the scheme-theoretic preimage `K.comap c`, and `c⁻¹(D_V)_red` is
  `(D_V.comap c).radical`. The structure data `f_{X̃}`, `D_{X̃}` of `X̃` are variables with the
  equations `c ≫ f_V = f_{X̃}` and `(D_V.comap c).radical = D_{X̃}`.
* The acting torus is an arbitrary monoid object `T` of `k`-schemes acting through
  `CategoryTheory.ModObj` on `X̃` and `V` (viewed over `Spec k` through their structure morphisms),
  and `c` is a morphism over `Spec k`; `T`-equivariance of `c` is `CategoryTheory.IsModHom`.
  `T`-stability of an ideal sheaf `𝒥` is `act⁻¹ 𝒥 = pr⁻¹ 𝒥`, as in `IsLogAction`.
* The fibre products `V ×_W W̃`, `W̃ ×_W W̃` and `X̃ ×_{W̃} Y` are given as pullback squares
  (`CategoryTheory.IsPullback`), which record both the commutativity and the universal property
  of each fibre product.
* Hypotheses in Włodarczyk's statement that the conclusion does not depend on are omitted: the
  log smooth structures of `W` and `W̃`, the compatibility of the torus actions with the
  boundaries and the structure morphisms to `B`, and the `T`-stability of `K̃` itself (only that
  of the `J_e(K̃, d)` enters, since `K 𝒪_{X̃} = J_d(K̃, d)`). Coherence is automatic for ideal
  sheaves on locally noetherian schemes and is not assumed.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits (pullback)

universe u

namespace MMP

/-- **Descent of a stable centre.** Let `p : W̃ ⟶ W` be surjective étale, `q₁, q₂ : Y ⟶ W̃` the
projections of `W̃ ×_W W̃`, and `X̃ = V ×_W W̃` with projections `c : X̃ ⟶ V` (a `T`-equivariant
morphism over `Spec k`) and `π̃ : X̃ ⟶ W̃`, where `(V, D_V, f_V)` is log smooth and `X̃` has the
structure `(c⁻¹(D_V)_red, f_V ∘ c)`. Let `(K̃, d)` be a centre on `X̃` with `K̃ ≠ 𝒪` and all
`J_e(K̃, d)` `T`-stable. For `k = 1, 2` let `Z_k = X̃ ×_{W̃} Y` along `π̃`, `q_k`, with projections
`h_k`, `π_k`, and let `φ : Z₂ ⟶ Z₁` satisfy `π₁ ∘ φ = π₂`, `c ∘ h₁ ∘ φ = c ∘ h₂` and
`φ^* J_e(K̃ 𝒪_{Z₁}, d) = J_e(K̃ 𝒪_{Z₂}, d)` for all `e`. Then there is `K ⊆ 𝒪_V` with
`K 𝒪_{X̃} = J_d(K̃, d) ≠ 𝒪_{X̃}` and `J_e(K 𝒪_{X̃}, d) = J_e(K̃, d)` for all `e`, such that
`(K, d)` is a centre on `V`, `K ≠ 𝒪_V`, and `K` and all `J_e(K, d)` are `T`-stable. -/
@[mmp "lem_tzn1_al_descent_centre"]
public theorem IsToroidalCentre.exists_comap_eq_weightedSectionIdeal_of_etale {k : Type u}
    [Field k] {B W W' Y V X Z₁ Z₂ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    (p : W' ⟶ W) [Etale p] [Surjective p] {q₁ q₂ : Y ⟶ W'} (hq : IsPullback q₁ q₂ p p)
    {fV : V ⟶ B} {DV : V.IdealSheafData} (hV : IsLogSmoothOver sB DB fV DV)
    {fX : X ⟶ B} {DX : X.IdealSheafData} (G : Over (Spec (.of k))) [MonObj G]
    [ModObj G (Over.mk (fX ≫ sB))] [ModObj G (Over.mk (fV ≫ sB))]
    (c : Over.mk (fX ≫ sB) ⟶ Over.mk (fV ≫ sB)) [IsModHom G c]
    (hfX : c.left ≫ fV = fX) (hDX : (DV.comap c.left).radical = DX)
    {π' : X ⟶ W'} {πV : V ⟶ W} (hX : IsPullback c.left π' πV p)
    {K' : X.IdealSheafData} {d : ℕ} (hK' : IsToroidalCentre sB DB fX DX K' d) (hK'top : K' ≠ ⊤)
    (hJ : ∀ e : ℤ,
      (weightedSectionIdeal K' d e).comap (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left =
        (weightedSectionIdeal K' d e).comap (snd G (Over.mk (fX ≫ sB))).left)
    {h₁ : Z₁ ⟶ X} {π₁ : Z₁ ⟶ Y} (hZ₁ : IsPullback h₁ π₁ π' q₁)
    {h₂ : Z₂ ⟶ X} {π₂ : Z₂ ⟶ Y} (hZ₂ : IsPullback h₂ π₂ π' q₂)
    (φ : Z₂ ⟶ Z₁) (hφπ : φ ≫ π₁ = π₂) (hφc : φ ≫ h₁ ≫ c.left = h₂ ≫ c.left)
    (hφ : ∀ e : ℤ, (weightedSectionIdeal (K'.comap h₁) d e).comap φ =
      weightedSectionIdeal (K'.comap h₂) d e) :
    ∃ K : V.IdealSheafData, K.comap c.left = weightedSectionIdeal K' d d ∧
      K.comap c.left ≠ ⊤ ∧
      (∀ e : ℤ, weightedSectionIdeal (K.comap c.left) d e = weightedSectionIdeal K' d e) ∧
      IsToroidalCentre sB DB fV DV K d ∧ K ≠ ⊤ ∧
      K.comap (ModObj.smul (M := G) (X := Over.mk (fV ≫ sB))).left =
        K.comap (snd G (Over.mk (fV ≫ sB))).left ∧
      ∀ e : ℤ,
        (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := Over.mk (fV ≫ sB))).left =
          (weightedSectionIdeal K d e).comap (snd G (Over.mk (fV ≫ sB))).left := by
  have hd : 0 < d := hK'.pos
  haveI hetc : Etale c.left := MorphismProperty.of_isPullback (P := @Etale) hX.flip inferInstance
  haveI hsurc : Surjective c.left :=
    MorphismProperty.of_isPullback (P := @Surjective) hX.flip inferInstance
  haveI hetq₁ : Etale q₁ := MorphismProperty.of_isPullback (P := @Etale) hq.flip inferInstance
  haveI hetq₂ : Etale q₂ := MorphismProperty.of_isPullback (P := @Etale) hq inferInstance
  haveI hset₁ : Etale h₁ := MorphismProperty.of_isPullback (P := @Etale) hZ₁.flip hetq₁
  haveI hset₂ : Etale h₂ := MorphismProperty.of_isPullback (P := @Etale) hZ₂.flip hetq₂
  have hcπ : c.left ≫ πV = π' ≫ p := hX.w
  haveI hiso1 : IsIso (pullback.lift c.left π' hcπ : X ⟶ pullback πV p) :=
    inferInstanceAs (IsIso hX.isoPullback.hom)
  have hh : h₂ ≫ π' = (π₂ ≫ hq.isoPullback.hom) ≫ pullback.snd p p := by
    simp [hZ₂.w]
  have hb : IsPullback h₂ (π₂ ≫ hq.isoPullback.hom) π' (pullback.snd p p) :=
    hZ₂.of_iso (Iso.refl _) (Iso.refl _) hq.isoPullback (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  haveI hiso2 : IsIso (pullback.lift h₂ (π₂ ≫ hq.isoPullback.hom) hh :
      Z₂ ⟶ pullback π' (pullback.snd p p)) :=
    inferInstanceAs (IsIso hb.isoPullback.hom)
  have hu₁ : (φ ≫ h₁) ≫ π' = (π₂ ≫ hq.isoPullback.hom) ≫ pullback.fst p p := by
    rw [Category.assoc, hZ₁.w, ← Category.assoc, hφπ]; simp
  have hu₂ : (φ ≫ h₁) ≫ c.left = h₂ ≫ c.left := by rw [Category.assoc]; exact hφc
  have hL : (weightedSectionIdeal K' d d).comap (φ ≫ h₁) =
      (weightedSectionIdeal K' d d).comap h₂ := by
    rw [Scheme.IdealSheafData.comap_comp, ← weightedSectionIdeal_comap_of_smooth h₁ K' hd,
      ← weightedSectionIdeal_comap_of_smooth h₂ K' hd, hφ]
  have hov := (isIso_pullback_lift_and_comap_fst_eq_comap_snd p c.left π' πV hcπ h₂
    (π₂ ≫ hq.isoPullback.hom) hh (φ ≫ h₁) hu₁ hu₂).2 _ hL
  obtain ⟨K, hK, hKe, hKtop, hKtop'⟩ :=
    MMP.exists_comap_eq_weightedSectionIdeal_of_etale c.left (IsPullback.of_hasPullback c.left c.left)
      K' hd (by simpa using hov)
  have hKc : K.comap c.left ≠ ⊤ := fun h => hK'top (hKtop.2 h)
  have hKt : K ≠ ⊤ := fun h => hKc (hKtop'.2 h)
  have hKw : ∀ e : ℤ, weightedSectionIdeal (K.comap c.left) d e = weightedSectionIdeal K' d e :=
    fun e => (hKe e).1.trans (hKe e).2
  have hcm : ModObj.smul (M := G) (X := Over.mk (fX ≫ sB)) ≫ c =
      (G ◁ c) ≫ ModObj.smul (M := G) (X := Over.mk (fV ≫ sB)) := IsModHom.smul_hom (f := c)
  have hstab : K.comap (ModObj.smul (M := G) (X := Over.mk (fV ≫ sB))).left =
      K.comap (snd G (Over.mk (fV ≫ sB))).left :=
    comap_smul_eq_comap_snd_of_comap_flat_surjective G c hcm K (by rw [hK]; exact hJ d)
  refine ⟨K, hK, hKc, hKw, ?_, hKt, hstab, fun e =>
    comap_smul_eq_comap_snd_of_comap_flat_surjective G c hcm _ (by rw [(hKe e).2]; exact hJ e)⟩
  have hK'' : IsToroidalCentre sB DB (c.left ≫ fV) (DV.comap c.left).radical K' d := by
    rw [hfX, hDX]; exact hK'
  exact IsToroidalCentre.of_etale_of_weightedSectionIdeal_comap_eq hV c.left hK'' hKw

end MMP

end
