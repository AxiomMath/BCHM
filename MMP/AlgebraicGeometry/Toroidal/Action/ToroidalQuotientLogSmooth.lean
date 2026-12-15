module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.GoodQuotient.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction
public import MMP.AlgebraicGeometry.DiagonalizableAction.PointStabilizer
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAction
public import MMP.AlgebraicGeometry.GoodQuotient.FiniteGroupFixedPoint
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.RelativeSpecInvariants
public import MMP.AlgebraicGeometry.DiagonalizableAction.FiniteGroupCharacterGrading
public import MMP.AlgebraicGeometry.Toroidal.Slice.GradedSliceInvariants
public import MMP.AlgebraicGeometry.DiagonalizableAction.ActionGrading
public import MMP.AlgebraicGeometry.Toric.FiniteKernelCharacters
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Branches
public import MMP.AlgebraicGeometry.GoodQuotient.Categorical
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphism
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalActionIffAutomorphisms
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphismEtaleLocal
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.RingTheory.Henselian.HenselizationQuotient
import all MMP.AlgebraicGeometry.Toroidal.Torification.SliceThroughClosedPoint
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.EtaleNeighbourhood
import all MMP.AlgebraicGeometry.GoodQuotient.FiniteGroupFixedPoint
import all MMP.AlgebraicGeometry.DiagonalizableAction.RestrictedGrading

/-!
# Good quotients of toroidal torus actions are log smooth

Let a split torus `T = Spec k[M]` over an algebraically closed field `k` of characteristic zero act
on a log smooth `B`-scheme `(W, D_W, f)` (`IsLogAction`), with `B` locally of finite type and `W`
of finite type over `k`, such that every closed point of `W` has finite stabilizer
(`pointStabilizer`) and the action is toroidal at every closed point (`IsToroidalActionAt`). Let
`π : W → Y` be a good quotient (`IsGoodQuotient`) and `f̄ : Y → B` a morphism with `f = f̄ ∘ π`.
Then `(Y, π(D_W)_red, f̄)` is a log smooth `B`-scheme (`IsLogSmoothOver`).

Near a closed point `y = π(w)` of `Y`, a slice `S` through `w` (`IsGoodQuotient.exists_slice`) is a
`B`-submanifold, stable under the finite stabilizer `H = T_w`, on which `H` acts toroidally at `w`,
and `π` restricts to the quotient map `S → S/H` over an affine neighbourhood of `y`; the toroidal
chart of `S/H` at `y` given by `IsGoodQuotient.nonempty_toroidalChartOverBase_map` is a chart of
`(Y, π(D_W)_red, f̄)`.

## Main results

* `IsLogSmoothOver.of_isGoodQuotient`: the good quotient of a log smooth `B`-scheme by a
  toroidal torus action with finite stabilizers is log smooth, with boundary `π(D_W)_red`.

## Implementation notes

* As in `IsGoodQuotient`, the torus is `Spec k[M]` viewed over `Spec k`, with `M` a free
  abelian group of finite rank (its character group), acting on `W` viewed over `Spec k` through
  `f ≫ sB` by a `CategoryTheory.ModObj` structure. That `T` acts on the log `B`-scheme
  `(W, D_W, f)` is `IsLogAction`: the action is over `B` and `D_W` is `T`-stable.
* Closed points are represented by `k`-points, as in `pointStabilizer`; over an algebraically
  closed field and for `W` locally of finite type these are the closed points. Finiteness of the
  stabilizers is finiteness of the subgroup `T_x ⊆ T(k)`, and toroidality of the action is
  `IsToroidalActionAt` at every `k`-point.
* The reduced image `π(D_W)_red` is the radical of the pushforward ideal sheaf
  `(D_W.map π).radical`; its support is the closure of `π(D_W)`, which equals `π(D_W)` since
  `D_W` is `T`-stable (`IsGoodQuotient.image_support_eq_support_map`).
* Abramovich and Temkin work over `ℂ`, with schemes of finite type over a smooth quasi-projective
  base `B` carrying a simple normal crossings divisor. Here `k` is any algebraically closed field
  of characteristic zero, `W` is of finite type over `k` (locally of finite type and
  quasi-compact), and the only assumption on `B` is that it is locally of finite type over `k`,
  which is the hypothesis of `IsGoodQuotient.exists_slice`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

section Reduction

open CategoryTheory.Limits

/-- A good quotient is surjective. -/
private theorem surjective_of_isGoodQuotient_tq {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π) : Function.Surjective π := by
  have h := IsGoodQuotient.image_support_eq_support_map hπ ⊥
    (by rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot])
  intro y
  have hy : y ∈ ((⊥ : X.left.IdealSheafData).map π).support := by
    haveI : IsAffineHom π := hπ.1
    have hb : (⊥ : X.left.IdealSheafData).map π = ⊥ := by
      apply Scheme.IdealSheafData.ext
      funext V
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      obtain ⟨hinj, -⟩ := hπ.2.2 V.1 V.2
      simp only [Scheme.IdealSheafData.ideal_bot]
      exact Ideal.comap_bot_of_injective _ hinj
    rw [hb, Scheme.IdealSheafData.support_bot]
    trivial
  have : y ∈ π '' ((⊥ : X.left.IdealSheafData).support : Set X.left) := by
    rw [h]; exact hy
  obtain ⟨x, -, hx⟩ := this
  exact ⟨x, hx⟩

/-- Every point of a scheme locally of finite type over an algebraically closed field `k`
specializes to the point of a `k`-point. -/
private theorem exists_kpoint_specializes {k : Type u} [Field k] [IsAlgClosed k] {W : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] (w : W) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p,
      w ⤳ z.left (IsLocalRing.closedPoint k) := by
  haveI : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨w', hw', hw'cl⟩ := nonempty_inter_closedPoints (X := W) (Z := closure {w})
    ⟨w, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  have hw'c : IsClosed ({w'} : Set W) := hw'cl
  refine ⟨Over.homMk (pointOfClosedPoint p w' hw'c) (by
    simpa using pointOfClosedPoint_comp p w' hw'c), ?_⟩
  have : (Over.homMk (pointOfClosedPoint p w' hw'c) (by
    simpa using pointOfClosedPoint_comp p w' hw'c) :
      𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p).left (IsLocalRing.closedPoint k) = w' :=
    pointOfClosedPoint_apply p w' hw'c _
  rw [this]
  exact specializes_iff_mem_closure.2 hw'

/-- A toroidal chart at a point of the image of its étale chart map is a toroidal chart at that
point. -/
private theorem nonempty_chart_of_mem_range {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (w₂ : W) (h : w₂ ∈ Set.range c.φ.base) :
    Nonempty (ToroidalChartOverBase sB DB f DW w₂) := by
  have hV : f.base w₂ ∈ c.V := by
    obtain ⟨x, rfl⟩ := h
    exact c.range_subset ⟨x, rfl⟩
  exact ⟨{ c with
    isBaseChart := ⟨hV, c.isBaseChart.smooth, c.isBaseChart.comap_monoidToricBoundary⟩
    mem_range := h }⟩

end Reduction

section Algebra

/-- The degree-zero part of a graded ring `Ā`, which is the image of a surjection of a ring `A`
graded by `M`, with `M → N` sending the degree `ψ` into the degree `r ψ`, is the image of the
sum of the pieces of degrees mapping to zero. -/
private theorem graded_image_zero {M N A Ā : Type*} [AddCommGroup M] [AddCommGroup N]
    [DecidableEq N] [CommRing A] [CommRing Ā] (r : M →+ N) (Λ : AddSubgroup M)
    (hr : ∀ ψ, r ψ = 0 ↔ ψ ∈ Λ) (𝒜 : M → AddSubgroup A) (htop : ⨆ ψ, 𝒜 ψ = ⊤)
    (𝒢 : N → AddSubgroup Ā) [GradedRing 𝒢] (φ : A →+* Ā) (hφ : Function.Surjective φ)
    (hmap : ∀ ψ, ∀ a ∈ 𝒜 ψ, φ a ∈ 𝒢 (r ψ)) :
    𝒢 0 = (⨆ ψ ∈ Λ, 𝒜 ψ).map φ.toAddMonoidHom := by
  classical
  have key : ∀ a ∈ ⨆ ψ, 𝒜 ψ,
      GradedRing.proj 𝒢 0 (φ a) ∈ (⨆ ψ ∈ Λ, 𝒜 ψ).map φ.toAddMonoidHom := by
    intro a ha
    induction ha using AddSubgroup.iSup_induction' 𝒜 with
    | hp ψ a ha =>
      by_cases h0 : r ψ = 0
      · have hψ : ψ ∈ Λ := (hr ψ).1 h0
        have h1 := hmap ψ a ha
        rw [h0] at h1
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒢 h1]
        exact ⟨a, AddSubgroup.mem_iSup_of_mem ψ (AddSubgroup.mem_iSup_of_mem hψ ha), rfl⟩
      · have h1 := hmap ψ a ha
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒢 h1 h0]
        exact zero_mem _
    | h1 => rw [map_zero, map_zero]; exact zero_mem _
    | hadd a b _ _ ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
  refine le_antisymm (fun b hb => ?_) ?_
  · obtain ⟨a, rfl⟩ := hφ b
    have hb' : GradedRing.proj 𝒢 0 (φ a) = φ a := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒢 hb]
    rw [← hb']
    exact key a (by rw [htop]; trivial)
  · rintro _ ⟨a, ha, rfl⟩
    induction ha using AddSubgroup.iSup_induction' (fun ψ => ⨆ (_ : ψ ∈ Λ), 𝒜 ψ) with
    | hp ψ a ha =>
      by_cases hψ : ψ ∈ Λ
      · have ha' : a ∈ 𝒜 ψ := by
          have : (⨆ (_ : ψ ∈ Λ), 𝒜 ψ) = 𝒜 ψ := by simp [hψ]
          rwa [this] at ha
        have := hmap ψ a ha'
        rwa [(hr ψ).2 hψ] at this
      · have : (⨆ (_ : ψ ∈ Λ), 𝒜 ψ) = ⊥ := by simp [hψ]
        rw [this] at ha
        rw [(AddSubgroup.mem_bot.1 ha)]
        simpa using zero_mem _
    | h1 => show φ 0 ∈ 𝒢 0; rw [map_zero]; exact zero_mem _
    | hadd a b _ _ ha hb =>
      show φ (a + b) ∈ 𝒢 0
      rw [map_add]
      exact add_mem ha hb

end Algebra

section Equivariance

open CategoryTheory.Limits

private theorem appLE_top_top_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤)
    (s : Γ(Y, ⊤)) : f.appLE ⊤ ⊤ h s = f.appTop s := by
  have : X.presheaf.map (homOfLE h).op = 𝟙 _ := X.presheaf.map_id (Opposite.op ⊤)
  show (f.app ⊤ ≫ X.presheaf.map (homOfLE h).op) s = f.app ⊤ s
  rw [this]
  rfl

private theorem appLE_homogeneous_aux3 {A₁ A₂ X₁ X₂ B B₁ : Scheme.{u}} (a₁ pr₁ : A₁ ⟶ X₁)
    (a₂ pr₂ : A₂ ⟶ X₂) (fs₁ : A₁ ⟶ B₁) (fs₂ : A₂ ⟶ B) (ρ : B₁ ⟶ B) (f : X₁ ⟶ X₂)
    (g : A₁ ⟶ A₂) (e1 : a₁ ≫ f = g ≫ a₂) (e2 : pr₁ ≫ f = g ≫ pr₂) (e3 : g ≫ fs₂ = fs₁ ≫ ρ)
    (c : Γ(B, ⊤)) (c₁ : Γ(B₁, ⊤)) (hc : ρ.appTop c = c₁)
    (V : X₂.Opens) (U : X₁.Opens) (h : U ≤ f ⁻¹ᵁ V) (s : Γ(X₂, V))
    (hs : a₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_left s =
      fs₂.appLE ⊤ (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) le_top c *
        pr₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_right s) :
    a₁.appLE U (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) inf_le_left (f.appLE V U h s) =
      fs₁.appLE ⊤ (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) le_top c₁ *
        pr₁.appLE U (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) inf_le_right (f.appLE V U h s) := by
  have key := appLE_homogeneous_aux'' a₁ pr₁ a₂ pr₂ (fs₁ ≫ ρ) fs₂ f g e1 e2 e3 c V U h s hs
  have hcomp := Scheme.Hom.comp_appLE fs₁ ρ ⊤ (a₁ ⁻¹ᵁ U ⊓ pr₁ ⁻¹ᵁ U) (le_top.trans (by simp))
  subst hc
  erw [hcomp] at key
  exact key

/-- Pulling back along a morphism equivariant along `ρ : H = Spec k[M ⧸ Λ] → T = Spec k[M]` maps
a section of degree `ψ` to a section of degree `ψ mod Λ`. -/
private theorem appTop_mem_homogeneousSections_slice {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] (Λ : AddSubgroup M)
    {X₁ X₂ : Over (Spec (.of k))} [ModObj (TorK k (M ⧸ Λ)) X₁] [ModObj (TorK k M) X₂]
    (ι : X₁ ⟶ X₂)
    (hι : ModObj.smul (M := TorK k (M ⧸ Λ)) (X := X₁) ≫ ι =
      (rhoBialg (k := k) Λ ⊗ₘ ι) ≫ ModObj.smul (M := TorK k M) (X := X₂))
    (ψ : M) (s : Γ(X₂.left, ⊤)) (hs : s ∈ homogeneousSections ψ X₂ ⊤) :
    ι.left.appTop s ∈ homogeneousSections (QuotientAddGroup.mk' Λ ψ) X₁ ⊤ := by
  set H := TorK k (M ⧸ Λ) with hH
  set T := TorK k M with hT
  set ρ := rhoBialg (k := k) Λ with hρ
  have e1 : (ModObj.smul (M := H) (X := X₁)).left ≫ ι.left =
      (ρ ⊗ₘ ι).left ≫ (ModObj.smul (M := T) (X := X₂)).left := by
    have := congrArg (·.left) hι
    simpa only [Over.comp_left] using this
  have e2 : (snd H X₁).left ≫ ι.left = (ρ ⊗ₘ ι).left ≫ (snd T X₂).left := by
    have := congrArg (·.left) (CartesianMonoidalCategory.tensorHom_snd ρ ι)
    simpa only [Over.comp_left] using this.symm
  have e3 : (ρ ⊗ₘ ι).left ≫ (fst T X₂).left = ((fst H X₁).left ≫ ρ.left) := by
    have := congrArg (·.left) (CartesianMonoidalCategory.tensorHom_fst ρ ι)
    simpa only [Over.comp_left] using this
  have hle : (⊤ : X₁.left.Opens) ≤ ι.left ⁻¹ᵁ ⊤ := by simp
  rw [← appLE_top_top_eq ι.left hle s]
  unfold homogeneousSections at hs ⊢
  change _ = _ at hs ⊢
  exact appLE_homogeneous_aux3 (ModObj.smul (M := H) (X := X₁)).left (snd H X₁).left
    (ModObj.smul (M := T) (X := X₂)).left (snd T X₂).left (fst H X₁).left (fst T X₂).left
    ρ.left ι.left (ρ ⊗ₘ ι).left e1 e2 e3 (chrFn k ψ) _ (rho_appTop_chr (k := k) Λ ψ) ⊤ ⊤ hle
    s hs

end Equivariance

section SliceInvariants

open CategoryTheory.Limits

set_option synthInstance.maxHeartbeats 200000 in
/-- Invariants of a graded slice, for an affine scheme with a torus action: the pieces `A_ψ` span
`A`, the quotient by `(u_i - 1)` is injective on `A_0`, and the image of `A_0` is the image of
`⨆_{ψ ∈ Λ} A_ψ`. -/
private theorem slice_invariants_scheme {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {U : Scheme.{u}} [IsAffine U] (sU : U ⟶ Spec (.of k)) [ModObj (TorK k M) (Over.mk sU)]
    {n : ℕ} {χ : Fin n → M} (hχ : LinearIndependent ℤ χ) (u : Fin n → Γ(U, ⊤))
    (hunit : ∀ i, IsUnit (u i))
    (hu : ∀ i, u i ∈ homogeneousSections (χ i) (Over.mk sU) ⊤) :
    (⨆ ψ : M, homogeneousSections ψ (Over.mk sU) ⊤ = ⊤) ∧
    Set.InjOn (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ u i - 1)))
      (SetLike.coe (homogeneousSections (0 : M) (Over.mk sU) ⊤)) ∧
    (homogeneousSections (0 : M) (Over.mk sU) ⊤).map
        (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ u i - 1))).toAddMonoidHom =
      (⨆ ψ ∈ AddSubgroup.closure (Set.range χ), homogeneousSections ψ (Over.mk sU) ⊤).map
        (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ u i - 1))).toAddMonoidHom := by
  classical
  letI alg : Algebra k Γ(U, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ sU.appTop).hom.toAlgebra
  have hiso : U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(U, ⊤))) = sU := by
    have e1 : CommRingCat.ofHom (algebraMap k Γ(U, ⊤)) =
        (Scheme.ΓSpecIso (.of k)).inv ≫ sU.appTop := rfl
    rw [e1, Scheme.isoSpec_hom, Spec.map_comp]
    exact (by
      intro X R s
      rw [← Scheme.toSpecΓ_naturality_assoc]
      simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _
  let Y : Over (Spec (.of k)) := Over.mk sU
  let Y' : Over (Spec (.of k)) := (Spec (.of Γ(U, ⊤))).asOver (Spec (.of k))
  let e₀ : Y ≅ Y' := Over.isoMk U.isoSpec (by exact hiso)
  letI instY' : ModObj (TorK k M) Y' := modObjOfIso' e₀
  have hf0 : ∀ a : Γ(U, ⊤), e₀.hom.left.appTop ((Scheme.ΓSpecIso (.of Γ(U, ⊤))).inv a) = a := by
    intro a
    show (U.isoSpec.hom).appTop _ = _
    rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
    exact Iso.inv_hom_id_apply _ _
  have hmem : ∀ (ψ : M) (a : Γ(U, ⊤)),
      (Scheme.ΓSpecIso (.of Γ(U, ⊤))).inv a ∈ homogeneousSections ψ Y' ⊤ ↔
        a ∈ homogeneousSections ψ Y ⊤ := by
    intro ψ a
    refine (mem_homogeneousSections_modObjOfIso' ψ (inferInstance : ModObj (TorK k M) Y) e₀
      _).trans ?_
    rw [hf0]
  have hpieces : ∀ ψ : M, (homogeneousSections ψ Y' ⊤).map
      (Scheme.ΓSpecIso (.of Γ(U, ⊤))).hom.hom.toAddMonoidHom = homogeneousSections ψ Y ⊤ := by
    intro ψ
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : x = (Scheme.ΓSpecIso (.of Γ(U, ⊤))).inv ((Scheme.ΓSpecIso (.of Γ(U, ⊤))).hom x) := by
        simp
      rw [this] at hx
      exact (hmem ψ _).1 hx
    · intro ha
      exact ⟨(Scheme.ΓSpecIso (.of Γ(U, ⊤))).inv a, (hmem ψ a).2 ha, by simp⟩
  have hf : ∀ i, (Scheme.ΓSpecIso (.of Γ(U, ⊤))).inv (u i) ∈ homogeneousSections (χ i) Y' ⊤ :=
    fun i => (hmem (χ i) (u i)).2 (hu i)
  obtain ⟨hinj, hrange⟩ := injOn_mk_homogeneousSections_zero_and_map_eq (k := k) (M := M)
    (A := Γ(U, ⊤)) (χ := χ) hχ hunit hf
  obtain ⟨htop, -⟩ := iSup_eq_top_and_iSupIndep_map (k := k) (M := M) Γ(U, ⊤) instY'
  have hfun : ∀ ψ : M, homogeneousSections ψ (Over.mk sU) ⊤ =
      (homogeneousSections ψ ((Spec (.of Γ(U, ⊤))).asOver (Spec (.of k))) ⊤).map
        (Scheme.ΓSpecIso (.of Γ(U, ⊤))).hom.hom.toAddMonoidHom := fun ψ => (hpieces ψ).symm
  simp only [hfun]
  exact ⟨htop, hinj, hrange⟩

end SliceInvariants

section RingStep

open CategoryTheory.Limits

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  {B Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : Z ⟶ B}
  [ModObj (TorK k M) (Over.mk (f ≫ sB))]

/-- The slice `V(u_i - 1)` in the affine open `U`. -/
private noncomputable abbrev sliceIdeal (U : Z.Opens) {n : ℕ} (u : Fin n → Γ(Z, U)) :
    U.toScheme.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i ↦ U.topIso.inv (u i) - 1))

/-- The inclusion of the slice into `Z`. -/
private noncomputable abbrev sliceHom (U : Z.Opens) {n : ℕ} (u : Fin n → Γ(Z, U)) :
    (sliceIdeal U u).subscheme ⟶ Z :=
  (sliceIdeal U u).subschemeι ≫ U.ι

/-- The slice as a `k`-scheme. -/
private noncomputable abbrev sliceOver (U : Z.Opens) {n : ℕ} (u : Fin n → Γ(Z, U)) :
    Over (Spec (.of k)) :=
  Over.mk ((sliceHom U u ≫ f) ≫ sB)

/-- The inclusion of the slice. -/
private noncomputable abbrev sliceInc (U : Z.Opens) {n : ℕ} (u : Fin n → Γ(Z, U)) :
    sliceOver (f := f) (sB := sB) U u ⟶ Over.mk (f ≫ sB) :=
  Over.homMk (sliceHom U u) (Category.assoc (sliceHom U u) f sB).symm

/-- Sections over `U` homogeneous for the action on `Z` are those whose image in `Γ(U, ⊤)` is
homogeneous for the restricted action. -/
private theorem mem_hs_topIso_iff (U : Z.Opens)
    (hst : IsStableRange (TorK k M) (openHom (sB := sB) f U)) (ψ : M) (s : Γ(Z, U)) :
    letI := stableAction U hst
    U.topIso.inv s ∈ homogeneousSections ψ (Over.mk ((U.ι ≫ f) ≫ sB)) ⊤ ↔
      s ∈ homogeneousSections ψ (Over.mk (f ≫ sB)) U := by
  letI := stableAction U hst
  haveI := stableAction_isModHom U hst
  have hD : (⊤ : (Over.mk ((U.ι ≫ f) ≫ sB)).left.Opens) = (openHom (sB := sB) f U).left ⁻¹ᵁ U := by
    show (⊤ : U.toScheme.Opens) = U.ι ⁻¹ᵁ U
    simp
  rw [topIso_inv_eq_appLE]
  exact (mem_homogeneousSections_iff_of_isOpenImmersion (openHom (sB := sB) f U) ψ U
    (by simp [openHom]) ⊤ hD s)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Invariants of the slice.** The functions on `V` pulled back to the slice are the invariants
of the slice under `H`: the map from `T`-invariant sections over `U` to sections of the slice
is injective with image the `H`-invariant sections. -/
private theorem ring_step1 (U : Z.Opens)
    (hst : IsStableRange (TorK k M) (openHom (sB := sB) f U))
    [IsAffine U.toScheme] {n : ℕ} (χ : Fin n → M) (hli : LinearIndependent ℤ χ)
    (u : Fin n → Γ(Z, U))
    (hunit : ∀ i, IsUnit (u i)) (hu : ∀ i, u i ∈ homogeneousSections (χ i) (Over.mk (f ≫ sB)) U)
    (Λ : AddSubgroup M) (hΛ : Λ = AddSubgroup.closure (Set.range χ)) [hfi : Λ.FiniteIndex]
    [ModObj (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) U u)]
    (hmH : ModObj.smul (M := TorK k (M ⧸ Λ))
        (X := sliceOver (f := f) (sB := sB) U u) ≫ sliceInc (f := f) (sB := sB) U u =
      (rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) U u) ≫
        ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))) :
    Set.InjOn (fun a : Γ(Z, U) => (sliceIdeal U u).subschemeι.appTop (U.topIso.inv a))
        (SetLike.coe (homogeneousSections (0 : M) (Over.mk (f ≫ sB)) U)) ∧
      (fun a : Γ(Z, U) => (sliceIdeal U u).subschemeι.appTop (U.topIso.inv a)) ''
          (SetLike.coe (homogeneousSections (0 : M) (Over.mk (f ≫ sB)) U)) =
        SetLike.coe (homogeneousSections (0 : M ⧸ Λ)
          (sliceOver (f := f) (sB := sB) U u) ⊤) := by
  classical
  letI actU : ModObj (TorK k M) (Over.mk ((U.ι ≫ f) ≫ sB)) := stableAction U hst
  haveI hmodU : IsModHom (TorK k M) (openHom (sB := sB) f U) := stableAction_isModHom U hst
  set S₀ := sliceIdeal U u with hS₀
  haveI hS₀aff : IsAffine S₀.subscheme :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine S₀.subschemeι).1
  have hunit' : ∀ i, IsUnit (U.topIso.inv (u i)) := fun i => (hunit i).map U.topIso.inv.hom
  have hu' : ∀ i, U.topIso.inv (u i) ∈
      homogeneousSections (χ i) (Over.mk ((U.ι ≫ f) ≫ sB)) ⊤ :=
    fun i => (mem_hs_topIso_iff U hst (χ i) (u i)).2 (hu i)
  obtain ⟨htop, hinj, hrange⟩ := slice_invariants_scheme ((U.ι ≫ f) ≫ sB) hli
    (fun i => U.topIso.inv (u i)) hunit' hu'
  rw [← hΛ] at hrange
  have hsurj : Function.Surjective S₀.subschemeι.appTop :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine S₀.subschemeι).2
  have hker : ∀ a : Γ(U.toScheme, ⊤), S₀.subschemeι.appTop a = 0 ↔
      a ∈ Ideal.span (Set.range fun i ↦ U.topIso.inv (u i) - 1) := by
    intro a
    have h := Scheme.IdealSheafData.ker_subschemeι_app (I := S₀)
      ⟨⊤, isAffineOpen_top U.toScheme⟩
    have h2 : S₀.ideal ⟨⊤, isAffineOpen_top U.toScheme⟩ =
        Ideal.span (Set.range fun i ↦ U.topIso.inv (u i) - 1) := by
      show (Scheme.IdealSheafData.ofIdealTop _).ideal _ = _
      rw [Scheme.IdealSheafData.ofIdealTop_ideal]
      have h1 : U.toScheme.presheaf.map (homOfLE (le_refl (⊤ : U.toScheme.Opens))).op = 𝟙 _ :=
        U.toScheme.presheaf.map_id (Opposite.op ⊤)
      have : (U.toScheme.presheaf.map (homOfLE (le_refl (⊤ : U.toScheme.Opens))).op).hom =
          RingHom.id _ := by rw [h1]; rfl
      rw [this, Ideal.map_id]
    rw [← h2, ← h]
    exact (RingHom.mem_ker).symm
  have hφq : ∀ a b : Γ(U.toScheme, ⊤), S₀.subschemeι.appTop a = S₀.subschemeι.appTop b ↔
      Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ U.topIso.inv (u i) - 1)) a =
        Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ U.topIso.inv (u i) - 1)) b := by
    intro a b
    rw [Ideal.Quotient.eq, ← hker, map_sub, sub_eq_zero]
  let ιS : sliceOver (f := f) (sB := sB) U u ⟶ Over.mk ((U.ι ≫ f) ≫ sB) :=
    Over.homMk S₀.subschemeι rfl
  have hι : sliceInc (f := f) (sB := sB) U u = ιS ≫ openHom (sB := sB) f U :=
    Over.OverMorphism.ext rfl
  haveI hmono : Mono (openHom (sB := sB) f U) := Over.mono_of_mono_left _
  have hmH'' : ModObj.smul (M := TorK k (M ⧸ Λ)) (X := sliceOver (f := f) (sB := sB) U u) ≫ ιS =
      (rhoBialg (k := k) Λ ⊗ₘ ιS) ≫
        ModObj.smul (M := TorK k M) (X := Over.mk ((U.ι ≫ f) ≫ sB)) := by
    refine (cancel_mono (openHom (sB := sB) f U)).1 ?_
    have hm : ModObj.smul (M := TorK k M) (X := Over.mk ((U.ι ≫ f) ≫ sB)) ≫
        openHom (sB := sB) f U = (TorK k M ◁ openHom (sB := sB) f U) ≫
          ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB)) := IsModHom.smul_hom
    have e : (rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) U u) =
        (rhoBialg (k := k) Λ ⊗ₘ ιS) ≫ (TorK k M ◁ openHom (sB := sB) f U) := by
      rw [hι]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simp only [Category.assoc]
    rw [← hι, hmH, e, Category.assoc, hm]
  have hF1 : ∀ (ψ : M) (x : Γ(U.toScheme, ⊤)),
      x ∈ homogeneousSections ψ (Over.mk ((U.ι ≫ f) ≫ sB)) ⊤ →
      S₀.subschemeι.appTop x ∈ homogeneousSections (QuotientAddGroup.mk' Λ ψ)
        (sliceOver (f := f) (sB := sB) U u) ⊤ :=
    fun ψ x hx => appTop_mem_homogeneousSections_slice Λ ιS hmH'' ψ x hx
  haveI : Finite (M ⧸ Λ) := inferInstance
  haveI : NeZero (AddMonoid.exponent (M ⧸ Λ)) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity k (AddMonoid.exponent (M ⧸ Λ)) :=
    Helpers_lem_tzn1_qt_kernel_characters.hasEnoughRoots _
  obtain ⟨hGR, -⟩ := exists_gradedRing_homogeneousSections (k := k) (M := M ⧸ Λ)
    (sliceOver (f := f) (sB := sB) U u)
  have hG := graded_image_zero (A := Γ(U.toScheme, ⊤)) (Ā := Γ(S₀.subscheme, ⊤))
    (QuotientAddGroup.mk' Λ) Λ (fun ψ => QuotientAddGroup.eq_zero_iff ψ)
    (fun ψ => homogeneousSections ψ (Over.mk ((U.ι ≫ f) ≫ sB)) ⊤) htop
    (fun l => homogeneousSections l (sliceOver (f := f) (sB := sB) U u) ⊤)
    S₀.subschemeι.appTop.hom hsurj (fun ψ a ha => hF1 ψ a ha)
  have hinvinj : Function.Injective U.topIso.inv := (ConcreteCategory.bijective_of_isIso U.topIso.inv).1
  have hhom : ∀ x : Γ(U.toScheme, ⊤), U.topIso.inv (U.topIso.hom x) = x := fun x =>
    U.topIso.hom_inv_id_apply x
  refine ⟨fun a ha b hb hab => ?_, ?_⟩
  · have ha' := (mem_hs_topIso_iff U hst 0 a).2 ha
    have hb' := (mem_hs_topIso_iff U hst 0 b).2 hb
    exact hinvinj (hinj ha' hb' (((hφq _ _).1 hab)))
  · ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' := (mem_hs_topIso_iff U hst 0 a).2 ha
      have := hF1 0 _ ha'
      rw [map_zero] at this
      exact SetLike.mem_coe.2 this
    · intro hb
      have hb := SetLike.mem_coe.1 hb
      have hb' : b ∈ (⨆ ψ ∈ Λ, homogeneousSections ψ (Over.mk ((U.ι ≫ f) ≫ sB)) ⊤).map
          S₀.subschemeι.appTop.hom.toAddMonoidHom := by
        rw [← hG]; exact hb
      obtain ⟨x', hx', rfl⟩ := hb'
      have hx'' : Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ U.topIso.inv (u i) - 1)) x' ∈
          (homogeneousSections (0 : M) (Over.mk ((U.ι ≫ f) ≫ sB)) ⊤).map
            (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ U.topIso.inv (u i) - 1))).toAddMonoidHom := by
        rw [hrange]; exact ⟨x', hx', rfl⟩
      obtain ⟨x₀, hx₀, hx₀e⟩ := hx''
      refine ⟨U.topIso.hom x₀, ?_, ?_⟩
      · exact (mem_hs_topIso_iff U hst 0 _).1 (by rw [hhom]; exact hx₀)
      · show S₀.subschemeι.appTop (U.topIso.inv (U.topIso.hom x₀)) = S₀.subschemeι.appTop x'
        rw [hhom]
        exact (hφq _ _).2 hx₀e

end RingStep

section Restrict

/-- Global sections of the restriction of a morphism to the preimage of an open. -/
private theorem restrict_appTop_eq {X Y : Scheme.{u}} (π : X ⟶ Y) (V : Y.Opens) (g : Γ(Y, V)) :
    (π ∣_ V).appTop (V.topIso.inv g) = (π ⁻¹ᵁ V).topIso.inv (π.app V g) := by
  have hι1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := fun x _ => x.2
  have hι2 : (⊤ : (π ⁻¹ᵁ V).toScheme.Opens) ≤ (π ⁻¹ᵁ V).ι ⁻¹ᵁ (π ⁻¹ᵁ V) := fun x _ => x.2
  have hr1 : (⊤ : (π ⁻¹ᵁ V).toScheme.Opens) ≤ (π ∣_ V) ⁻¹ᵁ ⊤ := (Scheme.Hom.preimage_top _).ge
  have hc1 : (⊤ : (π ⁻¹ᵁ V).toScheme.Opens) ≤ ((π ∣_ V) ≫ V.ι) ⁻¹ᵁ V := fun x _ => ((π ∣_ V) x).2
  have hc2 : (⊤ : (π ⁻¹ᵁ V).toScheme.Opens) ≤ ((π ⁻¹ᵁ V).ι ≫ π) ⁻¹ᵁ V := fun x _ => x.2
  have e1 := Scheme.Hom.appLE_comp_appLE (π ∣_ V) V.ι V ⊤ ⊤ hι1 hr1
  have e2 := Scheme.Hom.appLE_comp_appLE (π ⁻¹ᵁ V).ι π V (π ⁻¹ᵁ V) ⊤ le_rfl hι2
  have e3 := appLE_congr_hom'' (morphismRestrict_ι π V) V ⊤ hc1 hc2
  calc (π ∣_ V).appTop (V.topIso.inv g)
      = (π ∣_ V).appLE ⊤ ⊤ hr1 (V.ι.appLE V ⊤ hι1 g) := by
        rw [topIso_inv_eq_appLE, appLE_top_top_eq]
    _ = ((π ∣_ V) ≫ V.ι).appLE V ⊤ hc1 g := by rw [← e1]; rfl
    _ = ((π ⁻¹ᵁ V).ι ≫ π).appLE V ⊤ hc2 g := by rw [e3]
    _ = (π ⁻¹ᵁ V).ι.appLE (π ⁻¹ᵁ V) ⊤ hι2 (π.appLE V (π ⁻¹ᵁ V) le_rfl g) := by
        rw [← e2]; rfl
    _ = (π ⁻¹ᵁ V).topIso.inv (π.app V g) := by
        rw [topIso_inv_eq_appLE, Scheme.Hom.app_eq_appLE]

/-- A morphism of affine schemes inducing an isomorphism on global sections is an isomorphism. -/
private theorem isIso_of_isIso_appTop' {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    [IsIso f.appTop] : IsIso f := by
  have h := Scheme.toSpecΓ_naturality f
  have : f = X.toSpecΓ ≫ Spec.map f.appTop ≫ inv Y.toSpecΓ := by
    rw [← Category.assoc, ← h]; simp
  rw [this]; infer_instance

end Restrict

section GoodQuotientSlice

open CategoryTheory.Limits

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  {B Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : Z ⟶ B}
  [ModObj (TorK k M) (Over.mk (f ≫ sB))]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The slice is a good quotient by `H` over an open subscheme of `Y`. -/
private theorem exists_good_quotient_of_slice {Y : Scheme.{u}} {π : Z ⟶ Y}
    (hπ : IsGoodQuotient (X := Over.mk (f ≫ sB)) M π)
    (V : Y.Opens) (hV : IsAffineOpen V) (hU : IsAffineOpen (π ⁻¹ᵁ V))
    {n : ℕ} (χ : Fin n → M) (hli : LinearIndependent ℤ χ) (u : Fin n → Γ(Z, π ⁻¹ᵁ V))
    (hunit : ∀ i, IsUnit (u i))
    (hu : ∀ i, u i ∈ homogeneousSections (χ i) (Over.mk (f ≫ sB)) (π ⁻¹ᵁ V))
    (Λ : AddSubgroup M) (hΛ : Λ = AddSubgroup.closure (Set.range χ)) [hfi : Λ.FiniteIndex]
    [ModObj (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)]
    (hmH : ModObj.smul (M := TorK k (M ⧸ Λ))
        (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) ≫
          sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u =
      (rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u) ≫
        ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))) :
    ∃ (Y' : Scheme.{u}) (π' : (sliceIdeal (π ⁻¹ᵁ V) u).subscheme ⟶ Y') (g : Y' ⟶ Y),
      IsGoodQuotient (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) (M ⧸ Λ) π' ∧
      IsOpenImmersion g ∧ π' ≫ g = sliceHom (π ⁻¹ᵁ V) u ≫ π ∧
      Set.range g ⊆ (V : Set Y) := by
  classical
  have hst := isStableRange_preimage hπ V
  haveI hUaff : IsAffine (π ⁻¹ᵁ V).toScheme := hU
  haveI hVaff : IsAffine V.toScheme := hV
  haveI hS₀aff : IsAffine (sliceIdeal (π ⁻¹ᵁ V) u).subscheme :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine
      (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι).1
  obtain ⟨hringinj, hringrange⟩ := ring_step1 (π ⁻¹ᵁ V) hst χ hli u hunit hu Λ hΛ hmH
  obtain ⟨q, hqdef⟩ : ∃ q : (sliceIdeal (π ⁻¹ᵁ V) u).subscheme ⟶ V.toScheme,
      q = (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι ≫ (π ∣_ V) := ⟨_, rfl⟩
  have hqj : q ≫ V.ι = sliceHom (π ⁻¹ᵁ V) u ≫ π := by
    rw [hqdef]
    show ((sliceIdeal (π ⁻¹ᵁ V) u).subschemeι ≫ (π ∣_ V)) ≫ V.ι =
      ((sliceIdeal (π ⁻¹ᵁ V) u).subschemeι ≫ (π ⁻¹ᵁ V).ι) ≫ π
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
  have hq : (ModObj.smul (M := TorK k (M ⧸ Λ))
        (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫ q =
      (snd (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫ q := by
    refine (cancel_mono V.ι).1 ?_
    have hj1 : (ModObj.smul (M := TorK k (M ⧸ Λ))
          (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫ sliceHom (π ⁻¹ᵁ V) u =
        (rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u).left ≫
          (ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left := by
      have := congrArg (·.left) hmH
      simp only [Over.comp_left] at this
      exact this
    have hj2 : (snd (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫
          sliceHom (π ⁻¹ᵁ V) u =
        (rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u).left ≫
          (snd (TorK k M) (Over.mk (f ≫ sB))).left := by
      have := congrArg (·.left) (CartesianMonoidalCategory.tensorHom_snd (rhoBialg (k := k) Λ)
        (sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u))
      simp only [Over.comp_left] at this
      exact this.symm
    have hinv := hπ.2.1
    have e1 : ((ModObj.smul (M := TorK k (M ⧸ Λ))
        (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫ q) ≫ V.ι =
        (ModObj.smul (M := TorK k (M ⧸ Λ))
        (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫ sliceHom (π ⁻¹ᵁ V) u ≫ π := by
      rw [Category.assoc, hqj]
    have e2 : ((snd (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫ q) ≫
        V.ι = (snd (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫
          sliceHom (π ⁻¹ᵁ V) u ≫ π := by
      rw [Category.assoc, hqj]
    rw [e1, e2]
    calc (ModObj.smul (M := TorK k (M ⧸ Λ))
          (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫ sliceHom (π ⁻¹ᵁ V) u ≫ π
        = ((ModObj.smul (M := TorK k (M ⧸ Λ))
          (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫ sliceHom (π ⁻¹ᵁ V) u) ≫ π :=
          (Category.assoc _ _ _).symm
      _ = ((rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u).left ≫
          (ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left) ≫ π := by rw [hj1]
      _ = (rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u).left ≫
          (ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left ≫ π :=
          Category.assoc _ _ _
      _ = (rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u).left ≫
          (snd (TorK k M) (Over.mk (f ≫ sB))).left ≫ π := by rw [hinv]
      _ = ((rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u).left ≫
          (snd (TorK k M) (Over.mk (f ≫ sB))).left) ≫ π := (Category.assoc _ _ _).symm
      _ = ((snd (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫
          sliceHom (π ⁻¹ᵁ V) u) ≫ π := by rw [← hj2]
      _ = (snd (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u)).left ≫
          sliceHom (π ⁻¹ᵁ V) u ≫ π := Category.assoc _ _ _
  haveI : IsAffineHom q := inferInstance
  obtain ⟨Y', p', π', hp', hgood, hcomp, hW⟩ := exists_isGoodQuotient_isAffineHom_comp_eq
    (M ⧸ Λ) (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) q hq
  obtain ⟨hA, hinj', hrange'⟩ := hW ⊤ (isAffineOpen_top V.toScheme)
  haveI hY'aff : IsAffine Y' := by
    have h := hA
    rw [Scheme.Hom.preimage_top] at h
    haveI : IsAffine (⊤ : Y'.Opens).toScheme := h
    exact IsAffine.of_isIso (Scheme.topIso Y').inv
  obtain ⟨hπinj, hπrange⟩ := hπ.2.2 V hV
  have hmem : ∀ g : Γ(Y, V), π.app V g ∈ SetLike.coe (homogeneousSections (0 : M)
      (Over.mk (f ≫ sB)) (π ⁻¹ᵁ V)) := fun g => by
    rw [← hπrange]; exact ⟨g, rfl⟩
  have hqapp : ∀ g : Γ(V.toScheme, ⊤), q.appTop g =
      (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι.appTop ((π ⁻¹ᵁ V).topIso.inv
        (π.app V (V.topIso.hom g))) := by
    intro g
    have := restrict_appTop_eq π V (V.topIso.hom g)
    rw [V.topIso.hom_inv_id_apply] at this
    rw [hqdef]
    show (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι.appTop ((π ∣_ V).appTop g) = _
    rw [this]
  have hqinj : Function.Injective q.appTop := by
    intro g₁ g₂ h
    rw [hqapp, hqapp] at h
    have h1 := hringinj (hmem _) (hmem _) h
    have h2 := hπinj h1
    exact (ConcreteCategory.bijective_of_isIso V.topIso.hom).1 h2
  have hqrange : ∀ b : Γ((sliceIdeal (π ⁻¹ᵁ V) u).subscheme, ⊤),
      b ∈ homogeneousSections (0 : M ⧸ Λ) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) ⊤ →
        ∃ g, q.appTop g = b := by
    intro b hb
    have hb' : b ∈ (fun a : Γ(Z, π ⁻¹ᵁ V) => (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι.appTop
        ((π ⁻¹ᵁ V).topIso.inv a)) '' SetLike.coe (homogeneousSections (0 : M)
          (Over.mk (f ≫ sB)) (π ⁻¹ᵁ V)) := by
      rw [hringrange]; exact hb
    obtain ⟨a, ha, rfl⟩ := hb'
    rw [← hπrange] at ha
    obtain ⟨g', rfl⟩ := ha
    refine ⟨V.topIso.inv g', ?_⟩
    rw [hqapp, V.topIso.inv_hom_id_apply]
  have hqmem : ∀ g, q.appTop g ∈
      homogeneousSections (0 : M ⧸ Λ) (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) ⊤ := by
    intro g
    have : q.appTop g ∈ (fun a : Γ(Z, π ⁻¹ᵁ V) => (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι.appTop
        ((π ⁻¹ᵁ V).topIso.inv a)) '' SetLike.coe (homogeneousSections (0 : M)
          (Over.mk (f ≫ sB)) (π ⁻¹ᵁ V)) := ⟨_, hmem _, (hqapp g).symm⟩
    rw [hringrange] at this
    exact this
  have hπ'inj : Function.Injective π'.appTop := hinj'
  have hπ'range : Set.range π'.appTop = SetLike.coe (homogeneousSections (0 : M ⧸ Λ)
      (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) ⊤) := hrange'
  have hcompTop : ∀ g, q.appTop g = π'.appTop (p'.appTop g) := by
    intro g
    rw [← hcomp, Scheme.Hom.comp_appTop]
    rfl
  have hinj_p : Function.Injective p'.appTop :=
    fun g₁ g₂ h => hqinj (by rw [hcompTop, hcompTop, h])
  have hsurj_p : Function.Surjective p'.appTop := by
    intro y
    have hy : π'.appTop y ∈ SetLike.coe (homogeneousSections (0 : M ⧸ Λ)
        (sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) ⊤) := by
      rw [← hπ'range]; exact ⟨y, rfl⟩
    obtain ⟨g, hg⟩ := hqrange _ hy
    refine ⟨g, hπ'inj ?_⟩
    rw [← hcompTop]; exact hg
  haveI : IsIso p'.appTop := (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj_p, hsurj_p⟩
  haveI : IsIso p' := isIso_of_isIso_appTop' p'
  refine ⟨Y', π', p' ≫ V.ι, hgood, inferInstance, ?_, ?_⟩
  · rw [← Category.assoc, hcomp, hqj]
  · rintro _ ⟨y, rfl⟩
    exact (p' y).2

end GoodQuotientSlice

section Henselization

open IsLocalRing

/-- A map of henselizations lying over a surjective local homomorphism is surjective. -/
private theorem surjective_of_isHenselization_of_surjective {A B : Type*} [CommRing A]
    [IsLocalRing A] [CommRing B] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ]
    (hφ : Function.Surjective φ) (Hw : Type*) [CommRing Hw] [IsLocalRing Hw] [Algebra A Hw]
    [IsHenselization A (ResidueField A) Hw] (Rh : Type*) [CommRing Rh] [IsLocalRing Rh]
    [Algebra B Rh] [IsHenselization B (ResidueField B) Rh] (π' : Hw →+* Rh)
    (hπ : π'.comp (algebraMap A Hw) = (algebraMap B Rh).comp φ) : Function.Surjective π' := by
  classical
  haveI : HenselianLocalRing Hw := IsHenselization.henselian A (ResidueField A)
  haveI : HenselianLocalRing Rh := IsHenselization.henselian B (ResidueField B)
  haveI : IsLocalHom (algebraMap A Hw) := IsHenselization.isLocalHom (L := ResidueField A)
  haveI : IsLocalHom (algebraMap B Rh) := IsHenselization.isLocalHom (L := ResidueField B)
  haveI hπl : IsLocalHom π' :=
    Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_of_isHenselization_compat
      (R := A) φ π' hπ
  have hJ : RingHom.ker φ ≤ maximalIdeal A := by
    intro x hx
    by_contra hxm
    have hu : IsUnit x := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hxm
    have : IsUnit (φ x) := hu.map φ
    rw [RingHom.mem_ker.1 hx] at this
    exact not_isUnit_zero this
  have hIm : (RingHom.ker φ).map (algebraMap A Hw) ≤ maximalIdeal Hw :=
    (Ideal.map_mono hJ).trans (IsHenselization.map_maximalIdeal (R := A) (L := ResidueField A)
      (Rh := Hw)).le
  set I : Ideal Hw := (RingHom.ker φ).map (algebraMap A Hw) with hI
  have hI1 : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal Hw).ne_top hIm
  haveI : Nontrivial (Hw ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI1
  haveI : IsLocalRing (Hw ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI hHQ : HenselianLocalRing (Hw ⧸ I) := by
    have key := MMP.isHenselization_quotient_of_le_maximalIdeal (R := A) (Rh := Hw) hJ
    haveI : Nontrivial (A ⧸ RingHom.ker φ) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ)
    letI : IsLocalRing (A ⧸ RingHom.ker φ) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    haveI := key
    exact IsHenselization.henselian (A ⧸ RingHom.ker φ) (ResidueField (A ⧸ RingHom.ker φ))
  have hq : IsLocalHom (Ideal.Quotient.mk I) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : x * z - 1 ∈ I := by
      rw [← Ideal.Quotient.eq]
      simpa [mul_comm] using hy
    have h2 : x * z - 1 ∈ maximalIdeal Hw := hIm h1
    by_contra hxu
    have : x ∈ maximalIdeal Hw := hxu
    have h3 : x * z ∈ maximalIdeal Hw := Ideal.mul_mem_right _ _ this
    have h4 : (1 : Hw) ∈ maximalIdeal Hw := by
      have := sub_mem h3 h2
      simpa using this
    exact (maximalIdeal.isMaximal Hw).ne_top ((Ideal.eq_top_iff_one _).2 h4)
  let g0 : A →+* Hw ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap A Hw)
  haveI : IsLocalHom g0 := inferInstance
  have hg0 : RingHom.ker φ ≤ RingHom.ker g0 := fun x hx => by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)
  let bq : B →+* Hw ⧸ I := RingHom.liftOfSurjective φ hφ ⟨g0, hg0⟩
  have hbq : ∀ c, bq (φ c) = g0 c := fun c => by
    have := RingHom.liftOfSurjective_comp φ hφ ⟨g0, hg0⟩
    exact RingHom.congr_fun this c
  haveI : IsLocalHom bq := ⟨fun b hb => by
    obtain ⟨c, rfl⟩ := hφ b
    rw [hbq] at hb
    exact (isUnit_of_map_unit g0 c hb).map φ⟩
  obtain ⟨lam, hlam, hlaml⟩ := Helpers_lem_tzn1_qt_submanifold_branches.exists_hom_of_isHenselization
    (R := B) (Rh := Rh) (T := Hw ⧸ I) bq
  have hπI : I ≤ RingHom.ker π' := by
    refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have := RingHom.congr_fun hπ x
    simp only [RingHom.comp_apply] at this
    rw [this, RingHom.mem_ker.1 hx, map_zero]
  let ρ : Hw ⧸ I →+* Rh := Ideal.Quotient.lift I π' (fun x hx => hπI hx)
  have hρq : ∀ x, ρ (Ideal.Quotient.mk I x) = π' x := fun x => Ideal.Quotient.lift_mk _ _ _
  haveI : IsLocalHom ρ := ⟨fun y hy => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hρq] at hy
    exact (isUnit_of_map_unit π' x hy).map _⟩
  have hB : ρ.comp lam = RingHom.id Rh := by
    refine Helpers_lem_tzn1_qt_submanifold_branches.hom_ext_of_isHenselization
      (R := B) (Rh := Rh) (T := Rh) (algebraMap B Rh) _ _ ?_ ?_
    · refine RingHom.ext fun b => ?_
      obtain ⟨c, rfl⟩ := hφ b
      have h1 := RingHom.congr_fun hlam (φ c)
      simp only [RingHom.comp_apply] at h1 ⊢
      rw [h1, hbq]
      show ρ (Ideal.Quotient.mk I (algebraMap A Hw c)) = _
      rw [hρq]
      exact RingHom.congr_fun hπ c
    · rfl
  intro r
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (lam r)
  refine ⟨x, ?_⟩
  rw [← hρq, hx]
  exact RingHom.congr_fun hB r

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Toroidality of an endomorphism restricts to an invariant submanifold. -/
private theorem isToroidalEndomorphismAt_slice {k : Type u} [Field k] [IsAlgClosed k]
    {B U : Scheme.{u}} {sB : B ⟶ Spec (.of k)} [LocallyOfFiniteType sB] {DB : Mori.Divisor B}
    {fU : U ⟶ B} {DU : U.IdealSheafData} (hlogU : IsLogSmoothOver sB DB fU DU)
    {S₀ : U.IdealSheafData} {n : ℕ} (hS₀ : IsSubmanifoldOverBase sB DB fU DU S₀ n)
    {z : S₀.subscheme} (hzc : IsClosed ({z} : Set S₀.subscheme))
    (Ag : S₀.subscheme ⟶ S₀.subscheme) (Au : U ⟶ U)
    (hsqU : Ag ≫ S₀.subschemeι = S₀.subschemeι ≫ Au)
    (hA : Ag z = z) (hA' : Au (S₀.subschemeι z) = S₀.subschemeι z)
    (htorU : IsToroidalEndomorphismAt Au DU (S₀.subschemeι z) hA') :
    IsToroidalEndomorphismAt Ag (DU.comap S₀.subschemeι).radical z hA := by
  intro Rh _ _ _ _ σ hσ
  obtain ⟨Hw, _, _, _, hHw⟩ := IsLocalRing.exists_isHenselization_residueField
    (U.presheaf.stalk (S₀.subschemeι z))
  haveI := hHw
  haveI : HenselianLocalRing Hw :=
    IsLocalRing.IsHenselization.henselian (U.presheaf.stalk (S₀.subschemeι z))
      (IsLocalRing.ResidueField (U.presheaf.stalk (S₀.subschemeι z)))
  haveI : HenselianLocalRing Rh :=
    IsLocalRing.IsHenselization.henselian (S₀.subscheme.presheaf.stalk z)
      (IsLocalRing.ResidueField (S₀.subscheme.presheaf.stalk z))
  haveI : IsLocalHom (algebraMap (S₀.subscheme.presheaf.stalk z) Rh) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (S₀.subscheme.presheaf.stalk z))
  haveI : IsLocalHom (algebraMap (U.presheaf.stalk (S₀.subschemeι z)) Hw) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (U.presheaf.stalk (S₀.subschemeι z)))
  obtain ⟨π', hπ, hπl⟩ :=
    Helpers_lem_tzn1_qt_submanifold_branches.exists_hom_of_isHenselization
      (R := U.presheaf.stalk (S₀.subschemeι z)) (Rh := Hw) (T := Rh)
      ((algebraMap (S₀.subscheme.presheaf.stalk z) Rh).comp (S₀.subschemeι.stalkMap z).hom)
  have hbr := hlogU.branches_radical_comap_subschemeι_eq_image_map hS₀ hzc Hw Rh π' hπ
  set τ : U.presheaf.stalk (S₀.subschemeι z) →+* U.presheaf.stalk (S₀.subschemeι z) :=
    ((U.presheaf.stalkCongr (.of_eq hA'.symm)).hom ≫ Au.stalkMap (S₀.subschemeι z)).hom with hτ
  set τZ : S₀.subscheme.presheaf.stalk z →+* S₀.subscheme.presheaf.stalk z :=
    ((S₀.subscheme.presheaf.stalkCongr (.of_eq hA.symm)).hom ≫ Ag.stalkMap z).hom with hτZ
  haveI hτl : IsLocalHom τ := by
    rw [hτ]
    simp only [CommRingCat.hom_comp]
    infer_instance
  have hσ' : σ.comp (algebraMap (S₀.subscheme.presheaf.stalk z) Rh) =
      (algebraMap (S₀.subscheme.presheaf.stalk z) Rh).comp τZ := hσ
  haveI hτZl : IsLocalHom τZ := by
    rw [hτZ]
    simp only [CommRingCat.hom_comp]
    infer_instance
  obtain ⟨σ', hσ'1, hσ'l⟩ :=
    Helpers_lem_tzn1_qt_submanifold_branches.exists_hom_of_isHenselization
      (R := U.presheaf.stalk (S₀.subschemeι z)) (Rh := Hw) (T := Hw)
      ((algebraMap (U.presheaf.stalk (S₀.subschemeι z)) Hw).comp τ)
  haveI := hσ'l
  haveI : IsLocalHom σ := by
    have hmax : IsLocalRing.maximalIdeal Rh =
        Ideal.map (algebraMap (S₀.subscheme.presheaf.stalk z) Rh)
          (IsLocalRing.maximalIdeal (S₀.subscheme.presheaf.stalk z)) :=
      (IsLocalRing.IsHenselization.map_maximalIdeal
        (R := S₀.subscheme.presheaf.stalk z)
        (L := IsLocalRing.ResidueField (S₀.subscheme.presheaf.stalk z))
        (Rh := Rh)).symm
    have key : Ideal.map σ (IsLocalRing.maximalIdeal Rh) ≤ IsLocalRing.maximalIdeal Rh := by
      rw [hmax, Ideal.map_map, hσ', ← Ideal.map_map]
      exact Ideal.map_mono (IsLocalRing.map_maximalIdeal_le τZ)
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    exact key (Ideal.mem_map_of_mem σ (show a ∈ IsLocalRing.maximalIdeal Rh from hna)) ha
  have hcomm : σ.comp π' = π'.comp σ' := by
    refine Helpers_lem_tzn1_qt_submanifold_branches.hom_ext_of_isHenselization
      (R := U.presheaf.stalk (S₀.subschemeι z)) (Rh := Hw) (T := Rh)
      ((σ.comp π').comp (algebraMap (U.presheaf.stalk (S₀.subschemeι z)) Hw))
      (σ.comp π') (π'.comp σ') rfl ?_
    refine RingHom.ext fun t => ?_
    have a1 := RingHom.congr_fun hπ t
    have a2 := RingHom.congr_fun hσ'1 t
    have a3 := RingHom.congr_fun hπ (τ t)
    have a4 := RingHom.congr_fun hσ' ((S₀.subschemeι.stalkMap z).hom t)
    have a5 : τZ ((S₀.subschemeι.stalkMap z).hom t) = (S₀.subschemeι.stalkMap z).hom (τ t) :=
      Helpers_lem_tzn1_qt_submanifold_simple.stalk_comm_sm S₀.subschemeι Ag Au hsqU z hA hA' t
    simp only [RingHom.comp_apply] at a1 a2 a3 a4 ⊢
    rw [a2, a3, a1, a4, a5]
  have hπsurj : Function.Surjective π' :=
    surjective_of_isHenselization_of_surjective (S₀.subschemeι.stalkMap z).hom
      (Scheme.Hom.stalkMap_surjective S₀.subschemeι z) Hw Rh π' hπ
  obtain ⟨hbranch, hcot⟩ := htorU Hw σ' hσ'1
  refine ⟨fun 𝔮 h𝔮 => ?_, fun a ha => ?_⟩
  · rw [hbr] at h𝔮
    obtain ⟨𝔭, h𝔭, rfl⟩ := h𝔮
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, hbranch 𝔭 h𝔭]
  · obtain ⟨a₀, rfl⟩ := hπsurj a
    have ha₀ : a₀ ∈ IsLocalRing.maximalIdeal Hw := fun hu => ha (hu.map π')
    have h1 := hcot a₀ ha₀
    have h2 : σ (π' a₀) - π' a₀ = π' (σ' a₀ - a₀) := by
      rw [map_sub, ← RingHom.comp_apply σ π', hcomm, RingHom.comp_apply]
    rw [h2]
    have h3 : π' (σ' a₀ - a₀) ∈ Ideal.map π' (IsLocalRing.maximalIdeal Hw ^ 2 ⊔
        sSup (IdealSheafData.branches DU (S₀.subschemeι z) Hw)) := Ideal.mem_map_of_mem _ h1
    refine (?_ : Ideal.map π' (IsLocalRing.maximalIdeal Hw ^ 2 ⊔
        sSup (IdealSheafData.branches DU (S₀.subschemeι z) Hw)) ≤
        IsLocalRing.maximalIdeal Rh ^ 2 ⊔
          sSup (IdealSheafData.branches (DU.comap S₀.subschemeι).radical z Rh)) h3
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_sSup, hbr]
    exact sup_le_sup (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le π') 2)
      (iSup₂_le fun I hI => le_sSup ⟨I, hI, rfl⟩)

end Henselization

section Boundary

open CategoryTheory.Limits

private theorem mem_support_comap_tq {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (x : X) : x ∈ (I.comap f).support ↔ f x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

/-- A radical ideal sheaf pulled back along a smooth morphism is determined by its support. -/
private theorem comap_radical_eq_of_support {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [Smooth g]
    (A : Y.IdealSheafData) (A' : Y'.IdealSheafData)
    (h : ∀ y' : Y', g y' ∈ A.support ↔ y' ∈ A'.support) :
    A.radical.comap g = A'.radical := by
  haveI : IsReduced A.radical.subscheme := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have h1 := radical_comap_eq_comap_of_smooth' A.radical g
  calc A.radical.comap g = (A.radical.comap g).radical := h1.symm
    _ = Scheme.IdealSheafData.vanishingIdeal (A.radical.comap g).support :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal A'.support := by
        congr 1
        refine TopologicalSpace.Closeds.ext (Set.ext fun y' => ?_)
        show y' ∈ (A.radical.comap g).support ↔ y' ∈ A'.support
        rw [mem_support_comap_tq, Scheme.IdealSheafData.support_radical]
        exact h y'
    _ = A'.radical := Scheme.IdealSheafData.vanishingIdeal_support

/-- A toroidal chart on an open subscheme gives a toroidal chart. -/
private theorem nonempty_chart_of_isOpenImmersion {k : Type u} [Field k] {B Y Y' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D : Y.IdealSheafData}
    {D' : Y'.IdealSheafData} {f' : Y ⟶ B} (g : Y' ⟶ Y) [IsOpenImmersion g]
    (hD : D.comap g = D') (y' : Y') (c : ToroidalChartOverBase sB DB (g ≫ f') D' y') :
    Nonempty (ToroidalChartOverBase sB DB f' D (g y')) := by
  haveI := c.etale_φ
  haveI : Etale g := inferInstance
  have hpt : (g ≫ f') y' = f' (g y') := rfl
  refine ⟨{
    V := c.V, r := c.r, u := c.u,
    isBaseChart := ?_,
    Q := c.Q, addCommMonoid := c.addCommMonoid, isToricAddMonoid := c.isToricAddMonoid,
    θ := c.θ, injective_gp := c.injective_gp, not_isAddUnit := c.not_isAddUnit, m := c.m,
    U := c.U, φ := c.φ ≫ g, etale_φ := inferInstance, mem_range := ?_, range_subset := ?_,
    ψ := c.ψ, etale_ψ := c.etale_ψ, pr_comp_ψ := ?_, comap_eq := ?_ }⟩
  · have := c.isBaseChart
    rw [hpt] at this
    exact this
  · obtain ⟨x, hx⟩ := c.mem_range
    exact ⟨x, by rw [Scheme.Hom.comp_apply, hx]⟩
  · have := c.range_subset
    simpa only [Category.assoc] using this
  · have := c.pr_comp_ψ
    simpa only [Category.assoc] using this
  · have h2 : D.comap (c.φ ≫ g) = (D.comap g).comap c.φ :=
      Scheme.IdealSheafData.comap_comp D c.φ g
    rw [h2, hD]
    exact c.comap_eq

/-- The images of the support of a stable ideal sheaf and of its trace on a slice agree. -/
private theorem support_iff_slice {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {B Z Y Y' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : Z ⟶ B}
    [ModObj (TorK k M) (Over.mk (f ≫ sB))] {DZ : Z.IdealSheafData}
    (hstab : DZ.comap (ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left =
      DZ.comap (snd (TorK k M) (Over.mk (f ≫ sB))).left)
    {π : Z ⟶ Y} (hπinv : (ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left ≫ π =
      (snd (TorK k M) (Over.mk (f ≫ sB))).left ≫ π)
    {X₀ : Over (Spec (.of k))} (ι₀ : X₀ ⟶ Over.mk (f ≫ sB))
    (π' : X₀.left ⟶ Y') (g : Y' ⟶ Y) (hg : Function.Injective g)
    (hπ'g : π' ≫ g = ι₀.left ≫ π) (D₀ : X₀.left.IdealSheafData)
    (hD₀ : ∀ s, s ∈ D₀.support ↔ ι₀.left s ∈ DZ.support)
    (hsurj : ∀ x : Z, π x ∈ Set.range g → x ∈ Set.range
      (TorK k M ◁ ι₀ ≫ ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left) (y' : Y') :
    g y' ∈ π '' (DZ.support : Set Z) ↔ y' ∈ π' '' (D₀.support : Set X₀.left) := by
  have hsm : ∀ q, (ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left q ∈ DZ.support ↔
      (snd (TorK k M) (Over.mk (f ≫ sB))).left q ∈ DZ.support := fun q => by
    rw [← mem_support_comap_tq, ← mem_support_comap_tq, hstab]
  have hinv : ∀ q, π ((ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left q) =
      π ((snd (TorK k M) (Over.mk (f ≫ sB))).left q) := fun q => by
    have := congrArg (fun φ => φ q) hπinv
    simpa only [Scheme.Hom.comp_apply] using this
  have hπ'g' : ∀ s, g (π' s) = π (ι₀.left s) := fun s => by
    have := congrArg (fun φ => φ s) hπ'g
    simpa only [Scheme.Hom.comp_apply] using this
  constructor
  · rintro ⟨x, hx, hxe⟩
    obtain ⟨p, hp⟩ := hsurj x ⟨y', hxe.symm⟩
    have hp' : (ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left
        ((TorK k M ◁ ι₀).left p) = x := hp
    have hsn : (snd (TorK k M) (Over.mk (f ≫ sB))).left ((TorK k M ◁ ι₀).left p) =
        ι₀.left ((snd (TorK k M) X₀).left p) := by
      have := congrArg (fun φ => φ.left p) (CartesianMonoidalCategory.whiskerLeft_snd (TorK k M) ι₀)
      simpa only [Over.comp_left, Scheme.Hom.comp_apply] using this
    refine ⟨(snd (TorK k M) X₀).left p, (hD₀ _).2 ?_, ?_⟩
    · rw [← hsn, ← hsm, hp']; exact hx
    · apply hg
      rw [hπ'g', ← hsn, ← hinv, hp', hxe]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨ι₀.left s, (hD₀ s).1 hs, (hπ'g' s).symm⟩

/-- Every point of `Z` over the image of the slice lies in the image of the action map. -/
private theorem mem_range_slice_action {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {B Z Y Y' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : Z ⟶ B}
    [ModObj (TorK k M) (Over.mk (f ≫ sB))] {π : Z ⟶ Y} (V : Y.Opens)
    {X₀ : Over (Spec (.of k))} (ι₀ : X₀ ⟶ Over.mk (f ≫ sB))
    (a : (TorK k M ⊗ X₀).left ⟶ (π ⁻¹ᵁ V).toScheme)
    (ha : a ≫ (π ⁻¹ᵁ V).ι =
      (TorK k M ◁ ι₀ ≫ ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left)
    (hsurj : Surjective a) (g : Y' ⟶ Y) (hrange : Set.range g ⊆ (V : Set Y)) :
    ∀ x : Z, π x ∈ Set.range g → x ∈ Set.range
      (TorK k M ◁ ι₀ ≫ ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left := by
  intro x hx
  have hxV : π x ∈ V := hrange hx
  have hxU : x ∈ Set.range (π ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]; exact hxV
  obtain ⟨x', rfl⟩ := hxU
  obtain ⟨p, rfl⟩ := hsurj.1 x'
  exact ⟨p, (congrArg (fun φ => φ p) ha).symm⟩

end Boundary

section Toroidality

open CategoryTheory.Limits

private theorem isToroidalEndomorphismAt_congr_point {X : Scheme.{u}} (h : X ⟶ X)
    (D : X.IdealSheafData) {x y : X} (e : x = y) (hx : h x = x) (hy : h y = y) :
    IsToroidalEndomorphismAt h D x hx ↔ IsToroidalEndomorphismAt h D y hy := by
  subst e
  exact Iff.rfl

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  {B Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : Z ⟶ B}
  [ModObj (TorK k M) (Over.mk (f ≫ sB))]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The action of the stabilizer `H` on the slice is toroidal at the base point if the action of
`T` on `Z` is toroidal at that point. -/
private theorem isToroidalActionAt_slice [LocallyOfFiniteType sB] {DB : Mori.Divisor B}
    {DZ : Z.IdealSheafData} [LocallyOfFiniteType (f ≫ sB)]
    (hZ : IsLogSmoothOver sB DB f DZ) (U : Z.Opens)
    (hst : IsStableRange (TorK k M) (openHom (sB := sB) f U))
    [IsAffine U.toScheme] {n : ℕ} (χ : Fin n → M)
    (u : Fin n → Γ(Z, U))
    (Λ : AddSubgroup M) [Λ.FiniteIndex]
    [ModObj (TorK k (M ⧸ Λ)) (sliceOver (f := f) (sB := sB) U u)]
    (hmH : ModObj.smul (M := TorK k (M ⧸ Λ))
        (X := sliceOver (f := f) (sB := sB) U u) ≫ sliceInc (f := f) (sB := sB) U u =
      (rhoBialg (k := k) Λ ⊗ₘ sliceInc (f := f) (sB := sB) U u) ≫
        ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB)))
    (hS₀ : IsSubmanifoldOverBase sB DB (U.ι ≫ f) (DZ.comap U.ι) (sliceIdeal U u) n)
    (zT : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (z₀ : 𝟙_ (Over (Spec (.of k))) ⟶ sliceOver (f := f) (sB := sB) U u)
    (hz₀ : z₀ ≫ sliceInc (f := f) (sB := sB) U u = zT)
    (hstabH : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ TorK k M,
      t ∈ pointStabilizer (TorK k M) (Over.mk (f ≫ sB)) zT ↔
        ∃ h : 𝟙_ (Over (Spec (.of k))) ⟶ TorK k (M ⧸ Λ), h ≫ rhoBialg (k := k) Λ = t)
    (htor : IsToroidalActionAt (TorK k M) (f ≫ sB) DZ zT) :
    IsToroidalActionAt (TorK k (M ⧸ Λ)) ((sliceHom U u ≫ f) ≫ sB)
      ((DZ.comap U.ι).comap (sliceIdeal U u).subschemeι).radical z₀ := by
  classical
  letI actU : ModObj (TorK k M) (Over.mk ((U.ι ≫ f) ≫ sB)) := stableAction U hst
  haveI hmodU : IsModHom (TorK k M) (openHom (sB := sB) f U) := stableAction_isModHom U hst
  haveI hS₀aff : IsAffine (sliceIdeal U u).subscheme :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine (sliceIdeal U u).subschemeι).1
  have hlogU : IsLogSmoothOver sB DB (U.ι ≫ f) (DZ.comap U.ι) := isLogSmoothOver_comap_open hZ U
  have hrad : (DZ.comap U.ι).radical = DZ.comap U.ι :=
    radical_eq_of_isReduced _ hlogU.isReduced
  rw [isToroidalActionAt_iff_forall_isToroidalEndomorphismAt]
  intro g hgx
  have hgT : g ≫ rhoBialg (k := k) Λ ∈ pointStabilizer (TorK k M) (Over.mk (f ≫ sB)) zT :=
    (hstabH _).2 ⟨g, rfl⟩
  have htorT := (isToroidalActionAt_iff_forall_isToroidalEndomorphismAt (TorK k M) (f ≫ sB) DZ
    zT).1 htor (g ≫ rhoBialg (k := k) Λ) hgT
  obtain ⟨Ag, hAgdef⟩ : ∃ Ag : (sliceIdeal U u).subscheme ⟶ (sliceIdeal U u).subscheme,
      Ag = (lift (toUnit (sliceOver (f := f) (sB := sB) U u) ≫ g) (𝟙 _) ≫
        ModObj.smul (M := TorK k (M ⧸ Λ)) (X := sliceOver (f := f) (sB := sB) U u)).left :=
    ⟨_, rfl⟩
  obtain ⟨Az, hAzdef⟩ : ∃ Az : Z ⟶ Z,
      Az = (lift (toUnit (Over.mk (f ≫ sB)) ≫ g ≫ rhoBialg (k := k) Λ) (𝟙 _) ≫
        ModObj.smul (M := TorK k M) (X := Over.mk (f ≫ sB))).left := ⟨_, rfl⟩
  obtain ⟨Au, hAudef⟩ : ∃ Au : U.toScheme ⟶ U.toScheme,
      Au = (lift (toUnit (Over.mk ((U.ι ≫ f) ≫ sB)) ≫ g ≫ rhoBialg (k := k) Λ) (𝟙 _) ≫
        ModObj.smul (M := TorK k M) (X := Over.mk ((U.ι ≫ f) ≫ sB))).left := ⟨_, rfl⟩
  have hsqj : Ag ≫ sliceHom U u = sliceHom U u ≫ Az := by
    rw [hAgdef, hAzdef]
    exact lift_smul_comm_incl (rhoBialg (k := k) Λ) (sliceInc (f := f) (sB := sB) U u) hmH g
  have hsq2 : Au ≫ U.ι = U.ι ≫ Az := by
    rw [hAudef, hAzdef]
    exact lift_smul_comm_incl' (G := TorK k M) (openHom (sB := sB) f U)
      (g ≫ rhoBialg (k := k) Λ)
  have hsqU : Ag ≫ (sliceIdeal U u).subschemeι = (sliceIdeal U u).subschemeι ≫ Au := by
    refine (cancel_mono U.ι).1 ?_
    calc (Ag ≫ (sliceIdeal U u).subschemeι) ≫ U.ι = Ag ≫ sliceHom U u := Category.assoc _ _ _
      _ = sliceHom U u ≫ Az := hsqj
      _ = (sliceIdeal U u).subschemeι ≫ (U.ι ≫ Az) := Category.assoc _ _ _
      _ = (sliceIdeal U u).subschemeι ≫ (Au ≫ U.ι) := by rw [hsq2]
      _ = ((sliceIdeal U u).subschemeι ≫ Au) ≫ U.ι := (Category.assoc _ _ _).symm
  have hzpt : ((sliceInc (f := f) (sB := sB) U u).left) (z₀.left (IsLocalRing.closedPoint k)) =
      zT.left (IsLocalRing.closedPoint k) :=
    congrArg (fun φ => φ.left (IsLocalRing.closedPoint k)) hz₀
  have hA : Ag (z₀.left (IsLocalRing.closedPoint k)) = z₀.left (IsLocalRing.closedPoint k) := by
    rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hgx
    have hx : z₀ ≫ lift (toUnit (sliceOver (f := f) (sB := sB) U u) ≫ g) (𝟙 _) ≫
        ModObj.smul (M := TorK k (M ⧸ Λ)) (X := sliceOver (f := f) (sB := sB) U u) = z₀ := by
      rw [← Category.assoc, comp_lift, ← Category.assoc,
        Subsingleton.elim (z₀ ≫ toUnit _) (𝟙 _)]
      simpa using hgx
    rw [hAgdef]
    conv_rhs => rw [← hx]
    rfl
  have hA' : Au ((sliceIdeal U u).subschemeι (z₀.left (IsLocalRing.closedPoint k))) =
      (sliceIdeal U u).subschemeι (z₀.left (IsLocalRing.closedPoint k)) := by
    have := congrArg (fun q => q (z₀.left (IsLocalRing.closedPoint k))) hsqU
    simp only [Scheme.Hom.comp_apply] at this
    rw [hA] at this
    exact this.symm
  have hAz' : Az (U.ι ((sliceIdeal U u).subschemeι (z₀.left (IsLocalRing.closedPoint k)))) =
      U.ι ((sliceIdeal U u).subschemeι (z₀.left (IsLocalRing.closedPoint k))) := by
    have := congrArg (fun q => q ((sliceIdeal U u).subschemeι
      (z₀.left (IsLocalRing.closedPoint k)))) hsq2
    simp only [Scheme.Hom.comp_apply] at this
    rw [hA'] at this
    exact this.symm
  haveI hlftZ : LocallyOfFiniteType (((sliceHom U u) ≫ f) ≫ sB) := by
    simp only [sliceHom, Category.assoc]; infer_instance
  have hzc : IsClosed ({z₀.left (IsLocalRing.closedPoint k)} :
      Set (sliceIdeal U u).subscheme) :=
    isClosed_image_of_lft_sm' (((sliceHom U u) ≫ f) ≫ sB) (𝟙 (Spec (.of k))) z₀.left
      (by exact Over.w z₀) (IsLocalRing.closedPoint k) (IsLocalRing.isClosed_singleton_closedPoint k)
  have hpc : IsClosed ({(sliceIdeal U u).subschemeι (z₀.left (IsLocalRing.closedPoint k))} :
      Set U.toScheme) := by
    have hce : Topology.IsClosedEmbedding (sliceIdeal U u).subschemeι :=
      Scheme.Hom.isClosedEmbedding _
    have := hce.isClosedMap _ hzc
    rwa [Set.image_singleton] at this
  haveI hlftU : LocallyOfFiniteType ((U.ι ≫ f) ≫ sB) := by
    rw [Category.assoc]; infer_instance
  have htorZ : IsToroidalEndomorphismAt Az DZ
      (U.ι ((sliceIdeal U u).subschemeι (z₀.left (IsLocalRing.closedPoint k)))) hAz' := by
    have hxT : Az (zT.left (IsLocalRing.closedPoint k)) = zT.left (IsLocalRing.closedPoint k) := by
      rw [← hzpt]; exact hAz'
    have h1 : IsToroidalEndomorphismAt Az DZ (zT.left (IsLocalRing.closedPoint k)) hxT := by
      subst hAzdef
      exact htorT
    exact (isToroidalEndomorphismAt_congr_point Az DZ hzpt.symm hxT hAz').1 h1
  have htorUrad := (isToroidalEndomorphismAt_iff_of_etale (f ≫ sB) ((U.ι ≫ f) ≫ sB) U.ι
    (Category.assoc _ _ _).symm DZ (DZ.comap U.ι).radical rfl Az Au hsq2 hpc hA').2 htorZ
  rw [hrad] at htorUrad
  have := isToroidalEndomorphismAt_slice hlogU hS₀ hzc Ag Au hsqU hA hA' htorUrad
  subst hAgdef
  exact this

end Toroidality

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} [LocallyOfFiniteType sB] {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} [LocallyOfFiniteType (f ≫ sB)]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The chart at the image of a `k`-point. -/
private theorem nonempty_chart_at_kpoint
    (hW : IsLogSmoothOver sB DB f DW)
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB f DW)
    (hfin : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (f ≫ sB)) x :
          Set (𝟙_ (Over (Spec (.of k))) ⟶
            (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))).Finite)
    (htor : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      IsToroidalActionAt ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (f ≫ sB)
        DW x)
    {π : W ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk (f ≫ sB)) M π) {f' : Y ⟶ B}
    (hf : π ≫ f' = f) (z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)) :
    Nonempty (ToroidalChartOverBase sB DB f' (DW.map π).radical
      (π (z.left (IsLocalRing.closedPoint k)))) := by
  classical
  obtain ⟨V, hV, hU, hzV, n, χ, u, hli, hu, hfi, hstab, hS₀, hS₀aff, hlogS, instH, z₀, hmH,
    hactS, hz₀, hfix, ⟨a, hα1, hα2, hα3, hα4⟩, hequiv, hsimple⟩ :=
    IsGoodQuotient.exists_slice hW hact hfin hπ z
  haveI hfi' : (AddSubgroup.closure (Set.range χ)).FiniteIndex := hfi
  letI := instH
  have hρ := rho_eq_rhoBialg (k := k) (AddSubgroup.closure (Set.range χ))
  rw [hρ] at hstab hmH
  have hst := isStableRange_preimage hπ V
  haveI hUaff : IsAffine (π ⁻¹ᵁ V).toScheme := hU
  have hunit : ∀ i, IsUnit (u i) := fun i => (hu i).1
  have hhom : ∀ i, u i ∈ homogeneousSections (χ i) (Over.mk (f ≫ sB)) (π ⁻¹ᵁ V) :=
    fun i => (hu i).2.1
  obtain ⟨Y', π', g, hgood, hopen, hπ'g, hrange⟩ := exists_good_quotient_of_slice hπ V hV hU χ
    hli u hunit hhom (AddSubgroup.closure (Set.range χ)) rfl hmH
  haveI := hopen
  have hw : lift (𝟙 (TorK k (M ⧸ AddSubgroup.closure (Set.range χ))))
      (toUnit (TorK k (M ⧸ AddSubgroup.closure (Set.range χ))) ≫ z₀) ≫
        ModObj.smul (M := TorK k (M ⧸ AddSubgroup.closure (Set.range χ)))
          (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) =
      toUnit (TorK k (M ⧸ AddSubgroup.closure (Set.range χ))) ≫ z₀ := by
    refine (fixed_iff_forall_pts (k := k) (N := M ⧸ AddSubgroup.closure (Set.range χ)) z₀).2 ?_
    intro h
    have h1 := hfix h
    rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at h1
    show z₀ ≫ lift (toUnit _ ≫ h) (𝟙 _) ≫ ModObj.smul
      (M := TorK k (M ⧸ AddSubgroup.closure (Set.range χ)))
      (X := sliceOver (f := f) (sB := sB) (π ⁻¹ᵁ V) u) = z₀
    rw [← Category.assoc, comp_lift, ← Category.assoc,
      Subsingleton.elim (z₀ ≫ toUnit _) (𝟙 _)]
    simpa using h1
  have htor₀ := isToroidalActionAt_slice hW (π ⁻¹ᵁ V) hst χ u
    (AddSubgroup.closure (Set.range χ)) hmH hS₀ z z₀ hz₀ hstab (htor z)
  have hfbar : π' ≫ (g ≫ f') = (sliceHom (π ⁻¹ᵁ V) u) ≫ f := by
    rw [← Category.assoc, hπ'g, Category.assoc, hf]
  obtain ⟨c'⟩ := IsGoodQuotient.nonempty_toroidalChartOverBase_map
    (N := M ⧸ AddSubgroup.closure (Set.range χ)) (S := (sliceIdeal (π ⁻¹ᵁ V) u).subscheme)
    (Y := Y') hlogS hactS hgood hfbar z₀ hw htor₀
  have hginj : Function.Injective g := g.isOpenEmbedding.injective
  have hKI : (DW.map π).radical.comap g =
      (((DW.comap (π ⁻¹ᵁ V).ι).comap (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι).radical.map π').radical := by
    refine comap_radical_eq_of_support g (DW.map π) _ (fun y' => ?_)
    have h1 := IsGoodQuotient.image_support_eq_support_map hπ DW hact.comap_eq
    have h2 := IsGoodQuotient.image_support_eq_support_map hgood
      (((DW.comap (π ⁻¹ᵁ V).ι).comap (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι).radical) hactS.comap_eq
    have hD₀ : ∀ s, s ∈ (((DW.comap (π ⁻¹ᵁ V).ι).comap
        (sliceIdeal (π ⁻¹ᵁ V) u).subschemeι).radical).support ↔
        (sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u).left s ∈ DW.support := fun s => by
      rw [Scheme.IdealSheafData.support_radical, mem_support_comap_tq, mem_support_comap_tq]
      rfl
    have hsurj := mem_range_slice_action V (sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u) a hα1 hα4
      g hrange
    have key := support_iff_slice (f := f) (sB := sB) hact.comap_eq hπ.2.1
      (sliceInc (f := f) (sB := sB) (π ⁻¹ᵁ V) u) π' g hginj hπ'g _ hD₀ hsurj y'
    rw [← SetLike.mem_coe, ← h1, ← SetLike.mem_coe, ← h2]
    exact key
  have hpt : g (π' (z₀.left (IsLocalRing.closedPoint k))) = π (z.left (IsLocalRing.closedPoint k)) := by
    have h1 := congrArg (fun φ => φ (z₀.left (IsLocalRing.closedPoint k))) hπ'g
    simp only [Scheme.Hom.comp_apply] at h1
    rw [h1]
    exact congrArg π (congrArg (fun φ => φ.left (IsLocalRing.closedPoint k)) hz₀)
  have := nonempty_chart_of_isOpenImmersion (f' := f') g hKI _ c'
  rw [hpt] at this
  exact this

end Main

/-- **Good quotients of toroidal actions are log smooth.** Let `B` be locally of finite type over
`k` and let a split torus `T = Spec k[M]` act on a log smooth `B`-scheme `(W, D_W, f)`, of finite
type over `k`, with finite stabilizers of closed points and toroidally at every closed point. If
`π : W → Y` is a good quotient and `f̄ : Y → B` satisfies `f̄ ∘ π = f`, then
`(Y, π(D_W)_red, f̄)` is a log smooth `B`-scheme. -/
@[mmp "lem_tzn1_qt_toroidal_quotient"]
public theorem IsLogSmoothOver.of_isGoodQuotient {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} [LocallyOfFiniteType sB] {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} [LocallyOfFiniteType (f ≫ sB)] [QuasiCompact (f ≫ sB)]
    (hW : IsLogSmoothOver sB DB f DW)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB f DW)
    (hfin : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (f ≫ sB)) x :
          Set (𝟙_ (Over (Spec (.of k))) ⟶
            (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))).Finite)
    (htor : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      IsToroidalActionAt ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (f ≫ sB)
        DW x)
    {π : W ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk (f ≫ sB)) M π) {f' : Y ⟶ B}
    (hf : π ≫ f' = f) :
    IsLogSmoothOver sB DB f' (DW.map π).radical := by
  classical
  refine ⟨?_, fun y => ?_⟩
  · rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  · obtain ⟨w, rfl⟩ := surjective_of_isGoodQuotient_tq hπ y
    obtain ⟨z, hz⟩ := exists_kpoint_specializes (f ≫ sB) w
    obtain ⟨c⟩ := nonempty_chart_at_kpoint hW hact hfin htor hπ hf z
    refine nonempty_chart_of_mem_range c _ ?_
    have hopen : IsOpen (Set.range c.φ.base) := by
      haveI := c.etale_φ
      haveI : Flat c.φ := inferInstance
      haveI : LocallyOfFinitePresentation c.φ := inferInstance
      haveI : UniversallyOpen c.φ := UniversallyOpen.of_flat c.φ
      exact (Scheme.Hom.isOpenMap c.φ).isOpen_range
    exact (hz.map π.continuous).mem_open hopen c.mem_range

end MMP
