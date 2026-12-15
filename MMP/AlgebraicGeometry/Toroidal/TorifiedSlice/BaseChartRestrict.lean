module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.DropUnitBaseCoordinatesAux
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExistsAux
import all MMP.AlgebraicGeometry.Toroidal.SharpChart.BaseChartRestriction
import all MMP.AlgebraicGeometry.Toroidal.SncBase.BaseChartExists

/-!
# Restricting a base chart to the complement of some coordinate hyperplanes

Let `B` be a scheme over a field `k` with a divisor `D_B`, and let `(V, u_1, …, u_r)` be a base
chart of `(B, D_B)` (`IsBaseChart`): `V ⊆ B` is open, `u_1, …, u_r` are functions on `V`, and
`u = (u_1, …, u_r) : V → 𝔸^r`. Let `J₀ ⊆ {1, …, r}` with complement `I₀`, let `r' = |I₀|`, let
`σ : {1, …, r'} → I₀` be a bijection and put `V' = V ∖ ⋃_{j ∈ J₀} V(u_j)`. On `V'` the `u_j`,
`j ∈ J₀`, are units, so `u` maps `V'` into `𝔸^{I₀} × 𝔾_m^{J₀}`. Composing with the projection
`𝔸^{I₀} × 𝔾_m^{J₀} → 𝔸^{I₀} ≅ 𝔸^{r'}`, the map `(u_{σ(1)}, …, u_{σ(r')})|_{V'} : V' → 𝔸^{r'}` is
smooth, and `D_B ∩ V'` is the preimage of the union of the coordinate hyperplanes of `𝔸^{r'}`.
Hence `V'` with these coordinates is a base chart of `(B, D_B)` at each point of `V'`.

Suppose moreover that `θ : ℕ^r → G` is a homomorphism to a commutative monoid and that `J₀` is the
set of `j` with `θ(e_j)` a unit of `G`, where `e_j` is the `j`-th basis vector. For `c ∈ ℕ` let
`𝔸_G = Spec k[G]` be the toric variety of `G`, and let `M_G = V ×_{𝔸^r} 𝔸_G × 𝔸^c`, the fibre
product of `u : V → 𝔸^r` and the morphism `𝔸_G → 𝔸^r` induced by `θ`, times affine `c`-space,
and let `pr_V : M_G → V` be the projection. For `j ∈ J₀` the pullback of `u_j` to `M_G` is the
pullback of the basis element of `k[G]` indexed by `θ(e_j)`, which is a unit; so `pr_V` lands in
`V'`.

## Main results

* `IsBaseChart.isBaseChart_inf_iInf_basicOpen_and_mem`: `V'` with the coordinates
  `u_{σ(1)}, …, u_{σ(r')}` is a base chart at every point of `V'`, and `pr_V` maps `M_G` into `V'`
  when `J₀` is the set of `j` with `θ(e_j)` a unit.

## Implementation notes

* `J₀` is a subset of `Fin r`, `I₀` the subtype `{i // i ∉ J₀}`, and `σ : Fin r' ≃ I₀`. The
  open `V'` is `V ⊓ ⨅_{j ∈ J₀} D(u_j)`, and the restriction of `u_i` to `V'` is
  `B.presheaf.map (homOfLE inf_le_left).op (u i)`.
* The model `M_G`, the morphisms `u : V ⟶ 𝔸^r` and `𝔸_G ⟶ 𝔸^r` and the projection
  `pr_V : M_G ⟶ B` are written out explicitly, with `ℕ^r` the monoid `ULift (Fin r) →₀ ℕ`,
  `𝔸^r = Spec k[ℕ^r]`, `𝔸_G = Spec k[G]` and `𝔸^c = 𝔸(ULift (Fin c); -)`.
* In Abramovich–Karu, `(B, D_B)` is an SNC base over `ℂ`; neither assumption is used, so `k` is
  any field and `D_B` is not required to have simple normal crossings.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

private theorem appTop_toSpecΓ_comp_specMap (X : Scheme.{u}) (R : CommRingCat.{u})
    (f : R ⟶ Γ(X, ⊤)) (x : R) :
    (X.toSpecΓ ≫ Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = f x := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    ← CommRingCat.comp_apply (Scheme.ΓSpecIso R).inv (Spec.map f).appTop,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

private theorem appTop_specMap_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso R).inv, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]

private theorem isUnit_appTop_mapDomain_single {k : Type u} [Field k] {G : Type u}
    [AddCommMonoid G] (N : Type u) [AddCommMonoid N] (θ : N →+ G) (n : N)
    (hn : IsAddUnit (θ n)) :
    IsUnit ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k N))).inv
        (AddMonoidAlgebra.single n 1))) := by
  rw [appTop_specMap_ΓSpecIso_inv]
  obtain ⟨w, hw⟩ := hn
  refine IsUnit.map _ ?_
  have : (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
      (AddMonoidAlgebra.single n 1) = AddMonoidAlgebra.of' k G (w : G) := by
    simp [AddMonoidAlgebra.of', hw]
  rw [this]
  exact Helpers_lem_tzn1_qt_drop_units.isUnit_of'_addUnit w

private theorem isBaseChart_restrict_aux {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB D b V u) (J₀ : Set (Fin r)) {r' : ℕ}
    (σ : Fin r' ≃ {i : Fin r // i ∉ J₀}) (b' : B)
    (hb' : b' ∈ V ⊓ ⨅ (j : Fin r) (_ : j ∈ J₀), B.basicOpen (u j)) :
    IsBaseChart sB D b' (V ⊓ ⨅ (j : Fin r) (_ : j ∈ J₀), B.basicOpen (u j))
      (fun i ↦ B.presheaf.map (homOfLE inf_le_left).op (u (σ i).1)) := by
  classical
  set W : B.Opens := V ⊓ ⨅ (j : Fin r) (_ : j ∈ J₀), B.basicOpen (u j) with hWdef
  have hWV : W ≤ V := inf_le_left
  have hWb : ∀ j, j ∈ J₀ → W ≤ B.basicOpen (u j) := fun j hj =>
    inf_le_right.trans ((iInf₂_le j hj : (⨅ (j : Fin r) (_ : j ∈ J₀),
      B.basicOpen (u j)) ≤ B.basicOpen (u j)))
  have hVsm : Smooth (AffineSpace.homOfVector (V.ι ≫ sB)
      (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down))) :=
    aux_smooth_homOfVector _ _ hV.smooth
  let ι' : ULift.{u} (Fin r') → ULift.{u} (Fin r) := fun i => ⟨(σ i.down).1⟩
  have hι' : Function.Injective ι' := fun a a' h => by
    have h1 : (σ a.down).1 = (σ a'.down).1 := congrArg ULift.down h
    exact ULift.ext <| σ.injective (Subtype.ext h1)
  have hVsm' : Smooth (AffineSpace.homOfVector (V.ι ≫ sB)
      (fun a : ULift.{u} (Fin r') => V.topIso.inv.hom (u (σ a.down).1))) := by
    have : AffineSpace.homOfVector (V.ι ≫ sB)
        (fun a : ULift.{u} (Fin r') => V.topIso.inv.hom (u (σ a.down).1)) =
        AffineSpace.homOfVector (V.ι ≫ sB)
          (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down)) ≫
        AffineSpace.reindex ι' (Spec (.of k)) := by
      apply AffineSpace.hom_ext
      · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.reindex_over,
          AffineSpace.homOfVector_over]
      · intro i
        rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
          AffineSpace.homOfVector_appTop_coord]
    rw [this]
    haveI := aux_smooth_reindex ι' hι' (Spec (.of k))
    infer_instance
  have hWsm : Smooth (AffineSpace.homOfVector (W.ι ≫ sB)
      (fun a : ULift.{u} (Fin r') => W.topIso.inv.hom
        (B.presheaf.map (homOfLE hWV).op (u (σ a.down).1)))) := by
    refine Helpers_lem_tsr_snc_chart_exists.smooth_homOfVector_restrict sB V W hWV ⊤
      (fun _ => trivial) (σ := ULift.{u} (Fin r')) (fun a => u (σ a.down).1) ?_
    infer_instance
  have hWsm' := MMP.smooth_toSpecΓ_comp_eval₂ (W.ι ≫ sB) _ hWsm
  have hVsupp : V.ι.base ⁻¹' (D.supp : Set B) = V.toScheme.zeroLocus
      {∏ i : ULift.{u} (Fin r), V.topIso.inv.hom (u i.down)} := by
    have h1 := congrArg (fun J : V.toScheme.IdealSheafData => (J.support : Set V.toScheme))
      hV.comap_monoidToricBoundary
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage] at h1
    have h3 := preimage_support_monoidToricBoundary (V.ι ≫ sB)
      (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down))
    have h4 : ((Mori.DivisorWithCoeffs.suppIdeal D).support : Set B) = D.supp := by
      rw [Mori.DivisorWithCoeffs.suppIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact (congrArg (fun s : Set B => V.ι.base ⁻¹' s) h4.symm).trans (h1.symm.trans h3)
  have hsupp : W.ι.base ⁻¹' (D.supp : Set B) = W.toScheme.zeroLocus
      {∏ i : ULift.{u} (Fin r'), W.topIso.inv.hom
        (B.presheaf.map (homOfLE hWV).op (u (σ i.down).1))} := by
    ext y
    have hy1 : y.1 ∈ V := hWV y.2
    have hL : y ∈ W.ι.base ⁻¹' (D.supp : Set B) ↔
        ¬ ∀ i : Fin r, y.1 ∈ B.basicOpen (u i) := by
      have h2 : y ∈ W.ι.base ⁻¹' (D.supp : Set B) ↔
          (⟨y.1, hy1⟩ : V.toScheme) ∈ V.ι.base ⁻¹' (D.supp : Set B) := Iff.rfl
      refine (h2.trans ((Set.ext_iff.mp hVsupp ⟨y.1, hy1⟩).trans
        (aux_mem_zeroLocus_prod_ulift (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down))
          ⟨y.1, hy1⟩))).trans (not_congr (forall_congr' fun i => ?_))
      exact aux_mem_basicOpen_topIso_inv V (u i) ⟨y.1, hy1⟩
    have hR : ∀ i : Fin r', y ∈ W.toScheme.basicOpen (W.topIso.inv.hom
        (B.presheaf.map (homOfLE hWV).op (u (σ i).1))) ↔ y.1 ∈ B.basicOpen (u (σ i).1) :=
      fun i => by
        rw [aux_mem_basicOpen_topIso_inv W _ y, Scheme.basicOpen_res]
        exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
    rw [hL, aux_mem_zeroLocus_prod_ulift]
    refine not_congr ⟨fun h i => (hR i).2 (h _), fun h i => ?_⟩
    by_cases hi : i ∈ J₀
    · exact hWb i hi y.2
    · simpa using (hR (σ.symm ⟨i, hi⟩)).1 (h _)
  haveI : Smooth W.ι := inferInstance
  haveI := hWsm'
  exact ⟨hb', hWsm', comap_monoidToricBoundary_eq_suppIdeal W.ι (W.ι ≫ sB) _ D hsupp⟩

/-- **Restricting a base chart to the complement of some coordinate hyperplanes.** Let `(V, u)`
be a base chart of `(B, D)`, `J₀ ⊆ Fin r`, `σ : Fin r' ≃ {i // i ∉ J₀}` and
`V' = V ⊓ ⨅_{j ∈ J₀} D(u_j)`. Then `(V', u_{σ(1)}|_{V'}, …, u_{σ(r')}|_{V'})` is a base chart at
every point of `V'`. Moreover, if `θ : ℕ^r → G` is a monoid homomorphism with
`J₀ = {j : θ(e_j) ∈ G^×}` and `c ≥ 0`, then the projection `pr_V : V ×_{𝔸^r} 𝔸_G × 𝔸^c ⟶ B` maps
every point into `V'`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_base_chart"]
public theorem IsBaseChart.isBaseChart_inf_iInf_basicOpen_and_mem {k : Type u} [Field k]
    {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens}
    {r : ℕ} {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB D b V u) (J₀ : Set (Fin r)) {r' : ℕ}
    (σ : Fin r' ≃ {i : Fin r // i ∉ J₀}) :
    -- the open `V' = V ∖ ⋃_{j ∈ J₀} V(u_j)`
    let V' : B.Opens := V ⊓ ⨅ (j : Fin r) (_ : j ∈ J₀), B.basicOpen (u j)
    (∀ b' ∈ V', IsBaseChart sB D b' V'
      (fun i ↦ B.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op (u (σ i).1))) ∧
    ∀ (G : Type u) [AddCommMonoid G] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ G),
      J₀ = {j | IsAddUnit (θ (Finsupp.single (ULift.up j) 1))} → ∀ c : ℕ,
      -- the morphism `u : V ⟶ 𝔸^r`
      let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
        V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
      -- the morphism `𝔸_G ⟶ 𝔸^r` induced by `θ`
      let cθ : Spec (.of (AddMonoidAlgebra k G)) ⟶
          Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
      -- the projection `pr_V : M_G = V ×_{𝔸^r} 𝔸_G × 𝔸^c ⟶ V ⊆ B`
      let prV : 𝔸(ULift.{u} (Fin c); pullback a cθ) ⟶ B :=
        (𝔸(ULift.{u} (Fin c); pullback a cθ) ↘ pullback a cθ) ≫ pullback.fst a cθ ≫ V.ι
      ∀ y : 𝔸(ULift.{u} (Fin c); pullback a cθ), prV y ∈ V' := by
  intro V'
  refine ⟨fun b' hb' => isBaseChart_restrict_aux hV J₀ σ b' hb', ?_⟩
  intro G _ θ hJ c a cθ prV y
  have hmemiInf : ∀ {ι : Type} [Finite ι] (s : ι → B.Opens) (x : B),
      x ∈ (⨅ i, s i) ↔ ∀ i, x ∈ s i := by
    intro ι _ s x
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
    simp
  have hA : ∀ j : Fin r, a.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k
      (ULift.{u} (Fin r) →₀ ℕ)))).inv (MvPolynomial.X ⟨j⟩)) = V.topIso.inv (u j) := by
    intro j
    refine (appTop_toSpecΓ_comp_specMap V.toScheme _ (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down))) _).trans ?_
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hB : ∀ j ∈ J₀, IsUnit (cθ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k
      (ULift.{u} (Fin r) →₀ ℕ)))).inv (MvPolynomial.X ⟨j⟩))) := by
    intro j hj
    rw [hJ] at hj
    exact isUnit_appTop_mapDomain_single (k := k) (ULift.{u} (Fin r) →₀ ℕ) θ
      (Finsupp.single ⟨j⟩ 1) hj
  have key : ∀ (q : ↥(pullback a cθ)), ∀ j ∈ J₀,
      (pullback.fst a cθ).base q ∈ V.toScheme.basicOpen (V.topIso.inv (u j)) := by
    intro q j hj
    have h1 : (pullback.fst a cθ).appTop (V.topIso.inv (u j)) =
        (pullback.snd a cθ).appTop (cθ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k
      (ULift.{u} (Fin r) →₀ ℕ)))).inv (MvPolynomial.X ⟨j⟩))) := by
      rw [← hA j]
      have e : (pullback.fst a cθ ≫ a).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k
          (ULift.{u} (Fin r) →₀ ℕ)))).inv (MvPolynomial.X ⟨j⟩)) =
          (pullback.snd a cθ ≫ cθ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k
          (ULift.{u} (Fin r) →₀ ℕ)))).inv (MvPolynomial.X ⟨j⟩)) := by
        rw [pullback.condition]
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        CommRingCat.comp_apply] at e
      exact e
    have h2 : IsUnit ((pullback.fst a cθ).appTop (V.topIso.inv (u j))) := by
      rw [h1]; exact (hB j hj).map _
    have h3 : q ∈ (pullback.fst a cθ) ⁻¹ᵁ V.toScheme.basicOpen (V.topIso.inv (u j)) := by
      rw [Scheme.preimage_basicOpen]
      change q ∈ Scheme.basicOpen _ ((pullback.fst a cθ).appTop (V.topIso.inv (u j)))
      rw [Scheme.basicOpen_of_isUnit _ h2]
      trivial
    exact h3
  refine ⟨(((pullback.fst a cθ).base ((𝔸(ULift.{u} (Fin c); pullback a cθ) ↘ pullback a cθ).base
    y))).2, ?_⟩
  rw [SetLike.mem_coe, hmemiInf]
  intro j
  by_cases hj : j ∈ J₀
  · rw [iInf_pos hj]
    exact (aux_mem_basicOpen_topIso_inv V (u j) _).1 (key _ j hj)
  · rw [iInf_neg hj]; trivial

end MMP
