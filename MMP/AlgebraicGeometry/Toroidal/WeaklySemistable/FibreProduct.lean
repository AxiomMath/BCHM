module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Prod
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.BaseChange

/-!
# Fibre products of weakly semistable morphisms

Let `(B, D_B)` be an snc pair and `f_a : X_a → B` weakly semistable over `(B, D_B)` for
`a = 1, 2`, with `X_a` a normal variety. Then every connected component `Z` of `X₁ ×_B X₂` is a
normal variety, and the composite `Z → X₁ ×_B X₂ → X₁ → B` is weakly semistable over `(B, D_B)`.

The proof writes `X₁ ×_B X₂` as the base change of `f₁ × f₂ : X₁ ×_k X₂ → B ×_k B` along the
diagonal `Δ : B → B ×_k B`. The product is weakly semistable over the product snc pair, and
`Δ⁻¹` of the support of the product divisor is `Supp D_B`, so base change applies.

## Main results

* `IsWeaklySemistable.connectedComponent_fibreProduct`: every connected component of
  `X₁ ×_B X₂` is a normal variety, weakly semistable over `(B, D_B)`.

## Implementation notes

* The base field is an algebraically closed field `k` of characteristic zero, in place of `ℂ`,
  as for the base change theorem `IsWeaklySemistable.connectedComponent_pullback`.
* A connected component of `X₁ ×_B X₂` is an open subscheme `Z` whose underlying set is
  `connectedComponent z` for some point `z`; connected components of the locally noetherian
  scheme `X₁ ×_B X₂` are open.
* A weakly semistable morphism in the sense of `IsWeaklySemistable` is, in [Abramovich–Karu], a
  morphism from a normal variety. The normality of `X₁` and `X₂` is therefore a hypothesis, and
  the normality of the components `Z` is part of the conclusion.
* The morphism `Z → B` is taken through the first projection; it equals the one through the
  second projection by `CategoryTheory.Limits.pullback.condition`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

private lemma isNormal_of_etale_pullback {Y S V W : Scheme.{u}} [IsNormal Y] (T : Y ⟶ S)
    (Zm : V ⟶ S) [Smooth Zm] (c : W ⟶ pullback T Zm) [Etale c] : IsNormal W := by
  haveI : Smooth (pullback.fst T Zm) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback T Zm).flip ‹_›
  haveI : IsNormal (pullback T Zm) := isNormal_of_smooth (pullback.fst T Zm)
  exact isNormal_of_etale c

/-- The source of a weakly semistable morphism from a variety is normal: it is covered by the
images of étale morphisms from schemes étale over `X_σ ×_{𝔸^n} V`. -/
private lemma isNormal_of_isWeaklySemistable {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hX : AlgebraicGeometry.IsVariety k (f ≫ sB)) (h : IsWeaklySemistable sB DB f) :
    IsNormal X := by
  haveI := hX.toLocallyOfFiniteType
  refine isNormal_of_forall_exists_flat fun y => ?_
  obtain ⟨x, hxy, hxc⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (f ≫ sB)
    (closure ({y} : Set X)) isClosed_closure ⟨y, subset_closure rfl⟩
  obtain ⟨c, -⟩ := h x hxc
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  haveI := c.isSNCChart.smooth
  haveI := c.etale_c
  haveI : Etale c.q := c.isSNCChart.etale
  haveI := c.etale_p
  haveI : Etale (c.p ≫ pullback.fst f c.q) := inferInstance
  haveI : IsNormal (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id
      c.isRationalPolyhedral c.salient
  have hW : IsNormal c.W := isNormal_of_etale_pullback _ _ c.c
  haveI : UniversallyOpen (c.p ≫ pullback.fst f c.q) :=
    UniversallyOpen.of_flat (c.p ≫ pullback.fst f c.q)
  refine ⟨c.W, c.p ≫ pullback.fst f c.q, inferInstance, hW, ?_⟩
  exact (specializes_iff_mem_closure.mpr hxy).mem_open
    (Scheme.Hom.isOpenMap (c.p ≫ pullback.fst f c.q)).isOpen_range ⟨c.w, c.fst_apply⟩

/-- Normal variety and weak semistability transfer along an isomorphism of the source. -/
private lemma transport_iso {k : Type u} [Field k] {Y Y' B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (g : Y ⟶ Y') [IsIso g] (h : Y' ⟶ B)
    (hv : IsNormalVariety k (h ≫ sB)) (hws : IsWeaklySemistable sB DB h) :
    IsNormalVariety k (g ≫ h ≫ sB) ∧ IsWeaklySemistable sB DB (g ≫ h) := by
  obtain ⟨hvar', hnorm'⟩ := hv
  haveI := hvar'.toLocallyOfFiniteType
  haveI := hvar'.toQuasiCompact
  haveI := hvar'.toIsSeparated
  haveI : IsIntegral Y' := hvar'.toIsIntegral
  haveI : Nonempty Y := ⟨(inv g).base (Nonempty.some inferInstance)⟩
  haveI : IsIntegral Y := isIntegral_of_isOpenImmersion g
  haveI := hnorm'
  have hvar : AlgebraicGeometry.IsVariety k (g ≫ h ≫ sB) :=
    (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  haveI hnY : IsNormal Y := isNormal_of_etale g
  have hvar2 : AlgebraicGeometry.IsVariety k ((g ≫ h) ≫ sB) := by
    rwa [Category.assoc]
  refine ⟨⟨hvar, hnY⟩, ?_⟩
  refine (isWeaklySemistable_of_forall_weaklySemistablePrechart (DB := DB) hvar2 ?_).2.2
  intro x hx
  haveI : LocallyOfFiniteType (g ≫ h ≫ sB) := hvar.toLocallyOfFiniteType
  have hgx : IsClosed ({g.base x} : Set Y') :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (g ≫ h ≫ sB) (h ≫ sB) g rfl x hx
  obtain ⟨c, hc⟩ := hws (g.base x) hgx
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  let m : pullback h c.q ⟶ pullback (g ≫ h) c.q :=
    pullback.lift (pullback.fst h c.q ≫ inv g) (pullback.snd h c.q)
      (by simp [pullback.condition])
  haveI : IsIso m :=
    ⟨pullback.lift (pullback.fst (g ≫ h) c.q ≫ g) (pullback.snd (g ≫ h) c.q)
      (by simp [pullback.condition]), by ext <;> simp [m], by ext <;> simp [m]⟩
  haveI := c.etale_p
  haveI : Etale (c.p ≫ m) := inferInstance
  have hmfst : m ≫ pullback.fst (g ≫ h) c.q = pullback.fst h c.q ≫ inv g := by simp [m]
  have hmsnd : m ≫ pullback.snd (g ≫ h) c.q = pullback.snd h c.q := by simp [m]
  refine ⟨{
    V := c.V, q := c.q, b' := c.b', n := c.n, z := c.z, i := c.i, isSNCChart := c.isSNCChart,
    N := c.N, addCommGroup := c.addCommGroup, free := c.free, finite := c.finite, σ := c.σ,
    isRationalPolyhedral := c.isRationalPolyhedral, salient := c.salient, φ := c.φ,
    mapsTo := c.mapsTo, isWeaklySemistable := hc, W := c.W, p := c.p ≫ m, etale_p := inferInstance,
    w := c.w, fst_apply := ?_, snd_apply := ?_, isVariety := ?_, c := c.c, etale_c := c.etale_c,
    c_snd := ?_ }⟩
  · show ((c.p ≫ m) ≫ pullback.fst (g ≫ h) c.q).base c.w = x
    rw [Category.assoc, hmfst]
    have h1 : (c.p ≫ pullback.fst h c.q).base c.w = g.base x := c.fst_apply
    change (inv g).base ((c.p ≫ pullback.fst h c.q).base c.w) = x
    rw [h1]
    change (g ≫ inv g).base x = x
    rw [IsIso.hom_inv_id]
    rfl
  · show ((c.p ≫ m) ≫ pullback.snd (g ≫ h) c.q).base c.w = c.b'
    rw [Category.assoc, hmsnd]; exact c.snd_apply
  · have : (c.p ≫ m) ≫ pullback.snd (g ≫ h) c.q ≫ c.q ≫ sB =
        c.p ≫ pullback.snd h c.q ≫ c.q ≫ sB := by
      rw [Category.assoc, ← Category.assoc m, hmsnd]
    rw [this]; exact c.isVariety
  · exact c.c_snd.trans (by rw [Category.assoc c.p m, hmsnd])

private lemma preimage_connectedComponent_homeomorph {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) (z : β) :
    h ⁻¹' connectedComponent z = connectedComponent (h.symm z) := by
  apply subset_antisymm
  · intro x hx
    exact h.symm.continuous.image_connectedComponent_subset z ⟨h x, hx, by simp⟩
  · intro x hx
    simpa using h.continuous.image_connectedComponent_subset (h.symm z) ⟨x, hx, rfl⟩

private lemma mem_supp_sum_single_iff {B₁ B₂ B : Scheme.{u}} (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B) (x : B) (D : Divisor B)
    (hD : D = (∑ E ∈ D₁.support, Finsupp.single (E₁ E) (1 : ℤ)) +
        ∑ E ∈ D₂.support, Finsupp.single (E₂ E) (1 : ℤ))
    (hx : x ∈ D.supp) :
    (∃ E ∈ D₁.support, x ∈ (E₁ E).support) ∨ ∃ E ∈ D₂.support, x ∈ (E₂ E).support := by
  classical
  obtain ⟨T, hT, hxT⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp hx
  by_contra hcon
  push Not at hcon
  apply hT
  show D T = 0
  rw [hD, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.finset_sum_apply,
    Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro E hE
    rw [Finsupp.single_apply]
    have : E₂ E ≠ T := fun h => hcon.2 E hE (h ▸ hxT)
    simp [this]
  · intro E hE
    rw [Finsupp.single_apply]
    have : E₁ E ≠ T := fun h => hcon.1 E hE (h ▸ hxT)
    simp [this]

/-- **Fibre products of weakly semistable morphisms.** Let `(B, D_B)` be an snc pair over an
algebraically closed field of characteristic zero, and `f₁ : X₁ ⟶ B`, `f₂ : X₂ ⟶ B` weakly
semistable over `(B, D_B)` with `X₁`, `X₂` normal varieties. Then every connected component `Z`
of `X₁ ×_B X₂` is a normal variety and `Z → X₁ ×_B X₂ → B` is weakly semistable over
`(B, D_B)`. -/
@[mmp "thm_tsr_ws_fibre_product"]
public theorem IsWeaklySemistable.connectedComponent_fibreProduct {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X₁ X₂ B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Divisor B} (hB : IsSNCPair sB DB) {f₁ : X₁ ⟶ B} {f₂ : X₂ ⟶ B}
    (hX₁ : IsNormalVariety k (f₁ ≫ sB)) (hX₂ : IsNormalVariety k (f₂ ≫ sB))
    (hf₁ : IsWeaklySemistable sB DB f₁) (hf₂ : IsWeaklySemistable sB DB f₂)
    (Z : (pullback f₁ f₂).Opens)
    (hZ : ∃ z : (pullback f₁ f₂ : Scheme.{u}),
      (Z : Set (pullback f₁ f₂ : Scheme.{u})) = connectedComponent z) :
    IsNormalVariety k (Z.ι ≫ pullback.fst f₁ f₂ ≫ f₁ ≫ sB) ∧
      IsWeaklySemistable sB DB (Z.ι ≫ pullback.fst f₁ f₂ ≫ f₁) := by
  classical
  haveI hv₁ : AlgebraicGeometry.IsVariety k (f₁ ≫ sB) := hX₁.1
  haveI hv₂ : AlgebraicGeometry.IsVariety k (f₂ ≫ sB) := hX₂.1
  obtain ⟨E₁, E₂, hE₁, hE₂, hsnc⟩ := IsSNCPair.prod hB hB
  have hws := IsWeaklySemistable.prod hB hB hf₁ hf₂ E₁ E₂ hE₁ hE₂
  have hvar : AlgebraicGeometry.IsVariety k
      (pullback.map (f₁ ≫ sB) (f₂ ≫ sB) sB sB f₁ f₂ (𝟙 _) (by simp) (by simp) ≫
        pullback.fst sB sB ≫ sB) := by
    have : pullback.map (f₁ ≫ sB) (f₂ ≫ sB) sB sB f₁ f₂ (𝟙 _) (by simp) (by simp) ≫
        pullback.fst sB sB ≫ sB = pullback.fst (f₁ ≫ sB) (f₂ ≫ sB) ≫ f₁ ≫ sB := by simp
    rw [this]
    exact isVariety_pullback_of_isAlgClosed k _ _
  have hnorm := isNormal_of_isWeaklySemistable hvar hws
  have hP := pullback_map_diagonal_isPullback f₁ f₂ sB
  let e := hP.flip.isoPullback
  have he2 : e.hom ≫ pullback.snd _ _ = pullback.fst f₁ f₂ ≫ f₁ := hP.flip.isoPullback_hom_snd
  obtain ⟨z, hz⟩ := hZ
  have hZ' : ∃ z' : (pullback (pullback.map (f₁ ≫ sB) (f₂ ≫ sB) sB sB f₁ f₂ (𝟙 _) (by simp)
      (by simp)) (pullback.diagonal sB) : Scheme.{u}),
      ((e.inv ⁻¹ᵁ Z : (pullback (pullback.map (f₁ ≫ sB) (f₂ ≫ sB) sB sB f₁ f₂ (𝟙 _) (by simp)
      (by simp)) (pullback.diagonal sB)).Opens) : Set _) = connectedComponent z' :=
    ⟨e.inv.homeomorph.symm z, by
      show e.inv.base ⁻¹' (Z : Set _) = _
      rw [hz]
      exact preimage_connectedComponent_homeomorph e.inv.homeomorph z⟩
  have hgD : (pullback.diagonal sB).base ⁻¹' ((Mori.DivisorWithCoeffs.supp
        (R := ℤ) (X := pullback sB sB) ((∑ E ∈ DB.support, Finsupp.single (E₁ E) (1 : ℤ)) +
        ∑ E ∈ DB.support, Finsupp.single (E₂ E) (1 : ℤ))) : Set _) ⊆
      (DB.supp : Set B) := by
    intro b hb
    obtain (⟨E, hE, hbE⟩ | ⟨E, hE, hbE⟩) := mem_supp_sum_single_iff DB DB E₁ E₂ _ _ rfl
      (SetLike.mem_coe.mp hb)
    · have hsupp : (E₁ E).support = (pullback.fst sB sB).base ⁻¹' E.support := by
        unfold AlgebraicGeometry.PrimeDivisor.support
        rw [hE₁ E hE, Scheme.IdealSheafData.support_comap]
        rfl
      rw [hsupp] at hbE
      have : (pullback.fst sB sB).base ((pullback.diagonal sB).base b) = b := by
        change (pullback.diagonal sB ≫ pullback.fst sB sB).base b = b
        rw [pullback.diagonal_fst]; rfl
      rw [Set.mem_preimage, this] at hbE
      exact Mori.DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, Finsupp.mem_support_iff.mp hE, hbE⟩
    · have hsupp : (E₂ E).support = (pullback.snd sB sB).base ⁻¹' E.support := by
        unfold AlgebraicGeometry.PrimeDivisor.support
        rw [hE₂ E hE, Scheme.IdealSheafData.support_comap]
        rfl
      rw [hsupp] at hbE
      have : (pullback.snd sB sB).base ((pullback.diagonal sB).base b) = b := by
        change (pullback.diagonal sB ≫ pullback.snd sB sB).base b = b
        rw [pullback.diagonal_snd]; rfl
      rw [Set.mem_preimage, this] at hbE
      exact Mori.DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, Finsupp.mem_support_iff.mp hE, hbE⟩
  obtain ⟨hn, hw⟩ := IsWeaklySemistable.connectedComponent_pullback hsnc hB ⟨hvar, hnorm⟩ hws
    (pullback.diagonal sB) (by simp) hgD (e.inv ⁻¹ᵁ Z) hZ'
  let r := e.inv ∣_ Z
  have hr : r ≫ Z.ι = (e.inv ⁻¹ᵁ Z).ι ≫ e.inv := morphismRestrict_ι e.inv Z
  haveI : IsIso r := inferInstance
  have key : r ≫ (Z.ι ≫ pullback.fst f₁ f₂ ≫ f₁) =
      (e.inv ⁻¹ᵁ Z).ι ≫ pullback.snd _ _ := by
    rw [← Category.assoc r Z.ι, hr, Category.assoc, ← he2, e.inv_hom_id_assoc]
  have hcomp : Z.ι ≫ pullback.fst f₁ f₂ ≫ f₁ =
      inv r ≫ ((e.inv ⁻¹ᵁ Z).ι ≫ pullback.snd _ _) := (IsIso.eq_inv_comp r).mpr key
  obtain ⟨h1, h2⟩ := transport_iso (inv r) ((e.inv ⁻¹ᵁ Z).ι ≫ pullback.snd _ _)
    (by rw [Category.assoc]; exact hn) hw
  have hc2 : Z.ι ≫ pullback.fst f₁ f₂ ≫ f₁ ≫ sB =
      inv r ≫ ((e.inv ⁻¹ᵁ Z).ι ≫ pullback.snd _ _) ≫ sB := by
    simpa only [Category.assoc] using congrArg (· ≫ sB) hcomp
  rw [hc2, hcomp]
  exact ⟨h1, h2⟩

end MMP
