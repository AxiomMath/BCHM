module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.GoodQuotient.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificBlowup
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificFamily
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAction
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphism
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.BranchesAux
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceData
public import MMP.AlgebraicGeometry.Toroidal.Torification.ActionLift
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.Charts
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.ToroidalAction
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalActionIffAutomorphisms
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.FiniteType
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift
public import MMP.AlgebraicGeometry.DiagonalizableAction.GradedPieceIdealStable
import all MMP.RingTheory.Henselian.HenselizationCotangent
import all MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphismEtaleLocal
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.HenselizationAction
import all MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothBranches
import all MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.RoofTransport
import all MMP.AlgebraicGeometry.Toroidal.Torification.SliceThroughClosedPoint
import all MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.Charts
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.EtaleNeighbourhood
import all MMP.AlgebraicGeometry.Toroidal.Torification.ActionLift
import all MMP.AlgebraicGeometry.Toroidal.Torification.CommutingGroupAction
import all MMP.AlgebraicGeometry.Toroidal.Torification.SliceDataEquivariance

/-!
# The torus action on a torific blow-up is toroidal

Let `(B, D_B)` be an SNC base over an algebraically closed field `k` of characteristic zero and
let the split torus `T = Spec k[M]` act (`IsLogAction`) on a log smooth `B`-scheme `(Z, D_Z, f)`
(`IsLogSmoothOver`), with `Z` integral and locally of finite type over `k`. Assume the action is
simple at every closed point (`IsSimpleActionAt`), every closed point has finite stabilizer
(`pointStabilizer`), and `π : Z → Y` is a good quotient (`IsGoodQuotient`). Let
`S = (l_1, …, l_k)` be a torific family (`IsTorificFamily`), `b : Z^tor → Z` the normalized
blow-up of `Z` along the torific ideal `𝓘_S` (`normalizedBlowUp`, `torificIdeal`) and `D^tor` the
torific boundary (`torificBoundary`). Let `T` act on the torific blow-up `(Z^tor, D^tor, f ∘ b)` as
an action on a log `B`-scheme, with `b` equivariant. Then the action of `T` on `Z^tor` is toroidal
(`IsToroidalActionAt`) at every closed point of `Z^tor`.

## Main results

* `IsLogSmoothOver.isToroidalActionAt_torificBlowUp`: the action of `T` on the torific blow-up is
  toroidal at every `k`-point.

## Implementation notes

* As in `IsLogSmoothOver.torificBlowUp`, the torus is `Spec k[M]` for a free `ℤ`-module `M` of
  finite rank, acting on `Z` viewed over `Spec k` through `f ≫ sB` by a `CategoryTheory.ModObj`
  structure; closed points are `k`-points. The torification theorem of Abramovich and Temkin is
  stated over `ℂ`; in `IsLogSmoothOver.isToroidalActionAt_torificBlowUp` the field `k` is any
  algebraically closed field of characteristic zero, and "of finite type" is weakened to locally
  of finite type over `k`.
* The action on `Z^tor` is a `CategoryTheory.ModObj` structure on `Z^tor` viewed over `Spec k`
  through `(b ≫ f) ≫ sB`, satisfying `IsLogAction` for the structure morphism `b ≫ f` and the
  boundary `D^tor`; equivariance of `b` is `CategoryTheory.IsModHom` for `b` as a morphism of
  `k`-schemes. An action of `T` on `Z^tor` with these properties exists and is unique by
  `IsGoodQuotient.existsUnique_torificBlowUp_action`;
  `IsLogSmoothOver.isToroidalActionAt_torificBlowUp` takes the action as data, so it applies to
  the action whatever its construction.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-! ### Algebra of henselizations -/

section Algebra

open IsLocalRing

private theorem cotangent_aux
    {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    {Ah Bh : Type*} [CommRing Ah] [IsLocalRing Ah] [Algebra A Ah]
    [IsHenselization A (ResidueField A) Ah]
    [CommRing Bh] [IsLocalRing Bh] [Algebra B Bh] [IsHenselization B (ResidueField B) Bh]
    (ψ₀ : A →+* B) [IsLocalHom ψ₀] (τ : B →+* B) [IsLocalHom τ]
    (ψ : Ah →+* Bh) (hψ : ψ.comp (algebraMap A Ah) = (algebraMap B Bh).comp ψ₀)
    (σA : Ah →+* Ah) (σB : Bh →+* Bh)
    (hσB : σB.comp (algebraMap B Bh) = (algebraMap B Bh).comp τ)
    (𝒯 : Set B) (hT : ∀ e ∈ 𝒯, e ∈ maximalIdeal B ∧ τ e = e)
    (hF1 : maximalIdeal B ≤ Ideal.span 𝒯 ⊔ Ideal.map ψ₀ (maximalIdeal A))
    (hF2 : ∀ b, τ b - b ∈ maximalIdeal B)
    (hcomm : σB.comp ψ = ψ.comp σA)
    (𝔞 : Ideal Ah) (hcot : ∀ a ∈ maximalIdeal Ah, σA a - a ∈ maximalIdeal Ah ^ 2 ⊔ 𝔞) :
    ∀ b ∈ maximalIdeal Bh, σB b - b ∈ maximalIdeal Bh ^ 2 ⊔ Ideal.map ψ 𝔞 := by
  set N := maximalIdeal Bh with hNdef
  have hN : Ideal.map (algebraMap B Bh) (maximalIdeal B) = N :=
    IsHenselization.map_maximalIdeal (L := ResidueField B)
  have hNA : Ideal.map (algebraMap A Ah) (maximalIdeal A) = maximalIdeal Ah :=
    IsHenselization.map_maximalIdeal (L := ResidueField A)
  set C : Ideal Bh := N ^ 2 ⊔ Ideal.map ψ 𝔞 with hC
  have hτm : ∀ c ∈ maximalIdeal B, τ c ∈ maximalIdeal B := fun c hc hu =>
    hc (isUnit_of_map_unit τ c hu)
  have hσN : ∀ n ∈ N, σB n ∈ N := by
    intro n hn
    rw [← hN] at hn
    have : σB n ∈ Ideal.map (algebraMap B Bh) (maximalIdeal B) := by
      refine Submodule.span_induction (p := fun n _ => σB n ∈ Ideal.map (algebraMap B Bh)
        (maximalIdeal B)) ?_ ?_ ?_ ?_ hn
      · rintro _ ⟨c, hc, rfl⟩
        have := congrArg (fun φ => φ c) hσB
        simp only [RingHom.comp_apply] at this
        rw [this]
        exact Ideal.mem_map_of_mem _ (hτm c hc)
      · simp
      · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro a b _ hb; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb
    rwa [hN] at this
  have hres : ∀ c : Bh, σB c - c ∈ N := by
    intro c
    obtain ⟨r, hr⟩ := exists_sub_mem_maximalIdeal_henselization (R := B) (Rh := Bh) c
    have e1 : σB c - c = (σB (c - algebraMap B Bh r) - (c - algebraMap B Bh r)) +
        (σB (algebraMap B Bh r) - algebraMap B Bh r) := by
      simp only [map_sub]; ring
    rw [e1]
    refine add_mem (sub_mem (hσN _ hr) hr) ?_
    have := congrArg (fun φ => φ r) hσB
    simp only [RingHom.comp_apply] at this
    rw [this, ← map_sub, ← hN]
    exact Ideal.mem_map_of_mem _ (hF2 r)
  have hN2C : N ^ 2 ≤ C := le_sup_left
  have hψm : ∀ a ∈ maximalIdeal A, algebraMap B Bh (ψ₀ a) ∈ N := fun a ha => by
    rw [← hN]
    exact Ideal.mem_map_of_mem _ (fun hu => ha (isUnit_of_map_unit ψ₀ a hu))
  have hψN : ∀ w ∈ maximalIdeal Ah, ψ w ∈ N := by
    intro w hw
    rw [← hNA] at hw
    refine Submodule.span_induction (p := fun w _ => ψ w ∈ N) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨c, hc, rfl⟩
      have := congrArg (fun φ => φ c) hψ
      simp only [RingHom.comp_apply] at this
      rw [this]
      exact hψm c hc
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro a b _ hb; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb
  have hψC : ∀ u ∈ maximalIdeal Ah ^ 2 ⊔ 𝔞, ψ u ∈ C := by
    intro u hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    refine add_mem (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hu₂))
    have h1 : ψ u₁ ∈ Ideal.map ψ (maximalIdeal Ah ^ 2) := Ideal.mem_map_of_mem _ hu₁
    rw [Ideal.map_pow] at h1
    refine Ideal.pow_right_mono ?_ 2 h1
    exact Ideal.map_le_iff_le_comap.2 fun w hw => hψN w hw
  set S : Set Bh := (algebraMap B Bh) '' 𝒯 ∪ ψ '' (maximalIdeal Ah : Set Ah) with hS
  have hgen : ∀ s ∈ S, s ∈ N ∧ σB s - s ∈ C := by
    rintro s (⟨e, he, rfl⟩ | ⟨w, hw, rfl⟩)
    · obtain ⟨he1, he2⟩ := hT e he
      refine ⟨by rw [← hN]; exact Ideal.mem_map_of_mem _ he1, ?_⟩
      have := congrArg (fun φ => φ e) hσB
      simp only [RingHom.comp_apply] at this
      rw [this, he2, sub_self]; exact zero_mem _
    · refine ⟨hψN w hw, ?_⟩
      have := congrArg (fun φ => φ w) hcomm
      simp only [RingHom.comp_apply] at this
      rw [this, ← map_sub]
      exact hψC _ (hcot w hw)
  have hspan : ∀ x ∈ Ideal.span S, x ∈ N ∧ σB x - x ∈ C := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ N ∧ σB x - x ∈ C) hgen ?_ ?_ ?_ hx
    · exact ⟨zero_mem _, by simp⟩
    · rintro a b _ _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      refine ⟨add_mem ha1 hb1, ?_⟩
      have : σB (a + b) - (a + b) = (σB a - a) + (σB b - b) := by rw [map_add]; ring
      rw [this]; exact add_mem ha2 hb2
    · rintro c a _ ⟨ha1, ha2⟩
      refine ⟨Ideal.mul_mem_left _ _ ha1, ?_⟩
      have : σB (c • a) - c • a = σB c * (σB a - a) + (σB c - c) * a := by
        simp only [smul_eq_mul, map_mul]; ring
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ _ ha2) (hN2C ?_)
      rw [pow_two]
      exact Ideal.mul_mem_mul (hres c) ha1
  intro b hb
  have hbS : b ∈ Ideal.span S := by
    rw [← hN] at hb
    have h1 := Ideal.map_mono (f := algebraMap B Bh) hF1 hb
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_map, ← hψ, ← Ideal.map_map, hNA] at h1
    have hle : Ideal.span ((algebraMap B Bh) '' 𝒯) ⊔ Ideal.map ψ (maximalIdeal Ah) ≤
        Ideal.span S :=
      sup_le (Ideal.span_mono Set.subset_union_left) (Ideal.span_mono Set.subset_union_right)
    exact hle h1
  exact (hspan b hbS).2

end Algebra

/-! ### Stalk endomorphisms -/

/-- The stalk endomorphism at a fixed point. -/
private noncomputable abbrev stalkEnd {X : Scheme.{u}} (h : X ⟶ X) (x : X) (hx : h x = x) :
    X.presheaf.stalk x →+* X.presheaf.stalk x :=
  ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap x).hom

private theorem germ_stalkCongr' {X : Scheme.{u}} {x y : X} (e : x = y) {U : X.Opens}
    (hx : x ∈ U) (hy : y ∈ U) :
    X.presheaf.germ U x hx ≫ (X.presheaf.stalkCongr (.of_eq e)).hom =
      X.presheaf.germ U y hy := by
  subst e
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl]

private theorem stalkEnd_germ {X : Scheme.{u}} (h : X ⟶ X) (x : X) (hx : h x = x)
    (s : Γ(X, ⊤)) :
    stalkEnd h x hx (X.presheaf.germ ⊤ x trivial s) =
      X.presheaf.germ ⊤ x trivial (h.appTop s) := by
  have h1 := Scheme.Hom.germ_stalkMap h ⊤ x (by trivial)
  have h2 := germ_stalkCongr' (X := X) hx.symm (U := ⊤) (x := x) (y := h x) trivial trivial
  have h3 : X.presheaf.germ ⊤ x trivial ≫ (X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫
      h.stalkMap x = h.appTop ≫ X.presheaf.germ ⊤ x trivial := by
    rw [← Category.assoc, h2]
    exact h1
  have := congrArg (fun φ => φ s) (congrArg CommRingCat.Hom.hom h3)
  simpa using this

/-- Commutation of stalk endomorphisms with the stalk map of a commuting morphism. -/
private theorem stalkEnd_comm {X X' : Scheme.{u}} (g : X' ⟶ X) (h : X ⟶ X) (h' : X' ⟶ X')
    (hcomm : h' ≫ g = g ≫ h) {x' : X'} (hx' : h' x' = x') (hx : h (g x') = g x')
    (t : X.presheaf.stalk (g x')) :
    stalkEnd h' x' hx' (g.stalkMap x' t) = g.stalkMap x' (stalkEnd h (g x') hx t) := by
  have e := congrArg CommRingCat.Hom.hom (stalkMap_compat g h h' hcomm hx' hx)
  have := congrArg (fun φ => φ t) e
  simpa using this.symm

private theorem stalkEnd_id {X : Scheme.{u}} (x : X) (hx : (𝟙 X : X ⟶ X) x = x)
    (t : X.presheaf.stalk x) : stalkEnd (𝟙 X) x hx t = t := by
  simp [stalkEnd, TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl]

private theorem isLocalHom_stalkEnd {X : Scheme.{u}} (h : X ⟶ X) (x : X) (hx : h x = x) :
    IsLocalHom (stalkEnd h x hx) := by
  unfold stalkEnd
  rw [CommRingCat.hom_comp]
  haveI : IsLocalHom (X.presheaf.stalkCongr (.of_eq hx.symm)).hom.hom :=
    isLocalHom_of_iso _
  infer_instance

/-- An endomorphism over `k` fixing a `k`-point acts trivially on the residue field. -/
private theorem stalkEnd_sub_mem {k : Type u} [Field k] {P : Scheme.{u}}
    (sP : P ⟶ Spec (.of k)) (c : Spec (.of k) ⟶ P) (hc : c ≫ sP = 𝟙 _) (g : P ⟶ P)
    (hg : g ≫ sP = sP) (hy : g (c (IsLocalRing.closedPoint k)) = c (IsLocalRing.closedPoint k))
    (b : P.presheaf.stalk (c (IsLocalRing.closedPoint k))) :
    stalkEnd g _ hy b - b ∈
      IsLocalRing.maximalIdeal (P.presheaf.stalk (c (IsLocalRing.closedPoint k))) := by
  haveI := isLocalHom_stalkEnd g _ hy
  have hsurj := residueField_map_stalkMap_surjective_of_point sP (𝟙 _) sP (by simp) c hc
  obtain ⟨tb, htb⟩ := hsurj (IsLocalRing.residue _ b)
  obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective tb
  set t' := (sP.stalkMap (c (IsLocalRing.closedPoint k))).hom t with ht'
  have h1 : b - t' ∈ IsLocalRing.maximalIdeal _ := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← htb]
    simp [ht', IsLocalRing.ResidueField.map_residue]
  have h2 : stalkEnd g _ hy t' = t' := by
    have := stalkEnd_comm sP (𝟙 _) g (by simp [hg]) hy (by simp) t
    rw [stalkEnd_id _ (by simp)] at this
    exact this
  have e : stalkEnd g _ hy b - b = (stalkEnd g _ hy (b - t') - (b - t')) := by
    rw [map_sub, h2]; ring
  rw [e]
  refine sub_mem (fun hu => h1 ?_) h1
  exact isUnit_of_map_unit (stalkEnd g _ hy) _ hu

/-! ### Morphisms out of the spectrum of a local ring -/

private theorem hom_ext_spec_appTop {Q R : CommRingCat.{u}} (u v : Spec Q ⟶ Spec R)
    (h : u.appTop = v.appTop) : u = v := by
  have key : ∀ w : Spec Q ⟶ Spec R, Spec.preimage w =
      (Scheme.ΓSpecIso R).inv ≫ w.appTop ≫ (Scheme.ΓSpecIso Q).hom := by
    intro w
    have h1 := Scheme.ΓSpecIso_naturality (Spec.preimage w)
    rw [Spec.map_preimage] at h1
    rw [h1, Iso.inv_hom_id_assoc]
  rw [← Spec.map_preimage u, ← Spec.map_preimage v, key u, key v, h]

section Alpha

variable {P : Scheme.{u}} (y : P) {Q : CommRingCat.{u}} [IsLocalRing Q]
  (π : P.presheaf.stalk y ⟶ Q) [IsLocalHom π.hom]

/-- The morphism `Spec Q ⟶ P` through the stalk at `y`. -/
private noncomputable def alphaMor : Spec Q ⟶ P := Spec.map π ≫ P.fromSpecStalk y

private theorem alphaMor_closedPoint : alphaMor y π (IsLocalRing.closedPoint Q) = y := by
  show (P.fromSpecStalk y) ((Spec.map π) (IsLocalRing.closedPoint Q)) = y
  rw [Spec_closedPoint]
  exact Scheme.fromSpecStalk_closedPoint

private theorem stalkCongr_stalkClosedPointTo_alphaMor :
    (P.presheaf.stalkCongr (.of_eq (alphaMor_closedPoint y π).symm)).hom ≫
      Scheme.stalkClosedPointTo (alphaMor y π) = π := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
  rw [← Category.assoc, germ_stalkCongr' (X := P) (alphaMor_closedPoint y π).symm hU
    (by rw [alphaMor_closedPoint]; exact hU)]
  exact Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk π U _

end Alpha

private theorem stalkClosedPointTo_congr {X : Scheme.{u}} {Q : CommRingCat.{u}} [IsLocalRing Q]
    (f g : Spec Q ⟶ X) (h : f = g) :
    Scheme.stalkClosedPointTo f =
      (X.presheaf.stalkCongr (.of_eq (by rw [h]))).hom ≫ Scheme.stalkClosedPointTo g := by
  subst h
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl]

private theorem stalkEnd_stalkClosedPointTo {X : Scheme.{u}} {Q : CommRingCat.{u}}
    [IsLocalRing Q] (f : Spec Q ⟶ X) (r : X ⟶ X) (hr : f ≫ r = f)
    (hrx : r (f (IsLocalRing.closedPoint Q)) = f (IsLocalRing.closedPoint Q)) :
    (X.presheaf.stalkCongr (.of_eq hrx.symm)).hom ≫ r.stalkMap _ ≫ Scheme.stalkClosedPointTo f =
      Scheme.stalkClosedPointTo f := by
  have h1 := Scheme.stalkClosedPointTo_comp f r
  have h2 := stalkClosedPointTo_congr (f ≫ r) f hr
  rw [← h1, h2]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ Scheme.stalkClosedPointTo f)
    (X.presheaf.stalkCongr (.of_eq hrx.symm)).hom_inv_id).trans (Category.id_comp _)

private theorem stalkEnd_stalkCongr {X : Scheme.{u}} (r : X ⟶ X) {x x' : X} (e : x = x')
    (hx : r x = x) (hx' : r x' = x') (s : X.presheaf.stalk x) :
    (X.presheaf.stalkCongr (.of_eq e)).hom (stalkEnd r x hx s) =
      stalkEnd r x' hx' ((X.presheaf.stalkCongr (.of_eq e)).hom s) := by
  subst e
  simp [stalkEnd, TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl]

section Alpha2

variable {P : Scheme.{u}} (y : P) {Q : CommRingCat.{u}} [IsLocalRing Q]
  (π : P.presheaf.stalk y ⟶ Q) [IsLocalHom π.hom]

private theorem alphaMor_stalkEnd (r : P ⟶ P) (hr : alphaMor y π ≫ r = alphaMor y π)
    (hry : r y = y) (b : P.presheaf.stalk y) : π (stalkEnd r y hry b) = π b := by
  have hrx : r (alphaMor y π (IsLocalRing.closedPoint Q)) =
      alphaMor y π (IsLocalRing.closedPoint Q) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun φ => φ (IsLocalRing.closedPoint Q)) hr)
  have hA := stalkCongr_stalkClosedPointTo_alphaMor y π
  have hB := stalkEnd_stalkClosedPointTo (alphaMor y π) r hr hrx
  have e := (alphaMor_closedPoint y π).symm
  have h1 : π (stalkEnd r y hry b) = Scheme.stalkClosedPointTo (alphaMor y π)
      ((P.presheaf.stalkCongr (.of_eq e)).hom (stalkEnd r y hry b)) :=
    (congrArg (fun φ => φ (stalkEnd r y hry b)) (congrArg CommRingCat.Hom.hom hA)).symm
  have h2 : π b = Scheme.stalkClosedPointTo (alphaMor y π)
      ((P.presheaf.stalkCongr (.of_eq e)).hom b) :=
    (congrArg (fun φ => φ b) (congrArg CommRingCat.Hom.hom hA)).symm
  rw [h1, h2, stalkEnd_stalkCongr r e hry hrx]
  exact congrArg (fun φ => φ ((P.presheaf.stalkCongr (.of_eq e)).hom b))
    (congrArg CommRingCat.Hom.hom hB)

private theorem alphaMor_appTop (s : Γ(P, ⊤)) :
    (alphaMor y π).appTop s = (Scheme.ΓSpecIso Q).inv (π (P.presheaf.germ ⊤ y trivial s)) := by
  have h1 := Scheme.ΓSpecIso_inv_naturality π
  have h2 := Scheme.fromSpecStalk_appTop (X := P) (x := y)
  unfold alphaMor
  rw [Scheme.Hom.comp_appTop, h2]
  have := congrArg (fun φ => φ (P.presheaf.germ ⊤ y trivial s)) (congrArg CommRingCat.Hom.hom h1)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this ⊢
  have e3 : ∀ t, ((Spec (P.presheaf.stalk y)).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (P.presheaf.stalk y)).Opens) ≤ ⊤)).op).hom t = t := by
    intro t; simp
  rw [e3]
  exact this.symm

end Alpha2

/-! ### The maximal ideal of a product at a rational point -/

private theorem not_isUnit_of_stalkMap_eq_zero {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (t : Y.presheaf.stalk (f x)) (h : f.stalkMap x t = 0) : ¬ IsUnit t := fun hu => by
  have := hu.map (f.stalkMap x).hom
  rw [show (f.stalkMap x).hom t = 0 from h] at this
  exact not_isUnit_zero this

section F1

variable {k : Type u} [Field k]

/-- At a rational point `(x₀, y₀)` of a product `X × Y` over `k` with `X = Spec R`, the maximal
ideal of the local ring is generated by the functions of `X` vanishing at `x₀` and the maximal
ideal of `Y` at `y₀`. -/
private theorem F1 {R : CommRingCat.{u}} (a : CommRingCat.of k ⟶ R) (ε : R ⟶ CommRingCat.of k)
    (hε : a ≫ ε = 𝟙 _) {Y P : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
    (fst : P ⟶ Spec R) (snd : P ⟶ Y) (hpb : IsPullback fst snd (Spec.map a) sY)
    (b : Spec (.of k) ⟶ Y) (hb : b ≫ sY = 𝟙 _)
    (c : Spec (.of k) ⟶ P)
    (hc1 : c ≫ fst = Spec.map ε) (hc2 : c ≫ snd = b) :
    (∀ g ∈ RingHom.ker (Spec.map ε).appTop.hom,
      (fst.appTop ≫ P.presheaf.germ ⊤ (c (IsLocalRing.closedPoint k)) trivial).hom g ∈
        IsLocalRing.maximalIdeal (P.presheaf.stalk (c (IsLocalRing.closedPoint k)))) ∧
    IsLocalRing.maximalIdeal (P.presheaf.stalk (c (IsLocalRing.closedPoint k))) ≤
      Ideal.map (fst.appTop ≫
          P.presheaf.germ ⊤ (c (IsLocalRing.closedPoint k)) trivial).hom
        (RingHom.ker (Spec.map ε).appTop.hom) ⊔
      Ideal.map (snd.stalkMap (c (IsLocalRing.closedPoint k))).hom
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (snd (c (IsLocalRing.closedPoint k))))) := by
  classical
  have hcond : fst ≫ Spec.map a = snd ≫ sY := hpb.w
  have hεε : Spec.map ε ≫ Spec.map a = 𝟙 _ := by
    rw [← Spec.map_comp, hε, Spec.map_id]
  obtain ⟨ι₁, hι₁fst, hι₁snd⟩ : ∃ ι₁ : Y ⟶ P, ι₁ ≫ fst = sY ≫ Spec.map ε ∧ ι₁ ≫ snd = 𝟙 Y :=
    ⟨hpb.lift (sY ≫ Spec.map ε) (𝟙 Y) (by
      rw [Category.assoc, hεε, Category.comp_id, Category.id_comp]),
      hpb.lift_fst _ _ _, hpb.lift_snd _ _ _⟩
  have hrc : c ≫ (snd ≫ ι₁) = c := by
    apply hpb.hom_ext
    · rw [Category.assoc, Category.assoc, hι₁fst, ← Category.assoc c snd, hc2, hc1,
        ← Category.assoc b, hb, Category.id_comp]
    · rw [Category.assoc, Category.assoc, hι₁snd, Category.comp_id]
  have hry : (snd ≫ ι₁) (c (IsLocalRing.closedPoint k)) = c (IsLocalRing.closedPoint k) := by
    have := congrArg (fun φ => φ (IsLocalRing.closedPoint k)) hrc
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans this
  obtain ⟨ν, hν⟩ : ∃ ν : Γ(Spec R, ⊤) →+* P.presheaf.stalk (c (IsLocalRing.closedPoint k)),
      ν = (fst.appTop ≫ P.presheaf.germ ⊤ (c (IsLocalRing.closedPoint k)) trivial).hom :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal (P.presheaf.stalk (c (IsLocalRing.closedPoint k))),
      K = Ideal.map ν (RingHom.ker (Spec.map ε).appTop.hom) := ⟨_, rfl⟩
  rw [← hν, ← hK]
  have hKle : K ≤ IsLocalRing.maximalIdeal (P.presheaf.stalk (c (IsLocalRing.closedPoint k))) := by
    rw [hK, Ideal.map_le_iff_le_comap]
    intro g hg hu
    have h1 := Scheme.Hom.germ_stalkMap c ⊤ (IsLocalRing.closedPoint k) (by trivial)
    have h2 : (c.stalkMap (IsLocalRing.closedPoint k)).hom (ν g) = 0 := by
      have e1 := congrArg (fun φ => φ (fst.appTop g)) (congrArg CommRingCat.Hom.hom h1)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1
      have hνg : ν g = P.presheaf.germ ⊤ (c (IsLocalRing.closedPoint k)) trivial
          (fst.appTop g) := by rw [hν]; rfl
      have e2 : c.appTop (fst.appTop g) = 0 := by
        have := congrArg (fun φ => φ g) (congrArg CommRingCat.Hom.hom
          (Scheme.Hom.comp_appTop c fst))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
        rw [← this, hc1]
        exact hg
      have e3 : (CommRingCat.Hom.hom (Scheme.Hom.app c ⊤)) (fst.appTop g) = 0 := e2
      rw [hνg]
      erw [e1]
      rw [e3, map_zero]
    exact not_isUnit_of_stalkMap_eq_zero c _ _ h2 hu
  refine ⟨fun g hg => hKle (by rw [hK]; exact Ideal.mem_map_of_mem ν hg), ?_⟩
  have hK1 : K ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    (top_le_iff.1 (h ▸ hKle))
  haveI : Nontrivial (P.presheaf.stalk (c (IsLocalRing.closedPoint k)) ⧸ K) :=
    Ideal.Quotient.nontrivial_iff.mpr hK1
  haveI hQloc : IsLocalRing (P.presheaf.stalk (c (IsLocalRing.closedPoint k)) ⧸ K) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
  have hqloc : IsLocalHom (Ideal.Quotient.mk K) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y', hy'⟩ := hx.exists_right_inv
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y'
    have h1 : x * z - 1 ∈ K := by
      rw [← Ideal.Quotient.eq]
      simpa [mul_comm] using hy'
    have h2 := hKle h1
    by_contra hxu
    have h3 : x ∈ IsLocalRing.maximalIdeal _ := hxu
    have h4 : x * z ∈ IsLocalRing.maximalIdeal _ := Ideal.mul_mem_right _ _ h3
    have h5 : (1 : P.presheaf.stalk (c (IsLocalRing.closedPoint k))) ∈
        IsLocalRing.maximalIdeal _ := by
      have := sub_mem h4 h2
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h5)
  obtain ⟨π, hπ⟩ : ∃ π : P.presheaf.stalk (c (IsLocalRing.closedPoint k)) ⟶
      CommRingCat.of (P.presheaf.stalk (c (IsLocalRing.closedPoint k)) ⧸ K),
      π = CommRingCat.ofHom (Ideal.Quotient.mk K) := ⟨_, rfl⟩
  haveI hπloc : IsLocalHom π.hom := by rw [hπ]; exact hqloc
  have hπK : ∀ t : P.presheaf.stalk (c (IsLocalRing.closedPoint k)), π t = 0 ↔ t ∈ K := by
    intro t
    rw [hπ]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hεapp : ∀ t : Γ(Spec (.of k), ⊤),
      (Spec.map ε).appTop ((Spec.map a).appTop t) = t := by
    intro t
    have := congrArg (fun φ => φ t) (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.comp_appTop (Spec.map ε) (Spec.map a)))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [← this, hεε]
    rfl
  have hα_fst : alphaMor (c (IsLocalRing.closedPoint k)) π ≫ fst =
      alphaMor (c (IsLocalRing.closedPoint k)) π ≫ fst ≫ Spec.map a ≫ Spec.map ε := by
    apply hom_ext_spec_appTop
    refine CommRingCat.hom_ext (RingHom.ext fun g => ?_)
    have hL : (alphaMor (c (IsLocalRing.closedPoint k)) π ≫ fst).appTop g =
        (alphaMor (c (IsLocalRing.closedPoint k)) π).appTop (fst.appTop g) := by
      rw [Scheme.Hom.comp_appTop]; rfl
    have hR : (alphaMor (c (IsLocalRing.closedPoint k)) π ≫ fst ≫ Spec.map a ≫
        Spec.map ε).appTop g = (alphaMor (c (IsLocalRing.closedPoint k)) π).appTop
          (fst.appTop ((Spec.map a).appTop ((Spec.map ε).appTop g))) := by
      simp only [Scheme.Hom.comp_appTop]; rfl
    rw [hL, hR]
    have hmem : g - (Spec.map a).appTop ((Spec.map ε).appTop g) ∈
        RingHom.ker (Spec.map ε).appTop.hom := by
      rw [RingHom.mem_ker]
      show (Spec.map ε).appTop (g - (Spec.map a).appTop ((Spec.map ε).appTop g)) = 0
      rw [map_sub, hεapp, sub_self]
    have h0 : (alphaMor (c (IsLocalRing.closedPoint k)) π).appTop
        (fst.appTop (g - (Spec.map a).appTop ((Spec.map ε).appTop g))) = 0 := by
      rw [alphaMor_appTop]
      have : π (P.presheaf.germ ⊤ (c (IsLocalRing.closedPoint k)) trivial
          (fst.appTop (g - (Spec.map a).appTop ((Spec.map ε).appTop g)))) = 0 := by
        rw [hπK]
        rw [hK]
        have h5 := Ideal.mem_map_of_mem ν hmem
        have e : ν (g - (Spec.map a).appTop ((Spec.map ε).appTop g)) =
            P.presheaf.germ ⊤ (c (IsLocalRing.closedPoint k)) trivial
              (fst.appTop (g - (Spec.map a).appTop ((Spec.map ε).appTop g))) := by
          rw [hν]; rfl
        rw [← e]; exact h5
      rw [this, map_zero]
    rw [map_sub, map_sub] at h0
    exact sub_eq_zero.1 h0
  have hα_r : alphaMor (c (IsLocalRing.closedPoint k)) π ≫ (snd ≫ ι₁) =
      alphaMor (c (IsLocalRing.closedPoint k)) π := by
    apply hpb.hom_ext
    · calc (alphaMor (c (IsLocalRing.closedPoint k)) π ≫ snd ≫ ι₁) ≫ fst
          = alphaMor (c (IsLocalRing.closedPoint k)) π ≫ snd ≫ sY ≫ Spec.map ε := by
            simp only [Category.assoc, hι₁fst]
        _ = alphaMor (c (IsLocalRing.closedPoint k)) π ≫ (fst ≫ Spec.map a) ≫ Spec.map ε := by
            rw [hcond, Category.assoc]
        _ = alphaMor (c (IsLocalRing.closedPoint k)) π ≫ fst := by
            rw [Category.assoc, ← hα_fst]
    · simp only [Category.assoc, hι₁snd, Category.comp_id]
  have key : ∀ β : P.presheaf.stalk (c (IsLocalRing.closedPoint k)),
      β - stalkEnd (snd ≫ ι₁) _ hry β ∈ K := by
    intro β
    rw [← hπK, map_sub, alphaMor_stalkEnd _ π _ hα_r hry β, sub_self]
  intro β hβ
  have hτ : stalkEnd (snd ≫ ι₁) _ hry β = (snd.stalkMap (c (IsLocalRing.closedPoint k))).hom
      ((ι₁.stalkMap (snd (c (IsLocalRing.closedPoint k)))).hom
        ((P.presheaf.stalkCongr (.of_eq hry.symm)).hom β)) := by
    simp only [stalkEnd, Scheme.Hom.stalkMap_comp]
    rfl
  have hτm : stalkEnd (snd ≫ ι₁) _ hry β ∈
      IsLocalRing.maximalIdeal (P.presheaf.stalk (c (IsLocalRing.closedPoint k))) := by
    haveI := isLocalHom_stalkEnd (snd ≫ ι₁) _ hry
    exact fun hu => hβ (isUnit_of_map_unit _ _ hu)
  have ha₁ : (ι₁.stalkMap (snd (c (IsLocalRing.closedPoint k)))).hom
        ((P.presheaf.stalkCongr (.of_eq hry.symm)).hom β) ∈
      IsLocalRing.maximalIdeal (Y.presheaf.stalk (snd (c (IsLocalRing.closedPoint k)))) := by
    intro hu
    rw [hτ] at hτm
    exact hτm (hu.map _)
  have : β = (β - stalkEnd (snd ≫ ι₁) _ hry β) + stalkEnd (snd ≫ ι₁) _ hry β := by ring
  rw [this]
  refine Submodule.add_mem_sup (key β) ?_
  rw [hτ]
  exact Ideal.mem_map_of_mem _ ha₁

end F1

/-! ### Branches along a smooth morphism, at one chart -/

/-- The branches of `g⁻¹(D_W)_red` at `w'` are the images of the branches of `D_W` at `g w'`, as
soon as `(W, D_W, f)` has a toroidal chart at `g w'`. -/
private theorem branches_comap_radical_of_chart {k : Type u} [Field k] [IsAlgClosed k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (g : W' ⟶ W) [Smooth g]
    {w' : W'} (c : ToroidalChartOverBase sB DB f DW (g.base w'))
    (hw' : IsClosed ({w'} : Set W'))
    (Hw : Type u) [CommRing Hw] [IsLocalRing Hw] [Algebra (W.presheaf.stalk (g w')) Hw]
    [IsLocalRing.IsHenselization (W.presheaf.stalk (g w'))
      (IsLocalRing.ResidueField (W.presheaf.stalk (g w'))) Hw]
    (Hw' : Type u) [CommRing Hw'] [IsLocalRing Hw'] [Algebra (W'.presheaf.stalk w') Hw']
    [IsLocalRing.IsHenselization (W'.presheaf.stalk w')
      (IsLocalRing.ResidueField (W'.presheaf.stalk w')) Hw']
    (gh : Hw →+* Hw')
    (hgh : gh.comp (algebraMap (W.presheaf.stalk (g w')) Hw) =
      (algebraMap (W'.presheaf.stalk w') Hw').comp (g.stalkMap w').hom) :
    IdealSheafData.branches (DW.comap g).radical w' Hw' =
      Ideal.map gh '' IdealSheafData.branches DW (g w') Hw := by
  obtain ⟨n, U'', ψ'', hψ''et, hφ''et, hw'mem, -, hpr, hcomap, hprQ, -, -⟩ :=
    ToroidalChartOverBase.exists_chart_of_smooth g w' c
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := hψ''et
  haveI := hφ''et
  have hcomm : (U''.ι ≫ pullback.fst c.φ g) ≫ c.φ = (U''.ι ≫ pullback.snd c.φ g) ≫ g := by
    simp only [Category.assoc, pullback.condition]
  have hw'mem' : ∃ x'' : U'', (U''.ι ≫ pullback.snd c.φ g) x'' = w' := by
    obtain ⟨x, hx⟩ := hw'mem
    exact ⟨x, hx⟩
  exact branches_eq_image_map_abs (k := k) (R := AddMonoidAlgebra k c.Q)
    (componentIdeals k c.Q) g c.φ (U''.ι ≫ pullback.snd c.φ g) (U''.ι ≫ pullback.fst c.φ g)
    c.ψ ψ'' hcomm hprQ c.comap_eq hcomap (sW := f ≫ sB)
    (by
      have := congrArg (fun t => t ≫ sB) c.pr_comp_ψ
      simpa only [Category.assoc] using this)
    (by
      have := congrArg (fun t => t ≫ sB) hpr
      simpa only [Category.assoc] using this)
    (locallyOfFiniteType_model c.isBaseChart c.Q c.θ c.m c.ψ)
    (locallyOfFiniteType_model c.isBaseChart c.Q c.θ (c.m + n) ψ'')
    (fun m Hm _ _ _ _ => branches_model_eq c.isBaseChart c.Q c.θ c.m m Hm)
    (fun m Hm _ _ _ _ => branches_model_eq c.isBaseChart c.Q c.θ (c.m + n) m Hm)
    hw' hw'mem' Hw Hw' gh hgh

/-! ### Toroidality of `id × h` on a product with a smooth `k`-scheme -/

section Product

open MonoidalCategory CartesianMonoidalCategory

/-- The scheme `Spec R` over `Spec k`, as an object of `Over (Spec k)`. -/
private noncomputable abbrev TT (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) := (Spec (.of R)).asOver (Spec (.of k))

private theorem isToroidalEndomorphismAt_congr_point' {X : Scheme.{u}} (f : X ⟶ X)
    (D : X.IdealSheafData) {x y : X} (e : x = y) (hx : f x = x) (hy : f y = y) :
    IsToroidalEndomorphismAt f D x hx ↔ IsToroidalEndomorphismAt f D y hy := by
  subst e; exact Iff.rfl

set_option maxHeartbeats 3200000 in
/-- **Toroidality of `id × h` on a product with a smooth `k`-scheme.** Let `T = Spec R` be a
smooth `k`-scheme of finite type with a `k`-point `t₀`, and let `h` be an endomorphism of a
`k`-scheme `W`, locally of finite type, fixing the `k`-point `s` and toroidal at `s` with respect
to `D`, with `(W, D, f)` having a toroidal chart at `s`. Then `id_T × h` is toroidal at `(t₀, s)`
with respect to `(pr_W⁻¹ D)_red`. -/
private theorem isToroidalEndomorphismAt_whiskerLeft {k : Type u} [Field k] [IsAlgClosed k]
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Smooth (TT k R).hom]
    (t₀ : 𝟙_ (Over (Spec (.of k))) ⟶ TT k R)
    {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    (W : Over (Spec (.of k))) [LocallyOfFiniteType W.hom] {f : W.left ⟶ B} (hf : f ≫ sB = W.hom)
    (D : W.left.IdealSheafData) (s : 𝟙_ (Over (Spec (.of k))) ⟶ W)
    (c₀ : ToroidalChartOverBase sB DB f D (s.left (IsLocalRing.closedPoint k)))
    (h : W ⟶ W) (hsh : s ≫ h = s)
    (hsx : h.left (s.left (IsLocalRing.closedPoint k)) = s.left (IsLocalRing.closedPoint k))
    (htor : IsToroidalEndomorphismAt h.left D (s.left (IsLocalRing.closedPoint k)) hsx)
    (hy : (TT k R ◁ h).left ((lift t₀ s).left (IsLocalRing.closedPoint k)) =
      (lift t₀ s).left (IsLocalRing.closedPoint k)) :
    IsToroidalEndomorphismAt (TT k R ◁ h).left
      (D.comap (snd (TT k R) W).left).radical
      ((lift t₀ s).left (IsLocalRing.closedPoint k)) hy := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : CommRingCat.of k ⟶ CommRingCat.of R,
      a = CommRingCat.ofHom (algebraMap k R) := ⟨_, rfl⟩
  have hTa : (TT k R).hom = Spec.map a := by rw [ha]; rfl
  obtain ⟨ε, hε⟩ : ∃ ε : CommRingCat.of R ⟶ CommRingCat.of k, Spec.map ε = t₀.left :=
    ⟨Spec.preimage t₀.left, Spec.map_preimage _⟩
  have hεa : a ≫ ε = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hε, ← hTa]
    exact Over.w t₀
  have hpb : IsPullback (fst (TT k R) W).left (snd (TT k R) W).left (Spec.map a) W.hom := by
    rw [← hTa]; exact IsPullback.of_hasPullback (TT k R).hom W.hom
  have hc1 : (lift t₀ s).left ≫ (fst (TT k R) W).left = Spec.map ε := by
    rw [hε]; exact congrArg Over.Hom.left (lift_fst t₀ s)
  have hc2 : (lift t₀ s).left ≫ (snd (TT k R) W).left = s.left :=
    congrArg Over.Hom.left (lift_snd t₀ s)
  have hb : s.left ≫ W.hom = 𝟙 _ := Over.w s
  obtain ⟨hF1a, hF1b⟩ := F1 a ε hεa W.hom (fst (TT k R) W).left (snd (TT k R) W).left hpb s.left hb
    (lift t₀ s).left hc1 hc2
  have hcw : (lift t₀ s).left ≫ (TT k R ⊗ W).hom = 𝟙 _ := Over.w (lift t₀ s)
  have hgw : (TT k R ◁ h).left ≫ (TT k R ⊗ W).hom = (TT k R ⊗ W).hom := Over.w (TT k R ◁ h)
  have hcomm_snd : (TT k R ◁ h).left ≫ (snd (TT k R) W).left = (snd (TT k R) W).left ≫ h.left :=
    congrArg Over.Hom.left (whiskerLeft_snd (TT k R) h)
  have hcomm_fst : (TT k R ◁ h).left ≫ (fst (TT k R) W).left = (fst (TT k R) W).left :=
    congrArg Over.Hom.left (whiskerLeft_fst (TT k R) h)
  haveI hlftT : LocallyOfFiniteType (TT k R).hom := by
    rw [hTa, ha]
    show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  haveI hlftP : LocallyOfFiniteType (TT k R ⊗ W).hom := by
    have : (TT k R ⊗ W).hom = (snd (TT k R) W).left ≫ W.hom := (Over.w (snd (TT k R) W)).symm
    rw [this]
    haveI : LocallyOfFiniteType (snd (TT k R) W).left := by
      show LocallyOfFiniteType (pullback.snd (TT k R).hom W.hom)
      infer_instance
    infer_instance
  haveI hsmsnd : Smooth (snd (TT k R) W).left := by
    show Smooth (pullback.snd (TT k R).hom W.hom)
    infer_instance
  have hw' := isClosed_singleton_kPoint (lift t₀ s)
  have hwe : (snd (TT k R) W).left ((lift t₀ s).left (IsLocalRing.closedPoint k)) =
      s.left (IsLocalRing.closedPoint k) := by
    rw [← hc2]; rfl
  have hwx : h.left ((snd (TT k R) W).left ((lift t₀ s).left (IsLocalRing.closedPoint k))) =
      (snd (TT k R) W).left ((lift t₀ s).left (IsLocalRing.closedPoint k)) := by
    rw [hwe]; exact hsx
  have htor' := (isToroidalEndomorphismAt_congr_point' h.left D hwe.symm hsx hwx).1 htor
  have c₀' : ToroidalChartOverBase sB DB f D
      ((snd (TT k R) W).left.base ((lift t₀ s).left (IsLocalRing.closedPoint k))) := by
    have : (snd (TT k R) W).left.base ((lift t₀ s).left (IsLocalRing.closedPoint k)) =
        s.left (IsLocalRing.closedPoint k) := hwe
    rw [this]; exact c₀
  set y : (TT k R ⊗ W).left := (lift t₀ s).left (IsLocalRing.closedPoint k) with hydef
  set w : W.left := (snd (TT k R) W).left y with hwdef
  intro Rh _ _ _ _ σ hσ
  obtain ⟨Hw, _, _, _, hHw⟩ :=
    IsLocalRing.exists_isHenselization_residueField (W.left.presheaf.stalk w)
  haveI := hHw
  haveI : HenselianLocalRing Hw :=
    IsLocalRing.IsHenselization.henselian (W.left.presheaf.stalk w)
      (IsLocalRing.ResidueField (W.left.presheaf.stalk w))
  haveI : HenselianLocalRing Rh :=
    IsLocalRing.IsHenselization.henselian ((TT k R ⊗ W).left.presheaf.stalk y)
      (IsLocalRing.ResidueField ((TT k R ⊗ W).left.presheaf.stalk y))
  haveI : IsLocalHom (algebraMap (W.left.presheaf.stalk w) Hw) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField (W.left.presheaf.stalk w))
  haveI : IsLocalHom (algebraMap ((TT k R ⊗ W).left.presheaf.stalk y) Rh) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField ((TT k R ⊗ W).left.presheaf.stalk y))
  haveI hψ₀l : IsLocalHom ((snd (TT k R) W).left.stalkMap y).hom := inferInstance
  obtain ⟨ψ, hψ, hψl⟩ :=
    Helpers_lem_tzn1_qt_submanifold_branches.exists_hom_of_isHenselization
      (R := W.left.presheaf.stalk w) (Rh := Hw) (T := Rh)
      ((algebraMap ((TT k R ⊗ W).left.presheaf.stalk y) Rh).comp ((snd (TT k R) W).left.stalkMap y).hom)
  haveI := isLocalHom_stalkEnd h.left w hwx
  obtain ⟨σA, hσA, hσAl⟩ :=
    Helpers_lem_tzn1_qt_submanifold_branches.exists_hom_of_isHenselization
      (R := W.left.presheaf.stalk w) (Rh := Hw) (T := Hw)
      ((algebraMap (W.left.presheaf.stalk w) Hw).comp (stalkEnd h.left w hwx))
  haveI := isLocalHom_stalkEnd (TT k R ◁ h).left y hy
  haveI : IsLocalHom σ := by
    have hmax : IsLocalRing.maximalIdeal Rh =
        Ideal.map (algebraMap ((TT k R ⊗ W).left.presheaf.stalk y) Rh)
          (IsLocalRing.maximalIdeal ((TT k R ⊗ W).left.presheaf.stalk y)) :=
      (IsLocalRing.IsHenselization.map_maximalIdeal
        (R := (TT k R ⊗ W).left.presheaf.stalk y)
        (L := IsLocalRing.ResidueField ((TT k R ⊗ W).left.presheaf.stalk y))
        (Rh := Rh)).symm
    have key : Ideal.map σ (IsLocalRing.maximalIdeal Rh) ≤ IsLocalRing.maximalIdeal Rh := by
      rw [hmax, Ideal.map_map, hσ, ← Ideal.map_map]
      exact Ideal.map_mono (IsLocalRing.map_maximalIdeal_le (stalkEnd (TT k R ◁ h).left y hy))
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    exact key (Ideal.mem_map_of_mem σ (show a ∈ IsLocalRing.maximalIdeal Rh from hna)) ha
  have hstalk : ∀ t : W.left.presheaf.stalk w,
      stalkEnd (TT k R ◁ h).left y hy ((snd (TT k R) W).left.stalkMap y t) =
        (snd (TT k R) W).left.stalkMap y (stalkEnd h.left w hwx t) :=
    fun t => stalkEnd_comm (snd (TT k R) W).left h.left (TT k R ◁ h).left hcomm_snd hy hwx t
  have hcomm : σ.comp ψ = ψ.comp σA := by
    refine Helpers_lem_tzn1_qt_submanifold_branches.hom_ext_of_isHenselization
      (R := W.left.presheaf.stalk w) (Rh := Hw) (T := Rh)
      ((σ.comp ψ).comp (algebraMap (W.left.presheaf.stalk w) Hw))
      (σ.comp ψ) (ψ.comp σA) rfl ?_
    refine RingHom.ext fun t => ?_
    have a1 := RingHom.congr_fun hψ t
    have a2 := RingHom.congr_fun hσA t
    have a3 := RingHom.congr_fun hψ (stalkEnd h.left w hwx t)
    have a4 := RingHom.congr_fun hσ ((snd (TT k R) W).left.stalkMap y t)
    simp only [RingHom.comp_apply] at a1 a2 a3 a4 ⊢
    rw [a1, a2, a3, a4, hstalk]
  have hbr := branches_comap_radical_of_chart (sB := sB) (DB := DB) (snd (TT k R) W).left c₀' hw'
    Hw Rh ψ hψ
  obtain ⟨hbranchA, hcotA⟩ := htor' Hw σA hσA
  have hτfix : ∀ g ∈ RingHom.ker (Spec.map ε).appTop.hom,
      stalkEnd (TT k R ◁ h).left y hy
          (((fst (TT k R) W).left.appTop ≫ (TT k R ⊗ W).left.presheaf.germ ⊤ y trivial).hom g) =
        ((fst (TT k R) W).left.appTop ≫ (TT k R ⊗ W).left.presheaf.germ ⊤ y trivial).hom g := by
    intro g _
    show stalkEnd _ y hy ((TT k R ⊗ W).left.presheaf.germ ⊤ y trivial
      ((fst (TT k R) W).left.appTop g)) = (TT k R ⊗ W).left.presheaf.germ ⊤ y trivial
      ((fst (TT k R) W).left.appTop g)
    rw [stalkEnd_germ]
    congr 1
    have e := congrArg (fun φ => φ g) (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.comp_appTop (TT k R ◁ h).left (fst (TT k R) W).left))
    rw [hcomm_fst] at e
    exact e.symm
  have hF2 : ∀ b : (TT k R ⊗ W).left.presheaf.stalk y,
      stalkEnd (TT k R ◁ h).left y hy b - b ∈
        IsLocalRing.maximalIdeal ((TT k R ⊗ W).left.presheaf.stalk y) :=
    stalkEnd_sub_mem (TT k R ⊗ W).hom (lift t₀ s).left hcw (TT k R ◁ h).left hgw hy
  obtain ⟨ν, hν⟩ : ∃ ν : Γ((TT k R).left, ⊤) →+* (TT k R ⊗ W).left.presheaf.stalk y,
      ν = ((fst (TT k R) W).left.appTop ≫ (TT k R ⊗ W).left.presheaf.germ ⊤ y trivial).hom :=
    ⟨_, rfl⟩
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : W.left.presheaf.stalk w →+* (TT k R ⊗ W).left.presheaf.stalk y,
      ψ₀ = ((snd (TT k R) W).left.stalkMap y).hom := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : (TT k R ⊗ W).left.presheaf.stalk y →+*
      (TT k R ⊗ W).left.presheaf.stalk y, τ = stalkEnd (TT k R ◁ h).left y hy := ⟨_, rfl⟩
  have hψ' : ψ.comp (algebraMap (W.left.presheaf.stalk w) Hw) =
      (algebraMap ((TT k R ⊗ W).left.presheaf.stalk y) Rh).comp ψ₀ := by rw [hψ₀]; exact hψ
  have hσ' : σ.comp (algebraMap ((TT k R ⊗ W).left.presheaf.stalk y) Rh) =
      (algebraMap ((TT k R ⊗ W).left.presheaf.stalk y) Rh).comp τ := by rw [hτ]; exact hσ
  have hF1a' : ∀ g ∈ RingHom.ker (Spec.map ε).appTop.hom,
      ν g ∈ IsLocalRing.maximalIdeal ((TT k R ⊗ W).left.presheaf.stalk y) := by
    intro g hg; rw [hν]; exact hF1a g hg
  have hF1b' : IsLocalRing.maximalIdeal ((TT k R ⊗ W).left.presheaf.stalk y) ≤
      Ideal.span (ν '' ((RingHom.ker (Spec.map ε).appTop.hom : Ideal Γ(Spec (.of R), ⊤)) :
        Set Γ(Spec (.of R), ⊤))) ⊔
      Ideal.map ψ₀ (IsLocalRing.maximalIdeal (W.left.presheaf.stalk w)) := by
    rw [hν, hψ₀]; exact hF1b
  have hτfix' : ∀ g ∈ RingHom.ker (Spec.map ε).appTop.hom, τ (ν g) = ν g := by
    intro g hg; rw [hτ, hν]; exact hτfix g hg
  have hF2' : ∀ b, τ b - b ∈ IsLocalRing.maximalIdeal ((TT k R ⊗ W).left.presheaf.stalk y) := by
    intro b; rw [hτ]; exact hF2 b
  haveI hτl : IsLocalHom τ := by rw [hτ]; infer_instance
  haveI hψ₀l' : IsLocalHom ψ₀ := by rw [hψ₀]; infer_instance
  have hcomm' : σ.comp ψ = ψ.comp σA := hcomm
  have hcot := cotangent_aux ψ₀ τ ψ hψ' σA σ hσ'
    (ν '' ((RingHom.ker (Spec.map ε).appTop.hom : Ideal Γ(Spec (.of R), ⊤)) :
      Set Γ(Spec (.of R), ⊤)))
    (by rintro _ ⟨g, hg, rfl⟩; exact ⟨hF1a' g hg, hτfix' g hg⟩) hF1b' hF2' hcomm'
    (sSup (IdealSheafData.branches D w Hw)) hcotA
  refine ⟨fun 𝔮 h𝔮 => ?_, fun a ha => ?_⟩
  · rw [hbr] at h𝔮
    obtain ⟨𝔭, h𝔭, rfl⟩ := h𝔮
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, hbranchA 𝔭 h𝔭]
  · have hs : sSup (IdealSheafData.branches (D.comap (snd (TT k R) W).left).radical y Rh) =
        Ideal.map ψ (sSup (IdealSheafData.branches D w Hw)) := by
      rw [hbr, sSup_image, Ideal.map_sSup]
    rw [hs]
    exact hcot a ha

end Product

/-- A `k`-point stabilizer element fixes the point as an automorphism of `X`. -/
private lemma comp_lift_smul_of_mem_pointStabilizer' {k : Type u} [Field k]
    (G X : Over (Spec (.of k))) [GrpObj G] [ModObj G X] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hg : g ∈ pointStabilizer G X x) :
    x ≫ lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) = x := by
  rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hg
  have t : x ≫ toUnit X = 𝟙 _ := toUnit_unique _ _
  have e : x ≫ lift (toUnit X ≫ g) (𝟙 X) = lift g x := by
    rw [comp_lift, ← Category.assoc, t, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, e]
  exact hg

/-- Stability of the boundary of the slice, from that of the boundary upstairs. -/
private theorem comap_smul_eq_of_equivariant {S : Scheme.{u}} {T H W Z : Over S} [MonObj T]
    [MonObj H] [ModObj T Z] [ModObj H W] (a : T ⊗ W ⟶ Z) (ρ : H ⟶ T) (one : 𝟙_ (Over S) ⟶ T)
    (e : lift (toUnit (H ⊗ W) ≫ one) (ModObj.smul (M := H) (X := W)) ≫ a =
      lift (fst H W ≫ ρ) (lift (toUnit (H ⊗ W) ≫ one) (snd H W) ≫ a) ≫
        ModObj.smul (M := T) (X := Z))
    (DT : Z.left.IdealSheafData)
    (hDT : DT.comap (ModObj.smul (M := T) (X := Z)).left = DT.comap (snd T Z).left)
    (D₀ : W.left.IdealSheafData)
    (hDa : DT.comap a.left = D₀.comap (snd T W).left) :
    D₀.comap (ModObj.smul (M := H) (X := W)).left = D₀.comap (snd H W).left := by
  have h1 := congrArg (fun φ => DT.comap φ.left) e
  simp only [Over.comp_left] at h1
  have hu : (lift (toUnit (H ⊗ W) ≫ one) (ModObj.smul (M := H) (X := W))).left ≫
      (snd T W).left = (ModObj.smul (M := H) (X := W)).left :=
    congrArg Over.Hom.left (lift_snd _ _)
  have hv : (lift (fst H W ≫ ρ) (lift (toUnit (H ⊗ W) ≫ one) (snd H W) ≫ a)).left ≫
      (snd T Z).left = (lift (toUnit (H ⊗ W) ≫ one) (snd H W) ≫ a).left :=
    congrArg Over.Hom.left (lift_snd _ _)
  have hw : (lift (toUnit (H ⊗ W) ≫ one) (snd H W)).left ≫ (snd T W).left =
      (snd H W).left := congrArg Over.Hom.left (lift_snd _ _)
  have L : DT.comap ((lift (toUnit (H ⊗ W) ≫ one) (ModObj.smul (M := H) (X := W))).left ≫
      a.left) = D₀.comap (ModObj.smul (M := H) (X := W)).left := by
    rw [Scheme.IdealSheafData.comap_comp, hDa, ← Scheme.IdealSheafData.comap_comp, hu]
  have R : DT.comap ((lift (fst H W ≫ ρ) (lift (toUnit (H ⊗ W) ≫ one) (snd H W) ≫ a)).left ≫
      (ModObj.smul (M := T) (X := Z)).left) = D₀.comap (snd H W).left := by
    rw [Scheme.IdealSheafData.comap_comp, hDT, ← Scheme.IdealSheafData.comap_comp, hv,
      Over.comp_left, Scheme.IdealSheafData.comap_comp, hDa, ← Scheme.IdealSheafData.comap_comp, hw]
  rw [← L, ← R]
  exact h1

/-- The equivariance relation, at the generic point of `T × W`, says that `id_T × h` intertwines
the action maps. -/
private theorem whiskerLeft_comp_eq_of_equivariant {S : Scheme.{u}} {T H W Z : Over S}
    [MonObj T] [MonObj H] [ModObj T Z] [ModObj H W] (a : T ⊗ W ⟶ Z) (ρ : H ⟶ T)
    (h₀ : 𝟙_ (Over S) ⟶ H) (g : 𝟙_ (Over S) ⟶ T) (hg : h₀ ≫ ρ = g)
    (e : lift (fst T W) (lift (toUnit (T ⊗ W) ≫ h₀) (snd T W) ≫ ModObj.smul (M := H) (X := W)) ≫
        a = lift (toUnit (T ⊗ W) ≫ h₀ ≫ ρ) (lift (fst T W) (snd T W) ≫ a) ≫
          ModObj.smul (M := T) (X := Z)) :
    T ◁ (lift (toUnit W ≫ h₀) (𝟙 W) ≫ ModObj.smul (M := H) (X := W)) ≫ a =
      a ≫ (lift (toUnit Z ≫ g) (𝟙 Z) ≫ ModObj.smul (M := T) (X := Z)) := by
  have e1 : T ◁ (lift (toUnit W ≫ h₀) (𝟙 W) ≫ ModObj.smul (M := H) (X := W)) =
      lift (fst T W) (lift (toUnit (T ⊗ W) ≫ h₀) (snd T W) ≫ ModObj.smul (M := H) (X := W)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · have h1 : snd T W ≫ toUnit W ≫ h₀ = toUnit (T ⊗ W) ≫ h₀ := by
        rw [← Category.assoc, Subsingleton.elim (snd T W ≫ toUnit W) (toUnit (T ⊗ W))]
      simp only [whiskerLeft_snd, Category.assoc, lift_snd]
      rw [← Category.assoc (snd T W), comp_lift, h1, Category.comp_id]
  have e2 : lift (toUnit (T ⊗ W) ≫ h₀ ≫ ρ) (lift (fst T W) (snd T W) ≫ a) =
      a ≫ lift (toUnit Z ≫ g) (𝟙 Z) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [hg]
    · simp
  rw [e1, e, e2, Category.assoc]

section Assembly

variable {k : Type u} [Field k] [IsAlgClosed k]

set_option maxHeartbeats 3200000 in
/-- **Assembly.** Let `a : T × W → Z^tor` be an étale morphism over `k` which is equivariant for
the action of `H`, with `a⁻¹ D^tor = pr_W⁻¹ D_0`, injective on `(1, -)`, and let `x = a(1, s')`.
If the elements of `H_{s'}` are toroidal at `s'` and `(W, D_0)` has a toroidal chart at `s'`, then
every `g ∈ T_x` is toroidal at `x`. -/
private theorem toroidal_of_slice {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {Ztor W H : Over (Spec (.of k))} [GrpObj H]
    [ModObj (TT k (AddMonoidAlgebra k M)) Ztor] [ModObj H W]
    (ρ : H ⟶ TT k (AddMonoidAlgebra k M))
    (a : TT k (AddMonoidAlgebra k M) ⊗ W ⟶ Ztor) [Etale a.left] [LocallyOfFiniteType W.hom]
    (Dtor : Ztor.left.IdealSheafData) (D₀ : W.left.IdealSheafData)
    (hDa : Dtor.comap a.left = D₀.comap (snd (TT k (AddMonoidAlgebra k M)) W).left)
    (hequi : ∀ (Q : Over (Spec (.of k))) (h : Q ⟶ H) (t : Q ⟶ TT k (AddMonoidAlgebra k M))
      (s : Q ⟶ W),
      lift t (lift h s ≫ ModObj.smul (M := H) (X := W)) ≫ a =
        lift (h ≫ ρ) (lift t s ≫ a) ≫
          ModObj.smul (M := TT k (AddMonoidAlgebra k M)) (X := Ztor))
    (hinj : Function.Injective (lift (toUnit W ≫
      (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ TT k (AddMonoidAlgebra k M))) (𝟙 W) ≫ a).left)
    (s' : 𝟙_ (Over (Spec (.of k))) ⟶ W) (x : 𝟙_ (Over (Spec (.of k))) ⟶ Ztor)
    (hx : lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ TT k (AddMonoidAlgebra k M)) s' ≫ a = x)
    (hstab : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ TT k (AddMonoidAlgebra k M),
      g ∈ pointStabilizer (TT k (AddMonoidAlgebra k M)) Ztor x →
        ∃ h₀ : 𝟙_ (Over (Spec (.of k))) ⟶ H, h₀ ≫ ρ = g)
    {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W.left ⟶ B}
    (hf : f ≫ sB = W.hom)
    (c₀ : ToroidalChartOverBase sB DB f D₀ (s'.left (IsLocalRing.closedPoint k)))
    (htorH : ∀ h₀ ∈ pointStabilizer H W s', ∀ hfix,
      IsToroidalEndomorphismAt
        (lift (toUnit W ≫ h₀) (𝟙 W) ≫ ModObj.smul (M := H) (X := W)).left D₀
        (s'.left (IsLocalRing.closedPoint k)) hfix)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ TT k (AddMonoidAlgebra k M))
    (hgx : g ∈ pointStabilizer (TT k (AddMonoidAlgebra k M)) Ztor x)
    (hfix : (lift (toUnit Ztor ≫ g) (𝟙 Ztor) ≫
      ModObj.smul (M := TT k (AddMonoidAlgebra k M)) (X := Ztor)).left
        (x.left (IsLocalRing.closedPoint k)) = x.left (IsLocalRing.closedPoint k)) :
    IsToroidalEndomorphismAt (lift (toUnit Ztor ≫ g) (𝟙 Ztor) ≫
      ModObj.smul (M := TT k (AddMonoidAlgebra k M)) (X := Ztor)).left Dtor
        (x.left (IsLocalRing.closedPoint k)) hfix := by
  classical
  haveI : AddMonoid.FG M := by
    haveI : AddGroup.FG M := Module.Finite.iff_addGroup_fg.1 inferInstance
    exact AddGroup.fg_iff_addMonoid_fg.1 this
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k M) := AddMonoidAlgebra.finiteType_of_fg k M
  haveI hsm : Smooth (TT k (AddMonoidAlgebra k M)).hom := smooth_torus_hom_aux
  obtain ⟨h₀, hh₀⟩ := hstab g hgx
  let one : 𝟙_ (Over (Spec (.of k))) ⟶ TT k (AddMonoidAlgebra k M) := MonObj.one
  obtain ⟨σ, hσ⟩ : ∃ σ : W ⟶ W, σ = lift (toUnit W ≫ h₀) (𝟙 W) ≫ ModObj.smul (M := H) (X := W) :=
    ⟨_, rfl⟩
  have hs'σ : s' ≫ σ = s' := by
    have e0 := hequi (𝟙_ (Over (Spec (.of k)))) h₀ one s'
    rw [hh₀] at e0
    have hg' : lift g x ≫ ModObj.smul (M := TT k (AddMonoidAlgebra k M)) (X := Ztor) = x := by
      have := hgx
      rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at this
      exact this
    have e1 : lift h₀ s' = s' ≫ lift (toUnit W ≫ h₀) (𝟙 W) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Subsingleton.elim (s' ≫ toUnit W) (𝟙 _)]
      · simp
    have e2 : s' ≫ σ = lift h₀ s' ≫ ModObj.smul (M := H) (X := W) := by
      rw [hσ, e1, Category.assoc]
    have hpt : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ W,
        (lift (toUnit W ≫ one) (𝟙 W) ≫ a).left (t.left (IsLocalRing.closedPoint k)) =
          (lift one t ≫ a).left (IsLocalRing.closedPoint k) := by
      intro t
      have : t ≫ lift (toUnit W ≫ one) (𝟙 W) = lift one t := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [Subsingleton.elim (t ≫ toUnit W) (𝟙 _)]
        · simp
      have h1 : (lift one t ≫ a).left (IsLocalRing.closedPoint k) =
          (t ≫ (lift (toUnit W ≫ one) (𝟙 W) ≫ a)).left (IsLocalRing.closedPoint k) := by
        rw [← Category.assoc, this]
      exact h1.symm
    have e3 : lift one (s' ≫ σ) ≫ a = x := by
      rw [hx, hg'] at e0
      rw [e2]
      exact e0
    have e4 : (s' ≫ σ).left (IsLocalRing.closedPoint k) = s'.left (IsLocalRing.closedPoint k) := by
      apply hinj
      rw [hpt, hpt, e3, hx]
    have e5 : (s' ≫ σ).left = s'.left :=
      kPoint_ext W.hom _ _ (Over.w (s' ≫ σ)) (Over.w s') e4
    exact Over.OverMorphism.ext e5
  have hh₀s : h₀ ∈ pointStabilizer H W s' := by
    rw [mem_pointStabilizer_iff']
    rw [hσ] at hs'σ
    simpa only [Category.assoc] using hs'σ
  have hsx : σ.left (s'.left (IsLocalRing.closedPoint k)) = s'.left (IsLocalRing.closedPoint k) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun φ => φ.left (IsLocalRing.closedPoint k)) hs'σ)
  have htor' : IsToroidalEndomorphismAt σ.left D₀ (s'.left (IsLocalRing.closedPoint k)) hsx := by
    subst hσ; exact htorH h₀ hh₀s hsx
  have hy : (TT k (AddMonoidAlgebra k M) ◁ σ).left
      ((lift one s').left (IsLocalRing.closedPoint k)) =
      (lift one s').left (IsLocalRing.closedPoint k) := by
    have : lift one s' ≫ TT k (AddMonoidAlgebra k M) ◁ σ = lift one s' := by
      rw [lift_whiskerLeft, hs'σ]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun φ => φ.left (IsLocalRing.closedPoint k)) this)
  have hprod := isToroidalEndomorphismAt_whiskerLeft (R := AddMonoidAlgebra k M) one W hf D₀ s'
    c₀ σ hs'σ hsx htor' hy
  have e := hequi (TT k (AddMonoidAlgebra k M) ⊗ W) (toUnit (TT k (AddMonoidAlgebra k M) ⊗ W) ≫ h₀)
    (fst (TT k (AddMonoidAlgebra k M)) W) (snd (TT k (AddMonoidAlgebra k M)) W)
  have hcomm0 := whiskerLeft_comp_eq_of_equivariant a ρ h₀ g hh₀ (by
    rw [Category.assoc] at e; exact e)
  have hcomm : (TT k (AddMonoidAlgebra k M) ◁ σ).left ≫ a.left = a.left ≫
      (lift (toUnit Ztor ≫ g) (𝟙 Ztor) ≫
        ModObj.smul (M := TT k (AddMonoidAlgebra k M)) (X := Ztor)).left := by
    rw [hσ]; exact congrArg Over.Hom.left hcomm0
  haveI hlftP : LocallyOfFiniteType (TT k (AddMonoidAlgebra k M) ⊗ W).hom := by
    have : (TT k (AddMonoidAlgebra k M) ⊗ W).hom =
        (snd (TT k (AddMonoidAlgebra k M)) W).left ≫ W.hom := (Over.w (snd _ W)).symm
    rw [this]
    haveI : LocallyOfFiniteType (TT k (AddMonoidAlgebra k M)).hom := by
      show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.2 inferInstance
    haveI : LocallyOfFiniteType (snd (TT k (AddMonoidAlgebra k M)) W).left := by
      show LocallyOfFiniteType (pullback.snd (TT k (AddMonoidAlgebra k M)).hom W.hom)
      infer_instance
    infer_instance
  have hclosed := isClosed_singleton_kPoint (lift one s')
  have hiff := isToroidalEndomorphismAt_iff_of_etale (k := k) Ztor.hom
    (TT k (AddMonoidAlgebra k M) ⊗ W).hom a.left (Over.w a) Dtor ((Dtor.comap a.left).radical) rfl
    (lift (toUnit Ztor ≫ g) (𝟙 Ztor) ≫
      ModObj.smul (M := TT k (AddMonoidAlgebra k M)) (X := Ztor)).left
    (TT k (AddMonoidAlgebra k M) ◁ σ).left hcomm hclosed hy
  have hprod' : IsToroidalEndomorphismAt (TT k (AddMonoidAlgebra k M) ◁ σ).left
      (Dtor.comap a.left).radical ((lift one s').left (IsLocalRing.closedPoint k)) hy := by
    rw [hDa]; exact hprod
  have hres := hiff.1 hprod'
  have hpt : a.left ((lift one s').left (IsLocalRing.closedPoint k)) =
      x.left (IsLocalRing.closedPoint k) := by
    have := congrArg (fun φ => φ.left (IsLocalRing.closedPoint k)) hx
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans this
  exact (isToroidalEndomorphismAt_congr_point' _ Dtor hpt _ hfix).1 hres

end Assembly

/-- The toroidal charts of the torified slice, for an ideal equal to the product of the graded
pieces. -/
private theorem chart_of_eq {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u}
    [AddCommGroup N] [Finite N] {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : S ⟶ B} {DS : S.IdealSheafData} (hB : IsSNCBase sB DB) (hS : IsLogSmoothOver sB DB f DS)
    [IsAffine S]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) sB f DS)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (hz : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ z) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ z)
    (hsimple : IsSimpleActionAt ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (f ≫ sB) DS z)
    {n : ℕ} (lam : Fin n → N) (hlam : ∀ χ : N, χ ≠ 0 → ∃ j, lam j = χ)
    (J₀ : S.IdealSheafData)
    (hJ₀ : J₀ = Scheme.IdealSheafData.ofIdealTop
      (∏ j, Ideal.span (homogeneousSections (lam j) (Over.mk (f ≫ sB)) ⊤ :
        Set Γ((Over.mk (f ≫ sB)).left, ⊤))))
    (hX : ∀ U : (blowUp J₀).Opens, IsCompact (U : Set (blowUp J₀)) →
      (irreducibleComponents U).Finite)
    (s' : (blowUp J₀).normalizationScheme hX) (hs'cl : IsClosed ({s'} : Set _))
    (hs'z : (normalizedBlowUp J₀ hX).base s' = z.left (IsLocalRing.closedPoint k)) :
    Nonempty (ToroidalChartOverBase sB DB (normalizedBlowUp J₀ hX ≫ f)
      ((DS.comap (normalizedBlowUp J₀ hX) ⊓ J₀.comap (normalizedBlowUp J₀ hX)).radical) s') := by
  subst hJ₀
  exact IsSimpleActionAt.nonempty_toroidalChartOverBase_normalizedBlowUp hB hS hact z hz hsimple
    lam hlam hX s' hs'cl hs'z

/-- Toroidality of the stabilizer of a point of the torified slice, for an ideal equal to the
product of the graded pieces. -/
private theorem torif_of_eq {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u}
    [AddCommGroup N] [Finite N] {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : S ⟶ B} {DS : S.IdealSheafData} (hB : IsSNCBase sB DB) (hS : IsLogSmoothOver sB DB f DS)
    [IsAffine S]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) sB f DS)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (hz : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ z) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ z)
    (hsimple : IsSimpleActionAt ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (f ≫ sB) DS z)
    {n : ℕ} (lam : Fin n → N) (hlam : ∀ χ : N, χ ≠ 0 → ∃ j, lam j = χ)
    (J₀ : S.IdealSheafData)
    (hJ₀ : J₀ = Scheme.IdealSheafData.ofIdealTop
      (∏ j, Ideal.span (homogeneousSections (lam j) (Over.mk (f ≫ sB)) ⊤ :
        Set Γ((Over.mk (f ≫ sB)).left, ⊤))))
    (hX : ∀ U : (blowUp J₀).Opens, IsCompact (U : Set (blowUp J₀)) →
      (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB))]
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp J₀ hX) rfl :
        Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB) ⟶ Over.mk (f ≫ sB)))
    (hD : ((DS.comap (normalizedBlowUp J₀ hX) ⊓ J₀.comap (normalizedBlowUp J₀ hX)).radical).comap
        (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB))).left =
      ((DS.comap (normalizedBlowUp J₀ hX) ⊓ J₀.comap (normalizedBlowUp J₀ hX)).radical).comap
        (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB))).left)
    (s₁ : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB))
    (hs₁ : s₁ ≫ (Over.homMk (normalizedBlowUp J₀ hX) rfl :
      Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB) ⟶ Over.mk (f ≫ sB)) = z)
    (h₀ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
    (hh : h₀ ∈ pointStabilizer ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB)) s₁)
    (hfix : (lift (toUnit (Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB)) ≫ h₀)
        (𝟙 (Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB))) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB))).left
          (s₁.left (IsLocalRing.closedPoint k)) = s₁.left (IsLocalRing.closedPoint k)) :
    IsToroidalEndomorphismAt
      (lift (toUnit (Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB)) ≫ h₀)
        (𝟙 (Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB))) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (normalizedBlowUp J₀ hX ≫ f ≫ sB))).left
      ((DS.comap (normalizedBlowUp J₀ hX) ⊓ J₀.comap (normalizedBlowUp J₀ hX)).radical)
      (s₁.left (IsLocalRing.closedPoint k)) hfix := by
  subst hJ₀
  rename_i instX
  exact @IsSimpleActionAt.isToroidalEndomorphismAt_normalizedBlowUp k _ _ _ N _ _ B S sB DB f DS
    hB hS _ _ hact z hz hsimple n lam hlam hX instX hb hD s₁ hs₁ h₀ hh

/-! ### Auxiliary statements -/

private theorem comap_torifiedIdeal_smul_aux {k : Type u} [Field k] {N : Type u}
    [AddCommGroup N] (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    {ι : Type*} [Fintype ι] (l : ι → N) :
    (Scheme.IdealSheafData.ofIdealTop (∏ i, Ideal.span (homogeneousSections (l i) X ⊤ :
        Set Γ(X.left, ⊤)) : Ideal Γ(X.left, ⊤))).comap
      (Over.Hom.left (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := X))) =
    (Scheme.IdealSheafData.ofIdealTop (∏ i, Ideal.span (homogeneousSections (l i) X ⊤ :
        Set Γ(X.left, ⊤)) : Ideal Γ(X.left, ⊤))).comap
      (Over.Hom.left (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X)) := by
  have h := map_smul_prod_span_homogeneousSections X l
  exact (comap_ofIdealTop_eq_map _ _).trans
    ((congrArg Scheme.IdealSheafData.ofIdealTop h).trans (comap_ofIdealTop_eq_map _ _).symm)

private theorem irreducibleComponents_finite_aux (k : Type u) [Field k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] (J : Y.IdealSheafData) :
    ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite :=
  fun U _ => ((finiteType_normalizedBlowUp_and_models k).1 s J).2.1 U

private theorem locallyOfFiniteType_normalizedBlowUp_aux (k : Type u) [Field k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] (J : Y.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) :
    LocallyOfFiniteType (normalizedBlowUp J hX ≫ s) := by
  have h2 := (((finiteType_normalizedBlowUp_and_models k).1 s J).2.2.1 hX).2.1
  show LocallyOfFiniteType (((blowUp J).normalization hX ≫ blowUpToBase J) ≫ s)
  rw [Category.assoc]
  exact h2

section Stage2

set_option hygiene false in
local notation "𝕋" => (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

set_option hygiene false in
local notation "𝕏" => (Over.mk (f ≫ sB) : Over (Spec (.of k)))

set_option hygiene false in
local notation "𝕓" => normalizedBlowUp (torificIdeal 𝕏 π l) hI

set_option hygiene false in
local notation "ℤt" => (Over.mk (𝕓 ≫ f ≫ sB) : Over (Spec (.of k)))

set_option hygiene false in
local notation "𝔻t" => torificBoundary 𝕏 π l hI DZ

set_option hygiene false in
local notation "𝕏₀" => (Over.mk ((j ≫ f) ≫ sB) : Over (Spec (.of k)))

set_option hygiene false in
local notation "𝕚₀" => (Over.homMk j (Category.assoc j f sB).symm : 𝕏₀ ⟶ 𝕏)

set_option hygiene false in
local notation "ℍ" =>
  (Spec (.of (AddMonoidAlgebra k (M ⧸ K)))).asOver (Spec (.of k))

set_option hygiene false in
local notation "ρ₀" =>
  (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k
    (QuotientAddGroup.mk' K)).toRingHom)).asOver (Spec (.of k))

set_option hygiene false in
local notation "𝕁" => Scheme.IdealSheafData.ofIdealTop
  (∏ i, Ideal.span (homogeneousSections
    (QuotientAddGroup.mk (l i) : M ⧸ K) 𝕏₀ ⊤ : Set Γ((𝕏₀).left, ⊤)) : Ideal Γ(S₀, ⊤))

set_option hygiene false in
local notation "𝕓₀" => normalizedBlowUp 𝕁 hI₀

set_option hygiene false in
local notation "𝕎" => (Over.mk (𝕓₀ ≫ (j ≫ f) ≫ sB) : Over (Spec (.of k)))

set_option hygiene false in
local notation "𝕓₀'" => (Over.homMk 𝕓₀ rfl : 𝕎 ⟶ 𝕏₀)

set_option maxHeartbeats 1600000 in
/-- The part of the proof of toroidality for the torific blow-up which takes place after an
equivariant étale slice has been chosen. Every ingredient of the slice (the scheme `S₀`, the
morphism `j : S₀ ⟶ Z`, the subgroup `K`, the boundary `D₀`, the étale chart `a`) is a variable. -/
private theorem toroidalAction_of_slice_data {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {B Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Z ⟶ B}
    {DZ : Z.IdealSheafData} (hB : IsSNCBase sB DB)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    {Y : Scheme.{u}} {π : Z ⟶ Y}
    {ι : Type*} [Fintype ι] {l : ι → M}
    (hI : ∀ U : (blowUp (torificIdeal (Over.mk (f ≫ sB)) π l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal (Over.mk (f ≫ sB)) π l))) →
        (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk ((normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f) ≫ sB))]
    (hact' : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB
      (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f)
      (torificBoundary (Over.mk (f ≫ sB)) π l hI DZ))
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI)
          (Category.assoc _ _ _) :
        Over.mk ((normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f) ≫ sB) ⟶
          Over.mk (f ≫ sB)))
    (x : 𝟙_ (Over (Spec (.of k))) ⟶
      Over.mk ((normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f) ≫ sB))
    {S₀ : Scheme.{u}} (j : S₀ ⟶ Z) (K : AddSubgroup M) [K.FiniteIndex]
    {D₀ : S₀.IdealSheafData} [IsAffine S₀] [UniversallyInjective j]
    (hLS : IsLogSmoothOver sB DB (j ≫ f) D₀)
    [ModObj ((Spec (.of (AddMonoidAlgebra k (M ⧸ K)))).asOver (Spec (.of k)))
      (Over.mk ((j ≫ f) ≫ sB))]
    (z₀ : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((j ≫ f) ≫ sB))
    (hequiv : ModObj.smul (M := ℍ) (X := 𝕏₀) ≫ 𝕚₀ = (ρ₀ ⊗ₘ 𝕚₀) ≫ ModObj.smul (M := 𝕋) (X := 𝕏))
    (hlog : IsLogAction ℍ sB (j ≫ f) D₀)
    (hz₀ : z₀ ≫ 𝕚₀ = x ≫ (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏))
    (hfix : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ ℍ, h ∈ pointStabilizer ℍ 𝕏₀ z₀)
    (hsimp : IsSimpleActionAt ℍ ((j ≫ f) ≫ sB) D₀ z₀)
    (hlcov : ∀ ν : M ⧸ K, ν ≠ 0 → ∃ i, (QuotientAddGroup.mk (l i) : M ⧸ K) = ν)
    (hstab : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ 𝕋,
      t ∈ pointStabilizer 𝕋 𝕏 (x ≫ (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏)) ↔
        ∃ h : 𝟙_ (Over (Spec (.of k))) ⟶ ℍ, h ≫ ρ₀ = t)
    (hI₀ : ∀ U : (blowUp 𝕁).Opens, IsCompact (U : Set (blowUp 𝕁)) →
      (irreducibleComponents U).Finite)
    (a : 𝕋 ⊗ 𝕎 ⟶ ℤt) [Etale a.left]
    (hpb : IsPullback a.left (𝕋 ◁ 𝕓₀').left 𝕓 (𝕋 ◁ 𝕚₀ ≫ ModObj.smul (M := 𝕋) (X := 𝕏)).left)
    (hDa : (𝔻t).comap a.left =
      ((D₀.comap 𝕓₀ ⊓ (𝕁).comap 𝕓₀).radical).comap (Over.Hom.left (snd 𝕋 𝕎))) :
    IsToroidalActionAt ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f) ≫ sB)
      (torificBoundary (Over.mk (f ≫ sB)) π l hI DZ) x := by
  classical
  haveI hlftB : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  letI instZ : ModObj 𝕋 ℤt := ‹ModObj 𝕋 (Over.mk ((𝕓 ≫ f) ≫ sB))›
  haveI hbm : IsModHom 𝕋 (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏) := hb
  haveI hfinq : Finite (M ⧸ K) := inferInstance
  obtain ⟨hlftS, hqcS⟩ := (finiteType_normalizedBlowUp_and_models k).2.2.1 hLS
  haveI := hlftS
  haveI := hqcS
  haveI : IsLocallyNoetherian S₀ := LocallyOfFiniteType.isLocallyNoetherian ((j ≫ f) ≫ sB)
  haveI : IsNormal S₀ := hLS.isNormal
  haveI : UniversallyInjective (𝕚₀).left := inferInstanceAs (UniversallyInjective j)
  haveI hHsm : Smooth (ℍ).hom := smooth_hom_quotient_aux (k := k) K
  haveI hlnX₀ : IsLocallyNoetherian (𝕏₀).left := inferInstanceAs (IsLocallyNoetherian S₀)
  haveI hnormX₀ : IsNormal (𝕏₀).left := inferInstanceAs (IsNormal S₀)
  have hJst := comap_torifiedIdeal_smul_aux 𝕏₀
      (fun i => (QuotientAddGroup.mk (l i) : M ⧸ K))
  obtain ⟨instS, hbm₀⟩ := (existsUnique_modObj_normalization_blowUp ℍ 𝕏₀ 𝕁 hJst hI₀).exists
  letI instS' : ModObj ℍ 𝕎 := instS
  haveI hbm₀' : IsModHom ℍ 𝕓₀' := hbm₀
  have hequi := fun (Q : Over (Spec (.of k))) (h : Q ⟶ ℍ) (t : Q ⟶ 𝕋) (s : Q ⟶ 𝕎) =>
    equivariant_of_isPullback_normalizedBlowUp_slice (torificIdeal 𝕏 π l) hI K j
      (fun i => QuotientAddGroup.mk (l i)) hequiv hI₀ a hpb Q h t s
  obtain ⟨hinj, hlift⟩ := injective_and_exists_lift_of_isPullback_smul 𝕚₀ 𝕓₀'
    (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏) a hpb
  obtain ⟨s', hs'b, hs'a⟩ := hlift (𝟙_ _) z₀ x hz₀.symm
  have hlu : lift (toUnit (𝟙_ (Over (Spec (.of k)))) ≫
      (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ 𝕋)) s' =
      lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ 𝕋) s' := by
    rw [toUnit_unit, Category.id_comp]
  have hs'a' : lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ 𝕋) s' ≫ a = x := by
    rw [← hlu]; exact hs'a
  have hDst := by
    have e := hequi (ℍ ⊗ 𝕎) (fst ℍ 𝕎)
      (toUnit (ℍ ⊗ 𝕎) ≫ (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ 𝕋)) (snd ℍ 𝕎)
    have e1 : lift (fst ℍ 𝕎) (snd ℍ 𝕎) = 𝟙 (ℍ ⊗ 𝕎) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [e1, Category.id_comp] at e
    have h2 : (𝔻t).comap (Over.Hom.left (ModObj.smul (M := 𝕋) (X := ℤt))) =
        (𝔻t).comap (Over.Hom.left (snd 𝕋 ℤt)) := hact'.comap_eq
    exact comap_smul_eq_of_equivariant a ρ₀ (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ 𝕋) e
      𝔻t h2 _ hDa
  have hz : lift (𝟙 ℍ) (toUnit ℍ ≫ z₀) ≫ ModObj.smul (M := ℍ) (X := 𝕏₀) = toUnit ℍ ≫ z₀ :=
    (fixed_iff_forall_pts (k := k) (N := M ⧸ K) (X := 𝕏₀)
      z₀).2 (fun h => comp_lift_smul_of_mem_pointStabilizer' ℍ 𝕏₀ z₀ h (hfix h))
  let lbar : Fin (Fintype.card ι) → M ⧸ K :=
    fun i => QuotientAddGroup.mk (l ((Fintype.equivFin ι).symm i))
  have hlbar : ∀ ν : M ⧸ K, ν ≠ 0 → ∃ i, lbar i = ν := by
    intro ν hν
    obtain ⟨i, hi⟩ := hlcov ν hν
    exact ⟨Fintype.equivFin ι i, by simp [lbar, hi]⟩
  have hJeq : Scheme.IdealSheafData.ofIdealTop
      (∏ m : Fin (Fintype.card ι), Ideal.span (homogeneousSections (lbar m)
        (Over.mk ((j ≫ f) ≫ sB)) ⊤ : Set Γ((Over.mk ((j ≫ f) ≫ sB)).left, ⊤))) = 𝕁 :=
    congrArg Scheme.IdealSheafData.ofIdealTop
      (Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ (fun m => rfl))
  haveI hlftS0 : LocallyOfFiniteType (𝕓₀ ≫ (j ≫ f) ≫ sB) :=
    locallyOfFiniteType_normalizedBlowUp_aux k ((j ≫ f) ≫ sB) 𝕁 hI₀
  haveI hlftS0' : LocallyOfFiniteType (𝕎).hom := hlftS0
  have hcl : IsClosed ({s'.left (IsLocalRing.closedPoint k)} : Set (𝕎).left) :=
    isClosed_singleton_kPoint s'
  have hbase : (𝕓₀).base (s'.left (IsLocalRing.closedPoint k)) =
      z₀.left (IsLocalRing.closedPoint k) :=
    congrArg (fun φ : 𝟙_ (Over (Spec (.of k))) ⟶ 𝕏₀ => φ.left (IsLocalRing.closedPoint k)) hs'b
  obtain ⟨c₀⟩ := chart_of_eq hB hLS hlog z₀ hz hsimp lbar hlbar 𝕁 hJeq.symm hI₀ _ hcl hbase
  have htorH : ∀ h₀ ∈ pointStabilizer ℍ 𝕎 s', ∀ hfix,
      IsToroidalEndomorphismAt
        (lift (toUnit 𝕎 ≫ h₀) (𝟙 𝕎) ≫ ModObj.smul (M := ℍ) (X := 𝕎)).left
        ((D₀.comap 𝕓₀ ⊓ (𝕁).comap 𝕓₀).radical) (s'.left (IsLocalRing.closedPoint k)) hfix :=
    fun h₀ hh₀ hfix => torif_of_eq hB hLS hlog z₀ hz hsimp lbar hlbar 𝕁 hJeq.symm hI₀
      hbm₀' hDst s' hs'b h₀ hh₀ hfix
  have hstab' : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ 𝕋, g ∈ pointStabilizer 𝕋 ℤt x →
      ∃ h₀ : 𝟙_ (Over (Spec (.of k))) ⟶ ℍ, h₀ ≫ ρ₀ = g := by
    intro g hgx
    refine (hstab g).1 ?_
    rw [mem_pointStabilizer_iff']
    have h1 := smul_point_comp (G := 𝕋) (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏) g
    have hfixZ := comp_lift_smul_of_mem_pointStabilizer' 𝕋 ℤt x g hgx
    calc (x ≫ (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏)) ≫ lift (toUnit 𝕏 ≫ g) (𝟙 𝕏) ≫
          ModObj.smul (M := 𝕋) (X := 𝕏)
        = x ≫ ((Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏) ≫ lift (toUnit 𝕏 ≫ g) (𝟙 𝕏) ≫
            ModObj.smul (M := 𝕋) (X := 𝕏)) := Category.assoc _ _ _
      _ = x ≫ ((lift (toUnit ℤt ≫ g) (𝟙 ℤt) ≫ ModObj.smul (M := 𝕋) (X := ℤt)) ≫
            (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏)) := congrArg (x ≫ ·) h1.symm
      _ = (x ≫ lift (toUnit ℤt ≫ g) (𝟙 ℤt) ≫ ModObj.smul (M := 𝕋) (X := ℤt)) ≫
            (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏) := (Category.assoc _ _ _).symm
      _ = x ≫ (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏) := congrArg (· ≫ (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏)) hfixZ
  rw [isToroidalActionAt_iff_forall_isToroidalEndomorphismAt]
  intro g hgx
  exact toroidal_of_slice (sB := sB) (DB := DB) (f := 𝕓₀ ≫ (j ≫ f)) ρ₀ a 𝔻t _ hDa hequi hinj s' x
    hs'a' hstab' rfl c₀ htorH g hgx _

end Stage2

section MainProof

set_option hygiene false in
local notation "𝕋" => (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

set_option hygiene false in
local notation "𝕏" => (Over.mk (f ≫ sB) : Over (Spec (.of k)))

set_option hygiene false in
local notation "𝕓" => normalizedBlowUp (torificIdeal 𝕏 π l) hI

set_option hygiene false in
local notation "ℤt" => (Over.mk (𝕓 ≫ f ≫ sB) : Over (Spec (.of k)))

set_option hygiene false in
local notation "𝕊₀" => Scheme.IdealSheafData.ofIdealTop
  (Ideal.span (Set.range fun i ↦ (π ⁻¹ᵁ V).topIso.inv (u i) - 1))

set_option hygiene false in
local notation "𝕛" => (𝕊₀).subschemeι ≫ (π ⁻¹ᵁ V).ι

set_option hygiene false in
local notation "𝕏₀" => (Over.mk ((𝕛 ≫ f) ≫ sB) : Over (Spec (.of k)))

set_option hygiene false in
local notation "𝕚₀" => (Over.homMk 𝕛 (Category.assoc 𝕛 f sB).symm : 𝕏₀ ⟶ 𝕏)

set_option hygiene false in
local notation "𝕁" => Scheme.IdealSheafData.ofIdealTop
  (∏ i, Ideal.span (homogeneousSections
    (QuotientAddGroup.mk (l i) : M ⧸ AddSubgroup.closure (Set.range χ)) 𝕏₀ ⊤ :
      Set Γ((𝕏₀).left, ⊤)) : Ideal Γ((𝕊₀).subscheme, ⊤))

set_option maxHeartbeats 400000 in
/-- **The torus action on a torific blow-up is toroidal.** Let the split torus `T = Spec k[M]` act
on the log smooth `B`-scheme `(Z, D_Z, f)`, with `Z` integral and locally of finite type over `k`,
such that the action is simple at every `k`-point, every `k`-point has finite stabilizer, and
`π : Z → Y` is a good quotient. Let `l` be a torific family, `b : Z^tor → Z` the normalized blow-up
of the torific ideal `𝓘_l` and `D^tor` the torific boundary. If `T` acts on the log `B`-scheme
`(Z^tor, D^tor, f ∘ b)` so that `b` is equivariant, this action is toroidal at every `k`-point of
`Z^tor`. -/
@[mmp "lem_tzn1_qt_torific_toroidal"]
public theorem IsLogSmoothOver.isToroidalActionAt_torificBlowUp {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {B Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Z ⟶ B}
    {DZ : Z.IdealSheafData} (hB : IsSNCBase sB DB) (hZ : IsLogSmoothOver sB DB f DZ)
    [IsIntegral Z] [LocallyOfFiniteType (f ≫ sB)]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB f DZ)
    (hsimple : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      IsSimpleActionAt ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (f ≫ sB) DZ x)
    (hfin : ∀ z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (f ≫ sB)) z :
        Set (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k)))).Finite)
    {Y : Scheme.{u}} {π : Z ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk (f ≫ sB)) M π)
    {ι : Type*} [Fintype ι] {l : ι → M} (hl : IsTorificFamily (Over.mk (f ≫ sB)) l)
    (hI : ∀ U : (blowUp (torificIdeal (Over.mk (f ≫ sB)) π l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal (Over.mk (f ≫ sB)) π l))) →
        (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk ((normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f) ≫ sB))]
    (hact' : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB
      (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f)
      (torificBoundary (Over.mk (f ≫ sB)) π l hI DZ))
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI)
          (Category.assoc _ _ _) :
        Over.mk ((normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f) ≫ sB) ⟶
          Over.mk (f ≫ sB)))
    (x : 𝟙_ (Over (Spec (.of k))) ⟶
      Over.mk ((normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f) ≫ sB)) :
    IsToroidalActionAt ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f) ≫ sB)
      (torificBoundary (Over.mk (f ≫ sB)) π l hI DZ) x := by
  classical
  letI instZ : ModObj 𝕋 ℤt := ‹ModObj 𝕋 (Over.mk ((𝕓 ≫ f) ≫ sB))›
  haveI hbm : IsModHom 𝕋 (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏) := hb
  haveI hlftB : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI hlnZ : IsLocallyNoetherian (Over.mk (f ≫ sB)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  obtain ⟨V, hV, hVU, hzV, n, χ, u, hli, hu, hFI, hstab, hsub, hAff, hLS, inst, z₀, hequiv,
    hlog, hz₀, hfix, ⟨a₀, ha₀, -, ha₀et, -⟩, -, hsimp⟩ :=
    IsGoodQuotient.exists_slice hZ hact hfin hπ (x ≫ (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏))
  haveI hFI' : (AddSubgroup.closure (Set.range χ)).FiniteIndex := hFI
  haveI hfinq : Finite (M ⧸ AddSubgroup.closure (Set.range χ)) := inferInstance
  have hcomp := IsGoodQuotient.torificIdeal_comap_slice_eq hπ
    (x ≫ (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏)) (hfin _) hl hV
    (fun i => ⟨(hu i).1, (hu i).2.1⟩) hstab hequiv
  haveI hlftS : LocallyOfFiniteType ((𝕛 ≫ f) ≫ sB) := by
    show LocallyOfFiniteType ((((𝕊₀).subschemeι ≫ (π ⁻¹ᵁ V).ι) ≫ f) ≫ sB)
    simp only [Category.assoc]; infer_instance
  haveI : IsAffine (𝕊₀).subscheme := hAff
  obtain ⟨-, hqcS⟩ := (finiteType_normalizedBlowUp_and_models k).2.2.1 hLS
  haveI := hqcS
  have hI₀ := @irreducibleComponents_finite_aux k _ (𝕊₀).subscheme ((𝕛 ≫ f) ≫ sB) hlftS hqcS 𝕁
  have hetale : Etale (𝕋 ◁ 𝕚₀ ≫ ModObj.smul (M := 𝕋) (X := 𝕏)).left := by
    rw [← ha₀]; infer_instance
  obtain ⟨a, haet, harange, hpb, hDa⟩ :=
    IsGoodQuotient.exists_isPullback_torificBlowUp_slice hact.comap_eq hπ
      (x ≫ (Over.homMk 𝕓 rfl : ℤt ⟶ 𝕏)) (hfin _) hl hI hV
      (fun i => ⟨(hu i).1, (hu i).2.1⟩) hstab hetale hequiv hI₀
  haveI hUI : UniversallyInjective (𝕛) :=
    inferInstanceAs (UniversallyInjective ((𝕊₀).subschemeι ≫ (π ⁻¹ᵁ V).ι))
  exact toroidalAction_of_slice_data hB hI hact' hb x (𝕛) (AddSubgroup.closure (Set.range χ))
    hLS z₀ hequiv hlog hz₀ hfix (hsimp hsimple) hcomp.2.2.1 hstab hI₀ a hpb hDa

end MainProof

end MMP
