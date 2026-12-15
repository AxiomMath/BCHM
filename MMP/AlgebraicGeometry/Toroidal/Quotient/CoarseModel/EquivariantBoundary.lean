module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Equivariant
public import MMP.AlgebraicGeometry.GoodQuotient.GroupActionDescends
public import MMP.AlgebraicGeometry.Toroidal.Torification.IdealAutomorphismStable

/-!
# The boundary of the equivariant log smooth coarse model is stable

Let `(W_n, T_n) → ⋯ → (W_0, 1)` be a cobordant sequence, let `Z ⊆ W_n` be a `T_n`-stable closed
subscheme with inclusion `j` and boundary `D_Z = (D_{W_n} ∩ Z)_red`, and let
`(Y_n, π_n, ρ_n, Y_Z, ι, π_Z, S, Z^tor, b, Y^tor, π^tor, p)` be a coarse datum for `Z`
(`CobordantSequence.CoarseDatum`) with log smooth coarse model `(Z♮, D♮, f♮, q)`
(`CobordantSequence.CoarseDatum.logSmoothCoarseModel`). Let a group `G` act on `W_n`, mapping
`Z` and `D_{W_n}` onto themselves, the restricted action on `Z` being by automorphisms of the
`k`-scheme `Z` commuting with `T_n`; let `G` act on `Z^tor` so that `b` is equivariant, and on
`Z♮ = Y^tor` so that `π^tor` is equivariant. Then `D♮` is `G`-stable.

Indeed, `D_Z` is `γ`-stable for `γ ∈ G`; `γ` descends to an automorphism `γ̄` of `Y_Z` with
`π_Z ∘ γ = γ̄ ∘ π_Z`, so the torific ideal `𝓘_S` is `γ`-stable, hence so is the support
`b⁻¹(D_Z ∪ V(𝓘_S))` of `D^tor`, its image under `π^tor` and the closure of that image.

## Main results

* `CobordantSequence.CoarseDatum.logSmoothCoarseModel_fst_comap_eq_self`: the boundary `D♮` of
  the log smooth coarse model satisfies `γ⁻¹(D♮) = D♮` for every `γ ∈ G`.

## Implementation notes

* Actions follow `CobordantSequence.CoarseDatum.logSmoothCoarseModel_snd_snd_equivariant`: an
  action on a scheme `V` is a group homomorphism `G →* Aut V`, and equivariance of `h` is
  `(ρ g).asIso.hom ≫ h = h ≫ (ρ' g).asIso.hom`. The action on `Z` is by automorphisms of the
  `k`-scheme `Z`, a homomorphism `G →* Aut` into the automorphisms of `Over.mk (j ≫ f ≫ s_B)`,
  and commuting with `T_n` is `(T ◁ γ) ≫ act = act ≫ γ`, as in
  `IsGoodQuotient.existsUnique_monoidHom_aut`.
* Włodarczyk [*Cobordant blow-ups*] asks the action on `W_n` to commute with `T_n`; only its
  restriction to `Z` is used, and that weaker hypothesis is the one assumed. "`γ` maps `D_{W_n}`
  onto itself" is the statement `γ(Supp D_{W_n}) = Supp D_{W_n}` about supports, which is all
  `D_Z = (D_{W_n} ∩ Z)_red` depends on.
* The action on `W_0`, the equivariance of `σ_{n,0}` and the finiteness of `G` belong to the
  situation of `logSmoothCoarseModel_snd_snd_equivariant` but play no role for `D♮`, and are
  omitted. "`D♮` is `G`-stable" is `D♮.comap γ = D♮` for the ideal sheaf `D♮`.
* The field `k` has characteristic zero, the setting in which group actions descend to good
  quotients; Włodarczyk [*Cobordant blow-ups*] works over `ℂ`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u v

namespace MMP

private theorem support_inf_eq {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  refine le_antisymm ?_ (sup_le (Scheme.IdealSheafData.support_antitone inf_le_left)
    (Scheme.IdealSheafData.support_antitone inf_le_right))
  rw [← Scheme.IdealSheafData.support_mul]
  refine Scheme.IdealSheafData.support_antitone ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_inf]
  exact Ideal.mul_le_inf

private theorem comap_vanishingIdeal_le {Y : Scheme.{u}} (γ : Y ⟶ Y)
    (F : TopologicalSpace.Closeds Y) (h : γ.base '' (F : Set Y) ⊆ F) :
    (Scheme.IdealSheafData.vanishingIdeal F).comap γ ≤
      Scheme.IdealSheafData.vanishingIdeal F := by
  rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  intro y hy
  rw [Scheme.IdealSheafData.support_comap]
  show γ y ∈ ((Scheme.IdealSheafData.vanishingIdeal F).support : Set Y)
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact h ⟨y, hy, rfl⟩

private theorem comap_vanishingIdeal_eq {Y : Scheme.{u}} {G : Type v} [Group G]
    (ρ : G →* Aut Y) (F : TopologicalSpace.Closeds Y)
    (h : ∀ g, (ρ g).asIso.hom.base '' (F : Set Y) ⊆ F) (g : G) :
    (Scheme.IdealSheafData.vanishingIdeal F).comap (ρ g).asIso.hom =
      Scheme.IdealSheafData.vanishingIdeal F := by
  refine le_antisymm (comap_vanishingIdeal_le _ _ (h g)) ?_
  have h2 := comap_vanishingIdeal_le _ _ (h g⁻¹)
  have h3 := Scheme.IdealSheafData.comap_mono (ρ g).asIso.hom h2
  have : (ρ g).asIso.hom ≫ (ρ g⁻¹).asIso.hom = 𝟙 Y := by
    have := congrArg (fun a => a.asIso.hom)
      (show ρ g⁻¹ * ρ g = 1 by rw [← map_mul, inv_mul_cancel, map_one])
    simpa using this
  simp only at h3
  rw [← Scheme.IdealSheafData.comap_comp, this, Scheme.IdealSheafData.comap_id] at h3
  exact h3

/-- **The boundary of the equivariant coarse model is stable.** Let `d` be a coarse datum for
`Z = H.subscheme` with log smooth coarse model `(Z♮, D♮, f♮, q)`, `D♮ = d.logSmoothCoarseModel.1`.
Let a group `G` act on `W_n` by `ρn`, mapping the support of `D_{W_n}` onto itself; on the
`k`-scheme `Z` by `ρZ`, the restriction of `ρn`, commuting with `T_n`; on `Z^tor` by `ρtor`, with
`b : Z^tor → Z` equivariant; and on `Y^tor` by `ρY`, with `π^tor` equivariant. Then `D♮` is
`G`-stable: `D♮.comap (ρY g) = D♮` for every `g ∈ G`. -/
@[mmp "lem_tzn1_lg_equivariant_coarse_boundary"]
public theorem CobordantSequence.CoarseDatum.logSmoothCoarseModel_fst_comap_eq_self
    {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {M : Type u} [AddCommGroup M]
    {φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n}
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul}
    {H : X.IdealSheafData}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (d : S.CoarseDatum M φ hφ H)
    {G : Type v} [Group G] (ρn : G →* Aut X)
    (hD : ∀ g : G, (ρn g).asIso.hom.base '' (DX.support : Set X) = DX.support)
    (ρZ : G →* Aut (Over.mk (H.subschemeι ≫ fX ≫ sB)))
    (hZ : ∀ g : G, (ρZ g).asIso.hom.left ≫ H.subschemeι = H.subschemeι ≫ (ρn g).asIso.hom)
    (hT : ∀ g : G,
      ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ (ρZ g).asIso.hom) ≫
          ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := Over.mk (H.subschemeι ≫ fX ≫ sB)) =
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := Over.mk (H.subschemeι ≫ fX ≫ sB)) ≫ (ρZ g).asIso.hom)
    (ρtor : G →* Aut (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l))
      d.finite_irreducibleComponents))
    (hb : ∀ g : G, (ρtor g).asIso.hom ≫
        normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
          d.finite_irreducibleComponents =
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
          d.finite_irreducibleComponents ≫ (ρZ g).asIso.hom.left)
    (ρY : G →* Aut d.Ytor)
    (hπtor : ∀ g : G, (ρtor g).asIso.hom ≫ d.πtor = d.πtor ≫ (ρY g).asIso.hom) (g : G) :
    d.logSmoothCoarseModel.1.comap (ρY g).asIso.hom = d.logSmoothCoarseModel.1 := by
  classical
  obtain ⟨σ, hσ, -⟩ := IsGoodQuotient.existsUnique_monoidHom_aut d.isGoodQuotient_πZ ρZ hT
  have hI : ∀ g : G, (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l).comap
      (ρZ g).asIso.hom.left = torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l := by
    intro g
    haveI : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (ρZ g).asIso.hom := ⟨(hT g).symm⟩
    have e := hσ g
    exact torificIdeal_comap_eq_self (M := M) (X := Over.mk (H.subschemeι ≫ fX ≫ sB))
      (Y := d.YZ) d.πZ d.l (ρZ g).asIso (σ g).asIso e
  have hsI : ∀ (g : G) (y : (Over.mk (H.subschemeι ≫ fX ≫ sB)).left),
      y ∈ ((torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l).support :
        Set (Over.mk (H.subschemeι ≫ fX ≫ sB)).left) →
      (ρZ g).asIso.hom.left y ∈
        ((torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l).support :
          Set (Over.mk (H.subschemeι ≫ fX ≫ sB)).left) := by
    intro g y hy
    have h1 : y ∈ (((torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l).comap
        (ρZ g).asIso.hom.left).support : Set (Over.mk (H.subschemeι ≫ fX ≫ sB)).left) := by
      rw [hI g]; exact hy
    rw [Scheme.IdealSheafData.support_comap] at h1
    exact h1
  have hsD : ∀ (g : G) (z : H.subscheme),
      z ∈ ((DX.comap H.subschemeι).radical.support : Set H.subscheme) →
      (ρZ g).asIso.hom.left z ∈ ((DX.comap H.subschemeι).radical.support : Set H.subscheme) := by
    intro g z hz
    rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap] at hz ⊢
    have hz' : H.subschemeι z ∈ (DX.support : Set X) := hz
    show H.subschemeι ((ρZ g).asIso.hom.left z) ∈ (DX.support : Set X)
    have e : H.subschemeι ((ρZ g).asIso.hom.left z) = (ρn g).asIso.hom (H.subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, hZ g, Scheme.Hom.comp_apply]
    rw [e, ← hD g]
    exact ⟨_, hz', rfl⟩
  have hsB : ∀ (g : G) (x : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l))
      d.finite_irreducibleComponents),
      x ∈ ((torificBoundary (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l
        d.finite_irreducibleComponents (DX.comap H.subschemeι).radical).support : Set _) →
      (ρtor g).asIso.hom x ∈ ((torificBoundary (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l
        d.finite_irreducibleComponents (DX.comap H.subschemeι).radical).support : Set _) := by
    intro g x hx
    unfold torificBoundary at hx ⊢
    rw [Scheme.IdealSheafData.support_radical, support_inf_eq] at hx ⊢
    have hbx : ∀ y, ((normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
        d.finite_irreducibleComponents) ((ρtor g).asIso.hom y)) =
        (ρZ g).asIso.hom.left ((normalizedBlowUp
          (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
          d.finite_irreducibleComponents) y) := fun y => by
      rw [← Scheme.Hom.comp_apply, hb g, Scheme.Hom.comp_apply]
    rcases hx with hx | hx
    · left
      rw [Scheme.IdealSheafData.support_comap] at hx ⊢
      show _ ∈ ((DX.comap H.subschemeι).radical.support : Set H.subscheme)
      rw [hbx]
      exact hsD g _ hx
    · right
      rw [Scheme.IdealSheafData.support_comap] at hx ⊢
      show _ ∈ ((torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l).support :
          Set (Over.mk (H.subschemeι ≫ fX ≫ sB)).left)
      rw [hbx]
      exact hsI g _ hx
  show (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure (d.πtor.base ''
      (torificBoundary (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l
        d.finite_irreducibleComponents (DX.comap H.subschemeι).radical).support))).comap
      (ρY g).asIso.hom = _
  refine comap_vanishingIdeal_eq ρY _ (fun g' => ?_) g
  rw [TopologicalSpace.Closeds.coe_closure]
  refine (image_closure_subset_closure_image (ρY g').asIso.hom.continuous).trans
    (closure_mono ?_)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨(ρtor g').asIso.hom x, hsB g' x hx, ?_⟩
  rw [← Scheme.Hom.comp_apply, hπtor g', Scheme.Hom.comp_apply]

end MMP

end
