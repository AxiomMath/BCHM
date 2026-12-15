module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth

/-!
# Tubular charts along a submanifold of codimension one

Let `H ⊆ W` be a `B`-submanifold of codimension `1` (`IsSubmanifoldOverBase`) of a
`B`-scheme `(W, D_W, f)`, with its structure `(H, D_H, f|_H)`, and let
`(V, u, Q, θ, m, φ_H, ψ_H)` be a toroidal chart of `H` at a point `w`
(`ToroidalChartOverBase`), `φ_H : U_H ⟶ H`, `ψ_H : U_H ⟶ M_H = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`.
Then the chart of `H` extends to a toroidal chart `(V, u, Q, θ, m + 1, φ_G, ψ_G)` of `W` at `w`,
`φ_G : G ⟶ W`, `ψ_G : G ⟶ V ×_{𝔸^r} 𝔸_Q × 𝔸^{m+1}`, in which the first coordinate `z_1` cuts
out `H`, `𝓘_H 𝒪_G = (ψ_G^* z_1)`, and whose restriction to `G_0 = φ_G⁻¹(H)` factors through
the chart of `H` by an étale morphism `ε : G_0 ⟶ U_H`: `φ_H ∘ ε = φ_G|_{G_0}` and
`pr_{M_H} ∘ ψ_G|_{G_0} = ψ_H ∘ ε`, where `pr_{M_H}` forgets `z_1`. Some point of `G_0` lies over
`w`.

## Main results

* `ToroidalChartOverBase.exists_tubular_chart`: a toroidal chart of a codimension-one
  `B`-submanifold `H` at `w` extends to a toroidal chart of `W` at `w` with one extra coordinate
  cutting out `H`, whose restriction to the preimage of `H` factors étale through the chart of
  `H`.

## Implementation notes

* The submanifold is the ideal sheaf `H : W.IdealSheafData`, with boundary
  `D_H = (D_W.comap H.subschemeι).radical` and morphism `f|_H = H.subschemeι ≫ f`. The point
  `w ∈ H` is a point `h` of `H.subscheme`, and the chart of `W` is at `H.subschemeι.base h`.
* The chart of `W` shares the base chart, the monoid and `θ` with the chart `cH` of `H`, so it
  is recorded by its remaining data `G`, `φ_G`, `ψ_G` and the conditions on them of
  `ToroidalChartOverBase`, written out for `cH.V`, `cH.u`, `cH.Q`, `cH.θ` and `cH.m + 1`.
* The coordinates of `𝔸^{m+1}` are indexed by `ULift (Fin (m + 1))`: `z_1` is the coordinate of
  index `0` and the coordinate `z_j` of `𝔸^m` is the coordinate of index `j + 1`. The projection
  `pr_{M_H}` is `AlgebraicGeometry.AffineSpace.reindex` along `j ↦ j + 1`.
* `G_0 = φ_G⁻¹(H)` is the closed subscheme `(H.comap φ_G).subscheme` of `G`, and
  `φ_G|_{G_0}` is `(H.comap φ_G).subschemeι ≫ φ_G` viewed in `W`; the identity
  `φ_H ∘ ε = φ_G|_{G_0}` is stated after composing with the closed immersion `H.subschemeι`.
* `(ψ_G^* z_1)` is the ideal sheaf `Scheme.IdealSheafData.ofIdealTop` of the principal ideal of
  global sections it generates.
* Log smoothness of `(W, D_W, f)`, assumed in [ATW, §4], is not a hypothesis: the chart of `W`
  near `H` is built from the relative parameters cutting out `H`, and the preimage of `D_W` in `G`
  is reduced, being an étale preimage of the reduced boundary of the chart of `W` near `H`.

## References

* [ATW] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization
  of ideals*, arXiv:2003.03659, §4
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace TubularAux

/-- The coordinate `z_i` of `𝔸^m_S`. -/
private noncomputable abbrev zc (S : Scheme.{u}) {m : ℕ} (i : Fin m) :
    Γ(𝔸(ULift.{u} (Fin m); S), ⊤) :=
  AffineSpace.coord S (⟨i⟩ : ULift.{u} (Fin m))

private lemma appTop_comp' {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

/-- The splitting `𝔸^1_{𝔸^m_S} ⟶ 𝔸^{m+1}_S`, an isomorphism. -/
private noncomputable def splitHom (S : Scheme.{u}) (m : ℕ) :
    𝔸(PUnit.{u+1}; 𝔸(ULift.{u} (Fin m); S)) ⟶ 𝔸(ULift.{u} (Fin (m+1)); S) :=
  AffineSpace.homOfVector ((𝔸(PUnit.{u+1}; 𝔸(ULift.{u} (Fin m); S)) ↘ _) ≫
      (𝔸(ULift.{u} (Fin m); S) ↘ S))
    (fun i => Fin.cases (AffineSpace.coord (𝔸(ULift.{u} (Fin m); S)) PUnit.unit)
      (fun j => (𝔸(PUnit.{u+1}; 𝔸(ULift.{u} (Fin m); S)) ↘ _).appTop (zc S j)) i.down)

/-- The inverse of `splitHom`. -/
private noncomputable def joinHom (S : Scheme.{u}) (m : ℕ) :
    𝔸(ULift.{u} (Fin (m+1)); S) ⟶ 𝔸(PUnit.{u+1}; 𝔸(ULift.{u} (Fin m); S)) :=
  AffineSpace.homOfVector (AffineSpace.reindex
    (fun j : ULift.{u} (Fin m) => (⟨j.down.succ⟩ : ULift.{u} (Fin (m+1)))) S)
    (fun _ => zc S (0 : Fin (m+1)))

private lemma splitHom_over (S : Scheme.{u}) (m : ℕ) :
    splitHom S m ≫ (𝔸(ULift.{u} (Fin (m+1)); S) ↘ S) =
      (𝔸(PUnit.{u+1}; 𝔸(ULift.{u} (Fin m); S)) ↘ _) ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) :=
  AffineSpace.homOfVector_over _ _

private lemma splitHom_coord_zero (S : Scheme.{u}) (m : ℕ) :
    (splitHom S m).appTop (zc S (0 : Fin (m+1))) =
      AffineSpace.coord (𝔸(ULift.{u} (Fin m); S)) PUnit.unit := by
  unfold splitHom
  rw [AffineSpace.homOfVector_appTop_coord]
  rfl

private lemma splitHom_coord_succ (S : Scheme.{u}) (m : ℕ) (j : Fin m) :
    (splitHom S m).appTop (zc S j.succ) =
      (𝔸(PUnit.{u+1}; 𝔸(ULift.{u} (Fin m); S)) ↘ _).appTop (zc S j) := by
  unfold splitHom
  rw [AffineSpace.homOfVector_appTop_coord]
  rfl

private lemma joinHom_coord (S : Scheme.{u}) (m : ℕ) :
    (joinHom S m).appTop (AffineSpace.coord (𝔸(ULift.{u} (Fin m); S)) PUnit.unit) =
      zc S (0 : Fin (m+1)) := by
  unfold joinHom
  rw [AffineSpace.homOfVector_appTop_coord]

private lemma joinHom_over (S : Scheme.{u}) (m : ℕ) :
    joinHom S m ≫ (𝔸(PUnit.{u+1}; 𝔸(ULift.{u} (Fin m); S)) ↘ _) =
      AffineSpace.reindex
        (fun j : ULift.{u} (Fin m) => (⟨j.down.succ⟩ : ULift.{u} (Fin (m+1)))) S :=
  AffineSpace.homOfVector_over _ _

private lemma reindex_succ_appTop (S : Scheme.{u}) (m : ℕ) (j : Fin m) :
    (AffineSpace.reindex
      (fun j : ULift.{u} (Fin m) => (⟨j.down.succ⟩ : ULift.{u} (Fin (m+1)))) S).appTop
        (zc S j) = zc S j.succ := by
  unfold AffineSpace.reindex
  rw [AffineSpace.homOfVector_appTop_coord]
  rfl

@[reassoc]
private lemma reindex_succ_over (S : Scheme.{u}) (m : ℕ) :
    AffineSpace.reindex
      (fun j : ULift.{u} (Fin m) => (⟨j.down.succ⟩ : ULift.{u} (Fin (m+1)))) S ≫
        (𝔸(ULift.{u} (Fin m); S) ↘ S) = (𝔸(ULift.{u} (Fin (m+1)); S) ↘ S) := by
  unfold AffineSpace.reindex
  exact AffineSpace.homOfVector_over _ _

private lemma splitHom_reindex (S : Scheme.{u}) (m : ℕ) :
    splitHom S m ≫ AffineSpace.reindex
      (fun j : ULift.{u} (Fin m) => (⟨j.down.succ⟩ : ULift.{u} (Fin (m+1)))) S =
        (𝔸(PUnit.{u+1}; 𝔸(ULift.{u} (Fin m); S)) ↘ _) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, reindex_succ_over, splitHom_over]
  · rintro ⟨j⟩
    rw [appTop_comp', reindex_succ_appTop, splitHom_coord_succ]

private instance isIso_splitHom (S : Scheme.{u}) (m : ℕ) : IsIso (splitHom S m) := by
  refine ⟨joinHom S m, ?_, ?_⟩
  · refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, joinHom_over, splitHom_reindex, Category.id_comp]
    · intro i
      rw [appTop_comp', joinHom_coord, splitHom_coord_zero]
      rfl
  · refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, splitHom_over, ← Category.assoc, joinHom_over, reindex_succ_over,
        Category.id_comp]
    · rintro ⟨i⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [appTop_comp', splitHom_coord_zero, joinHom_coord]
        rfl
      · rw [appTop_comp', splitHom_coord_succ, ← appTop_comp', joinHom_over,
          reindex_succ_appTop]
        rfl

@[reassoc]
private lemma map_over {S T : Scheme.{u}} (f : S ⟶ T) :
    AffineSpace.map PUnit.{u+1} f ≫ (𝔸(PUnit.{u+1}; T) ↘ T) = (𝔸(PUnit.{u+1}; S) ↘ S) ≫ f :=
  (AffineSpace.isPullback_map f).w

private instance etale_map {S T : Scheme.{u}} (f : S ⟶ T) [Etale f] :
    Etale (AffineSpace.map PUnit.{u+1} f) :=
  MorphismProperty.of_isPullback (P := @Etale) (AffineSpace.isPullback_map f).flip ‹Etale f›

/-- The `𝔸^1`-fibration `(p, t) : X ⟶ 𝔸^1_M`. -/
private noncomputable abbrev lineMap {X M : Scheme.{u}} (p : X ⟶ M) (t : Γ(X, ⊤)) :
    X ⟶ 𝔸(PUnit.{u+1}; M) :=
  AffineSpace.homOfVector p (fun _ => t)

/-- A morphism to `𝔸^{m+1}_S` is the composite of its `(ψ ≫ reindex, ψ^* z₀)` with the
splitting. -/
private lemma lineMap_splitHom {X : Scheme.{u}} (S : Scheme.{u}) (m : ℕ)
    (ψ : X ⟶ 𝔸(ULift.{u} (Fin (m+1)); S)) :
    lineMap (ψ ≫ AffineSpace.reindex
      (fun j : ULift.{u} (Fin m) => (⟨j.down.succ⟩ : ULift.{u} (Fin (m+1)))) S)
        (ψ.appTop (zc S (0 : Fin (m+1)))) ≫ splitHom S m = ψ := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, splitHom_over, ← Category.assoc, AffineSpace.homOfVector_over,
      Category.assoc, reindex_succ_over]
  · rintro ⟨i⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [appTop_comp', splitHom_coord_zero, AffineSpace.homOfVector_appTop_coord]
    · rw [appTop_comp', splitHom_coord_succ, ← appTop_comp', AffineSpace.homOfVector_over,
        appTop_comp', reindex_succ_appTop]

private lemma etale_lineMap_of_etale {X : Scheme.{u}} (S : Scheme.{u}) (m : ℕ)
    (ψ : X ⟶ 𝔸(ULift.{u} (Fin (m+1)); S)) [Etale ψ] :
    Etale (lineMap (ψ ≫ AffineSpace.reindex
      (fun j : ULift.{u} (Fin m) => (⟨j.down.succ⟩ : ULift.{u} (Fin (m+1)))) S)
        (ψ.appTop (zc S (0 : Fin (m+1))))) := by
  have h := lineMap_splitHom S m ψ
  have : lineMap (ψ ≫ AffineSpace.reindex
      (fun j : ULift.{u} (Fin m) => (⟨j.down.succ⟩ : ULift.{u} (Fin (m+1)))) S)
        (ψ.appTop (zc S (0 : Fin (m+1)))) = ψ ≫ inv (splitHom S m) :=
    (IsIso.eq_comp_inv _).2 h
  rw [this]
  infer_instance

/-- **Étale cancellation along a line.** If `(p, t) : X ⟶ 𝔸^1_M` is étale and `q : P ⟶ M` is étale,
then `(snd, fst^* t) : X ×_M P ⟶ 𝔸^1_P` is étale. -/
private lemma etale_lineMap_pullback {X M P : Scheme.{u}} (p : X ⟶ M) (t : Γ(X, ⊤))
    [Etale (lineMap p t)] (q : P ⟶ M) [Etale q] :
    Etale (lineMap (pullback.snd p q) ((pullback.fst p q).appTop t)) := by
  have hcomm : lineMap (pullback.snd p q) ((pullback.fst p q).appTop t) ≫
      AffineSpace.map PUnit.{u+1} q = pullback.fst p q ≫ lineMap p t := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, map_over, ← Category.assoc, AffineSpace.homOfVector_over,
        ← pullback.condition, Category.assoc, AffineSpace.homOfVector_over]
    · intro i
      rw [appTop_comp', AffineSpace.map_appTop_coord, appTop_comp',
        AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
  refine MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _
    (AffineSpace.map PUnit.{u+1} q) inferInstance ?_
  rw [hcomm]
  have : Etale (pullback.fst p q) := inferInstance
  infer_instance

/-- **The open neighbourhood of the diagonal.** Let `ι₀ : X₀ ⟶ X` be a closed immersion with
`ι₀ ≫ p` étale and `a : P ⟶ X₀`. In `T = X ×_M P` (formed with `p` and `a ≫ ι₀ ≫ p`) there is an
open `O` through which every point of `P` lifts compatibly, and on which the two maps to `X₀`
(`fst` where defined, and `snd ≫ a`) agree. -/
private lemma exists_open_diag {M X X₀ P : Scheme.{u}} (p : X ⟶ M) (ι₀ : X₀ ⟶ X)
    [IsClosedImmersion ι₀] [Etale (ι₀ ≫ p)] (a : P ⟶ X₀) :
    ∃ O : (pullback p (a ≫ ι₀ ≫ p)).Opens,
      (∀ x : P, ∃ q ∈ O, (pullback.fst p (a ≫ ι₀ ≫ p)) q = ι₀ (a x) ∧
        (pullback.snd p (a ≫ ι₀ ≫ p)) q = x) ∧
      (∀ (Z : Scheme.{u}) (z : Z ⟶ pullback p (a ≫ ι₀ ≫ p)) (ℓ : Z ⟶ X₀),
        (∀ x, z.base x ∈ O) → ℓ ≫ ι₀ = z ≫ pullback.fst p (a ≫ ι₀ ≫ p) →
          ℓ = z ≫ pullback.snd p (a ≫ ι₀ ≫ p) ≫ a) := by
  set T := pullback p (a ≫ ι₀ ≫ p) with hT
  set K := pullback (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ with hK
  have hcond : (pullback.snd (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀) ≫ ι₀ ≫ p =
      (pullback.fst (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ ≫ pullback.snd p (a ≫ ι₀ ≫ p) ≫ a) ≫
        ι₀ ≫ p := by
    have h1 := pullback.condition (f := pullback.fst p (a ≫ ι₀ ≫ p)) (g := ι₀)
    have h2 := pullback.condition (f := p) (g := a ≫ ι₀ ≫ p)
    calc _ = (pullback.snd (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ ≫ ι₀) ≫ p := by
            simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ ≫ pullback.fst p (a ≫ ι₀ ≫ p)) ≫ p := by
            rw [← h1]
      _ = _ := by
            rw [Category.assoc, h2]; simp only [Category.assoc]
  let κ : K ⟶ pullback (ι₀ ≫ p) (ι₀ ≫ p) :=
    pullback.lift (pullback.snd (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀)
      (pullback.fst (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ ≫ pullback.snd p (a ≫ ι₀ ≫ p) ≫ a) hcond
  have hκ1 : κ ≫ pullback.fst (ι₀ ≫ p) (ι₀ ≫ p) =
      pullback.snd (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ := pullback.lift_fst _ _ _
  have hκ2 : κ ≫ pullback.snd (ι₀ ≫ p) (ι₀ ≫ p) =
      pullback.fst (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ ≫ pullback.snd p (a ≫ ι₀ ≫ p) ≫ a :=
    pullback.lift_snd _ _ _
  let Δ := pullback.diagonal (ι₀ ≫ p)
  haveI : IsOpenImmersion Δ := inferInstance
  have hΔ1 : Δ ≫ pullback.fst (ι₀ ≫ p) (ι₀ ≫ p) = 𝟙 X₀ := pullback.diagonal_fst _
  have hΔ2 : Δ ≫ pullback.snd (ι₀ ≫ p) (ι₀ ≫ p) = 𝟙 X₀ := pullback.diagonal_snd _
  let ιK : K ⟶ T := pullback.fst (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀
  haveI : IsClosedImmersion ιK := inferInstance
  let Ω : Set K := κ.base ⁻¹' (Set.range Δ.base)
  have hΩ : IsOpen Ω := Δ.isOpenEmbedding.isOpen_range.preimage κ.continuous
  obtain ⟨O, hO, hOΩ⟩ := ιK.isClosedEmbedding.isInducing.isOpen_iff.1 hΩ
  refine ⟨⟨O, hO⟩, ?_, ?_⟩
  · intro x
    let sp : Spec (P.residueField x) ⟶ P := P.fromSpecResidueField x
    have hs : (sp ≫ a ≫ ι₀) ≫ p = sp ≫ a ≫ ι₀ ≫ p := by simp only [Category.assoc]
    let s : Spec (P.residueField x) ⟶ T := pullback.lift (sp ≫ a ≫ ι₀) sp hs
    have hsK : s ≫ pullback.fst p (a ≫ ι₀ ≫ p) = (sp ≫ a) ≫ ι₀ := by
      simp only [s, pullback.lift_fst, Category.assoc]
    let sK : Spec (P.residueField x) ⟶ K := pullback.lift s (sp ≫ a) hsK
    have hsK1 : sK ≫ ιK = s := pullback.lift_fst _ _ _
    have hsK2 : sK ≫ pullback.snd (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ = sp ≫ a :=
      pullback.lift_snd _ _ _
    have hs2 : s ≫ pullback.snd p (a ≫ ι₀ ≫ p) = sp := pullback.lift_snd _ _ _
    have hsK1' : sK ≫ pullback.fst (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ = s := pullback.lift_fst _ _ _
    have hdiag : sK ≫ κ = (sp ≫ a) ≫ Δ := by
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, hκ1, hΔ1, Category.comp_id, hsK2]
      · simp only [Category.assoc, hκ2, hΔ2, Category.comp_id]
        rw [← Category.assoc sK, hsK1', ← Category.assoc s, hs2]
    obtain ⟨y⟩ : Nonempty (Spec (P.residueField x)) := inferInstance
    refine ⟨s.base y, ?_, ?_, ?_⟩
    · have : sK.base y ∈ Ω := by
        show κ.base (sK.base y) ∈ Set.range Δ.base
        rw [← Scheme.Hom.comp_apply, hdiag, Scheme.Hom.comp_apply]
        exact ⟨_, rfl⟩
      rw [← hOΩ] at this
      rw [← hsK1, Scheme.Hom.comp_apply]
      exact this
    · rw [← Scheme.Hom.comp_apply, hsK]
      simp only [Scheme.Hom.comp_apply, sp, Scheme.fromSpecResidueField_apply]
    · rw [← Scheme.Hom.comp_apply]
      simp only [s, pullback.lift_snd, sp, Scheme.fromSpecResidueField_apply]
  · intro Z z ℓ hz hℓ
    let zK : Z ⟶ K := pullback.lift z ℓ hℓ.symm
    have hzK1 : zK ≫ ιK = z := pullback.lift_fst _ _ _
    have hzK2 : zK ≫ pullback.snd (pullback.fst p (a ≫ ι₀ ≫ p)) ι₀ = ℓ := pullback.lift_snd _ _ _
    have hrange : Set.range (zK ≫ κ).base ⊆ Set.range Δ.base := by
      rintro _ ⟨y, rfl⟩
      have : zK.base y ∈ Ω := by
        rw [← hOΩ]
        show ιK.base (zK.base y) ∈ O
        rw [← Scheme.Hom.comp_apply, hzK1]
        exact hz y
      exact this
    have hfac := IsOpenImmersion.lift_fac Δ (zK ≫ κ) hrange
    have e1 : (zK ≫ κ) ≫ pullback.fst (ι₀ ≫ p) (ι₀ ≫ p) =
        (zK ≫ κ) ≫ pullback.snd (ι₀ ≫ p) (ι₀ ≫ p) := by
      rw [← hfac]
      simp only [Category.assoc, hΔ1, hΔ2]
    rw [Category.assoc, hκ1, hzK2] at e1
    rw [Category.assoc, hκ2, ← Category.assoc zK, hzK1] at e1
    exact e1

/-- The abstract tubular chart construction: given a chart `(φ', ψ')` of `W` in which `H` is cut
out by the first coordinate, its restriction `(φ0, ψ0)` to `H`, and a chart `(φH, ψH)` of `H`
over the same kind of model, there are an étale `φG : G ⟶ W` and an étale `ψG : G ⟶ 𝔸^{m+1}_S`
with `H` cut out by `ψG^* z_1`, and an étale `ε : φG⁻¹(H) ⟶ U_H` compatible with the charts. -/
private lemma exists_tubular_aux
    {B W : Scheme.{u}} (f : W ⟶ B) (H DW : W.IdealSheafData) (h : H.subscheme)
    -- the chart of `W` cutting out `H` by its first coordinate
    {S' Z' X : Scheme.{u}} {m' : ℕ} (hm' : 1 ≤ m') (φ' : X ⟶ W) [Etale φ']
    (ψ' : X ⟶ 𝔸(ULift.{u} (Fin m'); S')) [Etale ψ'] (qS' : S' ⟶ Z') (prV' : S' ⟶ B)
    (Bd' : Z'.IdealSheafData)
    (hX0 : H.comap φ' = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
      fun i : Fin 1 ↦ ψ'.appTop (AffineSpace.coord S' (⟨Fin.castLE hm' i⟩ : ULift.{u} (Fin m'))))))
    (hpr' : ψ' ≫ (𝔸(ULift.{u} (Fin m'); S') ↘ S') ≫ prV' = φ' ≫ f)
    (hbd' : DW.comap φ' = (Bd'.comap ((𝔸(ULift.{u} (Fin m'); S') ↘ S') ≫ qS')).comap ψ')
    -- its restriction to `H`
    (φ0 : (H.comap φ').subscheme ⟶ H.subscheme)
    (ψ0 : (H.comap φ').subscheme ⟶ 𝔸(ULift.{u} (Fin (m' - 1)); S'))
    (h1 : φ0 ≫ H.subschemeι = (H.comap φ').subschemeι ≫ φ')
    (h2 : ψ0 ≫ (𝔸(ULift.{u} (Fin (m' - 1)); S') ↘ S') =
      (H.comap φ').subschemeι ≫ ψ' ≫ (𝔸(ULift.{u} (Fin m'); S') ↘ S'))
    (h3 : ∀ j : Fin (m' - 1), ψ0.appTop (AffineSpace.coord S' (⟨j⟩ : ULift.{u} (Fin (m' - 1)))) =
      ((H.comap φ').subschemeι ≫ ψ').appTop (AffineSpace.coord S'
        (⟨Fin.cast (Nat.add_sub_cancel' hm') (Fin.natAdd 1 j)⟩ : ULift.{u} (Fin m'))))
    (hE0 : Etale φ0) (hψ0 : Etale ψ0)
    (hpt0 : h ∈ Set.range φ0.base)
    (hpr0 : ψ0 ≫ (𝔸(ULift.{u} (Fin (m' - 1)); S') ↘ S') ≫ prV' = φ0 ≫ H.subschemeι ≫ f)
    (hbd0 : (DW.comap H.subschemeι).radical.comap φ0 =
      (Bd'.comap ((𝔸(ULift.{u} (Fin (m' - 1)); S') ↘ S') ≫ qS')).comap ψ0)
    -- a chart of `H`
    {S Z UH : Scheme.{u}} {m : ℕ} (φH : UH ⟶ H.subscheme) [Etale φH]
    (ψH : UH ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψH] (qS : S ⟶ Z) (prV : S ⟶ B)
    (Bd : Z.IdealSheafData)
    (hptH : h ∈ Set.range φH.base)
    (hprH : ψH ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ prV = φH ≫ H.subschemeι ≫ f)
    (hbdH : (DW.comap H.subschemeι).radical.comap φH =
      (Bd.comap ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS)).comap ψH) :
    ∃ (G : Scheme.{u}) (φG : G ⟶ W) (ψG : G ⟶ 𝔸(ULift.{u} (Fin (m + 1)); S))
      (ε : (H.comap φG).subscheme ⟶ UH),
      Etale φG ∧ H.subschemeι.base h ∈ Set.range φG.base ∧ Etale ψG ∧
      ψG ≫ (𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) ≫ prV = φG ≫ f ∧
      DW.comap φG = (Bd.comap ((𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) ≫ qS)).comap ψG ∧
      H.comap φG = Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {ψG.appTop (AffineSpace.coord S (⟨0⟩ : ULift.{u} (Fin (m + 1))))}) ∧
      Etale ε ∧
      ε ≫ φH ≫ H.subschemeι = (H.comap φG).subschemeι ≫ φG ∧
      (H.comap φG).subschemeι ≫ ψG ≫ AffineSpace.reindex
        (fun j : ULift.{u} (Fin m) ↦ (⟨j.down.succ⟩ : ULift.{u} (Fin (m + 1)))) S = ε ≫ ψH ∧
      H.subschemeι.base h ∈ Set.range ((H.comap φG).subschemeι ≫ φG).base := by
  obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
  haveI := hE0
  haveI := hψ0
  have h2' : ψ0 ≫ (𝔸(ULift.{u} (Fin m''); S') ↘ S') =
      (H.comap φ').subschemeι ≫ ψ' ≫ (𝔸(ULift.{u} (Fin (m'' + 1)); S') ↘ S') := h2
  have h3' : ∀ j : Fin m'', ψ0.appTop (AffineSpace.coord S' (⟨j⟩ : ULift.{u} (Fin m''))) =
      ((H.comap φ').subschemeι ≫ ψ').appTop (AffineSpace.coord S'
        (⟨Fin.cast (Nat.add_sub_cancel' hm') (Fin.natAdd 1 j)⟩ : ULift.{u} (Fin (m'' + 1)))) := h3
  have hpr0' : ψ0 ≫ (𝔸(ULift.{u} (Fin m''); S') ↘ S') ≫ prV' = φ0 ≫ H.subschemeι ≫ f := hpr0
  have hbd0' : (DW.comap H.subschemeι).radical.comap φ0 =
      (Bd'.comap ((𝔸(ULift.{u} (Fin m''); S') ↘ S') ≫ qS')).comap ψ0 := hbd0
  clear h2 h3 hpr0 hbd0
  set ι₀ := (H.comap φ').subschemeι with hι₀
  haveI : IsClosedImmersion ι₀ := inferInstance
  set p : X ⟶ 𝔸(ULift.{u} (Fin m''); S') := ψ' ≫ AffineSpace.reindex
    (fun j : ULift.{u} (Fin m'') ↦ (⟨j.down.succ⟩ : ULift.{u} (Fin (m'' + 1)))) S' with hp
  set t : Γ(X, ⊤) := ψ'.appTop (zc S' (0 : Fin (m'' + 1))) with ht
  have hψ0eq : ι₀ ≫ p = ψ0 := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [h2', hp]
      simp only [Category.assoc, reindex_succ_over]
    · rintro ⟨j⟩
      rw [h3' j, hp, ← Category.assoc, appTop_comp', reindex_succ_appTop]
      have : (Fin.cast (Nat.add_sub_cancel' hm') (Fin.natAdd 1 j) : Fin (m'' + 1)) = j.succ :=
        Fin.ext (by simp [add_comm])
      rw [this]
  haveI hι₀p : Etale (ι₀ ≫ p) := by rw [hψ0eq]; exact hψ0
  haveI hθ : Etale (lineMap p t) := etale_lineMap_of_etale S' m'' ψ'
  obtain ⟨P, r, a, hEr, hEa, hra, hPpt⟩ : ∃ (P : Scheme.{u}) (r : P ⟶ UH)
      (a : P ⟶ (H.comap φ').subscheme), Etale r ∧ Etale a ∧ r ≫ φH = a ≫ φ0 ∧
      ∀ (u : UH) (y : (H.comap φ').subscheme), φH u = φ0 y → ∃ x : P, r x = u ∧ a x = y :=
    ⟨pullback φH φ0, pullback.fst φH φ0, pullback.snd φH φ0, inferInstance, inferInstance,
      pullback.condition, fun u y huy => Scheme.Pullback.exists_preimage_pullback u y huy⟩
  haveI := hEr
  haveI := hEa
  haveI hq : Etale (a ≫ ι₀ ≫ p) := by rw [hψ0eq]; infer_instance
  haveI hΘT : Etale (lineMap (pullback.snd p (a ≫ ι₀ ≫ p))
      ((pullback.fst p (a ≫ ι₀ ≫ p)).appTop t)) := etale_lineMap_pullback p t (a ≫ ι₀ ≫ p)
  haveI hfst : Etale (pullback.fst p (a ≫ ι₀ ≫ p)) := inferInstance
  have hTc : pullback.fst p (a ≫ ι₀ ≫ p) ≫ p = pullback.snd p (a ≫ ι₀ ≫ p) ≫ a ≫ ι₀ ≫ p :=
    pullback.condition
  obtain ⟨O, hOpt, hOdiag⟩ := exists_open_diag p ι₀ a
  set fT := pullback.fst p (a ≫ ι₀ ≫ p) with hfT
  set sT := pullback.snd p (a ≫ ι₀ ≫ p) with hsT
  haveI hOet : Etale O.ι := inferInstance
  obtain ⟨φG, hφG⟩ : ∃ φG : O.toScheme ⟶ W, φG = O.ι ≫ fT ≫ φ' := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : O.toScheme ⟶ UH, ρ = O.ι ≫ sT ≫ r := ⟨_, rfl⟩
  obtain ⟨ψG, hψG⟩ : ∃ ψG : O.toScheme ⟶ 𝔸(ULift.{u} (Fin (m + 1)); S),
      ψG = O.ι ≫ lineMap sT (fT.appTop t) ≫ AffineSpace.map PUnit.{u+1} r ≫
        AffineSpace.map PUnit.{u+1} ψH ≫ splitHom S m := ⟨_, rfl⟩
  have hEφG : Etale φG := by rw [hφG]; infer_instance
  have hEψG : Etale ψG := by rw [hψG]; infer_instance
  have hF1 : ψG ≫ AffineSpace.reindex
      (fun j : ULift.{u} (Fin m) ↦ (⟨j.down.succ⟩ : ULift.{u} (Fin (m + 1)))) S = ρ ≫ ψH := by
    rw [hψG, hρ]
    simp only [Category.assoc, splitHom_reindex, map_over, map_over_assoc,
      AffineSpace.homOfVector_over, AffineSpace.homOfVector_over_assoc]
  have hF2 : ψG.appTop (zc S (0 : Fin (m + 1))) = (O.ι ≫ fT).appTop t := by
    rw [hψG]
    simp only [appTop_comp', splitHom_coord_zero, AffineSpace.map_appTop_coord,
      AffineSpace.homOfVector_appTop_coord]
  have hq2 : p ≫ (𝔸(ULift.{u} (Fin m''); S') ↘ S') ≫ qS' =
      ψ' ≫ (𝔸(ULift.{u} (Fin (m'' + 1)); S') ↘ S') ≫ qS' := by
    rw [hp]; simp only [Category.assoc, reindex_succ_over_assoc]
  have hq3 : p ≫ (𝔸(ULift.{u} (Fin m''); S') ↘ S') ≫ prV' = φ' ≫ f := by
    rw [hp]; simp only [Category.assoc, reindex_succ_over_assoc]; exact hpr'
  have hF6 : ψG ≫ (𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) =
      ρ ≫ ψH ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) := by
    rw [← reindex_succ_over S m, ← Category.assoc ψG, hF1, Category.assoc]
  have hF3 : ψG ≫ (𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) ≫ prV = φG ≫ f := by
    have e1 : ψG ≫ (𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) ≫ prV =
        ρ ≫ ψH ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ prV := by
      simpa only [Category.assoc] using congrArg (· ≫ prV) hF6
    rw [e1, hprH, hρ, hφG]
    calc (O.ι ≫ sT ≫ r) ≫ φH ≫ H.subschemeι ≫ f
        = O.ι ≫ sT ≫ (r ≫ φH) ≫ H.subschemeι ≫ f := by simp only [Category.assoc]
      _ = O.ι ≫ sT ≫ a ≫ φ0 ≫ H.subschemeι ≫ f := by rw [hra]; simp only [Category.assoc]
      _ = O.ι ≫ sT ≫ a ≫ ι₀ ≫ p ≫ (𝔸(ULift.{u} (Fin m''); S') ↘ S') ≫ prV' := by
          rw [← hpr0', ← hψ0eq]; simp only [Category.assoc]
      _ = O.ι ≫ fT ≫ p ≫ (𝔸(ULift.{u} (Fin m''); S') ↘ S') ≫ prV' := by
          rw [← Category.assoc fT, hTc]; simp only [Category.assoc]
      _ = (O.ι ≫ fT ≫ φ') ≫ f := by rw [hq3]; simp only [Category.assoc]
  have hF4 : DW.comap φG =
      (Bd.comap ((𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) ≫ qS)).comap ψG := by
    have e1 : ψG ≫ (𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) ≫ qS =
        ρ ≫ ψH ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ qS := by
      simpa only [Category.assoc] using congrArg (· ≫ qS) hF6
    have hmor : (O.ι ≫ sT ≫ a) ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m''); S') ↘ S') ≫ qS' =
        (O.ι ≫ fT) ≫ ψ' ≫ (𝔸(ULift.{u} (Fin (m'' + 1)); S') ↘ S') ≫ qS' := by
      rw [← hq2, ← hψ0eq]
      simp only [Category.assoc]
      rw [← Category.assoc fT, hTc]; simp only [Category.assoc]
    have e2 : ρ ≫ φH = (O.ι ≫ sT ≫ a) ≫ φ0 := by
      rw [hρ]; simp only [Category.assoc, hra]
    have hc2 : ∀ {A B C : Scheme.{u}} (I : C.IdealSheafData) (g : A ⟶ B) (h : B ⟶ C),
        (I.comap h).comap g = I.comap (g ≫ h) := fun I g h =>
      (Scheme.IdealSheafData.comap_comp I g h).symm
    have lhs : DW.comap φG = Bd'.comap ((O.ι ≫ fT) ≫ ψ' ≫
        (𝔸(ULift.{u} (Fin (m'' + 1)); S') ↘ S') ≫ qS') := by
      rw [hφG, Scheme.IdealSheafData.comap_comp DW O.ι (fT ≫ φ'),
        Scheme.IdealSheafData.comap_comp DW fT φ', hbd', hc2, hc2, hc2]
      simp only [Category.assoc]
    have rhs : (Bd.comap ((𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) ≫ qS)).comap ψG =
        Bd'.comap ((O.ι ≫ sT ≫ a) ≫ ψ0 ≫ (𝔸(ULift.{u} (Fin m''); S') ↘ S') ≫ qS') := by
      rw [hc2, e1, ← hc2 Bd ρ, ← hc2 Bd ψH, ← hbdH, hc2, e2,
        ← hc2 _ (O.ι ≫ sT ≫ a) φ0, hbd0', hc2, hc2]
      simp only [Category.assoc]
    rw [lhs, rhs, hmor]
  have hψ : ψG.appTop (AffineSpace.coord S (⟨0⟩ : ULift.{u} (Fin (m + 1)))) =
      O.ι.appTop (fT.appTop t) := by
    rw [← appTop_comp']; exact hF2
  have hF5 : H.comap φG = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {ψG.appTop (AffineSpace.coord S (⟨0⟩ : ULift.{u} (Fin (m + 1))))}) := by
    have hr : Set.range (fun i : Fin 1 ↦ ψ'.appTop
        (AffineSpace.coord S' (⟨Fin.castLE hm' i⟩ : ULift.{u} (Fin (m'' + 1))))) = {t} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        have : i = 0 := Subsingleton.elim _ _
        subst this
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
    have hc := congrArg (fun I : X.IdealSheafData => (I.comap fT).comap O.ι) hX0
    simp only at hc
    rw [Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
      Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image', hr,
      Set.image_singleton, Set.image_singleton, ← hψ] at hc
    rw [hφG, Scheme.IdealSheafData.comap_comp H O.ι (fT ≫ φ'),
      Scheme.IdealSheafData.comap_comp H fT φ']
    exact hc
  obtain ⟨ε, hε⟩ : ∃ ε : (H.comap φG).subscheme ⟶ UH, ε = (H.comap φG).subschemeι ≫ ρ :=
    ⟨_, rfl⟩
  haveI := hEψG
  have hEε : Etale ε := by
    have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hH1 : H.comap φG = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
        fun i : Fin 1 ↦ ψG.appTop (AffineSpace.coord S
          (⟨Fin.castLE hn1 i⟩ : ULift.{u} (Fin (m + 1)))))) := by
      rw [hF5]
      congr 2
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro rfl; exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩
        have : i = 0 := Subsingleton.elim _ _
        subst this
        rfl
    obtain ⟨ψGH, hGH1, hGH3, hGH4⟩ := Helpers_lem_tzn1_submanifold_chart.exists_etale_restrict
      hn1 ψG (H.comap φG) hH1
    have hGH1' : ψGH ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) =
        (H.comap φG).subschemeι ≫ ψG ≫ (𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) := hGH1
    have hGH3' : ∀ j : Fin m, ψGH.appTop (AffineSpace.coord S (⟨j⟩ : ULift.{u} (Fin m))) =
        ((H.comap φG).subschemeι ≫ ψG).appTop (AffineSpace.coord S
          (⟨Fin.cast (Nat.add_sub_cancel' hn1) (Fin.natAdd 1 j)⟩ :
            ULift.{u} (Fin (m + 1)))) := hGH3
    have hcomm : (ψGH : (H.comap φG).subscheme ⟶ 𝔸(ULift.{u} (Fin m); S)) = ε ≫ ψH := by
      refine AffineSpace.hom_ext ?_ ?_
      · have e : (ε ≫ ψH) ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) =
            (H.comap φG).subschemeι ≫ ψG ≫ (𝔸(ULift.{u} (Fin (m + 1)); S) ↘ S) := by
          rw [hε, hF6]; simp only [Category.assoc]
        exact hGH1.trans e.symm
      · rintro ⟨j⟩
        rw [hGH3' j, hε]
        have hidx : (Fin.cast (Nat.add_sub_cancel' hn1) (Fin.natAdd 1 j) : Fin (m + 1)) =
            j.succ := Fin.ext (by simp [add_comm])
        rw [hidx, appTop_comp']
        rw [show (AffineSpace.coord S (⟨j.succ⟩ : ULift.{u} (Fin (m + 1)))) =
          (AffineSpace.reindex
            (fun j : ULift.{u} (Fin m) ↦ (⟨j.down.succ⟩ : ULift.{u} (Fin (m + 1)))) S).appTop
              (AffineSpace.coord S (⟨j⟩ : ULift.{u} (Fin m))) from
          (reindex_succ_appTop S m j).symm, ← appTop_comp' ψG, hF1]
        simp only [appTop_comp']
    have : Etale (ε ≫ ψH) := by rw [← hcomm]; exact hGH4
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) ε ψH inferInstance this
  have hF9 : (H.comap φG).subschemeι ≫ ψG ≫ AffineSpace.reindex
      (fun j : ULift.{u} (Fin m) ↦ (⟨j.down.succ⟩ : ULift.{u} (Fin (m + 1)))) S = ε ≫ ψH := by
    rw [hF1, hε]; simp only [Category.assoc]
  have hGz : ∀ I : O.toScheme.IdealSheafData, I = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {ψG.appTop (AffineSpace.coord S (⟨0⟩ : ULift.{u} (Fin (m + 1))))}) →
      I.subschemeι.appTop (ψG.appTop (AffineSpace.coord S (⟨0⟩ : ULift.{u} (Fin (m + 1))))) = 0 := by
    rintro I rfl
    exact Helpers_lem_tzn1_submanifold_chart.appTop_subschemeι_ofIdealTop_eq_zero _
      (Set.mem_singleton _)
  have hgt : ((H.comap φG).subschemeι ≫ O.ι ≫ fT).appTop t = 0 := by
    rw [appTop_comp', appTop_comp', ← hψ]
    exact hGz _ hF5
  have hker : ι₀.ker ≤ ((H.comap φG).subschemeι ≫ O.ι ≫ fT).ker := by
    have hk : ι₀.ker = H.comap φ' := Scheme.IdealSheafData.ker_subschemeι _
    rw [hk]
    have key : ∀ I : X.IdealSheafData, I = Scheme.IdealSheafData.ofIdealTop (Ideal.span
        (Set.range fun i : Fin 1 ↦ ψ'.appTop
          (AffineSpace.coord S' (⟨Fin.castLE hm' i⟩ : ULift.{u} (Fin (m'' + 1)))))) →
        I ≤ ((H.comap φG).subschemeι ≫ O.ι ≫ fT).ker := by
      rintro I rfl
      refine Helpers_lem_tzn1_submanifold_chart.ofIdealTop_span_le_ker _ _ ?_
      rintro _ ⟨i, rfl⟩
      have : i = 0 := Subsingleton.elim _ _
      subst this
      exact hgt
    exact key _ hX0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (H.comap φG).subscheme ⟶ (H.comap φ').subscheme,
      ℓ ≫ ι₀ = (H.comap φG).subschemeι ≫ O.ι ≫ fT :=
    ⟨IsClosedImmersion.lift ι₀ _ hker, IsClosedImmersion.lift_fac _ _ _⟩
  have hℓ2 : ℓ = ((H.comap φG).subschemeι ≫ O.ι) ≫ sT ≫ a := by
    refine hOdiag _ _ ℓ (fun x => ?_) (by rw [hℓ]; simp only [Category.assoc])
    exact ((H.comap φG).subschemeι x).2
  have hρφ : ρ ≫ φH = (O.ι ≫ sT ≫ a) ≫ φ0 := by
    rw [hρ]; simp only [Category.assoc, hra]
  have hF7 : ε ≫ φH ≫ H.subschemeι = (H.comap φG).subschemeι ≫ φG := by
    have h5 : (H.comap φG).subschemeι ≫ O.ι ≫ sT ≫ a ≫ ι₀ =
        (H.comap φG).subschemeι ≫ O.ι ≫ fT := by
      rw [← hℓ, hℓ2]; simp only [Category.assoc]
    calc ε ≫ φH ≫ H.subschemeι = (H.comap φG).subschemeι ≫ (ρ ≫ φH) ≫ H.subschemeι := by
          rw [hε]; simp only [Category.assoc]
      _ = (H.comap φG).subschemeι ≫ ((O.ι ≫ sT ≫ a) ≫ φ0) ≫ H.subschemeι := by rw [hρφ]
      _ = ((H.comap φG).subschemeι ≫ O.ι ≫ sT ≫ a ≫ ι₀) ≫ φ' := by
          simp only [Category.assoc, h1]
      _ = (H.comap φG).subschemeι ≫ φG := by
          rw [h5, hφG]; simp only [Category.assoc]
  obtain ⟨u₀, hu₀⟩ := hptH
  obtain ⟨y₀, hy₀⟩ := hpt0
  obtain ⟨x₀, hx₀r, hx₀a⟩ := hPpt u₀ y₀ (by rw [hu₀, hy₀])
  obtain ⟨q, hqO, hqf, hqs⟩ := hOpt x₀
  have hφGq : φG ⟨q, hqO⟩ = H.subschemeι.base h := by
    have e : φG ⟨q, hqO⟩ = φ' (fT q) := by subst hφG; rfl
    rw [e, hqf, hx₀a]
    show φ' (ι₀ y₀) = _
    rw [← Scheme.Hom.comp_apply, ← h1, Scheme.Hom.comp_apply, hy₀]
  have hHsup : H.subschemeι.base h ∈ H.support := by
    have h0 : H.subschemeι h ∈ Set.range H.subschemeι := ⟨h, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at h0
    exact h0
  have hsup : (⟨q, hqO⟩ : O.toScheme) ∈ (H.comap φG).support := by
    rw [Scheme.IdealSheafData.support_comap]
    show φG ⟨q, hqO⟩ ∈ H.support
    rw [hφGq]
    exact hHsup
  have hmem : ∃ z : (H.comap φG).subscheme,
      (H.comap φG).subschemeι z = (⟨q, hqO⟩ : O.toScheme) := by
    have h0 : (⟨q, hqO⟩ : O.toScheme) ∈ Set.range (H.comap φG).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hsup
    exact h0
  obtain ⟨z, hz⟩ := hmem
  refine ⟨O.toScheme, φG, ψG, ε, hEφG, ⟨⟨q, hqO⟩, hφGq⟩, hEψG, hF3, hF4, hF5, hEε, hF7, hF9,
    ⟨z, ?_⟩⟩
  rw [Scheme.Hom.comp_apply, hz, hφGq]

end TubularAux

/-- **Tubular charts.** Let `H` be a `B`-submanifold of codimension `1` of the `B`-scheme
`(W, D_W, f)` and `cH = (V, u, Q, θ, m, φ_H, ψ_H)` a toroidal chart of
`(H, (D_W ∩ H)_red, f|_H)` at `h`. Then there are a toroidal chart `(V, u, Q, θ, m + 1, φ_G, ψ_G)`
of `(W, D_W, f)` at `h`, `φ_G : G ⟶ W`, and an étale `ε : G_0 = φ_G⁻¹(H) ⟶ U_H` such that
`𝓘_H 𝒪_G = (ψ_G^* z_1)`, `φ_H ∘ ε = φ_G|_{G_0}`, `pr_{M_H} ∘ ψ_G|_{G_0} = ψ_H ∘ ε`, and some point
of `G_0` lies over `h`. -/
@[mmp "lem_tzn1_al_pushforward_exists_tubular_chart"]
public theorem ToroidalChartOverBase.exists_tubular_chart {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    {h : H.subscheme}
    (cH : ToroidalChartOverBase sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical h) :
    -- `u : V ⟶ 𝔸^r`, the morphism of the base chart
    let uV : cH.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin cH.r) →₀ ℕ))) :=
      cH.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (cH.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin cH.r) ↦ cH.V.topIso.inv (cH.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin cH.r) →₀ ℕ)) ⟶
            Γ(cH.V.toScheme, ⊤))
    -- `𝔸_Q ⟶ 𝔸^r`, induced by `θ`
    let θA := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k cH.θ))
    ∃ (G : Scheme.{u}) (φG : G ⟶ W) (ψG : G ⟶ 𝔸(ULift.{u} (Fin (cH.m + 1)); pullback uV θA))
      (ε : (H.comap φG).subscheme ⟶ cH.U),
      -- `(V, u, Q, θ, m + 1, φ_G, ψ_G)` is a toroidal chart of `(W, D_W, f)` at `h`
      Etale φG ∧
      H.subschemeι.base h ∈ Set.range φG.base ∧
      Set.range (φG ≫ f).base ⊆ (cH.V : Set B) ∧
      Etale ψG ∧
      ψG ≫ (𝔸(ULift.{u} (Fin (cH.m + 1)); pullback uV θA) ↘ pullback uV θA) ≫
          pullback.fst uV θA ≫ cH.V.ι = φG ≫ f ∧
      DW.comap φG = ((monoidToricBoundary k cH.Q).comap
        ((𝔸(ULift.{u} (Fin (cH.m + 1)); pullback uV θA) ↘ pullback uV θA) ≫
          pullback.snd uV θA)).comap ψG ∧
      -- `𝓘_H 𝒪_G = (ψ_G^* z_1)`
      H.comap φG = Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {ψG.appTop (AffineSpace.coord (pullback uV θA) ⟨0⟩)}) ∧
      -- `ε : G_0 ⟶ U_H` is étale
      Etale ε ∧
      -- `φ_H ∘ ε = φ_G|_{G_0}`
      ε ≫ cH.φ ≫ H.subschemeι = (H.comap φG).subschemeι ≫ φG ∧
      -- `pr_{M_H} ∘ ψ_G|_{G_0} = ψ_H ∘ ε`
      (H.comap φG).subschemeι ≫ ψG ≫
          AffineSpace.reindex (fun j : ULift.{u} (Fin cH.m) ↦ ⟨j.down.succ⟩) (pullback uV θA) =
        ε ≫ cH.ψ ∧
      -- some point of `G_0` lies over `h`
      H.subschemeι.base h ∈ Set.range ((H.comap φG).subschemeι ≫ φG).base := by
  intro uV θA
  haveI := cH.etale_φ
  haveI := cH.etale_ψ
  have hmem : H.subschemeι.base h ∈ H.support := by
    have h0 : H.subschemeι h ∈ Set.range H.subschemeι := ⟨h, rfl⟩
    rwa [Scheme.IdealSheafData.range_subschemeι] at h0
  unfold IsSubmanifoldOverBase at hH
  obtain ⟨U, hw, s, hrel, hid⟩ := hH _ hmem
  unfold IsRelativeParameters at hrel
  obtain ⟨c, x, hx, hn, hgerm⟩ := hrel
  obtain ⟨Ux, hxU, hcomap⟩ := exists_open_comap_eq c.φ U H s hid
    (fun i => c.ψ.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)) x _ hx hw
    (fun i => (hgerm i).1)
  have hH' : H.comap (Ux.ι ≫ c.φ) = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
      fun i : Fin 1 ↦ (Ux.ι ≫ c.ψ).appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩))) := hcomap
  obtain ⟨φ0, ψ0, h1, h2, h3, hE0, hpt0, -, hψ0, hpr0, hbd0⟩ :=
    ToroidalChartOverBase.exists_chart_subscheme H h c x hx Ux hxU hn hH'
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI : Etale (Ux.ι ≫ c.φ) := inferInstance
  haveI : Etale (Ux.ι ≫ c.ψ) := inferInstance
  obtain ⟨G, φG, ψG, ε, e1, e2, e3, epr, e4, e5, e6, e7, e8, e9⟩ :=
    TubularAux.exists_tubular_aux f H DW h hn (Ux.ι ≫ c.φ) (Ux.ι ≫ c.ψ) (pullback.snd _ _)
      (pullback.fst _ _ ≫ c.V.ι) (monoidToricBoundary k c.Q) hH'
      (by rw [Category.assoc, c.pr_comp_ψ, Category.assoc])
      (by rw [Scheme.IdealSheafData.comap_comp DW Ux.ι c.φ, c.comap_eq]
          exact (Scheme.IdealSheafData.comap_comp _ Ux.ι c.ψ).symm)
      φ0 ψ0 h1 h2 h3 hE0 hψ0 hpt0 hpr0 hbd0 cH.φ cH.ψ (pullback.snd uV θA)
      (pullback.fst uV θA ≫ cH.V.ι) (monoidToricBoundary k cH.Q) cH.mem_range cH.pr_comp_ψ
      cH.comap_eq
  refine ⟨G, φG, ψG, ε, e1, e2, ?_, e3, epr, e4, e5, e6, e7, e8, e9⟩
  have hsub : Set.range (ψG ≫ (𝔸(ULift.{u} (Fin (cH.m + 1)); pullback uV θA) ↘ pullback uV θA) ≫
      pullback.fst uV θA ≫ cH.V.ι).base ⊆ Set.range cH.V.ι.base := by
    rintro _ ⟨y, rfl⟩
    exact ⟨pullback.fst uV θA ((𝔸(ULift.{u} (Fin (cH.m + 1)); pullback uV θA) ↘
      pullback uV θA) (ψG y)), rfl⟩
  rw [epr, Scheme.Opens.range_ι] at hsub
  exact hsub

end MMP

end
