module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.PointStabilizer
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphism
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphismEtaleLocal
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField

/-!
# Transport of toroidality along an étale roof through a fibre product

Let a group `k`-scheme `H` act on `k`-schemes `S̃`, `X₀` and `M'`, let `ξ : S̃ ⟶ S` and
`b₀ : X₀ ⟶ S` be morphisms of `k`-schemes, and let `P₀ = S̃ ×_S X₀` carry an `H`-action for which
both projections `p₀₁ : P₀ ⟶ S̃` and `p₀₂ : P₀ ⟶ X₀` are equivariant. Assume `p₀₂` étale, and let
`q : P₀ ⟶ M'` be an étale equivariant morphism with `p₀₂⁻¹(D₀) = q⁻¹(D')` for closed subschemes
`D₀ ⊆ X₀`, `D' ⊆ M'`. Let `z̃` be a `k`-point of `S̃` fixed by `H`, `s'` a `k`-point of `X₀` with
`b₀ ∘ s' = ξ ∘ z̃`, and `h` in the stabilizer of `s'`. Then `x' = q(z̃, s')` is a closed point of
`M'` fixed by `h`, and `h` is toroidal at `s'` with respect to `D₀` if and only if it is toroidal
at `x'` with respect to `D'`. Indeed `(z̃, s')` is fixed by `h`, and toroidality is transported
along the étale maps `p₀₂` and `q` (`isToroidalEndomorphismAt_iff_of_etale`).

## Main results

* `isToroidalEndomorphismAt_iff_of_etale_pullback`: the point `x' = q(z̃, s')` is a closed point of
  `M'` fixed by `h`, and `h` is toroidal at `s'` with respect to `D₀` if and only if it is toroidal
  at `x'` with respect to `D'`.

## Implementation notes

* As in `pointStabilizer`, the acting group is a group object `G` of `Over (Spec k)` and
  actions are `CategoryTheory.ModObj` structures, equivariance being `CategoryTheory.IsModHom`.
  In [AT14] `G` is a finite subgroup of the torus over `ℂ`; the proof only uses the action of
  the single `k`-point `h`, so any group object and any algebraically closed field `k` are
  allowed.
* An element `h` of `G(k)` acts on a `k`-scheme `X` by `lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`.
  A `k`-point `z̃` is fixed by `G` when the orbit map `G ⟶ S̃, g ↦ g · z̃` is constant at `z̃`.
* `P₀` is the fibre product `pullback ξ.left b₀.left` of schemes, a `k`-scheme through `S̃`.
* In [AT14] `X₀`, `M'` and `P₀` are of finite type over `k`, `D₀`, `D'` reduced and `H`-stable,
  and `H` acts on `S`. Only local finiteness of `X₀` and `M'` is used (`P₀` is étale over `X₀`),
  and toroidality only sees the radicals of the boundaries, which agree on `P₀` since
  `p₀₂⁻¹(D₀) = q⁻¹(D')`; so none of the other assumptions is needed.
* The fixed point `h · x' = x'` is part of the conclusion, so the toroidality condition at `x'`
  is stated under an existential over the proof `h ∈ G_{x'}`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
* [D. Abramovich, M. Temkin,
  *Torification of diagonalizable group actions on toroidal schemes*][AT14], arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-- The action of a `k`-point `h` of `G` commutes with every equivariant morphism. -/
private lemma smul_point_comp {k : Type u} [Field k] {G A B : Over (Spec (.of k))} [GrpObj G]
    [ModObj G A] [ModObj G B] (f : A ⟶ B) [IsModHom G f] (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (lift (toUnit A ≫ h) (𝟙 A) ≫ ModObj.smul (M := G) (X := A)) ≫ f =
      f ≫ lift (toUnit B ≫ h) (𝟙 B) ≫ ModObj.smul (M := G) (X := B) := by
  have key : lift (toUnit A ≫ h) (𝟙 A) ≫ MonoidalLeftActionStruct.actionHomRight G f =
      f ≫ lift (toUnit B ≫ h) (𝟙 B) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonoidalLeftActionStruct.actionHomRight]
  rw [Category.assoc, IsModHom.smul_hom, ← Category.assoc, key, Category.assoc]

/-- A point is fixed by the action of `h` iff `h` lies in its stabilizer. -/
private lemma mem_pointStabilizer_iff' {k : Type u} [Field k] {G X : Over (Spec (.of k))}
    [GrpObj G] [ModObj G X] (x h : _) :
    h ∈ pointStabilizer G X x ↔
      x ≫ lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) = x := by
  have e : x ≫ lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) =
      lift h x ≫ ModObj.smul (M := G) (X := X) := by
    rw [← Category.assoc, comp_lift, ← Category.assoc,
      Subsingleton.elim (x ≫ toUnit _) (𝟙 _)]
    simp
  rw [e, MulAction.mem_stabilizer_iff, Hom.smul_def]

/-- A `k`-point of a `k`-scheme locally of finite type is a closed point. -/
private lemma isClosed_singleton_kPoint {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    IsClosed ({y.left (IsLocalRing.closedPoint k)} : Set Y.left) := by
  have hcp : IsClosed ({IsLocalRing.closedPoint k} : Set (Spec (.of k))) := by
    have : ({IsLocalRing.closedPoint k} : Set (Spec (.of k))) = Set.univ :=
      Set.eq_univ_of_forall fun y => Subsingleton.elim y _
    rw [this]; exact isClosed_univ
  haveI : LocallyOfFiniteType (𝟙 (Spec (.of k))) := inferInstance
  exact (closedPoints_of_locallyOfFiniteType_field k).2.2 (𝟙 _) Y.hom y.left (by
    simpa using Over.w y) _ hcp

private lemma isToroidalEndomorphismAt_congr_point {X : Scheme.{u}} (f : X ⟶ X)
    (D : X.IdealSheafData) {x y : X} (e : x = y) (hx : f x = x) (hy : f y = y) :
    IsToroidalEndomorphismAt f D x hx ↔ IsToroidalEndomorphismAt f D y hy := by
  subst e; exact Iff.rfl

/-- **Toroidality transported through a fibre product.** Let the group `k`-scheme `G` act on
`S̃`, `X₀`, `M'` and on `P₀ = S̃ ×_S X₀` with equivariant projections `p₀₁`, `p₀₂`, let `p₀₂` and
`q : P₀ ⟶ M'` be étale with `q` equivariant and `p₀₂⁻¹(D₀) = q⁻¹(D')`, let `z̃` be a `k`-point of
`S̃` fixed by `G`, `s'` a `k`-point of `X₀` with `s' ≫ b₀ = z̃ ≫ ξ`, and `h ∈ G_{s'}`. Then
`x' = q(z̃, s')` is fixed by `h` and is a closed point of `M'`, and `h` is toroidal at `s'` with
respect to `D₀` if and only if `h` is toroidal at `x'` with respect to `D'`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_transport"]
public theorem isToroidalEndomorphismAt_iff_of_etale_pullback {k : Type u} [Field k]
    [IsAlgClosed k] {G : Over (Spec (.of k))} [GrpObj G]
    {S' S X₀ M' : Over (Spec (.of k))} [ModObj G S'] [ModObj G X₀] [ModObj G M']
    [LocallyOfFiniteType X₀.hom] [LocallyOfFiniteType M'.hom]
    (ξ : S' ⟶ S) (b₀ : X₀ ⟶ S) (D₀ : X₀.left.IdealSheafData) (D' : M'.left.IdealSheafData) :
    -- the fibre product `P₀ = S̃ ×_S X₀` as a `k`-scheme, with its two projections
    let P₀ : Over (Spec (.of k)) := Over.mk (pullback.fst ξ.left b₀.left ≫ S'.hom)
    let p₀₁ : P₀ ⟶ S' := Over.homMk (pullback.fst ξ.left b₀.left)
    let p₀₂ : P₀ ⟶ X₀ := Over.homMk (pullback.snd ξ.left b₀.left) (by
      dsimp only [P₀, Over.mk_hom]
      rw [← Over.w ξ, ← Over.w b₀, ← Category.assoc, ← Category.assoc, pullback.condition])
    ∀ [ModObj G P₀], IsModHom G p₀₁ → IsModHom G p₀₂ → Etale p₀₂.left →
    ∀ (q : P₀ ⟶ M'), IsModHom G q → Etale q.left → D₀.comap p₀₂.left = D'.comap q.left →
    -- a `k`-point `z̃` of `S̃` fixed by `G`
    ∀ (z : 𝟙_ (Over (Spec (.of k))) ⟶ S'),
      lift (𝟙 G) (toUnit G ≫ z) ≫ ModObj.smul (M := G) (X := S') = toUnit G ≫ z →
    -- a `k`-point `s'` of `X₀` over `ξ ∘ z̃`, and `h ∈ G_{s'}`
    ∀ (s' : 𝟙_ (Over (Spec (.of k))) ⟶ X₀) (hs : s' ≫ b₀ = z ≫ ξ)
      (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hh : h ∈ pointStabilizer G X₀ s'),
    -- the point `p̃ = (z̃, s')` of `P₀` and its image `x' = q(p̃)` in `M'`
    let p : 𝟙_ (Over (Spec (.of k))) ⟶ P₀ :=
      Over.homMk (pullback.lift z.left s'.left (congrArg CommaMorphism.left hs).symm) (by
        dsimp only [P₀, Over.mk_hom]
        rw [pullback.lift_fst_assoc, Over.w z])
    let x' : 𝟙_ (Over (Spec (.of k))) ⟶ M' := p ≫ q
    ∃ hx : h ∈ pointStabilizer G M' x',
      IsClosed ({x'.left (IsLocalRing.closedPoint k)} : Set M'.left) ∧
      (IsToroidalEndomorphismAt
          (lift (toUnit X₀ ≫ h) (𝟙 _) ≫ ModObj.smul (M := G) (X := X₀)).left D₀
          (s'.left (IsLocalRing.closedPoint k)) (by
            rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hh
            have hx : s' ≫ lift (toUnit X₀ ≫ h) (𝟙 _) ≫ ModObj.smul (M := G) (X := X₀) = s' := by
              rw [← Category.assoc, comp_lift, ← Category.assoc,
                Subsingleton.elim (s' ≫ toUnit _) (𝟙 _)]
              simpa using hh
            conv_rhs => rw [← hx]
            rfl) ↔
        IsToroidalEndomorphismAt
          (lift (toUnit M' ≫ h) (𝟙 _) ≫ ModObj.smul (M := G) (X := M')).left D'
          (x'.left (IsLocalRing.closedPoint k)) (by
            rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hx
            have hx' : x' ≫ lift (toUnit M' ≫ h) (𝟙 _) ≫ ModObj.smul (M := G) (X := M') = x' := by
              rw [← Category.assoc, comp_lift, ← Category.assoc,
                Subsingleton.elim (x' ≫ toUnit _) (𝟙 _)]
              simpa using hx
            conv_rhs => rw [← hx']
            rfl)) := by
  intro P₀ p₀₁ p₀₂ _ h1 h2 e2 q hq eq hD z hz s' hs h hh p x'
  have hx0 := (mem_pointStabilizer_iff' s' h).1 hh
  have hz' : z ≫ lift (toUnit S' ≫ h) (𝟙 S') ≫ ModObj.smul (M := G) (X := S') = z := by
    have e1 : h ≫ lift (𝟙 G) (toUnit G ≫ z) = lift h z := by
      rw [comp_lift, Category.comp_id, ← Category.assoc,
        Subsingleton.elim (h ≫ toUnit G) (𝟙 _), Category.id_comp]
    have e2' : z ≫ lift (toUnit S' ≫ h) (𝟙 S') = lift h z := by
      rw [comp_lift, ← Category.assoc, Subsingleton.elim (z ≫ toUnit S') (𝟙 _), Category.id_comp,
        Category.comp_id]
    have := congrArg (fun t => h ≫ t) hz
    simp only [← Category.assoc, e1, Subsingleton.elim (h ≫ toUnit G) (𝟙 _),
      Category.id_comp] at this
    rw [← Category.assoc, e2']
    exact this
  have hp1 : p ≫ p₀₁ = z := by
    apply Over.OverMorphism.ext
    simp [p, p₀₁]
  have hp2 : p ≫ p₀₂ = s' := by
    apply Over.OverMorphism.ext
    simp [p, p₀₂]
  have A1 : p ≫ (lift (toUnit P₀ ≫ h) (𝟙 P₀) ≫ ModObj.smul (M := G) (X := P₀)) ≫ p₀₁ =
      p ≫ p₀₁ := by
    rw [smul_point_comp, ← Category.assoc, hp1]
    exact hz'
  have A2 : p ≫ (lift (toUnit P₀ ≫ h) (𝟙 P₀) ≫ ModObj.smul (M := G) (X := P₀)) ≫ p₀₂ =
      p ≫ p₀₂ := by
    rw [smul_point_comp, ← Category.assoc, hp2]
    exact hx0
  have hpfix : p ≫ lift (toUnit P₀ ≫ h) (𝟙 P₀) ≫ ModObj.smul (M := G) (X := P₀) = p := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have := congrArg CommaMorphism.left A1
      simp only [Over.comp_left, Category.assoc] at this ⊢
      exact this
    · have := congrArg CommaMorphism.left A2
      simp only [Over.comp_left, Category.assoc] at this ⊢
      exact this
  have hx : x' ≫ lift (toUnit M' ≫ h) (𝟙 M') ≫ ModObj.smul (M := G) (X := M') = x' := by
    show (p ≫ q) ≫ lift (toUnit M' ≫ h) (𝟙 M') ≫ ModObj.smul (M := G) (X := M') = p ≫ q
    rw [Category.assoc, ← smul_point_comp q h, ← Category.assoc, hpfix]
  have hLP : LocallyOfFiniteType P₀.hom := by
    have : P₀.hom = p₀₂.left ≫ X₀.hom := (Over.w p₀₂).symm
    rw [this]; infer_instance
  have hclP := isClosed_singleton_kPoint p
  have hfixP : (lift (toUnit P₀ ≫ h) (𝟙 P₀) ≫ ModObj.smul (M := G) (X := P₀)).left
      (p.left (IsLocalRing.closedPoint k)) = p.left (IsLocalRing.closedPoint k) := by
    have := congrArg (fun t => t.left (IsLocalRing.closedPoint k)) hpfix
    exact this
  have hc2 := congrArg CommaMorphism.left (smul_point_comp p₀₂ h)
  have hcq := congrArg CommaMorphism.left (smul_point_comp q h)
  simp only [Over.comp_left] at hc2 hcq
  have T1 := isToroidalEndomorphismAt_iff_of_etale (k := k) X₀.hom P₀.hom p₀₂.left
    (Over.w p₀₂) D₀ (D₀.comap p₀₂.left).radical rfl
    (lift (toUnit X₀ ≫ h) (𝟙 X₀) ≫ ModObj.smul (M := G) (X := X₀)).left
    (lift (toUnit P₀ ≫ h) (𝟙 P₀) ≫ ModObj.smul (M := G) (X := P₀)).left
    (by simpa [Over.comp_left] using hc2) hclP hfixP
  have T2 := isToroidalEndomorphismAt_iff_of_etale (k := k) M'.hom P₀.hom q.left
    (Over.w q) D' (D'.comap q.left).radical rfl
    (lift (toUnit M' ≫ h) (𝟙 M') ≫ ModObj.smul (M := G) (X := M')).left
    (lift (toUnit P₀ ≫ h) (𝟙 P₀) ≫ ModObj.smul (M := G) (X := P₀)).left
    (by simpa [Over.comp_left] using hcq) hclP hfixP
  rw [← hD] at T2
  have hpt1 : p₀₂.left (p.left (IsLocalRing.closedPoint k)) = s'.left (IsLocalRing.closedPoint k) :=
    congrArg (fun t => t.left (IsLocalRing.closedPoint k)) hp2
  refine ⟨(mem_pointStabilizer_iff' x' h).2 hx, isClosed_singleton_kPoint x', ?_⟩
  exact (isToroidalEndomorphismAt_congr_point _ D₀ hpt1 _ _).symm.trans (T1.symm.trans T2)

end MMP
