module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStepLocalMaps
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantCharts

/-!
# The glued quotient morphism to the relative `Proj`

Let `(W_i, T_i) → ⋯ → (W_0, 1)` be a cobordant sequence on a log smooth `B`-scheme `W_0` of finite
type over an algebraically closed field `k` of characteristic zero, over an SNC base `(B, D_B)`,
let `π : W_i → Y` be a good quotient by `T_i`, and let `σ : W_{i+1} → W_i` be a cobordant blow-up
along a centre `J = K^{1/d}` with `T_i`-stable ideals of sections `J_e`, exceptional coordinate
`s`, `u = s⁻¹`, and the action of `T_{i+1} = T_i × 𝔾ₘ` on `W_{i+1}` lifting that of `T_i`. Let `𝒜`
be the graded algebra of invariants over `Y`, identified over every affine open `V ⊆ Y` with
`⨁_{e ≥ 0} J_e(π⁻¹ V)_0 u^e` by `ι`, and let `τ : Proj_Y 𝒜 → Y` be its relative `Proj`.

For an affine open `V ⊆ Y`, `E > 0` and `h ∈ 𝒜(V)_E`, let `D(h) ⊆ σ⁻¹(π⁻¹ V)` be the
non-vanishing locus of `h = (ι h) u^E`, `D_+(h) ⊆ τ⁻¹(V)` the chart `Spec (𝒜(V)_h)_0`, and
`π_h : D(h) → D_+(h)` the morphism of the inclusion `(𝒜(V)_h)_0 ⊆ 𝒪(D(h))`. The `D(h)` cover
`W_{i+1}` (`IsGoodQuotient.exists_invariant_mem_basicOpen_of_isCobordantBlowup`) and the `π_h`
agree on overlaps (`IsGoodQuotient.relativeProj_localQuotientMaps_compatible`), so they glue to a
unique morphism `π_{i+1} : W_{i+1} → Proj_Y 𝒜`; it lies over `π ∘ σ` and
`π_{i+1}⁻¹(D_+(h)) = D(h)`.

## Main results

* `IsGoodQuotient.exists_unique_glue_localQuotientMaps`: there is a unique morphism
  `π_{i+1} : W_{i+1} ⟶ Proj_Y 𝒜` restricting to `π_h` on every `D(h)`; it satisfies
  `π_{i+1} ≫ τ = σ ≫ π` and `π_{i+1}⁻¹(D_+(h)) = D(h)`.

## Implementation notes

* The hypotheses consist of the cobordant sequence `S` ending at `W_i = X`, the torus `T_i`
  presented as `Spec k[M]` by `φ` with `M` free of finite rank, the lifted action `act'`, and the
  graded algebra `𝒜` with its identification `ι`, where `p = W_i → B → Spec k` and `G = T_i`.
  The sequence `S` and the presentation `φ` enter only through the covering by the `D(h)`.
* The open `D(h)` is `X'.basicOpen y` for the section `y` of `σ⁻¹(π⁻¹ V)` with
  `y s^E = σ^*(ι h)`. The morphism `π_h` is built from any ring map `ψ : (𝒜(V)_h)_0 → 𝒪(D(y))`
  with `ψ(a/h^n) · y^n = w` whenever `w s^{nE} = σ^*(ι a)` (such a `ψ` exists and is unique),
  followed by `AlgebraicGeometry.Proj.awayι` and the open immersion
  `Stacks.RelativeProj.Situation.relativeProjChart`; the restriction property holds for every
  such `ψ`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*, arXiv:2203.03090]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite Limits

universe u

namespace MMP

section GlueAux

/-- Morphisms out of the members of a family of opens of `X'` that cover `X'` and agree on the
pairwise intersections glue to a unique morphism on `X'`. -/
private theorem glue_aux {X' R : Scheme.{u}} {J : Type u} (D : J → X'.Opens)
    (f : ∀ j, (D j).toScheme ⟶ R) (hcov : ∀ x : X', ∃ j, x ∈ D j)
    (hc : ∀ i j, X'.homOfLE (inf_le_left : D i ⊓ D j ≤ D i) ≫ f i =
      X'.homOfLE (inf_le_right : D i ⊓ D j ≤ D j) ≫ f j) :
    ∃ π' : X' ⟶ R, (∀ j, (D j).ι ≫ π' = f j) ∧
      ∀ π'' : X' ⟶ R, (∀ j, (D j).ι ≫ π'' = f j) → π'' = π' := by
  let 𝒰 : X'.OpenCover := Scheme.Cover.mkOfCovers J (fun j => (D j).toScheme) (fun j => (D j).ι)
    (fun x => by obtain ⟨j, hj⟩ := hcov x; exact ⟨j, ⟨x, hj⟩, rfl⟩)
  have hglue : ∀ i j : J,
      Limits.pullback.fst (D i).ι (D j).ι ≫ f i = Limits.pullback.snd (D i).ι (D j).ι ≫ f j := by
    intro i j
    have hp := isPullback_opens_inf (D i) (D j)
    refine (cancel_epi hp.isoPullback.hom).1 ?_
    have e1 : hp.isoPullback.hom ≫ Limits.pullback.fst (D i).ι (D j).ι =
        X'.homOfLE inf_le_left := hp.isoPullback_hom_fst
    have e2 : hp.isoPullback.hom ≫ Limits.pullback.snd (D i).ι (D j).ι =
        X'.homOfLE inf_le_right := hp.isoPullback_hom_snd
    rw [← Category.assoc, e1, ← Category.assoc, e2]
    exact hc i j
  exact ⟨𝒰.glueMorphisms f hglue, fun j => 𝒰.ι_glueMorphisms f hglue j,
    fun π'' h => 𝒰.hom_ext _ _ (fun j => (h j).trans (𝒰.ι_glueMorphisms f hglue j).symm)⟩

/-- Two morphisms out of `X'` agree if they agree on the members of a family of opens covering
`X'`. -/
private theorem hom_ext_aux {X' R : Scheme.{u}} {J : Type u} (D : J → X'.Opens)
    (hcov : ∀ x : X', ∃ j, x ∈ D j) (g₁ g₂ : X' ⟶ R)
    (h : ∀ j, (D j).ι ≫ g₁ = (D j).ι ≫ g₂) : g₁ = g₂ := by
  let 𝒰 : X'.OpenCover := Scheme.Cover.mkOfCovers J (fun j => (D j).toScheme) (fun j => (D j).ι)
    (fun x => by obtain ⟨j, hj⟩ := hcov x; exact ⟨j, ⟨x, hj⟩, rfl⟩)
  exact 𝒰.hom_ext _ _ h

/-- If a morphism `π'` restricts on each member of a covering family of opens to `F j`, then the
preimage of `U` is `W` as soon as it is so on every member. -/
private theorem preimage_aux {X' R : Scheme.{u}} {J : Type u} (D : J → X'.Opens)
    (F : ∀ j, (D j).toScheme ⟶ R) (π' : X' ⟶ R) (hπ' : ∀ j, (D j).ι ≫ π' = F j)
    (hcov : ∀ x : X', ∃ j, x ∈ D j) (U : R.Opens) (W : X'.Opens)
    (h : ∀ j, F j ⁻¹ᵁ U = (D j).ι ⁻¹ᵁ W) : π' ⁻¹ᵁ U = W := by
  apply SetLike.ext
  intro x
  obtain ⟨j, hj⟩ := hcov x
  have e1 : π' x = F j ⟨x, hj⟩ := by
    rw [← hπ' j]
    rfl
  have h4 : F j ⟨x, hj⟩ ∈ U ↔ x ∈ W :=
    Eq.to_iff (congrArg (fun V : (D j).toScheme.Opens => (⟨x, hj⟩ : (D j).toScheme) ∈ V) (h j))
  show π' x ∈ U ↔ x ∈ W
  rw [e1]
  exact h4

end GlueAux

/-- **The glued quotient morphism.** Let `S` be a cobordant sequence over an SNC base on a
`B`-scheme `W` of finite type over `k`, ending at `X` with the action `act` of `T_n`, identified
with `Spec k[M]` by `φ`; let `π : X ⟶ Y` be a good quotient, `σ : X' ⟶ X` the cobordant blow-up
along `K^{1/d}` with exceptional coordinate `s` and lifted action `act'`, and `𝒜` the graded
algebra of invariants, identified over the affine opens `V ⊆ Y` with `⨁_{e ≥ 0} J_e(π⁻¹ V)_0 u^e`
by `ι`. Then there is a unique morphism `π' : X' ⟶ Proj_Y 𝒜` whose restriction to every `D(y)`,
for `h ∈ 𝒜_E(V)`, `E > 0`, `y s^E = σ^*(ι h)`, is the local quotient map `π_h`; it satisfies
`π' ≫ τ = σ ≫ π` and `π'⁻¹(D_+(h)) = D(y)`. -/
@[mmp "lem_tzn1_qt_tower_quotient_step_glue"]
public theorem IsGoodQuotient.exists_unique_glue_localQuotientMaps {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    [LocallyOfFiniteType (f ≫ sB)] [QuasiCompact (f ≫ sB)] {n : ℕ} {X : Scheme.{u}}
    {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s₀)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul)
    {Y : Scheme.{u}} {π : X ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk (fX ≫ sB)) M π)
    (K : X.IdealSheafData) (d : ℕ)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
      (Over.mk (σ ≫ fX ≫ sB)))
    (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ fX ≫ sB)), IsCobordantBlowup (fX ≫ sB) K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ fX ≫ sB))).left.appTop s)
    (𝒜 : SheafOfModules.GradedAlgebra.{u, u, u, u} Y.ringCatSheaf)
    (h₁ : ∀ (i j : ℤ) (V : Y.Opensᵒᵖ) (a : (𝒜.piece i).val.obj V)
      (b : (𝒜.piece j).val.obj V), (𝒜.mul i j).app V a b ≍ (𝒜.mul j i).app V b a)
    (h₂ : ∀ n < 0, IsZero (𝒜.piece n))
    (h₃ : ∀ n, (𝒜.piece n).IsQuasicoherent)
    (ι : ∀ (V : Y.Opens) (e : ℤ), (𝒜.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V))
    (hι : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (hO : IsAffineOpen (π ⁻¹ᵁ V)),
      let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
      let J : ℤ → Ideal Γ(X, U) := fun e ↦ (weightedSectionIdeal K d e).ideal U
      let R : M → AddSubgroup Γ(X, U) := fun χ ↦ homogeneousSections χ (Over.mk (fX ≫ sB)) U.1
      (∀ e : ℤ, Function.Injective (ι V e)) ∧
      (∀ e : ℕ, Set.range (ι V e) = (J e : Set Γ(X, U)) ∩ (R 0 : Set Γ(X, U))) ∧
      (∀ (e : ℤ) (x y : (𝒜.piece e).val.obj (op V)), ι V e (x + y) = ι V e x + ι V e y) ∧
      (∀ (e : ℤ) (r : Y.ringCatSheaf.obj.obj (op V)) (x : (𝒜.piece e).val.obj (op V)),
        ι V e (r • x) = π.app V r * ι V e x) ∧
      (∀ (i j : ℤ) (x : (𝒜.piece i).val.obj (op V)) (y : (𝒜.piece j).val.obj (op V)),
        ι V (i + j) ((𝒜.mul i j).app (op V) x y) = ι V i x * ι V j y) ∧
      ι V 0 (𝒜.one.eval (op V)) = 1 ∧
      (∀ (V' : Y.Opens) (_ : IsAffineOpen V') (h : V' ≤ V) (e : ℤ)
        (x : (𝒜.piece e).val.obj (op V)),
        ι V' e ((𝒜.piece e).val.map (homOfLE h).op x) =
          X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x))) :
    let 𝒮 : Stacks.RelativeProj.Situation.{u} := ⟨Y, 𝒜, h₁, h₂, h₃⟩
    let s' : ∀ V : Y.Opens, Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V) := fun V ↦ X'.presheaf.map (homOfLE le_top).op s
    -- `ψ` is the inclusion `(𝒜(V)_h)_0 = 𝒪(D(y))_0 ⊆ 𝒪(D(y))`: `ψ(a/h^n) · y^n = w` whenever
    -- `w s^{nE} = σ^*(ι a)`
    let IsInclusion : ∀ (V : Y.affineOpens) (E : ℕ) (h : (𝒜.piece E).val.obj (op V.1))
        (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
        (HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y)) → Prop :=
      fun V E h y ψ ↦
        ∀ (n : ℕ) (a : 𝒮.sectionPieces V.1 (n • E)) (w : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
          w * s' V.1 ^ (n • E) = σ.app (π ⁻¹ᵁ V.1) (ι V.1 (n • E : ℕ) a) →
          ψ (HomogeneousLocalization.Away.mk (𝒮.sectionRingGrading V.1)
              (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) n
              (DirectSum.of (𝒮.sectionPieces V.1) (n • E) a)
              (AddMonoidHom.mem_range.2 ⟨a, rfl⟩)) *
            X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op y ^ n =
          X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op w
    -- the chart `D_+(h) ⊆ Proj_Y 𝒜`
    let Dplus : ∀ (V : Y.affineOpens) (E : ℕ), (𝒜.piece E).val.obj (op V.1) →
        𝒮.relativeProj.Opens := fun V E h ↦
      𝒮.relativeProjChart V ''ᵁ
        Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)
    -- the morphism `π_h : D(y) ⟶ D_+(h) ⊆ Proj_Y 𝒜` of `ψ`
    let πh : ∀ (V : Y.affineOpens) (E : ℕ), 0 < E → ∀ (h : (𝒜.piece E).val.obj (op V.1))
        (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
        (HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y)) →
        ((X'.basicOpen y).toScheme ⟶ 𝒮.relativeProj) := fun V E hE h y ψ ↦
      (X'.basicOpen y).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)
          (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) hE ≫ 𝒮.relativeProjChart V
    -- `π'` restricts to `π_h` on every `D(h)`
    let IsGlued : (X' ⟶ 𝒮.relativeProj) → Prop := fun π' ↦
      ∀ (V : Y.affineOpens) (E : ℕ) (hE : 0 < E) (h : (𝒜.piece E).val.obj (op V.1))
        (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
        y * s' V.1 ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h) →
        ∀ ψ : HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
            (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y),
          IsInclusion V E h y ψ → (X'.basicOpen y).ι ≫ π' = πh V E hE h y ψ
    ∃ π' : X' ⟶ 𝒮.relativeProj,
      IsGlued π' ∧
      -- uniqueness
      (∀ π'' : X' ⟶ 𝒮.relativeProj, IsGlued π'' → π'' = π') ∧
      -- `τ ∘ π_{i+1} = π_i ∘ σ`
      π' ≫ 𝒮.relativeProjToBase = σ ≫ π ∧
      -- `π_{i+1}⁻¹(D_+(h)) = D(h)`
      (∀ (V : Y.affineOpens) (E : ℕ), 0 < E →
        ∀ (h : (𝒜.piece E).val.obj (op V.1)) (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
          y * s' V.1 ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h) →
          π' ⁻¹ᵁ Dplus V E h = X'.basicOpen y) := by
  intro 𝒮 s' IsInclusion Dplus πh IsGlued
  haveI : IsAffineHom π := hπ.1
  have hOaff : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (π ⁻¹ᵁ W) :=
    fun W hW => IsAffineHom.isAffine_preimage W hW
  have LM := IsGoodQuotient.relativeProj_localQuotientMaps_compatible M φ hφ hπ K d
    comap_weightedSectionIdeal σ s act' isCobordantBlowup smul_comp_σ smul_s 𝒜 h₁ h₂ h₃ ι hι
  have exψ : ∀ (V : Y.affineOpens) (E : ℕ) (hE : 0 < E) (h : (𝒜.piece E).val.obj (op V.1))
      (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)), y * s' V.1 ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h) →
      ∃ ψ : HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y),
        IsInclusion V E h y ψ := by
    intro V E hE h y hy
    have hO := hOaff V.1 V.2
    obtain ⟨hinj, hrange, hadd, -, hmul, hone, -⟩ := hι V.1 V.2 hO
    obtain ⟨θ, -, -, -, -, -, ψ, -, -, hψ⟩ :=
      IsGoodQuotient.exists_isLocalization_basicOpen_of_isCobordantBlowup M φ hφ hπ K d
        comap_weightedSectionIdeal σ s act' isCobordantBlowup smul_comp_σ smul_s 𝒜 h₁ h₂ h₃ V.1 hO
        (ι V.1) hinj hrange hadd hmul hone E hE h y hy
    exact ⟨ψ, hψ⟩
  have hcov : ∀ x : X', ∃ (V : Y.affineOpens) (E : ℕ) (_ : 0 < E)
      (h : (𝒜.piece E).val.obj (op V.1)) (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
      y * s' V.1 ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h) ∧ x ∈ X'.basicOpen y := by
    intro x
    obtain ⟨W, hWaff, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := π (σ x))
      (U := ⊤) trivial
    have hO := hOaff W hWaff
    obtain ⟨e, g, y, he, hgJ, hgR, hy, hxy⟩ :=
      IsGoodQuotient.exists_invariant_mem_basicOpen_of_isCobordantBlowup hB S M φ hφ hπ K d
        comap_weightedSectionIdeal σ s isCobordantBlowup W hO x hxW
    obtain ⟨hinj, hrange, -⟩ := hι W hWaff hO
    have hg : g ∈ Set.range (ι W e) := by
      rw [hrange e]
      exact ⟨hgJ, hgR⟩
    obtain ⟨h, rfl⟩ := hg
    exact ⟨⟨W, hWaff⟩, e, he, h, y, hy, hxy⟩
  let J := Σ' (V : Y.affineOpens) (E : ℕ) (h : (𝒜.piece E).val.obj (op V.1))
    (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1))
    (ψ : HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
      (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y)),
    0 < E ∧ y * s' V.1 ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h) ∧ IsInclusion V E h y ψ
  let D : J → X'.Opens := fun j ↦ X'.basicOpen j.2.2.2.1
  let F : ∀ j : J, (D j).toScheme ⟶ 𝒮.relativeProj := fun j ↦
    πh j.1 j.2.1 j.2.2.2.2.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1
  have hcovJ : ∀ x : X', ∃ j : J, x ∈ D j := by
    intro x
    obtain ⟨V, E, hE, h, y, hy, hx⟩ := hcov x
    obtain ⟨ψ, hψ⟩ := exψ V E hE h y hy
    exact ⟨⟨V, E, h, y, ψ, hE, hy, hψ⟩, hx⟩
  have hc : ∀ i j : J, X'.homOfLE (inf_le_left : D i ⊓ D j ≤ D i) ≫ F i =
      X'.homOfLE (inf_le_right : D i ⊓ D j ≤ D j) ≫ F j := by
    rintro ⟨V, E, h, y, ψ, hE, hy, hψ⟩ ⟨V', E', h', y', ψ', hE', hy', hψ'⟩
    exact (LM V V' E E' hE hE' h h' y y' hy hy' ψ ψ' hψ hψ').2.1
  obtain ⟨π', hπ', huniq⟩ := glue_aux D F hcovJ hc
  refine ⟨π', ?_, ?_, ?_, ?_⟩
  · intro V E hE h y hy ψ hψ
    exact hπ' ⟨V, E, h, y, ψ, hE, hy, hψ⟩
  · intro π'' hG
    refine huniq π'' (fun j ↦ ?_)
    rcases j with ⟨V, E, h, y, ψ, hE, hy, hψ⟩
    exact hG V E hE h y hy ψ hψ
  · refine hom_ext_aux D hcovJ _ _ (fun j ↦ ?_)
    rcases j with ⟨V, E, h, y, ψ, hE, hy, hψ⟩
    rw [← Category.assoc, hπ' ⟨V, E, h, y, ψ, hE, hy, hψ⟩]
    exact (LM V V E E hE hE h h y y hy hy ψ ψ hψ hψ).1
  · intro V E hE h y hy
    obtain ⟨ψ, hψ⟩ := exψ V E hE h y hy
    refine preimage_aux D F π' hπ' hcovJ _ _ (fun j ↦ ?_)
    rcases j with ⟨V', E', h', y', ψ', hE', hy', hψ'⟩
    exact (LM V V' E E' hE hE' h h' y y' hy hy' ψ ψ' hψ hψ').2.2

end MMP
