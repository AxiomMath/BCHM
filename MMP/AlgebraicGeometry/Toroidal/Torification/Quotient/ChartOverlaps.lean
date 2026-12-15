module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.ChartsOverAffineOpen
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.ChartsStable
import all MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.ChartsStable

/-!
# Overlaps of the charts of the normalized blow-up

Let `k` be a field, `M` a commutative monoid, and `T = Spec k[M]` act on an integral `k`-scheme
`X`, with action and projection `act, pr : T × X → X`. An open `V ⊆ X` is `T`-stable if
`act⁻¹(V) = pr⁻¹(V)`; then the action makes `𝒪(V)` an `M`-graded ring, whose degree-`0` part
`𝒪(V)_0` consists of the invariant sections. Let `I ⊆ 𝒪_X` be an ideal sheaf, `U ⊆ X` a `T`-stable
affine open, and `(a_μ)_{μ ∈ κ}` nonzero invariant sections in `𝒪(U)` generating `I(U)`. Let
`μ_I : Bl_I X → X` be the blow-up, which over `U` is `Proj ⨁_n I(U)ⁿ`, let `ν : Z^tor → Bl_I X` be
its normalization, `b = μ_I ∘ ν`, and `U_μ = ν⁻¹(D_+(a_μ))` the charts over `U`, where `a_μ` has
degree one. Let `T` act on `Z^tor` so that `b` is equivariant, with action and projection
`act, pr : T × Z^tor → Z^tor`. For `μ, μ' ∈ κ` let `t ∈ 𝒪(U_μ)` be the pull-back of `a_{μ'} / a_μ`,
i.e. the section with `t · b^* a_μ = b^* a_{μ'}`. Then `t` is invariant, `U_μ ∩ U_{μ'} = D(t)`, and
`𝒪(D(t))_0` consists of the `z` with `z t^n = c|_{D(t)}` for some `n ≥ 0` and some `c ∈ 𝒪(U_μ)_0`.

## Main results

* `normalizedBlowUp_affineCharts_overlaps`: the ratio `t = a_{μ'} / a_μ` on `U_μ` is invariant,
  `U_μ ∩ U_{μ'} = D(t)`, and `𝒪(D(t))_0` is the localization of `𝒪(U_μ)_0` at `t`.

## Implementation notes

* No good quotient of `X` is assumed, only two of its consequences: `U` is `T`-stable and the `a_μ`
  are invariant.
* The ratio `t = a_{μ'} / a_μ` is taken to be any `t ∈ Γ(Z^tor, U_μ)` with
  `t · b^* a_μ = b^* a_{μ'}`. Since `Γ(Z^tor, U_μ)` is a domain and `b^* a_μ ≠ 0`
  (`normalizedBlowUp_affineCharts`), there is exactly one such section, the pull-back along `ν` of
  the ratio `a_{μ'} / a_μ` on `D_+(a_μ)` (`blowUpChartOpen_affineCharts`).
* Restriction `Γ(Z^tor, U_μ) → Γ(Z^tor, D(t))` is the presheaf map along `D(t) ≤ U_μ`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629, §4.2.1
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Stacks.AlgebraicGeometry.Normalization

universe u

namespace MMP

/-- A section `t` with `t * r = r'`, where `r` and `r'` have equal pull-backs along `act` and `pr`
and the germs of `r` are nonzerodivisors, has equal pull-backs along `act` and `pr`
(`pr` flat). -/
private lemma ratio_invariant_aux {Z P : Scheme.{u}} (act pr : P ⟶ Z) [Flat pr] (W : Z.Opens)
    (O : P.Opens) (hOa : O ≤ act ⁻¹ᵁ W) (hOp : O ≤ pr ⁻¹ᵁ W) (r t : Γ(Z, W))
    (hreg : ∀ x (hx : x ∈ W), IsSMulRegular (Z.presheaf.stalk x) (Z.presheaf.germ W x hx r))
    (hr : act.appLE W O hOa r = pr.appLE W O hOp r)
    (hr' : act.appLE W O hOa (t * r) = pr.appLE W O hOp (t * r)) :
    act.appLE W O hOa t = pr.appLE W O hOp t := by
  refine TopCat.Presheaf.section_ext P.sheaf O _ _ fun y hy => ?_
  have hyp : pr y ∈ W := hOp hy
  have ep := stalkMap_germ_appLE pr W O hOp y hy r
  letI : Algebra (Z.presheaf.stalk (pr y)) (P.presheaf.stalk y) := (pr.stalkMap y).hom.toAlgebra
  haveI : Module.Flat (Z.presheaf.stalk (pr y)) (P.presheaf.stalk y) :=
    (Flat.stalkMap (f := pr) y : (pr.stalkMap y).hom.Flat)
  have hreg' : IsSMulRegular (P.presheaf.stalk y)
      (P.presheaf.germ O y hy (pr.appLE W O hOp r)) := by
    rw [← ep]
    exact IsSMulRegular.of_flat (hreg (pr y) hyp)
  have h1 := congrArg (P.presheaf.germ O y hy) hr'
  have h0 := congrArg (P.presheaf.germ O y hy) hr
  simp only [map_mul] at h1
  rw [h0] at h1
  have h2 : P.presheaf.germ O y hy (pr.appLE W O hOp r) *
      P.presheaf.germ O y hy (act.appLE W O hOa t) =
      P.presheaf.germ O y hy (pr.appLE W O hOp r) *
      P.presheaf.germ O y hy (pr.appLE W O hOp t) := by
    rw [mul_comm, h1, mul_comm]
  exact hreg' h2

private lemma mem_zero_iff_aux {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))} [ModObj (chGm k M) X]
    (U : X.left.Opens) (a : Γ(X.left, U)) :
    a ∈ homogeneousSections (0 : M) X U ↔
      (chAct (M := M) X).appLE U (chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U) inf_le_left a =
      (chPr (M := M) X).appLE U (chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U)
        inf_le_right a := by
  refine ⟨fun h => invariant_aux (M := M) U h, fun h => ?_⟩
  have hc : (AddMonoidAlgebra.of' k M 0) = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  have hc1 : (chGm k M ⊗ X).left.presheaf.map (homOfLE (le_top :
      chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U ≤ ⊤)).op
      ((fst (chGm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M 0))) = 1 := by
    rw [hc]
    erw [map_one, map_one, map_one]
  have h' : (chAct (M := M) X).appLE U (chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U)
        inf_le_left a =
      (chGm k M ⊗ X).left.presheaf.map (homOfLE (le_top :
          chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U ≤ ⊤)).op
        ((fst (chGm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M 0))) *
      (chPr (M := M) X).appLE U (chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U)
        inf_le_right a := by
    rw [hc1, one_mul]; exact h
  exact h'

/-- Let `k` be a field, `M` a commutative monoid, and `T = Spec k[M]` act on an integral `k`-scheme
`X`. Let `I` be an ideal sheaf on `X`, `U ⊆ X` a `T`-stable affine open, and `a_μ` nonzero
invariant generators of `I(U)`. Let `b : Z^tor → X` be the normalized blow-up of `I`, the composite
of the normalization `ν : Z^tor → Bl_I X` and the blow-up, equivariant for an action of `T`, with
charts `U μ = ν⁻¹(D_+(a_μ))` over `U`, where `a_μ` has degree one. If `t ∈ Γ(Z^tor, U μ)` satisfies
`t · b^* a_μ = b^* a_{μ'}`, then `t` is invariant, `U μ ∩ U μ' = D(t)`, and `z ∈ Γ(Z^tor, D(t))`
is invariant iff `z t^n = c|_{D(t)}` for some `n` and some invariant `c ∈ Γ(Z^tor, U μ)`. -/
@[mmp "lem_tzn1_qt_torific_quotient_charts_overlaps"]
public theorem normalizedBlowUp_affineCharts_overlaps {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] [DecidableEq M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] [IsIntegral X.left]
    (I : X.left.IdealSheafData) (U : X.left.affineOpens)
    (hU : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ⁻¹ᵁ U.1 =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ⁻¹ᵁ U.1)
    {κ : Type*} (a : κ → I.ideal U)
    (ha : Ideal.span (Set.range fun μ ↦ (a μ : Γ(X.left, U))) = I.ideal U)
    (ha₀ : ∀ μ, (a μ : Γ(X.left, U)) ≠ 0)
    (hainv : ∀ μ, (a μ : Γ(X.left, U)) ∈ homogeneousSections (0 : M) X U.1)
    (hX : ∀ V : (blowUp I).Opens, IsCompact (V : Set (blowUp I)) →
      (irreducibleComponents V).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp I hX ≫ X.hom))]
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp I hX) rfl : Over.mk (normalizedBlowUp I hX ≫ X.hom) ⟶ X)) :
    let Xt : Over (Spec (.of k)) := Over.mk (normalizedBlowUp I hX ≫ X.hom)
    let b : Xt.left ⟶ X.left := normalizedBlowUp I hX
    -- the charts `U μ = ν⁻¹(D_+(a_μ))`, contained in `b⁻¹(U)`
    let Uc : κ → Xt.left.Opens := fun μ ↦
      normalization (blowUp I) hX ⁻¹ᵁ (blowUpChartOpen I U (a μ)).1
    let hle : ∀ μ, Uc μ ≤ b ⁻¹ᵁ U.1 := fun μ ↦
      (normalization (blowUp I) hX).preimage_mono (blowUpChartOpen_le I U (a μ))
    ∀ (μ μ' : κ) (t : Γ(Xt.left, Uc μ)),
      t * b.appLE U.1 (Uc μ) (hle μ) (a μ) = b.appLE U.1 (Uc μ) (hle μ) (a μ') →
      let ρ := Xt.left.presheaf.map (homOfLE (Xt.left.basicOpen_le t)).op
      -- `t = a_{μ'} / a_μ` is invariant
      t ∈ homogeneousSections (0 : M) Xt (Uc μ) ∧
      -- `U μ ∩ U μ' = D(t)`
      Uc μ ⊓ Uc μ' = Xt.left.basicOpen t ∧
      -- `𝒪(D(t))_0 = {z | z t^n = c|_{D(t)}, c ∈ 𝒪(U μ)_0}`
      ∀ z : Γ(Xt.left, Xt.left.basicOpen t),
        z ∈ homogeneousSections (0 : M) Xt (Xt.left.basicOpen t) ↔
          ∃ n : ℕ, ∃ c ∈ homogeneousSections (0 : M) Xt (Uc μ), z * ρ t ^ n = ρ c := by
  intro Xt b Uc hle μ μ' t ht ρ
  classical
  have hstab : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (X := Xt)).left ⁻¹ᵁ Uc μ =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Xt).left ⁻¹ᵁ Uc μ :=
    (normalizedBlowUp_affineCharts_stable I U hU a ha ha₀ hainv hX hb μ).1
  obtain ⟨hch, -, hne, -, hrat⟩ := normalizedBlowUp_affineCharts I U a ha ha₀ hX
  have hB := blowUpChartOpen_affineCharts I U a ha
  let ν := normalization (blowUp I) hX
  haveI hdom : IsDomain Γ(Xt.left, Uc μ) := (hch μ).2.1
  have hres : ∀ (ν' : κ), b.appLE U.1 (Uc μ) (hle μ) (a ν' : Γ(X.left, U)) =
      ν.app (blowUpChartOpen I U (a μ)).1 ((blowUpToBase I).appLE U.1
        (blowUpChartOpen I U (a μ)).1 (blowUpChartOpen_le I U (a μ)) (a ν' : Γ(X.left, U))) :=
    fun ν' ↦ (appLE_comp_apply_aux (blowUpToBase I) ν U.1 (blowUpChartOpen I U (a μ)).1 (Uc μ)
      (blowUpChartOpen_le I U (a μ)) le_rfl (hle μ) (a ν' : Γ(X.left, U))).trans
      (by rw [Scheme.Hom.app_eq_appLE])
  have hr0 : b.appLE U.1 (Uc μ) (hle μ) (a μ : Γ(X.left, U)) ≠ 0 := by
    rw [hres]; exact hne μ
  obtain ⟨t₀, ht₀⟩ := (hB.2.2.2.1 μ μ').exists
  let t₁ : Γ(Xt.left, Uc μ) := ν.app (blowUpChartOpen I U (a μ)).1 t₀
  have h2 : t₁ * b.appLE U.1 (Uc μ) (hle μ) (a μ : Γ(X.left, U)) =
      b.appLE U.1 (Uc μ) (hle μ) (a μ' : Γ(X.left, U)) := by
    rw [hres, hres]
    exact (hrat μ μ' t₀ ht₀).1
  have htt : t = t₁ := mul_right_cancel₀ hr0 (ht.trans h2.symm)
  have hov : Uc μ ⊓ Uc μ' = Xt.left.basicOpen t := by
    rw [htt]; exact (hrat μ μ' t₀ ht₀).2
  haveI hflat : Flat (chPr (M := M) Xt) := by
    change Flat (Limits.pullback.snd (chGm k M).hom Xt.hom)
    have : Flat (chGm k M).hom := by
      show Flat (Spec.map _)
      rw [Flat.SpecMap_iff]
      have : Module.Flat k (AddMonoidAlgebra k M) := inferInstance
      exact RingHom.flat_algebraMap_iff.2 this
    infer_instance
  have hinvβ : ∀ ν' : κ, (chAct (M := M) Xt).appLE (Uc μ)
      (chAct (M := M) Xt ⁻¹ᵁ Uc μ ⊓ chPr (M := M) Xt ⁻¹ᵁ Uc μ) inf_le_left
        (b.appLE U.1 (Uc μ) (hle μ) (a ν' : Γ(X.left, U))) =
      (chPr (M := M) Xt).appLE (Uc μ)
      (chAct (M := M) Xt ⁻¹ᵁ Uc μ ⊓ chPr (M := M) Xt ⁻¹ᵁ Uc μ) inf_le_right
        (b.appLE U.1 (Uc μ) (hle μ) (a ν' : Γ(X.left, U))) := by
    intro ν'
    let G := chGm k M
    let bh : Xt ⟶ X := Over.homMk (normalizedBlowUp I hX) rfl
    have hact : (G ◁ bh).left ≫ (ModObj.smul (M := G) (X := X)).left =
        (ModObj.smul (M := G) (X := Xt)).left ≫ b := by
      have := congrArg Over.Hom.left (IsModHom.smul_hom (A := G) (f := bh))
      rw [Over.comp_left, Over.comp_left] at this
      exact this.symm
    have hpr : (G ◁ bh).left ≫ (snd G X).left = (snd G Xt).left ≫ b := by
      have := congrArg Over.Hom.left (whiskerLeft_snd G bh)
      rw [Over.comp_left, Over.comp_left] at this
      exact this
    have hpre : ∀ (g : (G ⊗ X).left ⟶ X.left) (g' : (G ⊗ Xt).left ⟶ Xt.left),
        (G ◁ bh).left ≫ g = g' ≫ b →
        (G ◁ bh).left ⁻¹ᵁ (g ⁻¹ᵁ U.1) = g' ⁻¹ᵁ (b ⁻¹ᵁ U.1) := fun g g' h => by
      show ((G ◁ bh).left ≫ g) ⁻¹ᵁ U.1 = (g' ≫ b) ⁻¹ᵁ U.1
      rw [h]
    have hleO : chAct (M := M) Xt ⁻¹ᵁ Uc μ ⊓ chPr (M := M) Xt ⁻¹ᵁ Uc μ ≤
        (G ◁ bh).left ⁻¹ᵁ ((ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ U.1 ⊓
          (snd G X).left ⁻¹ᵁ U.1) := fun y hy => by
      have h1 : y ∈ (G ◁ bh).left ⁻¹ᵁ ((ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ U.1) := by
        rw [hpre _ _ hact]; exact (chAct (M := M) Xt).preimage_mono (hle μ) hy.1
      have h2 : y ∈ (G ◁ bh).left ⁻¹ᵁ ((snd G X).left ⁻¹ᵁ U.1) := by
        rw [hpre _ _ hpr]; exact (chPr (M := M) Xt).preimage_mono (hle μ) hy.2
      exact ⟨h1, h2⟩
    have e1 := congrArg (fun φ => φ.hom (a ν' : Γ(X.left, U)))
      (nat_aux (G ◁ bh).left (ModObj.smul (M := G) (X := X)).left b
        (ModObj.smul (M := G) (X := Xt)).left hact U.1 _ _ (Uc μ) inf_le_left hleO (hle μ)
        inf_le_left)
    have e2 := congrArg (fun φ => φ.hom (a ν' : Γ(X.left, U)))
      (nat_aux (G ◁ bh).left (snd G X).left b (snd G Xt).left hpr U.1 _ _ (Uc μ) inf_le_right
        hleO (hle μ) inf_le_right)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1 e2
    show _ = _
    rw [← e1, ← e2]
    exact congrArg _ (invariant_aux (M := M) U.1 (hainv ν'))
  have hinv : t ∈ homogeneousSections (0 : M) Xt (Uc μ) := by
    refine (mem_zero_iff_aux (M := M) (Uc μ) t).2 ?_
    refine ratio_invariant_aux (chAct (M := M) Xt) (chPr (M := M) Xt) (Uc μ) _ inf_le_left
      inf_le_right (b.appLE U.1 (Uc μ) (hle μ) (a μ : Γ(X.left, U))) t
      (fun x hx ↦ @regular_germ _ _ (hch μ).1 hdom _ hr0 x hx) (hinvβ μ) ?_
    rw [ht]
    exact hinvβ μ'
  refine ⟨hinv, hov, fun z ↦ ?_⟩
  have hgr := (homogeneousSections_isInternal_basicOpen_of_stable (hch μ).1 hstab).2 t hinv
  exact hgr.2.2.2 0 z

end MMP
