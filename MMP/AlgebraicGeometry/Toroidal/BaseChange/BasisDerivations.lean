module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Chart
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
public import MMP.AlgebraicGeometry.Toroidal.Chart.IdChart
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartExtAux
public import MMP.AlgebraicGeometry.Morphisms.DerivationBaseChangeAux

/-!
# Basis derivations under base change

Let `(W, D_W, f)` be a log smooth `B`-scheme, `β : (B'', D'') ⟶ (B, D_B)` a base modification
and `(W'', D_{W''}, f'')`, with `g : W'' ⟶ W`, the base change of `(W, D_W, f)` along `β`. A
toroidal chart `c = (V, u, Q, θ, m, φ, ψ)` of `W` at `g(w'')` induces a toroidal chart
`c'' = (V'', v, Q'', θ'', m, φ'', ψ'')` of `W''` at `w''`, a homomorphism `ι : Q → Q''` and an
étale `γ : U'' ⟶ U ×_W W''` (`ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange`).
Write `γ_U = pr_U ∘ γ : U'' ⟶ U`.

On `U` there are the basis derivations `∂_j` and `δ_ℓ` (`ℓ ∈ L = Hom(Qᵍᵖ / θᵍᵖ(ℤ^r), k)`) of
`ToroidalChartOverBase.exists_basis_pullback_logDerivations`, and on `U''` the derivations
`∂''_j` and `δ''_{ℓ''}` (`ℓ'' ∈ L''`). The chart of `W''` can be chosen so that pulling back along
`γ_U` intertwines them: `∂''_j(γ_U^* a) = γ_U^*(∂_j a)` and
`δ''_{ℓ''}(γ_U^* a) = γ_U^*(δ_{ℓ'' ∘ ι} a)` for every local section `a` of `𝒪_U`.

## Main results

* `ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange_derivations`: the chart of the
  base change with all the properties of
  `ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange`, whose basis derivations are
  compatible with those of `c` along `γ_U`.

## Implementation notes

* The compatibility does not hold for every chart `c''` with the properties of
  `ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange`: the unit `e_q` in
  `γ_U^* χ^q = e_q · ψ''^* χ^{ι(q)}` must be killed by the derivations of `𝒪_{U''}` relative to
  `B''`, which holds when the `e_q` come from an étale cover of `V''` but not in general. The
  theorem therefore asserts the existence of a chart `c''` with those properties together with
  the compatibility.
* The derivations `∂_j`, `δ_ℓ` are characterised by their values on the `z_j` and the `χ^q`
  (second conjunct of `ToroidalChartOverBase.exists_basis_pullback_logDerivations`). The
  compatibility is stated for every derivation of `𝒪_U` relative to `B` and of `𝒪_{U''}`
  relative to `B''` with these values; the derivations of the source charts
  `(V, u, Q, θ, m, id_U, ψ)` and `(V'', v, Q'', θ'', m, id_{U''}, ψ'')`
  (`ToroidalChartOverBase.id_chart_conditions`) are such derivations.
* The form `ℓ'' ∘ ι ∈ L` is the unique `ℓ` with `ℓ(q) = ℓ''(ι(q))` for `q ∈ Q` (the `q ∈ Q`
  generate `Qᵍᵖ`); the statement quantifies over such `ℓ`.
* `γ_U^* a` for `a ∈ Γ(U, U₀)` is `γ_U.app U₀ a ∈ Γ(U'', γ_U⁻¹(U₀))`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

namespace BaseChangeDerivAux

section Defect

variable {X S : Scheme.{u}} {t : X ⟶ S}
  (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation t.c)

/-- The value of a derivation at an open, as a map of rings of sections. -/
private def dd (O : X.Opens) : Γ(X, O) →+ Γ(X, O) := D.d (X := op O)

private theorem dd_mul (O : X.Opens) (x y : Γ(X, O)) :
    dd D O (x * y) = x * dd D O y + y * dd D O x := D.d_mul (X := op O) x y

private theorem dd_res {O O₁ : X.Opens} (h : O₁ ≤ O) (x : Γ(X, O)) :
    dd D O₁ (X.presheaf.map (homOfLE h).op x) = X.presheaf.map (homOfLE h).op (dd D O x) :=
  D.d_map (homOfLE h).op x

private theorem dd_app (Z : S.Opens) (a : Γ(S, Z)) : dd D (t ⁻¹ᵁ Z) (t.app Z a) = 0 :=
  D.d_app (X := op Z) a

variable {U U'' B B'' : Scheme.{u}} {tU : U ⟶ B} {t'' : U'' ⟶ B''} (γU : U'' ⟶ U)
  (D₁ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation tU.c)
  (D₂ : (PresheafOfModulesOfCommRing.unit U''.presheaf).Derivation t''.c)

/-- The defect of `D' ∘ γ_U^* = γ_U^* ∘ D` at an open. -/
private def defect (O : U.Opens) (x : Γ(U, O)) : Γ(U'', γU ⁻¹ᵁ O) :=
  dd D₂ (γU ⁻¹ᵁ O) (γU.app O x) - γU.app O (dd D₁ O x)

private theorem defect_add (O : U.Opens) (x y : Γ(U, O)) :
    defect γU D₁ D₂ O (x + y) = defect γU D₁ D₂ O x + defect γU D₁ D₂ O y := by
  simp only [defect, map_add]
  abel

private theorem defect_mul (O : U.Opens) (x y : Γ(U, O)) :
    defect γU D₁ D₂ O (x * y) =
      γU.app O x * defect γU D₁ D₂ O y + γU.app O y * defect γU D₁ D₂ O x := by
  simp only [defect, map_mul, map_add, map_sub, dd_mul]
  ring

private theorem defect_res {O O₁ : U.Opens} (h : O₁ ≤ O) (x : Γ(U, O)) :
    defect γU D₁ D₂ O₁ (U.presheaf.map (homOfLE h).op x) =
      U''.presheaf.map (homOfLE (γU.preimage_mono h)).op (defect γU D₁ D₂ O x) := by
  have h1 : γU.app O₁ (U.presheaf.map (homOfLE h).op x) =
      U''.presheaf.map (homOfLE (γU.preimage_mono h)).op (γU.app O x) :=
    ConcreteCategory.congr_hom (Scheme.Hom.naturality γU (homOfLE h).op) x
  have h2 : γU.app O₁ (U.presheaf.map (homOfLE h).op (dd D₁ O x)) =
      U''.presheaf.map (homOfLE (γU.preimage_mono h)).op (γU.app O (dd D₁ O x)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.naturality γU (homOfLE h).op) (dd D₁ O x)
  simp only [defect, h1, dd_res, h2, map_sub]

/-- A derivation relative to `t''` is a derivation relative to `t'' ≫ β`. -/
private def weaken (β : B'' ⟶ B) : (PresheafOfModulesOfCommRing.unit U''.presheaf).Derivation
    (t'' ≫ β).c where
  d := fun {Y} => D₂.d (X := Y)
  d_mul := fun {Y} a b => D₂.d_mul a b
  d_map := fun {Y Z} g x => D₂.d_map g x
  d_app := fun {Y} a => D₂.d_app (X := op (β ⁻¹ᵁ Y.unop)) (β.c.app Y a)

/-- A derivation relative to `t''` is a derivation relative to any `T` equal to `t'' ≫ β`. -/
private def weaken' (β : B'' ⟶ B) (T : U'' ⟶ B) (hT : t'' ≫ β = T) :
    (PresheafOfModulesOfCommRing.unit U''.presheaf).Derivation T.c := by
  subst hT
  exact weaken D₂ β

private theorem dd_weaken' (β : B'' ⟶ B) (T : U'' ⟶ B) (hT : t'' ≫ β = T) (O : U''.Opens)
    (x : Γ(U'', O)) : dd (weaken' D₂ β T hT) O x = dd D₂ O x := by
  subst hT
  rfl

/-- `D' ∘ γ_U^* - γ_U^* ∘ D` kills sections pulled back from `B`. -/
private theorem defect_app_base (β : B'' ⟶ B) (hγ : γU ≫ tU = t'' ≫ β) (Z : B.Opens)
    (z : Γ(B, Z)) : defect γU D₁ D₂ (tU ⁻¹ᵁ Z) (tU.app Z z) = 0 := by
  have h1 := dd_app (weaken' D₂ β (γU ≫ tU) hγ.symm) Z z
  rw [dd_weaken'] at h1
  have h2 := dd_app D₁ Z z
  simp only [defect]
  rw [h2, map_zero, sub_zero]
  exact h1

/-- The defect as an additive map. -/
private def defectHom (O : U.Opens) : Γ(U, O) →+ Γ(U'', γU ⁻¹ᵁ O) :=
  AddMonoidHom.mk' (defect γU D₁ D₂ O) (defect_add γU D₁ D₂ O)

/-- Over an étale chart, the defect vanishes on `U₁` as soon as it vanishes on the sections
pulled back from `M`. -/
private theorem defect_eq_zero_of_etale {M : Scheme.{u}} (ψ : U ⟶ M) [Etale ψ] (N : M.Opens)
    (hN : IsAffineOpen N) (U₁ : U.Opens) (hU₁ : IsAffineOpen U₁) (h : U₁ ≤ ψ ⁻¹ᵁ N)
    (H : ∀ b : Γ(M, N), defect γU D₁ D₂ (ψ ⁻¹ᵁ N) (ψ.app N b) = 0) (x : Γ(U, U₁)) :
    defect γU D₁ D₂ U₁ x = 0 := by
  have hα : (ψ.appLE N U₁ h).hom.Etale :=
    HasRingHomProperty.appLE @Etale ψ inferInstance ⟨N, hN⟩ ⟨U₁, hU₁⟩ h
  have key := Helpers_lem_tzn1_log_derivations_chart_base_change.eq_of_etale
    (ψ.appLE N U₁ h).hom (γU.app U₁).hom hα (defectHom γU D₁ D₂ U₁) 0
    (fun x y => defect_mul γU D₁ D₂ U₁ x y) (fun x y => by simp)
    (fun b => by
      show defect γU D₁ D₂ U₁ (U.presheaf.map (homOfLE h).op (ψ.app N b)) = 0
      rw [defect_res, H, map_zero])
  exact DFunLike.congr_fun key x

/-- `D' ∘ γ_U^* - γ_U^* ∘ D` kills sections pulled back from an open `Y` of `Vs ⊆ B`. -/
private theorem defect_app_vs {M Vs : Scheme.{u}} (ψ : U ⟶ M) (p : M ⟶ Vs) (e : Vs ⟶ B)
    [IsOpenImmersion e] (E : ψ ≫ p ≫ e = tU) (β : B'' ⟶ B) (hγ : γU ≫ tU = t'' ≫ β)
    (Y : Vs.Opens) (r : Γ(Vs, Y)) :
    defect γU D₁ D₂ (ψ ⁻¹ᵁ (p ⁻¹ᵁ Y)) (ψ.app (p ⁻¹ᵁ Y) (p.app Y r)) = 0 := by
  have h1 := Helpers_lem_tzn1_log_derivations_chart_uniqueness.kill_pullback ψ p e tU E D₁ Y r
  have h2 := Helpers_lem_tzn1_log_derivations_chart_uniqueness.kill_pullback (γU ≫ ψ) p e
    (γU ≫ tU) (by rw [Category.assoc, E]) (weaken' D₂ β (γU ≫ tU) hγ.symm) Y r
  change dd D₁ _ _ = 0 at h1
  change dd (weaken' D₂ β (γU ≫ tU) hγ.symm) _ _ = 0 at h2
  rw [dd_weaken'] at h2
  simp only [defect]
  rw [h1, map_zero, sub_zero]
  exact h2

private theorem defect_one (O : U.Opens) : defect γU D₁ D₂ O 1 = 0 := by
  have h := defect_mul γU D₁ D₂ O 1 1
  rw [mul_one, map_one, one_mul] at h
  linear_combination -h

private theorem defect_neg (O : U.Opens) (x : Γ(U, O)) :
    defect γU D₁ D₂ O (-x) = -defect γU D₁ D₂ O x :=
  map_neg (defectHom γU D₁ D₂ O) x

private theorem defect_zero (O : U.Opens) : defect γU D₁ D₂ O 0 = 0 :=
  map_zero (defectHom γU D₁ D₂ O)

/-- The sections `b` of an open of a scheme `M` over `U` whose pullback along `ψ` has vanishing
defect form a subring. -/
private def defectSubring {M : Scheme.{u}} (ψ : U ⟶ M) (N : M.Opens) : Subring Γ(M, N) where
  carrier := {b | defect γU D₁ D₂ (ψ ⁻¹ᵁ N) (ψ.app N b) = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_mul] at *
    rw [defect_mul, ha, hb, mul_zero, mul_zero, add_zero]
  one_mem' := by
    simp only [Set.mem_setOf_eq, map_one]
    exact defect_one γU D₁ D₂ _
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    rw [defect_add, ha, hb, add_zero]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, map_zero]
    exact defect_zero γU D₁ D₂ _
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, map_neg] at *
    rw [defect_neg, ha, neg_zero]

/-- Local sections: the defect of a pullback of a global section of `M` is the restriction of the
defect of its global pullback. -/
private theorem defect_app_res {M : Scheme.{u}} (ψ : U ⟶ M) (N : M.Opens) (s : Γ(M, ⊤)) :
    defect γU D₁ D₂ (ψ ⁻¹ᵁ N) (ψ.app N (M.presheaf.map (homOfLE le_top).op s)) =
      U''.presheaf.map (homOfLE (γU.preimage_mono (ψ.preimage_mono le_top))).op
        (defect γU D₁ D₂ ⊤ (ψ.appTop s)) := by
  have h1 : ψ.app N (M.presheaf.map (homOfLE le_top).op s) =
      U.presheaf.map (homOfLE (ψ.preimage_mono le_top)).op (ψ.appTop s) :=
    ConcreteCategory.congr_hom (Scheme.Hom.naturality ψ (homOfLE (le_top : N ≤ ⊤)).op) s
  rw [h1]
  exact defect_res γU D₁ D₂ (O := ⊤) (O₁ := ψ ⁻¹ᵁ N) le_top (ψ.appTop s)

/-- The defect vanishes if it does so locally. -/
private theorem defect_eq_zero_of_local
    (H : ∀ (y : U) (U₀ : U.Opens), y ∈ U₀ → ∃ U₁ : U.Opens, y ∈ U₁ ∧ U₁ ≤ U₀ ∧
      ∀ x : Γ(U, U₁), defect γU D₁ D₂ U₁ x = 0)
    (U₀ : U.Opens) (x : Γ(U, U₀)) : defect γU D₁ D₂ U₀ x = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext (F := U''.presheaf) U''.sheaf.property
    (U := op (γU ⁻¹ᵁ U₀)) (s := defect γU D₁ D₂ U₀ x) (t := 0) ?_
  intro z hz
  obtain ⟨U₁, hy, hle, h0⟩ := H (γU z) U₀ hz
  refine ⟨γU ⁻¹ᵁ U₁, γU.preimage_mono hle, hy, ?_⟩
  have h1 := defect_res γU D₁ D₂ hle x
  exact (h1.symm.trans (h0 _)).trans (map_zero _).symm

end Defect

section Model

open Helpers_lem_tzn1_log_derivations_chart_uniqueness

variable {U U'' B B'' : Scheme.{u}} {tU : U ⟶ B} {t'' : U'' ⟶ B''} (γU : U'' ⟶ U)
  (D₁ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation tU.c)
  (D₂ : (PresheafOfModulesOfCommRing.unit U''.presheaf).Derivation t''.c)

/-- On the preimage of an affine open `Y` of the base chart, the defect vanishes on all pullbacks
of sections of the model, as soon as it vanishes on the coordinates and on a generating set of
`k[Q]`. -/
private theorem defect_model {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K)
    (κ : K ⟶ AQ) (hk : prQ β a n ≫ Spec.map κ = prV β a n ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    (ψ : U ⟶ 𝔸(n; pullback a (Spec.map β))) (E : ψ ≫ prV β a n ≫ e = tU)
    (βB : B'' ⟶ B) (hγ : γU ≫ tU = t'' ≫ βB)
    (hz : ∀ i : n, defect γU D₁ D₂ ⊤ (ψ.appTop (AffineSpace.coord _ i)) = 0)
    (hQ : ∀ x ∈ G,
      defect γU D₁ D₂ ⊤ (ψ.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x))) = 0)
    (Y : Vs.Opens) (hY : IsAffineOpen Y) (b : Γ(𝔸(n; pullback a (Spec.map β)), prV β a n ⁻¹ᵁ Y)) :
    defect γU D₁ D₂ (ψ ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y)) (ψ.app (prV β a n ⁻¹ᵁ Y) b) = 0 := by
  have hT : defectSubring γU D₁ D₂ ψ (prV β a n ⁻¹ᵁ Y) = ⊤ := by
    refine subring_eq_top β a n Y hY _ ?_ ?_ ?_
    · intro r
      exact defect_app_vs γU D₁ D₂ ψ (prV β a n) e E βB hγ Y r
    · intro x
      let ρ : AQ →+* Γ(𝔸(n; pullback a (Spec.map β)), prV β a n ⁻¹ᵁ Y) :=
        ((Scheme.ΓSpecIso AQ).inv ≫ (prQ β a n).appTop ≫
          (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op).hom
      have hsub : Subring.closure (G ∪ Set.range κ) ≤
          (defectSubring γU D₁ D₂ ψ (prV β a n ⁻¹ᵁ Y)).comap ρ := by
        rw [Subring.closure_le]
        rintro x (hx | ⟨c, rfl⟩)
        · show defect γU D₁ D₂ _ (ψ.app _ (ρ x)) = 0
          rw [show ρ x = (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op
            ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x)) from rfl, defect_app_res,
            hQ x hx]
          exact map_zero _
        · show defect γU D₁ D₂ _ (ψ.app _ (ρ (κ c))) = 0
          have h1 : (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv (κ c)) =
              (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := by
            rw [← hk]
            exact congrArg (prQ β a n).appTop
              (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c)
          rw [show ρ (κ c) = (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op
            ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv (κ c))) from rfl, defect_app_res, h1]
          have h2 : ψ.appTop ((prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c)) =
              tU.appTop (sB.appTop ((Scheme.ΓSpecIso K).inv c)) := by
            have := congrArg (fun T => T.appTop ((Scheme.ΓSpecIso K).inv c))
              (show ψ ≫ prV β a n ≫ e ≫ sB = tU ≫ sB by rw [← E]; simp)
            exact this
          rw [h2]
          have h3 := defect_app_base γU D₁ D₂ βB hγ ⊤ (sB.appTop ((Scheme.ΓSpecIso K).inv c))
          rw [show defect γU D₁ D₂ ⊤ (tU.appTop (sB.appTop ((Scheme.ΓSpecIso K).inv c))) = 0
            from h3]
          exact map_zero _
      rw [hG] at hsub
      exact hsub (Subring.mem_top x)
    · intro i
      show defect γU D₁ D₂ _ (ψ.app _ _) = 0
      rw [defect_app_res, hz i]
      exact map_zero _
  have hb : b ∈ defectSubring γU D₁ D₂ ψ (prV β a n ⁻¹ᵁ Y) := hT ▸ Subring.mem_top b
  exact hb

/-- **Compatibility, abstract form.** In a chart `ψ : U → M = 𝔸^n_{V ×_{𝔸^r} 𝔸_Q}` which is étale,
`D' ∘ γ_U^*` and `γ_U^* ∘ D` agree as soon as they agree on the coordinates and on a generating
set of `k[Q]`, and `D'` is a derivation over a base `B''` mapping to `B`. -/
private theorem defect_eq_zero_chart {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K)
    (κ : K ⟶ AQ) (hk : prQ β a n ≫ Spec.map κ = prV β a n ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    (ψ : U ⟶ 𝔸(n; pullback a (Spec.map β))) [Etale ψ] (E : ψ ≫ prV β a n ≫ e = tU)
    (βB : B'' ⟶ B) (hγ : γU ≫ tU = t'' ≫ βB)
    (hz : ∀ i : n, defect γU D₁ D₂ ⊤ (ψ.appTop (AffineSpace.coord _ i)) = 0)
    (hQ : ∀ x ∈ G,
      defect γU D₁ D₂ ⊤ (ψ.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x))) = 0)
    (U₀ : U.Opens) (x : Γ(U, U₀)) : defect γU D₁ D₂ U₀ x = 0 := by
  refine defect_eq_zero_of_local γU D₁ D₂ ?_ U₀ x
  intro y U₀' hy
  haveI := isAffineHom_prV β a n
  obtain ⟨Y, hY, hqY⟩ : ∃ Y : Vs.Opens, IsAffineOpen Y ∧ prV β a n (ψ y) ∈ Y :=
    ⟨(Vs.affineCover.f (Vs.affineCover.idx (prV β a n (ψ y)))).opensRange,
      isAffineOpen_opensRange _, Vs.affineCover.covers _⟩
  have hN : IsAffineOpen (prV β a n ⁻¹ᵁ Y) := IsAffineHom.isAffine_preimage _ hY
  obtain ⟨U₁, hU₁, hyU₁, hU₁le⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    U.isBasis_affineOpens) (show y ∈ U₀' ⊓ ψ ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y) from ⟨hy, hqY⟩)
  exact ⟨U₁, hyU₁, hU₁le.trans inf_le_left, fun x' =>
    defect_eq_zero_of_etale γU D₁ D₂ ψ _ hN U₁ hU₁ (hU₁le.trans inf_le_right)
      (fun b => defect_model γU D₁ D₂ β a n e sB κ hk G hG ψ E βB hγ hz hQ Y hY b) x'⟩

end Model

section Chart

variable {k : Type u} [Field k] {B W B'' U'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- **Compatibility in a toroidal chart.** If `D₁` is a derivation of `𝒪_U` relative to `B`,
`D₂` one of `𝒪_{U''}` relative to `B''`, and `γ_U : U'' ⟶ U` a morphism over `β : B'' ⟶ B`, then
`D₂ ∘ γ_U^* = γ_U^* ∘ D₁` as soon as this holds on the coordinates `z_j` and the monomials
`χ^q` of a toroidal chart of `U`. -/
private theorem defect_eq_zero_of_chart (c : ToroidalChartOverBase sB DB f DW w)
    {t'' : U'' ⟶ B''} (γU : U'' ⟶ c.U) (βB : B'' ⟶ B) (hγ : γU ≫ c.φ ≫ f = t'' ≫ βB)
    (D₁ : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (D₂ : (PresheafOfModulesOfCommRing.unit U''.presheaf).Derivation t''.c)
    (hz : ∀ j : Fin c.m,
      defect γU D₁ D₂ ⊤ (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) = 0)
    (hχ : ∀ q : c.Q,
      defect γU D₁ D₂ ⊤
        ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.of' k c.Q q))) = 0)
    (U₀ : c.U.Opens) (x : Γ(c.U, U₀)) : defect γU D₁ D₂ U₀ x = 0 := by
  haveI := c.etale_ψ
  let φu : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
      Γ(c.V.toScheme, ⊤) := CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down))
  let β : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
      CommRingCat.of (AddMonoidAlgebra k c.Q) :=
    CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)
  let κ₀ : CommRingCat.of k ⟶ CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) :=
    CommRingCat.ofHom (algebraMap k _)
  let κ : CommRingCat.of k ⟶ CommRingCat.of (AddMonoidAlgebra k c.Q) :=
    CommRingCat.ofHom (algebraMap k _)
  have hκ : κ₀ ≫ β = κ :=
    Helpers_lem_tzn1_log_derivations_chart_uniqueness.algebraMap_comp_mapDomain k _ _ c.θ
  have hφ : κ₀ ≫ φu = (Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact MvPolynomial.eval₂Hom_C _ _ x
  have hk := Helpers_lem_tzn1_log_derivations_chart_uniqueness.hk_aux β φu
    (ULift.{u} (Fin c.m)) κ₀ κ hκ (c.V.ι ≫ sB) hφ
  have hE : c.ψ ≫ Helpers_lem_tzn1_log_derivations_chart_uniqueness.prV β
      (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m)) ≫ c.V.ι = c.φ ≫ f :=
    c.pr_comp_ψ
  exact defect_eq_zero_chart γU D₁ D₂ β (c.V.toScheme.toSpecΓ ≫ Spec.map φu)
    (ULift.{u} (Fin c.m)) c.V.ι sB κ hk
    (Set.range (AddMonoidAlgebra.of' k c.Q))
    (Helpers_lem_tzn1_log_derivations_chart_uniqueness.closure_of'_union_range k c.Q)
    c.ψ hE βB hγ (fun i => hz i.down) (by rintro x ⟨q, rfl⟩; exact hχ q) U₀ x

end Chart

end BaseChangeDerivAux

set_option maxHeartbeats 4000000 in
/-- **Basis derivations under base change.** Let `(W'', D_{W''}, f'')`, with `g : W'' ⟶ W`, be
the normalized base change of a log smooth `B`-scheme `(W, D_W, f)` along a base modification
`β : B'' ⟶ B`, and let `c` be a toroidal chart of `W` at `g(w'')`. Then there are a toroidal
chart `c''` of `W''` at `w''`, maps `ϑ`, `ε`, a homomorphism `ι : Q → Q''` and an étale
`γ : U'' ⟶ U ×_W W''` with the properties of
`ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange`, such that pulling back along
`γ_U = pr_U ∘ γ : U'' ⟶ U` intertwines the basis derivations of
`ToroidalChartOverBase.exists_basis_pullback_logDerivations`: if `D`, `D''` are derivations of
`𝒪_U` over `B` and of `𝒪_{U''}` over `B''` with the values of `∂_j` and `∂''_j` (resp. of `δ_ℓ`
and `δ''_{ℓ''}`, where `ℓ = ℓ'' ∘ ι`) on the coordinates and the monomials, then
`D''(γ_U^* a) = γ_U^*(D a)` for every local section `a` of `𝒪_U`. -/
@[mmp "lem_tzn1_base_change_derivations_compatibility"]
public theorem ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange_derivations
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D'' : Mori.Divisor B''} {f : W ⟶ B} {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W}
    {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hW'' : IsNormalizedBaseChange f DW β D'' g f'' DW'') (w'' : W'')
    (c : ToroidalChartOverBase sB DB f DW (g.base w'')) :
    ∃ (c'' : ToroidalChartOverBase sB'' D'' f'' DW'' w'') (hV : c''.V ≤ β ⁻¹ᵁ c.V)
      (hm : c''.m = c.m) (ϑ : (ULift.{u} (Fin c.r) →₀ ℕ) →+ (ULift.{u} (Fin c''.r) →₀ ℕ))
      (ε : Fin c.r → (Γ(B'', c''.V))ˣ) (ι : c.Q →+ c''.Q) (γ : c''.U ⟶ pullback c.φ g),
      let γU : c''.U ⟶ c.U := γ ≫ pullback.fst c.φ g
      let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
        (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
      let χ'' : c''.Q → Γ(c''.U, ⊤) := fun q ↦
        (c''.ψ ≫ (𝔸(ULift.{u} (Fin c''.m); _) ↘ _) ≫ pullback.snd
          (c''.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c''.V.ι ≫ sB'').appTop).hom
              fun i : ULift.{u} (Fin c''.r) ↦ c''.V.topIso.inv (c''.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c''.r) →₀ ℕ)) ⟶
                Γ(c''.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c''.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c''.Q))).inv
            (AddMonoidAlgebra.of' k c''.Q q))
      let z : Fin c.m → Γ(c.U, ⊤) := fun j ↦ c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
      let z'' : Fin c''.m → Γ(c''.U, ⊤) := fun j ↦ c''.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
      let const : k → Γ(c.U, ⊤) := fun a ↦
        (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
      let const'' : k → Γ(c''.U, ⊤) := fun a ↦
        (c''.φ ≫ f'' ≫ sB'').appTop ((Scheme.ΓSpecIso (.of k)).inv a)
      let G := Algebra.GrothendieckAddGroup c.Q ⧸
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range
      let G'' := Algebra.GrothendieckAddGroup c''.Q ⧸
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c''.Q)).comp c''.θ)).range
      -- `c''` is compatible with `c` along `ϑ`, `ε`, `ι` and `γ`
      (∀ i : Fin c.r, B''.presheaf.map (homOfLE hV).op (β.app c.V (c.u i)) =
        ↑(ε i) * ∏ j : Fin c''.r, c''.u j ^ ϑ (Finsupp.single ⟨i⟩ 1) ⟨j⟩) ∧
      ι.comp c.θ = c''.θ.comp ϑ ∧
      (∀ x : c''.Q, ∃ n : ℕ, n ≠ 0 ∧
        ∃ (b : ULift.{u} (Fin c''.r) →₀ ℕ) (q : c.Q), n • x = c''.θ b + ι q) ∧
      (∀ x : c''.Q, ∃ (b b' : ULift.{u} (Fin c''.r) →₀ ℕ) (q q' : c.Q),
        x + c''.θ b' + ι q' = c''.θ b + ι q) ∧
      (∀ (b b' : ULift.{u} (Fin c''.r) →₀ ℕ) (q q' : c.Q),
        c''.θ b + ι q = c''.θ b' + ι q' → ∃ n : ℕ, n ≠ 0 ∧
          ∃ a a' : ULift.{u} (Fin c.r) →₀ ℕ,
            n • b + ϑ a = n • b' + ϑ a' ∧ n • q + c.θ a' = n • q' + c.θ a) ∧
      Etale γ ∧ γ ≫ pullback.snd c.φ g = c''.φ ∧
      (∀ q : c.Q, ∃ e : (Γ(c''.U, ⊤))ˣ, γU.appTop (χ q) = ↑e * χ'' (ι q)) ∧
      (∀ j : Fin c.m, γU.appTop (z j) = z'' (Fin.cast hm.symm j)) ∧
      -- `∂''_j ∘ γ_U^* = γ_U^* ∘ ∂_j`
      (∀ (j : Fin c.m)
        (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
        (D' : (PresheafOfModulesOfCommRing.unit c''.U.presheaf).Derivation (c''.φ ≫ f'').c),
        (∀ l, D.d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) →
        (∀ q, D.d (X := op ⊤) (χ q) = 0) →
        (∀ l, D'.d (X := op ⊤) (z'' l) =
          if Fin.cast hm.symm j = l then (1 : Γ(c''.U, ⊤)) else 0) →
        (∀ q, D'.d (X := op ⊤) (χ'' q) = 0) →
        ∀ (U₀ : c.U.Opens) (a : Γ(c.U, U₀)),
          D'.d (X := op (γU ⁻¹ᵁ U₀)) (γU.app U₀ a) = γU.app U₀ (D.d (X := op U₀) a)) ∧
      -- `δ''_{ℓ''} ∘ γ_U^* = γ_U^* ∘ δ_{ℓ'' ∘ ι}`
      ∀ (ℓ'' : G'' →+ k) (ℓ : G →+ k),
        (∀ q : c.Q, ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)) =
          ℓ'' (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (ι q)))) →
        ∀ (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
          (D' : (PresheafOfModulesOfCommRing.unit c''.U.presheaf).Derivation (c''.φ ≫ f'').c),
          (∀ q, D.d (X := op ⊤) (χ q) =
            const (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * χ q) →
          (∀ j, D.d (X := op ⊤) (z j) = 0) →
          (∀ q, D'.d (X := op ⊤) (χ'' q) =
            const'' (ℓ'' (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * χ'' q) →
          (∀ j, D'.d (X := op ⊤) (z'' j) = 0) →
          ∀ (U₀ : c.U.Opens) (a : Γ(c.U, U₀)),
            D'.d (X := op (γU ⁻¹ᵁ U₀)) (γU.app U₀ a) = γU.app U₀ (D.d (X := op U₀) a) := by
  classical
  obtain ⟨c'', hV, hm, ϑ, ε, ι, γ, h1, h2, h3, h4, h5, hét, hφ, hχe, hzc⟩ :=
    ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange hW hβ hW'' w'' c
  refine ⟨c'', hV, hm, ϑ, ε, ι, γ, ?_⟩
  intro γU χ χ'' z z'' const const'' G G''
  have hcond : g ≫ f = f'' ≫ β := by
    obtain ⟨hqc, eN, hg, hf'', hDW⟩ := hW''
    rw [← hg, ← hf'']
    simp [pullback.condition]
  have hγ : γU ≫ c.φ ≫ f = (c''.φ ≫ f'') ≫ β := by
    calc γU ≫ c.φ ≫ f = γ ≫ (pullback.fst c.φ g ≫ c.φ) ≫ f := by simp [γU]
      _ = γ ≫ (pullback.snd c.φ g ≫ g) ≫ f := by rw [pullback.condition]
      _ = (γ ≫ pullback.snd c.φ g) ≫ g ≫ f := by simp
      _ = (c''.φ ≫ f'') ≫ β := by rw [hφ, hcond]; simp
  have hfull : γU ≫ c.φ ≫ f ≫ sB = c''.φ ≫ f'' ≫ sB'' := by
    calc γU ≫ c.φ ≫ f ≫ sB = (γU ≫ c.φ ≫ f) ≫ sB := by simp
      _ = ((c''.φ ≫ f'') ≫ β) ≫ sB := by rw [hγ]
      _ = c''.φ ≫ f'' ≫ sB'' := by rw [Category.assoc, Category.assoc, hβ.comp_eq]
  have hconst : ∀ a : k, γU.appTop (const a) = const'' a := fun a =>
    congrArg (fun T => T.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) hfull
  refine ⟨h1, h2, h3, h4, h5, hét, hφ, fun q => ?_, fun j => hzc j, ?_, ?_⟩
  · obtain ⟨e, he, -⟩ := hχe q
    exact ⟨e, he⟩
  · intro j D D' hDz hDχ hD'z hD'χ U₀ a
    refine sub_eq_zero.1 (BaseChangeDerivAux.defect_eq_zero_of_chart c γU β hγ D D' ?_ ?_ U₀ a)
    · intro l
      have hD'l : BaseChangeDerivAux.dd D' ⊤ (z'' (Fin.cast hm.symm l)) =
          if j = l then (1 : Γ(c''.U, ⊤)) else 0 := by
        have := hD'z (Fin.cast hm.symm l)
        change BaseChangeDerivAux.dd D' ⊤ (z'' (Fin.cast hm.symm l)) = _ at this
        rw [this]
        simp only [Fin.cast_inj]
      have hDl : BaseChangeDerivAux.dd D ⊤ (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0 :=
        hDz l
      have e1 : BaseChangeDerivAux.dd D' ⊤ (γU.appTop (z l)) =
          if j = l then (1 : Γ(c''.U, ⊤)) else 0 := by
        rw [show γU.appTop (z l) = z'' (Fin.cast hm.symm l) from hzc l]
        exact hD'l
      have e2 : γU.appTop (BaseChangeDerivAux.dd D ⊤ (z l)) =
          if j = l then (1 : Γ(c''.U, ⊤)) else 0 := by
        rw [hDl]
        split_ifs
        · exact map_one _
        · exact map_zero _
      exact sub_eq_zero.2 (e1.trans e2.symm)
    · intro q
      obtain ⟨e, he, hed⟩ := hχe q
      have hD'q : BaseChangeDerivAux.dd D' ⊤ (χ'' (ι q)) = 0 := hD'χ (ι q)
      have hDq : BaseChangeDerivAux.dd D ⊤ (χ q) = 0 := hDχ q
      have hed' : BaseChangeDerivAux.dd D' ⊤ (↑e : Γ(c''.U, ⊤)) = 0 := hed D'
      have e1 : BaseChangeDerivAux.dd D' ⊤ (γU.appTop (χ q)) = 0 := by
        rw [show γU.appTop (χ q) = ↑e * χ'' (ι q) from he,
          BaseChangeDerivAux.dd_mul, hD'q, hed', mul_zero, mul_zero, add_zero]
      have e2 : γU.appTop (BaseChangeDerivAux.dd D ⊤ (χ q)) = 0 := by
        rw [hDq]
        exact map_zero _
      exact sub_eq_zero.2 (e1.trans e2.symm)
  · intro ℓ'' ℓ hℓ D D' hDχ hDz hD'χ hD'z U₀ a
    refine sub_eq_zero.1 (BaseChangeDerivAux.defect_eq_zero_of_chart c γU β hγ D D' ?_ ?_ U₀ a)
    · intro l
      have hD'l : BaseChangeDerivAux.dd D' ⊤ (z'' (Fin.cast hm.symm l)) = 0 :=
        hD'z (Fin.cast hm.symm l)
      have hDl : BaseChangeDerivAux.dd D ⊤ (z l) = 0 := hDz l
      have e1 : BaseChangeDerivAux.dd D' ⊤ (γU.appTop (z l)) = 0 := by
        rw [show γU.appTop (z l) = z'' (Fin.cast hm.symm l) from hzc l]
        exact hD'l
      have e2 : γU.appTop (BaseChangeDerivAux.dd D ⊤ (z l)) = 0 := by
        rw [hDl]
        exact map_zero _
      exact sub_eq_zero.2 (e1.trans e2.symm)
    · intro q
      obtain ⟨e, he, hed⟩ := hχe q
      have hD'q : BaseChangeDerivAux.dd D' ⊤ (χ'' (ι q)) =
          const'' (ℓ'' (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (ι q)))) *
            χ'' (ι q) := hD'χ (ι q)
      have hDq : BaseChangeDerivAux.dd D ⊤ (χ q) =
          const (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * χ q := hDχ q
      have hed' : BaseChangeDerivAux.dd D' ⊤ (↑e : Γ(c''.U, ⊤)) = 0 := hed D'
      have e1 : BaseChangeDerivAux.dd D' ⊤ (γU.appTop (χ q)) =
          ↑e * (const'' (ℓ'' (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (ι q)))) *
            χ'' (ι q)) := by
        rw [show γU.appTop (χ q) = ↑e * χ'' (ι q) from he,
          BaseChangeDerivAux.dd_mul, hD'q, hed', mul_zero, add_zero]
      have e2 : γU.appTop (BaseChangeDerivAux.dd D ⊤ (χ q)) =
          ↑e * (const'' (ℓ'' (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (ι q)))) *
            χ'' (ι q)) := by
        rw [hDq, map_mul, hconst, hℓ q, show γU.appTop (χ q) = ↑e * χ'' (ι q) from he]
        ring
      exact sub_eq_zero.2 (e1.trans e2.symm)

end MMP
