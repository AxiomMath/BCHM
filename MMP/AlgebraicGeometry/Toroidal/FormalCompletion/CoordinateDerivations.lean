module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartExtAux
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.Defs

/-!
# The coordinate derivations on the completed local ring of a sharp chart

Let `(V, u, Q, θ, m, φ, ψ)` with point `x̃ ∈ U` be a sharp chart (`SharpChartOverBase`) at a point
`w` of a `B`-scheme `(W, D_W, f)`, with `b = f(w)` and `κ(x̃) = κ(b)`. Let
`A = 𝒪_{B,b} ⊗_{k[ℕ^r]} k[Q]` be the graded local model of the chart
(`ToroidalChartOverBase.gradedLocalModel`), `𝔫 = 𝔪_b A + (χ^q : 0 ≠ q ∈ Q)` and `Â` the `𝔫`-adic
completion, so that `𝒪̂_{U,x̃} ≅ Â[[t_1, …, t_m]]` with `t_j = ψ^* z_j - a_j`
(`SharpChartOverBase.exists_adicCompletion_ringEquiv_mvPowerSeries`).

The basis derivation `∂/∂z_j` of `𝒪_U` relative to `B`
(`ToroidalChartOverBase.exists_basis_pullback_logDerivations`) satisfies `∂z_l/∂z_j = δ_{jl}` and
kills `𝒪_V` and every monomial `χ^q`. Every derivation maps `𝔪_{x̃}^{n+1}` into `𝔪_{x̃}^n`, so
`∂/∂z_j` extends continuously to `𝒪̂_{U,x̃}`; the extension kills `Â` and sends `t_l` to `δ_{jl}`,
hence it is the coefficientwise derivation `∂/∂t_j` of `Â[[t]]`.

## Main results

* `SharpChartOverBase.exists_derivation_adicCompletion_eq_pderiv`: the derivation `∂/∂z_j` extends
  to `𝒪̂_{U,x̃}`, and under `𝒪̂_{U,x̃} ≅ Â[[t]]` the extension is `MvPowerSeries.pderiv j`.

## Implementation notes

* Completed local rings are `AdicCompletion (IsLocalRing.maximalIdeal R) R` of the stalks `R`, `Â`
  is `AdicCompletion 𝔫 A` and `Â[[t]]` is `MvPowerSeries (Fin m) Â`; the ring `A`, the monomials
  `χ^q` and the ideal `𝔫` are those of `ToroidalChartOverBase.gradedLocalModel`. `∂/∂t_j` acting
  coefficientwise is `MvPowerSeries.pderiv j`, a derivation over `Â`.
* The derivation `∂/∂z_j` is any derivation `D` of `𝒪_U` relative to `B` with `D(z_l) = δ_{jl}` and
  `D(χ^q) = 0` on global sections; by the uniqueness clause of
  `ToroidalChartOverBase.exists_basis_pullback_logDerivations` it is the basis derivation.
* The identification `𝒪̂_{U,x̃} ≅ Â[[t]]` is any ring isomorphism `e` with the compatibilities of
  `SharpChartOverBase.exists_adicCompletion_ringEquiv_mvPowerSeries` (which provides one when
  `κ(x̃) = κ(b)`): it sends the elements of `𝒪_{B,b}`, the monomials `χ^q` and
  `t_j = ψ^* z_j - a_j` to the corresponding constants and to the variable `t_j`. The conclusion
  holds for every such `e`, so the hypothesis `κ(x̃) = κ(b)` is only needed to produce one.
* "Extends to `𝒪̂_{U,x̃}`" is the existence of a derivation `D̂` of `𝒪̂_{U,x̃}` agreeing with `D`
  on the image of every section of `𝒪_U` near `x̃`. Continuity is not a separate clause: `D̂`
  corresponds under `e` to `∂/∂t_j`, which is continuous, and `e` determines `D̂`.
* Exactness of the chart and log smoothness of `(W, D_W, f)` are not used and not assumed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Opposite

open Helpers_lem_tzn1_log_derivations_chart_uniqueness

universe u

namespace MMP

namespace FormalDerivAux

/-- A derivation `S → T` over an étale ring map `P → S` which kills `P` is zero. -/
private theorem eq_zero_of_etale {P S T : Type*} [CommRing P] [CommRing S] [CommRing T]
    (g : P →+* S) (ε : S →+* T) (hg : g.Etale) (δ : S →+ T)
    (hδ : ∀ a b, δ (a * b) = ε a * δ b + ε b * δ a) (hker : ∀ p, δ (g p) = 0) (s : S) :
    δ s = 0 := by
  letI : Algebra P S := g.toAlgebra
  letI : Algebra S T := ε.toAlgebra
  letI : Algebra P T := (ε.comp g).toAlgebra
  haveI : IsScalarTower P S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale P S := hg
  let D : Derivation P S T :=
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun p s => by
        show δ (g p * s) = ε (g p) * δ s
        have := hδ (g p) s
        rwa [hker, mul_zero, add_zero] at this
      map_one_eq_zero' := by
        have := hδ 1 1
        simpa using this
      leibniz' := fun a b => by
        show δ (a*b) = ε a * δ b + ε b * δ a
        exact hδ a b }
  have : D = 0 := by
    haveI : Subsingleton (KaehlerDifferential P S) :=
      Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
    have h1 := (KaehlerDifferential.linearMapEquivDerivation P S).apply_symm_apply D
    rw [← h1, Subsingleton.elim ((KaehlerDifferential.linearMapEquivDerivation P S).symm D) 0,
      map_zero]
  exact congrArg (fun D' => D' s) this

/-- Pullbacks of sections of `𝒪_B` are killed by the difference of the two derivations. -/
private theorem pullback_kill {U' B : Scheme.{u}} (t : U' ⟶ B) (x : U')
    {T : Type*} [CommRing T] (ε : U'.presheaf.stalk x →+* T) (pd : Derivation ℤ T T)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (HB : ∀ (Z : B.Opens) (r₀ : Γ(B, Z)) (hZ : t x ∈ Z),
      pd (ε (U'.presheaf.germ (t ⁻¹ᵁ Z) x hZ (t.app Z r₀))) = 0)
    (U₁ : U'.Opens) (hx : x ∈ U₁) (Z : B.Opens) (r₀ : Γ(B, Z)) (h : U₁ ≤ t ⁻¹ᵁ Z) :
    ε (U'.presheaf.germ U₁ x hx (D.d (X := op U₁)
        (U'.presheaf.map (homOfLE h).op (t.app Z r₀)))) =
      pd (ε (U'.presheaf.germ U₁ x hx (U'.presheaf.map (homOfLE h).op (t.app Z r₀)))) := by
  have h1 := D.d_map (X := op (t ⁻¹ᵁ Z)) (Y := op U₁) (homOfLE h).op (t.app Z r₀)
  have h2 : D.d (X := op (t ⁻¹ᵁ Z)) (t.app Z r₀) = 0 := D.d_app (X := op Z) r₀
  have h3 : (D.d (X := op U₁) (U'.presheaf.map (homOfLE h).op (t.app Z r₀)) : Γ(U', U₁)) =
      (0 : Γ(U', U₁)) := by
    have : D.d (X := op U₁) (U'.presheaf.map (homOfLE h).op (t.app Z r₀)) =
        (PresheafOfModulesOfCommRing.unit U'.presheaf).map (homOfLE h).op
          (D.d (X := op (t ⁻¹ᵁ Z)) (t.app Z r₀)) := h1
    rw [this, h2]
    exact map_zero _
  have h4 := congrArg (fun y : Γ(U', U₁) => ε (U'.presheaf.germ U₁ x hx y)) h3
  simp only [map_zero] at h4
  refine h4.trans ?_
  rw [TopCat.Presheaf.germ_res_apply]
  exact (HB Z r₀ (h hx)).symm

/-- The difference `s ↦ ε (D s) - ∂ (ε s)` of the two derivations on `Γ(U', U₁)`. -/
private theorem exists_delta {U' B : Scheme.{u}} (t : U' ⟶ B) (x : U')
    {T : Type*} [CommRing T] (ε : U'.presheaf.stalk x →+* T) (pd : Derivation ℤ T T)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (U₁ : U'.Opens) (hx : x ∈ U₁) :
    ∃ δ : Γ(U', U₁) →+ T,
      (∀ s, δ s = ε (U'.presheaf.germ U₁ x hx (D.d (X := op U₁) s)) -
        pd (ε (U'.presheaf.germ U₁ x hx s))) ∧
      ∀ a b, δ (a * b) = ε (U'.presheaf.germ U₁ x hx a) * δ b +
        ε (U'.presheaf.germ U₁ x hx b) * δ a := by
  let ε₁ : Γ(U', U₁) →+* T := ε.comp (U'.presheaf.germ U₁ x hx).hom
  refine ⟨AddMonoidHom.mk' (fun s => ε₁ (D.d (X := op U₁) s) - pd (ε₁ s)) ?_, fun s => rfl, ?_⟩
  · intro a b
    have e1 : ε₁ (D.d (X := op U₁) (a + b)) =
        ε₁ (D.d (X := op U₁) a) + ε₁ (D.d (X := op U₁) b) := by
      rw [map_add (D.d (X := op U₁)) a b]
      exact map_add ε₁ _ _
    rw [e1, map_add ε₁ a b, map_add pd]
    abel
  · intro a b
    show ε₁ (D.d (X := op U₁) (a * b)) - pd (ε₁ (a * b)) =
      ε₁ a * (ε₁ (D.d (X := op U₁) b) - pd (ε₁ b)) +
        ε₁ b * (ε₁ (D.d (X := op U₁) a) - pd (ε₁ a))
    rw [D.d_mul (X := op U₁) a b, map_mul]
    have : pd (ε₁ a * ε₁ b) = ε₁ a * pd (ε₁ b) + ε₁ b * pd (ε₁ a) := by
      rw [Derivation.leibniz]; simp [smul_eq_mul]
    rw [this]
    have e2 : ε₁ (a • D.d (X := op U₁) b + b • D.d (X := op U₁) a) =
        ε₁ a * ε₁ (D.d (X := op U₁) b) + ε₁ b * ε₁ (D.d (X := op U₁) a) := by
      show ε₁ (a * (id (D.d (X := op U₁) b) : Γ(U', U₁)) +
        b * (id (D.d (X := op U₁) a) : Γ(U', U₁))) = _
      rw [map_add, map_mul, map_mul]
      rfl
    rw [e2]
    ring

private theorem germ_d_res {U' B : Scheme.{u}} (t : U' ⟶ B) (x : U')
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (U₁ : U'.Opens) (hx : x ∈ U₁) (W : U'.Opens) (h : U₁ ≤ W) (s : Γ(U', W)) :
    U'.presheaf.germ U₁ x hx (D.d (X := op U₁) (U'.presheaf.map (homOfLE h).op s)) =
      U'.presheaf.germ W x (h hx) (D.d (X := op W) s) := by
  have h1 := D.d_map (X := op W) (Y := op U₁) (homOfLE h).op s
  have h2 : (D.d (X := op U₁) (U'.presheaf.map (homOfLE h).op s) : Γ(U', U₁)) =
      (PresheafOfModulesOfCommRing.unit U'.presheaf).map (homOfLE h).op
        (D.d (X := op W) s) := h1
  rw [h2]
  exact TopCat.Presheaf.germ_res_apply U'.presheaf (homOfLE h) x hx (D.d (X := op W) s)

private theorem delta_res {U' B : Scheme.{u}} (t : U' ⟶ B) (x : U')
    {T : Type*} [CommRing T] (ε : U'.presheaf.stalk x →+* T) (pd : Derivation ℤ T T)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (U₁ : U'.Opens) (hx : x ∈ U₁) (δ : Γ(U', U₁) →+ T)
    (hδ : ∀ s, δ s = ε (U'.presheaf.germ U₁ x hx (D.d (X := op U₁) s)) -
        pd (ε (U'.presheaf.germ U₁ x hx s)))
    (W : U'.Opens) (h : U₁ ≤ W) (s : Γ(U', W)) :
    δ (U'.presheaf.map (homOfLE h).op s) =
      ε (U'.presheaf.germ W x (h hx) (D.d (X := op W) s)) -
        pd (ε (U'.presheaf.germ W x (h hx) s)) := by
  rw [hδ, TopCat.Presheaf.germ_res_apply, germ_d_res t x D U₁ hx W h s]

private theorem appLE_map_top {X Y : Scheme.{u}} (φ' : X ⟶ Y) (M₀ : Y.Opens) (U₁ : X.Opens)
    (hle : U₁ ≤ φ' ⁻¹ᵁ M₀) (b : Γ(Y, ⊤)) :
    φ'.appLE M₀ U₁ hle (Y.presheaf.map (homOfLE le_top).op b) =
      X.presheaf.map (homOfLE le_top).op (φ'.appTop b) := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
  have := ConcreteCategory.congr_hom (Scheme.Hom.naturality φ' (homOfLE (le_top : M₀ ≤ ⊤)).op) b
  simp only [CommRingCat.comp_apply] at this
  erw [this, ← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

private theorem exists_pullback {U' M Vs B : Scheme.{u}} (φ' : U' ⟶ M) (p : M ⟶ Vs) (e : Vs ⟶ B)
    [IsOpenImmersion e] (Y : Vs.Opens) (r : Γ(Vs, Y)) :
    ∃ (r₀ : Γ(B, e ''ᵁ Y)) (h : φ' ⁻¹ᵁ (p ⁻¹ᵁ Y) ≤ (φ' ≫ p ≫ e) ⁻¹ᵁ (e ''ᵁ Y)),
      φ'.app (p ⁻¹ᵁ Y) (p.app Y r) =
        U'.presheaf.map (homOfLE h).op ((φ' ≫ p ≫ e).app (e ''ᵁ Y) r₀) := by
  have aux : ∀ (Z : B.Opens) (Y : Vs.Opens) (hZ : e ⁻¹ᵁ Z = Y) (r₀ : Γ(B, Z)),
      ∃ h : φ' ⁻¹ᵁ (p ⁻¹ᵁ Y) ≤ (φ' ≫ p ≫ e) ⁻¹ᵁ Z,
      φ'.app (p ⁻¹ᵁ Y) (p.app Y (Vs.presheaf.map (eqToHom hZ.symm).op (e.app Z r₀))) =
        U'.presheaf.map (homOfLE h).op ((φ' ≫ p ≫ e).app Z r₀) := by
    intro Z Y hZ r₀
    subst hZ
    have h : φ' ⁻¹ᵁ (p ⁻¹ᵁ (e ⁻¹ᵁ Z)) ≤ (φ' ≫ p ≫ e) ⁻¹ᵁ Z := le_rfl
    refine ⟨h, ?_⟩
    have h1 : Vs.presheaf.map (eqToHom (rfl : e ⁻¹ᵁ Z = e ⁻¹ᵁ Z).symm).op = 𝟙 _ := by
      simp
    have h2 : U'.presheaf.map (homOfLE h).op = 𝟙 _ := by
      rw [show homOfLE h = 𝟙 _ from rfl]
      simp
    rw [h1, h2]
    rfl
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, (e.appIso Y).hom r₀ = r :=
    ⟨(e.appIso Y).inv r, ConcreteCategory.congr_hom (e.appIso Y).inv_hom_id r⟩
  subst hr₀
  rw [Scheme.Hom.appIso_hom]
  obtain ⟨h, hh⟩ := aux (e ''ᵁ Y) Y (e.preimage_image_eq Y) r₀
  exact ⟨r₀, h, hh⟩

private theorem delta_pullback {U' B : Scheme.{u}} (t : U' ⟶ B) (x : U')
    {T : Type*} [CommRing T] (ε : U'.presheaf.stalk x →+* T) (pd : Derivation ℤ T T)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (HB : ∀ (Z : B.Opens) (r₀ : Γ(B, Z)) (hZ : t x ∈ Z),
      pd (ε (U'.presheaf.germ (t ⁻¹ᵁ Z) x hZ (t.app Z r₀))) = 0)
    (U₁ : U'.Opens) (hx : x ∈ U₁) (δ : Γ(U', U₁) →+ T)
    (hδ : ∀ s, δ s = ε (U'.presheaf.germ U₁ x hx (D.d (X := op U₁) s)) -
        pd (ε (U'.presheaf.germ U₁ x hx s)))
    (Z : B.Opens) (r₀ : Γ(B, Z)) (h : U₁ ≤ t ⁻¹ᵁ Z) :
    δ (U'.presheaf.map (homOfLE h).op (t.app Z r₀)) = 0 := by
  rw [hδ, pullback_kill t x ε pd D HB U₁ hx Z r₀ h, sub_self]

/-- The subring of elements of `R` whose image in `S` is killed by the derivation `δ`. -/
private def kerSubring {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (ε₁ : S →+* T)
    (δ : S →+ T) (hδm : ∀ a b, δ (a * b) = ε₁ a * δ b + ε₁ b * δ a) (ρ : R →+* S) :
    Subring R where
  carrier := {b | δ (ρ b) = 0}
  mul_mem' := fun {b b'} hb hb' => by
    simp only [Set.mem_setOf_eq, map_mul] at *
    rw [hδm, hb, hb']; simp
  one_mem' := by
    have := hδm 1 1
    simp only [mul_one, map_one] at this
    simpa using this
  add_mem' := fun {b b'} hb hb' => by
    simp only [Set.mem_setOf_eq, map_add] at *
    rw [hb, hb', add_zero]
  zero_mem' := by simp
  neg_mem' := fun {b} hb => by
    simp only [Set.mem_setOf_eq, map_neg] at *
    rw [hb, neg_zero]

private theorem mem_kerSubring {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (ε₁ : S →+* T) (δ : S →+ T) (hδm : ∀ a b, δ (a * b) = ε₁ a * δ b + ε₁ b * δ a) (ρ : R →+* S)
    (b : R) : b ∈ kerSubring ε₁ δ hδm ρ ↔ δ (ρ b) = 0 := Iff.rfl

/-- The two derivations `s ↦ ε (D s)` and `s ↦ ∂ (ε s)` of `𝒪_{U', x}` into `T` agree when they
agree on the pullbacks of sections of `𝒪_B`, on the coordinates and on a generating set of the
monomials: the chart map is étale, so `𝒪_{U'}` is unramified over the model. -/
private theorem kill_aux {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs B : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K)
    (κ : K ⟶ AQ) (hk : prQ β a n ≫ Spec.map κ = prV β a n ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    {U' : Scheme.{u}} (φ' : U' ⟶ 𝔸(n; pullback a (Spec.map β))) [Etale φ'] (t : U' ⟶ B)
    (E : φ' ≫ prV β a n ≫ e = t) (x : U')
    {T : Type*} [CommRing T] (ε : U'.presheaf.stalk x →+* T) (pd : Derivation ℤ T T)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (HB : ∀ (Z : B.Opens) (r₀ : Γ(B, Z)) (hZ : t x ∈ Z),
      pd (ε (U'.presheaf.germ (t ⁻¹ᵁ Z) x hZ (t.app Z r₀))) = 0)
    (hz : ∀ i : n, ε (U'.presheaf.germ ⊤ x trivial
        (D.d (X := op ⊤) (φ'.appTop (AffineSpace.coord _ i)))) =
      pd (ε (U'.presheaf.germ ⊤ x trivial (φ'.appTop (AffineSpace.coord _ i)))))
    (hQ : ∀ q ∈ G, ε (U'.presheaf.germ ⊤ x trivial
        (D.d (X := op ⊤) (φ'.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv q))))) =
      pd (ε (U'.presheaf.germ ⊤ x trivial
        (φ'.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv q)))))) :
    ∀ (W : U'.Opens) (hx : x ∈ W) (s : Γ(U', W)),
      ε (U'.presheaf.germ W x hx (D.d (X := op W) s)) = pd (ε (U'.presheaf.germ W x hx s)) := by
  subst E
  haveI := isAffineHom_prV β a n
  obtain ⟨Y, hY, hqY⟩ : ∃ Y : Vs.Opens, IsAffineOpen Y ∧ prV β a n (φ' x) ∈ Y :=
    ⟨(Vs.affineCover.f (Vs.affineCover.idx (prV β a n (φ' x)))).opensRange,
      isAffineOpen_opensRange _, Vs.affineCover.covers _⟩
  have hM₀ : IsAffineOpen (prV β a n ⁻¹ᵁ Y) := IsAffineHom.isAffine_preimage _ hY
  have key : ∀ (U₁ : U'.Opens) (hU₁ : IsAffineOpen U₁) (hx : x ∈ U₁)
      (hle : U₁ ≤ φ' ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y)) (s : Γ(U', U₁)),
      ε (U'.presheaf.germ U₁ x hx (D.d (X := op U₁) s)) =
        pd (ε (U'.presheaf.germ U₁ x hx s)) := by
    intro U₁ hU₁ hx hle s
    obtain ⟨δ, hδ, hδm⟩ := exists_delta _ x ε pd D U₁ hx
    suffices δ s = 0 by rw [hδ] at this; exact sub_eq_zero.1 this
    let g : Γ(𝔸(n; pullback a (Spec.map β)), prV β a n ⁻¹ᵁ Y) →+* Γ(U', U₁) :=
      (φ'.appLE _ U₁ hle).hom
    have hg : g.Etale := HasRingHomProperty.appLE @Etale φ' ‹_› ⟨_, hM₀⟩ ⟨U₁, hU₁⟩ hle
    let ε₁ : Γ(U', U₁) →+* T := ε.comp (U'.presheaf.germ U₁ x hx).hom
    refine eq_zero_of_etale g ε₁ hg δ hδm ?_ s
    have hall : kerSubring ε₁ δ hδm g = ⊤ := by
      refine subring_eq_top β a n Y hY _ ?_ ?_ ?_
      · intro r
        obtain ⟨r₀, h, hh⟩ := exists_pullback φ' (prV β a n) e Y r
        rw [mem_kerSubring]
        have e1 : g ((prV β a n).app Y r) =
            U'.presheaf.map (homOfLE hle).op (φ'.app _ ((prV β a n).app Y r)) := rfl
        rw [e1, hh, ← CommRingCat.comp_apply, ← U'.presheaf.map_comp]
        exact delta_pullback _ x ε pd D HB U₁ hx δ hδ _ r₀ _
      · intro q
        rw [mem_kerSubring]
        let ρ : AQ →+* Γ(U', U₁) := g.comp (((𝔸(n; pullback a (Spec.map β))).presheaf.map
          (homOfLE le_top).op).hom.comp (((prQ β a n).appTop).hom.comp
            (Scheme.ΓSpecIso AQ).inv.hom))
        have hρ : ∀ q, ρ q = U'.presheaf.map (homOfLE le_top).op
            (φ'.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv q))) :=
          fun q => appLE_map_top φ' _ U₁ hle _
        have hsub : Subring.closure (G ∪ Set.range κ) ≤ kerSubring ε₁ δ hδm ρ := by
          rw [Subring.closure_le]
          rintro q (hq | ⟨c, rfl⟩)
          · rw [SetLike.mem_coe, mem_kerSubring, hρ,
              delta_res _ x ε pd D U₁ hx δ hδ ⊤ le_top, hQ q hq, sub_self]
          · rw [SetLike.mem_coe, mem_kerSubring, hρ]
            have h1 : (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv (κ c)) =
                (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := by
              rw [← hk]
              exact congrArg (prQ β a n).appTop
                (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c)
            rw [h1]
            have h2 : φ'.appTop ((prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c)) =
                (φ' ≫ prV β a n ≫ e).app ⊤ (sB.appTop ((Scheme.ΓSpecIso K).inv c)) := rfl
            rw [h2]
            exact delta_pullback _ x ε pd D HB U₁ hx δ hδ ⊤ _ le_top
        rw [hG] at hsub
        exact hsub (Subring.mem_top q)
      · intro i
        rw [mem_kerSubring]
        have e1 : g ((𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE le_top).op
            (AffineSpace.coord _ i)) = U'.presheaf.map (homOfLE le_top).op
            (φ'.appTop (AffineSpace.coord _ i)) := appLE_map_top φ' _ U₁ hle _
        rw [e1, delta_res _ x ε pd D U₁ hx δ hδ ⊤ le_top, hz i, sub_self]
    intro p
    have : p ∈ kerSubring ε₁ δ hδm g := hall ▸ Subring.mem_top p
    exact this
  intro W hx s
  have hxM : x ∈ φ' ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y) := hqY
  obtain ⟨U₁, hU₁, hxU₁, hsub⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := W ⊓ φ' ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y)) ⟨hx, hxM⟩
  have hW : U₁ ≤ W := fun y hy => (hsub hy).1
  have hle : U₁ ≤ φ' ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y) := fun y hy => (hsub hy).2
  have hk' := key U₁ hU₁ hxU₁ hle (U'.presheaf.map (homOfLE hW).op s)
  rw [germ_d_res (φ' ≫ prV β a n ≫ e) x D U₁ hxU₁ W hW s, TopCat.Presheaf.germ_res_apply] at hk'
  exact hk'

private theorem germ_stalkCongr_inv {X : Scheme.{u}} {x y : X} (h : Inseparable x y)
    {U : X.Opens} (hx : x ∈ U) (hy : y ∈ U) :
    X.presheaf.germ U y hy ≫ (X.presheaf.stalkCongr h).inv = X.presheaf.germ U x hx := by
  simp
  exact TopCat.Presheaf.germ_stalkSpecializes _ _ _

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The monomial `χ^q` pulled back to `U`. -/
private noncomputable def chiF (c : ToroidalChartOverBase sB DB f DW w) (q : c.Q) :
    Γ(c.U, ⊤) :=
  (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
    (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
          Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))

/-- The coordinate `z_j` pulled back to `U`. -/
private noncomputable def zF (c : ToroidalChartOverBase sB DB f DW w) (j : Fin c.m) :
    Γ(c.U, ⊤) :=
  c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)

/-- Chart-level form of `kill_aux`. -/
private theorem chart_kill (c : ToroidalChartOverBase sB DB f DW w) (x : c.U)
    {T : Type*} [CommRing T] (ε : c.U.presheaf.stalk x →+* T) (pd : T →+ T)
    (hpd : ∀ a b, pd (a * b) = a * pd b + b * pd a)
    (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (HB : ∀ (Z : B.Opens) (r₀ : Γ(B, Z)) (hZ : (c.φ ≫ f) x ∈ Z),
      pd (ε (c.U.presheaf.germ ((c.φ ≫ f) ⁻¹ᵁ Z) x hZ ((c.φ ≫ f).app Z r₀))) = 0)
    (hz : ∀ j : Fin c.m, ε (c.U.presheaf.germ ⊤ x trivial (D.d (X := op ⊤) (zF c j))) =
      pd (ε (c.U.presheaf.germ ⊤ x trivial (zF c j))))
    (hχ : ∀ q : c.Q, ε (c.U.presheaf.germ ⊤ x trivial (D.d (X := op ⊤) (chiF c q))) =
      pd (ε (c.U.presheaf.germ ⊤ x trivial (chiF c q)))) :
    ∀ (W' : c.U.Opens) (hx : x ∈ W') (s : Γ(c.U, W')),
      ε (c.U.presheaf.germ W' x hx (D.d (X := op W') s)) =
        pd (ε (c.U.presheaf.germ W' x hx s)) := by
  haveI := c.etale_ψ
  let pd' : Derivation ℤ T T :=
    Derivation.mk' (AddMonoidHom.toIntLinearMap pd) (fun a b => by
      simpa [smul_eq_mul] using hpd a b)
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
  have hκ : κ₀ ≫ β = κ := algebraMap_comp_mapDomain k _ _ c.θ
  have hφ : κ₀ ≫ φu = (Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact MvPolynomial.eval₂Hom_C _ _ x
  exact kill_aux β (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m)) c.V.ι sB κ
    (hk_aux β φu (ULift.{u} (Fin c.m)) κ₀ κ hκ (c.V.ι ≫ sB) hφ)
    (Set.range (AddMonoidAlgebra.of' k c.Q)) (closure_of'_union_range k c.Q)
    c.ψ (c.φ ≫ f) c.pr_comp_ψ x ε pd' D HB (fun i => hz i.down)
    (by rintro q ⟨q', rfl⟩; exact hχ q')

/-- A ring equivalence transports a derivation of the target to a derivation of the source. -/
private theorem exists_derivation_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (pd : S →+ S) (hpd : ∀ a b, pd (a * b) = a * pd b + b * pd a) :
    ∃ Dc : Derivation ℤ R R, ∀ g, e (Dc g) = pd (e g) := by
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap
    (e.symm.toRingHom.toAddMonoidHom.comp (pd.comp e.toRingHom.toAddMonoidHom))) (fun a b => ?_),
    fun g => ?_⟩
  · show e.symm (pd (e (a * b))) = a • e.symm (pd (e b)) + b • e.symm (pd (e a))
    rw [map_mul, hpd, map_add, map_mul, map_mul, e.symm_apply_apply, e.symm_apply_apply,
      smul_eq_mul, smul_eq_mul]
  · show e (e.symm (pd (e g))) = pd (e g)
    exact e.apply_symm_apply _

end FormalDerivAux

/-- **The coordinate derivations on the completion.** Let `c` be a sharp chart with point `x̃`,
let `A` be its graded local model with ideal `𝔫 = 𝔪_b A + (χ^q : q ≠ 0)`, let `a_j ∈ 𝒪_{B,b}`,
and let `D = ∂/∂z_j` be a derivation of `𝒪_U` relative to `B` with `D(z_l) = δ_{jl}` and
`D(χ^q) = 0`. For every isomorphism `e : 𝒪̂_{U,x̃} ≅ Â[[t_1, …, t_m]]` sending the elements of
`𝒪_{B,b}` and the monomials `χ^q` to constants and `t_l = ψ^* z_l - a_l` to the variable `t_l`,
`D` extends to a derivation `D̂` of `𝒪̂_{U,x̃}`, and `e ∘ D̂ = ∂/∂t_j ∘ e`. -/
@[mmp "lem_tzn1_or_formal_derivations_t"]
public theorem SharpChartOverBase.exists_derivation_adicCompletion_eq_pderiv {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : SharpChartOverBase sB DB f DW w)
    (a : Fin c.m → B.presheaf.stalk (f.base w)) (j : Fin c.m) :
    let 𝒪 := B.presheaf.stalk (f.base w)
    let I : Ideal (AddMonoidAlgebra 𝒪 c.Q) := Ideal.span (Set.range fun i : Fin c.r ↦
      AddMonoidAlgebra.of' 𝒪 c.Q (c.θ (Finsupp.single ⟨i⟩ 1)) -
        algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q)
          (B.presheaf.germ c.V (f.base w) c.isBaseChart.mem (c.u i)))
    let 𝔫 : Ideal (AddMonoidAlgebra 𝒪 c.Q ⧸ I) := Ideal.map (algebraMap 𝒪 _) (maximalIdeal 𝒪) ⊔
      Ideal.span ((fun q ↦ Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q)) '' {q | q ≠ 0})
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    let z : Fin c.m → Γ(c.U, ⊤) := fun l ↦ c.ψ.appTop (AffineSpace.coord _ ⟨l⟩)
    ∀ (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c),
      (∀ l, D.d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) →
      (∀ q, D.d (X := op ⊤) (χ q) = 0) →
    ∀ (e : AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x) ≃+*
        MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I))),
      (∀ x : 𝒪, e (algebraMap _ _ (((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom x)) =
        MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
          (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) x))) →
      (∀ q : c.Q, e (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial (χ q))) =
        MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
          (Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q)))) →
      (∀ l, e (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial (z l) -
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom (a l))) = MvPowerSeries.X l) →
      ∃ Dc : Derivation ℤ
          (AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x))
          (AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x)),
        (∀ (U' : c.U.Opens) (hx : c.x ∈ U') (s : Γ(c.U, U')),
          Dc (algebraMap _ _ (c.U.presheaf.germ U' c.x hx s)) =
            algebraMap _ _ (c.U.presheaf.germ U' c.x hx (D.d (X := op U') s))) ∧
        ∀ g, e (Dc g) = MvPowerSeries.pderiv j (e g) := by
  intro 𝒪 I 𝔫 χ z D hDz hDχ e h1 h2 h3
  let ε : c.U.presheaf.stalk c.x →+*
      MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) :=
    (e : _ ≃+* _).toRingHom.comp (algebraMap (c.U.presheaf.stalk c.x)
      (AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x)))
  let pd : MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) →+
      MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) :=
    (MvPowerSeries.pderiv j).toLinearMap.toAddMonoidHom
  have hpd : ∀ y, pd y = MvPowerSeries.pderiv j y := fun y => rfl
  have hpdm : ∀ a b, pd (a * b) = a * pd b + b * pd a := fun a b => by
    simpa [hpd, smul_eq_mul] using (MvPowerSeries.pderiv j).leibniz a b
  have hbw : (c.φ ≫ f).base c.x = f.base w := by simp [c.φ_x]
  have main := FormalDerivAux.chart_kill c.toToroidalChartOverBase c.x ε pd hpdm D ?_ ?_ ?_
  rotate_left
  · intro Z r₀ hZ
    have hb : f.base w ∈ Z := hbw ▸ hZ
    have key : ((B.presheaf.stalkCongr (Inseparable.of_eq hbw)).inv ≫
        (c.φ ≫ f).stalkMap c.x).hom (B.presheaf.germ Z (f.base w) hb r₀) =
        c.U.presheaf.germ ((c.φ ≫ f) ⁻¹ᵁ Z) c.x hZ ((c.φ ≫ f).app Z r₀) := by
      calc _ = ((B.presheaf.germ Z (f.base w) hb ≫ (B.presheaf.stalkCongr
            (Inseparable.of_eq hbw)).inv) ≫ (c.φ ≫ f).stalkMap c.x).hom r₀ := rfl
        _ = ((B.presheaf.germ Z ((c.φ ≫ f).base c.x) hZ) ≫ (c.φ ≫ f).stalkMap c.x).hom r₀ := by
          rw [FormalDerivAux.germ_stalkCongr_inv (X := B) (Inseparable.of_eq hbw) hZ hb]
        _ = _ := by rw [Scheme.Hom.germ_stalkMap (c.φ ≫ f) Z c.x hZ]; rfl
    show pd (e (algebraMap _ _ _)) = 0
    rw [← key, h1 (B.presheaf.germ Z (f.base w) hb r₀), hpd]
    exact MvPowerSeries.pderiv_C
  · intro l
    have hb := h1 (a l)
    have hX := h3 l
    have hz1 : ε (c.U.presheaf.germ ⊤ c.x trivial
        (FormalDerivAux.zF c.toToroidalChartOverBase l)) =
        MvPowerSeries.X l + MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
          (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) (a l))) := by
      have h := congrArg₂ (· + ·) hX hb
      beta_reduce at h
      rwa [← map_add e, ← map_add (algebraMap _ _), sub_add_cancel] at h
    rw [hz1, map_add, hpd, hpd, MvPowerSeries.pderiv_C, add_zero, MvPowerSeries.pderiv_X,
      Pi.single_apply]
    have hD : (D.d (X := op ⊤) (FormalDerivAux.zF c.toToroidalChartOverBase l) : Γ(c.U, ⊤)) =
        (if j = l then (1 : Γ(c.U, ⊤)) else 0) := hDz l
    rw [hD]
    by_cases hjl : j = l
    · simp [hjl]
    · simp [hjl, Ne.symm hjl]
  · intro q
    have hD : (D.d (X := op ⊤) (FormalDerivAux.chiF c.toToroidalChartOverBase q) :
        Γ(c.U, ⊤)) = (0 : Γ(c.U, ⊤)) := hDχ q
    have h2' : pd (ε (c.U.presheaf.germ ⊤ c.x trivial
        (FormalDerivAux.chiF c.toToroidalChartOverBase q))) = 0 := by
      have := h2 q
      show pd (e (algebraMap _ _ _)) = 0
      rw [show e (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial
        (FormalDerivAux.chiF c.toToroidalChartOverBase q))) = _ from this, hpd]
      exact MvPowerSeries.pderiv_C
    rw [hD, map_zero, map_zero]
    exact h2'.symm
  obtain ⟨Dc, hDc⟩ := FormalDerivAux.exists_derivation_of_ringEquiv e pd hpdm
  exact ⟨Dc, fun U' hx s => e.injective ((hDc _).trans (main U' hx s).symm),
    fun g => (hDc g).trans (hpd _)⟩

end MMP
