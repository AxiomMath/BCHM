module
public import Mathlib.Algebra.Field.Defs
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartExt

/-!
# Logarithmic derivations vanishing at a point of a toroidal chart

Let `f : W ⟶ B` be a morphism of schemes over a field `k`, let `D_W` be a divisor on `W`, and let
`c` be a toroidal chart (`ToroidalChartOverBase`) of `(W, D_W, f)`: a base chart `(V, u)` of
`B`, a toric monoid `Q` with `θ : ℕ^r → Q`, an étale morphism `φ : U ⟶ W` and an étale morphism
`ψ` from `U` to `V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Write `z_j` and `χ^q` also for the pullbacks to `U`
along `ψ` of the coordinates of `𝔸^m` and of the monomials of `k[Q]`. Let `x ∈ U`, `ℓ : Q → k` an
additive map and `D` a derivation of `𝒪_U` relative to `B` (that is, killing `(f ∘ φ)⁻¹ 𝒪_B`) with
`D(z_j) = 0` and `D(χ^q) = ℓ(q) χ^q`. If `ℓ(q) = 0` whenever `χ^q` does not vanish at `x`, then
`D(g)(x) = 0` for every local section `g` of `𝒪_U` defined at `x`.

## Main results

* `ToroidalChartOverBase.evaluation_derivation_eq_zero`: the vanishing of `D(g)(x)`.

## Implementation notes

* Derivations of `𝒪_U` relative to `B` are
  `(PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c`, and the monomials
  `χ^q`, the coordinates `z_j` and the scalars `k → Γ(U, 𝒪_U)` are the global sections of `𝒪_U`
  obtained by pulling back along `c.ψ`.
* "`χ^q(ψ(x)) ≠ 0`" is stated as the non-vanishing at `x` of the pullback `ψ^* χ^q`
  (`AlgebraicGeometry.Scheme.evaluation`), which is equivalent since `κ(ψ(x)) → κ(x)` is
  injective.
* "`D(g)(x) = 0` for every local section `g` defined at `x`" is stated for every section `s` of
  `𝒪_U` over an open neighbourhood `U₁` of `x`.
* The base field is an arbitrary field `k`; Abramovich and Karu work over `k = ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AbramovichKaru2000]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

noncomputable section

namespace CentredVanishing

section EvD

variable {U' : Scheme.{u}} {S : Scheme.{u}} {t : U' ⟶ S}
  (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c) (x : U')

/-- The derivative of a section, viewed as a section of `𝒪_{U'}`. -/
private def dd (W : U'.Opens) (s : Γ(U', W)) : Γ(U', W) := D.d (X := op W) s

private theorem dd_add (W : U'.Opens) (a b : Γ(U', W)) : dd D W (a + b) = dd D W a + dd D W b :=
  (D.d (X := op W)).map_add a b

private theorem dd_zero (W : U'.Opens) : dd D W 0 = 0 := (D.d (X := op W)).map_zero

private theorem dd_neg (W : U'.Opens) (a : Γ(U', W)) : dd D W (-a) = - dd D W a :=
  (D.d (X := op W)).map_neg a

private theorem dd_one (W : U'.Opens) : dd D W 1 = 0 := der_one D (op W)

private theorem dd_mul (W : U'.Opens) (a b : Γ(U', W)) :
    dd D W (a * b) = a * dd D W b + b * dd D W a := D.d_mul (X := op W) a b

private theorem dd_res (W W' : U'.Opens) (h : W' ≤ W) (a : Γ(U', W)) :
    dd D W' (U'.presheaf.map (homOfLE h).op a) = U'.presheaf.map (homOfLE h).op (dd D W a) :=
  D.d_map (homOfLE h).op a

/-- The value at `x` of the derivative of a section defined at `x`. -/
private def evD (W : U'.Opens) (hx : x ∈ W) (s : Γ(U', W)) : U'.residueField x :=
  U'.evaluation W x hx (dd D W s)

private theorem evD_add (W : U'.Opens) (hx : x ∈ W) (a b : Γ(U', W)) :
    evD D x W hx (a + b) = evD D x W hx a + evD D x W hx b := by
  simp only [evD, dd_add, map_add]

private theorem evD_zero (W : U'.Opens) (hx : x ∈ W) : evD D x W hx 0 = 0 := by
  simp only [evD, dd_zero, map_zero]

private theorem evD_neg (W : U'.Opens) (hx : x ∈ W) (a : Γ(U', W)) :
    evD D x W hx (-a) = - evD D x W hx a := by
  simp only [evD, dd_neg, map_neg]

private theorem evD_one (W : U'.Opens) (hx : x ∈ W) : evD D x W hx 1 = 0 := by
  simp only [evD, dd_one, map_zero]

private theorem evD_mul (W : U'.Opens) (hx : x ∈ W) (a b : Γ(U', W)) :
    evD D x W hx (a * b) =
      U'.evaluation W x hx a * evD D x W hx b + U'.evaluation W x hx b * evD D x W hx a := by
  simp only [evD, dd_mul, map_add, map_mul]

private theorem eval_res (W W' : U'.Opens) (h : W' ≤ W) (hx : x ∈ W') (a : Γ(U', W)) :
    U'.evaluation W' x hx (U'.presheaf.map (homOfLE h).op a) = U'.evaluation W x (h hx) a := by
  rw [← Scheme.germ_residue, ← Scheme.germ_residue]
  simp [TopCat.Presheaf.germ_res_apply]

private theorem evD_res (W W' : U'.Opens) (h : W' ≤ W) (hx : x ∈ W') (a : Γ(U', W)) :
    evD D x W' hx (U'.presheaf.map (homOfLE h).op a) = evD D x W (h hx) a := by
  simp only [evD, dd_res, eval_res]

end EvD

section Kill

variable {U' M S : Scheme.{u}} (φ' : U' ⟶ M) {t : U' ⟶ S}
  (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c) (x : U')

/-- The subring of sections of `𝒪_M` over `W` whose pullback has derivative vanishing at `x`. -/
private def killAt (W : M.Opens) (hx : x ∈ φ' ⁻¹ᵁ W) : Subring Γ(M, W) where
  carrier := {b | evD D x (φ' ⁻¹ᵁ W) hx (φ'.app W b) = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, evD_mul, ha, hb, mul_zero, mul_zero, add_zero]
  one_mem' := by
    simp only [Set.mem_setOf_eq, map_one]
    exact evD_one D x _ hx
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, evD_add, ha, hb, add_zero]
  zero_mem' := by simp [evD_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [map_neg, evD_neg, ha, neg_zero]

private theorem killAt_res {W W' : M.Opens} (h : W' ≤ W) (hx' : x ∈ φ' ⁻¹ᵁ W')
    (hx : x ∈ φ' ⁻¹ᵁ W) {b : Γ(M, W)} (hb : b ∈ killAt φ' D x W hx) :
    M.presheaf.map (homOfLE h).op b ∈ killAt φ' D x W' hx' := by
  show evD D x (φ' ⁻¹ᵁ W') hx' (φ'.app W' _) = 0
  have h1 : φ'.app W' (M.presheaf.map (homOfLE h).op b) =
      U'.presheaf.map (homOfLE (φ'.preimage_mono h)).op (φ'.app W b) :=
    ConcreteCategory.congr_hom (Scheme.Hom.naturality φ' (homOfLE h).op) b
  rw [h1, evD_res]
  exact hb

private theorem killAt_basicOpen {W : M.Opens} (hW : IsAffineOpen W) (hxW : x ∈ φ' ⁻¹ᵁ W)
    (hall : killAt φ' D x W hxW = ⊤) (s : Γ(M, W)) (hx' : x ∈ φ' ⁻¹ᵁ M.basicOpen s) :
    killAt φ' D x (M.basicOpen s) hx' = ⊤ := by
  rw [eq_top_iff]
  intro b' _
  haveI := hW.isLocalization_basicOpen s
  obtain ⟨⟨x₁, ⟨y, hy⟩⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers s) b'
  have hle : M.basicOpen s ≤ W := M.basicOpen_le s
  have hrx : algebraMap Γ(M, W) Γ(M, M.basicOpen s) x₁ ∈ killAt φ' D x (M.basicOpen s) hx' :=
    killAt_res φ' D x hle hx' hxW (hall ▸ Subring.mem_top x₁)
  have hry : algebraMap Γ(M, W) Γ(M, M.basicOpen s) y ∈ killAt φ' D x (M.basicOpen s) hx' :=
    killAt_res φ' D x hle hx' hxW (hall ▸ Subring.mem_top y)
  have hu : IsUnit (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(M, M.basicOpen s) ⟨y, hy⟩
  have hu' : IsUnit (U'.evaluation (φ' ⁻¹ᵁ M.basicOpen s) x hx'
      (φ'.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y))) :=
    hu.map (φ'.app (M.basicOpen s) ≫ U'.evaluation (φ' ⁻¹ᵁ M.basicOpen s) x hx').hom
  show evD D x (φ' ⁻¹ᵁ M.basicOpen s) hx' (φ'.app (M.basicOpen s) b') = 0
  have hmul := evD_mul D x (φ' ⁻¹ᵁ M.basicOpen s) hx' (φ'.app (M.basicOpen s) b')
    (φ'.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y))
  rw [← map_mul, hxy] at hmul
  have h1 : evD D x (φ' ⁻¹ᵁ M.basicOpen s) hx'
      (φ'.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) y)) = 0 := hry
  have h2 : evD D x (φ' ⁻¹ᵁ M.basicOpen s) hx'
      (φ'.app (M.basicOpen s) (algebraMap Γ(M, W) Γ(M, M.basicOpen s) x₁)) = 0 := hrx
  rw [h1, h2, mul_zero, zero_add] at hmul
  rcases mul_eq_zero.1 hmul.symm with h | h
  · exact absurd h hu'.ne_zero
  · exact h

private theorem killAt_all {A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u)
    (φ' : U' ⟶ 𝔸(n; pullback a (Spec.map β)))
    (hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)) (hx : x ∈ φ' ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y)),
      (prV β a n).app Y r ∈ killAt φ' D x (prV β a n ⁻¹ᵁ Y) hx)
    (hQ : ∀ (g : AQ) (hx : x ∈ φ' ⁻¹ᵁ ⊤),
      (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv g) ∈ killAt φ' D x ⊤ hx)
    (hz : ∀ (i : n) (hx : x ∈ φ' ⁻¹ᵁ ⊤), AffineSpace.coord _ i ∈ killAt φ' D x ⊤ hx)
    (W : (𝔸(n; pullback a (Spec.map β))).Opens) (hx : x ∈ φ' ⁻¹ᵁ W) :
    killAt φ' D x W hx = ⊤ := by
  haveI := isAffineHom_prV β a n
  rw [eq_top_iff]
  intro b _
  have hp : φ' x ∈ W := hx
  obtain ⟨Y, hY, hqY⟩ : ∃ Y : Vs.Opens, IsAffineOpen Y ∧ prV β a n (φ' x) ∈ Y :=
    ⟨(Vs.affineCover.f (Vs.affineCover.idx (prV β a n (φ' x)))).opensRange,
      isAffineOpen_opensRange _, Vs.affineCover.covers _⟩
  have hY' : IsAffineOpen (prV β a n ⁻¹ᵁ Y) := IsAffineHom.isAffine_preimage _ hY
  obtain ⟨s, hsW, hxs₀⟩ := hY'.exists_basicOpen_le (V := W) ⟨φ' x, hp⟩ hqY
  have hxs : x ∈ φ' ⁻¹ᵁ (𝔸(n; pullback a (Spec.map β))).basicOpen s := hxs₀
  have hxY : x ∈ φ' ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y) := hqY
  have hxT : x ∈ φ' ⁻¹ᵁ ⊤ := trivial
  have hall : killAt φ' D x (prV β a n ⁻¹ᵁ Y) hxY = ⊤ :=
    subring_eq_top β a n Y hY _ (hV Y · hxY)
      (fun g => killAt_res φ' D x le_top hxY hxT (hQ g hxT))
      (fun i => killAt_res φ' D x le_top hxY hxT (hz i hxT))
  have hbs := killAt_basicOpen φ' D x hY' hxY hall s hxs
  have h0 : (𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hsW).op b ∈
      killAt φ' D x ((𝔸(n; pullback a (Spec.map β))).basicOpen s) hxs := hbs ▸ Subring.mem_top _
  have h0' : evD D x (φ' ⁻¹ᵁ (𝔸(n; pullback a (Spec.map β))).basicOpen s) hxs
      (φ'.app _ ((𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hsW).op b)) = 0 := h0
  have h1 : φ'.app _ ((𝔸(n; pullback a (Spec.map β))).presheaf.map (homOfLE hsW).op b) =
      U'.presheaf.map (homOfLE (φ'.preimage_mono hsW)).op (φ'.app W b) :=
    ConcreteCategory.congr_hom (Scheme.Hom.naturality φ' (homOfLE hsW).op) b
  rw [h1, evD_res] at h0'
  exact h0'

private theorem derivation_eq_zero_of_formallyUnramified
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (D : Derivation A B N) : D = 0 := by
  ext b
  rw [← Derivation.liftKaehlerDifferential_comp_D D b]
  simp [Subsingleton.elim (KaehlerDifferential.D A B b) 0]

/-- If `φ'` is étale and `ev_x ∘ D ∘ φ'^*` vanishes on all sections of `𝒪_M`, then `ev_x ∘ D`
vanishes. -/
private theorem evD_eq_zero_of_etale (φ' : U' ⟶ M) [Etale φ']
    (hall : ∀ (W : M.Opens) (hx : x ∈ φ' ⁻¹ᵁ W) (b : Γ(M, W)),
      evD D x (φ' ⁻¹ᵁ W) hx (φ'.app W b) = 0)
    (U₁ : U'.Opens) (hx : x ∈ U₁) (s : Γ(U', U₁)) : evD D x U₁ hx s = 0 := by
  obtain ⟨M₀, hM₀, hxM₀, -⟩ := exists_isAffineOpen_mem_and_subset (x := φ' x) (U := ⊤) trivial
  have hxM : x ∈ φ' ⁻¹ᵁ M₀ := hxM₀
  obtain ⟨U₀, hU₀, hxU₀, hU₀le⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := U₁ ⊓ φ' ⁻¹ᵁ M₀) ⟨hx, hxM⟩
  have e : U₀ ≤ φ' ⁻¹ᵁ M₀ := fun y hy => (hU₀le hy).2
  have e1 : U₀ ≤ U₁ := fun y hy => (hU₀le hy).1
  have hr : RingHom.Etale (φ'.appLE M₀ U₀ e).hom :=
    HasRingHomProperty.appLE @Etale φ' inferInstance ⟨M₀, hM₀⟩ ⟨U₀, hU₀⟩ e
  letI : Algebra Γ(M, M₀) Γ(U', U₀) := (φ'.appLE M₀ U₀ e).hom.toAlgebra
  haveI : Algebra.FormallyUnramified Γ(M, M₀) Γ(U', U₀) := by
    have : Algebra.Etale Γ(M, M₀) Γ(U', U₀) := hr
    infer_instance
  letI : Algebra Γ(U', U₀) (U'.residueField x) := (U'.evaluation U₀ x hxU₀).hom.toAlgebra
  letI : Module Γ(M, M₀) (U'.residueField x) :=
    Module.compHom _ (algebraMap Γ(M, M₀) Γ(U', U₀))
  haveI : IsScalarTower Γ(M, M₀) Γ(U', U₀) (U'.residueField x) :=
    ⟨fun a b n => by
      show (algebraMap Γ(M, M₀) Γ(U', U₀) a * b) • n =
        (algebraMap Γ(M, M₀) Γ(U', U₀) a) • (b • n)
      rw [mul_smul]⟩
  have hzero : ∀ m : Γ(M, M₀),
      evD D x U₀ hxU₀ (algebraMap Γ(M, M₀) Γ(U', U₀) m) = 0 := by
    intro m
    have : algebraMap Γ(M, M₀) Γ(U', U₀) m =
        U'.presheaf.map (homOfLE e).op (φ'.app M₀ m) := rfl
    rw [this, evD_res]
    exact hall M₀ hxM m
  let D' : Derivation Γ(M, M₀) Γ(U', U₀) (U'.residueField x) :=
    { toFun := fun b => evD D x U₀ hxU₀ b
      map_add' := fun a b => evD_add D x U₀ hxU₀ a b
      map_smul' := fun m b => by
        show evD D x U₀ hxU₀ (algebraMap Γ(M, M₀) Γ(U', U₀) m * b) =
          (algebraMap Γ(U', U₀) (U'.residueField x) (algebraMap Γ(M, M₀) Γ(U', U₀) m)) *
            evD D x U₀ hxU₀ b
        rw [evD_mul, hzero, mul_zero, add_zero]
        rfl
      map_one_eq_zero' := evD_one D x U₀ hxU₀
      leibniz' := fun a b => by
        exact evD_mul D x U₀ hxU₀ a b }
  have h0 := derivation_eq_zero_of_formallyUnramified D'
  have h1 : evD D x U₀ hxU₀ (U'.presheaf.map (homOfLE e1).op s) = 0 := by
    have := congrArg (fun F => F (U'.presheaf.map (homOfLE e1).op s)) (congrArg DFunLike.coe h0)
    exact this
  rwa [evD_res] at h1

end Kill

/-- The abstract form of the vanishing: a derivation of `𝒪_{U'}` relative to `B`, with
`ev_x ∘ D` vanishing on the pullbacks of the coordinates of `M = 𝔸^n_{V ×_{𝔸^r} 𝔸_Q}` and of a
generating set `G` of `k[Q]` (together with the constants `κ K`), has `ev_x ∘ D = 0`. -/
private theorem evD_zero_aux {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs B : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K)
    (κ : K ⟶ AQ) (hk : prQ β a n ≫ Spec.map κ = prV β a n ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    {U' : Scheme.{u}} (φ' : U' ⟶ 𝔸(n; pullback a (Spec.map β))) [Etale φ'] (t : U' ⟶ B)
    (E : φ' ≫ prV β a n ≫ e = t)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c) (x : U')
    (hz : ∀ i : n, evD D x ⊤ trivial (φ'.appTop (AffineSpace.coord _ i)) = 0)
    (hQ : ∀ g ∈ G, evD D x ⊤ trivial
      (φ'.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv g))) = 0)
    (U₁ : U'.Opens) (hx : x ∈ U₁) (s : Γ(U', U₁)) : evD D x U₁ hx s = 0 := by
  subst E
  have hxT : x ∈ φ' ⁻¹ᵁ ⊤ := trivial
  have hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)) (hx : x ∈ φ' ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y)),
      (prV β a n).app Y r ∈ killAt φ' D x (prV β a n ⁻¹ᵁ Y) hx := by
    intro Y r hx
    have h : dd D (φ' ⁻¹ᵁ (prV β a n ⁻¹ᵁ Y)) (φ'.app (prV β a n ⁻¹ᵁ Y) ((prV β a n).app Y r)) =
        0 := kill_pullback φ' (prV β a n) e _ rfl D Y r
    show evD D x _ hx (φ'.app _ ((prV β a n).app Y r)) = 0
    simp only [evD, h, map_zero]
  have hQ' : ∀ (g : AQ) (hx : x ∈ φ' ⁻¹ᵁ ⊤),
      (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv g) ∈ killAt φ' D x ⊤ hx := by
    intro g hx
    let ρ : AQ →+* Γ(𝔸(n; pullback a (Spec.map β)), ⊤) :=
      ((Scheme.ΓSpecIso AQ).inv ≫ (prQ β a n).appTop).hom
    have hsub : Subring.closure (G ∪ Set.range κ) ≤ (killAt φ' D x ⊤ hx).comap ρ := by
      rw [Subring.closure_le]
      rintro g (hg | ⟨c, rfl⟩)
      · exact hQ g hg
      · have h1 : (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv (κ c)) =
            (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := by
          rw [← hk]
          exact congrArg (prQ β a n).appTop
            (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c)
        have h1' : ρ (κ c) = (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := h1
        have h2 : dd D (φ' ⁻¹ᵁ ⊤) (φ'.app ⊤ ((prV β a n ≫ e ≫ sB).appTop
            ((Scheme.ΓSpecIso K).inv c))) = 0 :=
          D.d_app (X := op ⊤) (sB.appTop ((Scheme.ΓSpecIso K).inv c))
        show evD D x _ hx (φ'.app ⊤ (ρ (κ c))) = 0
        rw [h1']
        simp only [evD, h2, map_zero]
    rw [hG] at hsub
    exact hsub (Subring.mem_top g)
  have hz' : ∀ (i : n) (hx : x ∈ φ' ⁻¹ᵁ ⊤), AffineSpace.coord _ i ∈ killAt φ' D x ⊤ hx :=
    fun i hx => hz i
  have hall : ∀ (W : (𝔸(n; pullback a (Spec.map β))).Opens) (hx : x ∈ φ' ⁻¹ᵁ W)
      (b : Γ(𝔸(n; pullback a (Spec.map β)), W)),
      evD D x (φ' ⁻¹ᵁ W) hx (φ'.app W b) = 0 := by
    intro W hx b
    have := killAt_all D x β a n φ' hV hQ' hz' W hx
    have hb : b ∈ killAt φ' D x W hx := this ▸ Subring.mem_top b
    exact hb
  exact evD_eq_zero_of_etale D x φ' hall U₁ hx s

end CentredVanishing

end

/-- **Logarithmic derivations vanishing at a point of a chart.** Let `c` be a toroidal chart,
`x` a point of its source, `ℓ : Q →+ k` and `D` a derivation of `𝒪_U` relative to `B` with
`D(z_j) = 0` and `D(χ^q) = ℓ(q) χ^q`. If `ℓ(q) = 0` for every `q` with `χ^q(x) ≠ 0`, then
`D(s)(x) = 0` for every section `s` of `𝒪_U` over an open neighbourhood of `x`. -/
@[mmp "lem_tzn1_centred_chart_vanishing"]
public theorem ToroidalChartOverBase.evaluation_derivation_eq_zero {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) :
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    let z : Fin c.m → Γ(c.U, ⊤) := fun j ↦ c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
    let const : k → Γ(c.U, ⊤) := fun a ↦ (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
    ∀ (ℓ : c.Q →+ k)
      (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c),
      (∀ j, D.d (X := op ⊤) (z j) = 0) →
      (∀ q, D.d (X := op ⊤) (χ q) = const (ℓ q) * χ q) →
      (∀ q, Scheme.evaluation _ ⊤ x trivial (χ q) ≠ 0 → ℓ q = 0) →
      ∀ (U₁ : c.U.Opens) (hx : x ∈ U₁) (s : Γ(c.U, U₁)),
        Scheme.evaluation _ U₁ x hx (D.d (X := op U₁) s) = 0 := by
  intro χ z const ℓ D hz hχ hℓ U₁ hx s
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
  have hκ : κ₀ ≫ β = κ := algebraMap_comp_mapDomain k _ _ c.θ
  have hφ : κ₀ ≫ φu = (Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact MvPolynomial.eval₂Hom_C _ _ x
  have hk := hk_aux β φu (ULift.{u} (Fin c.m)) κ₀ κ hκ (c.V.ι ≫ sB) hφ
  have hz' : ∀ i : ULift.{u} (Fin c.m),
      CentredVanishing.evD D x ⊤ trivial (c.ψ.appTop (AffineSpace.coord _ i)) = 0 := by
    intro i
    have h : CentredVanishing.dd D ⊤ (c.ψ.appTop (AffineSpace.coord _ i)) = 0 := hz i.down
    simp only [CentredVanishing.evD, h, map_zero]
  have hQ' : ∀ g ∈ Set.range (AddMonoidAlgebra.of' k c.Q),
      CentredVanishing.evD D x ⊤ trivial (c.ψ.appTop ((prQ β
        (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k c.Q))).inv g))) = 0 := by
    rintro _ ⟨q, rfl⟩
    have h1 : CentredVanishing.dd D ⊤ (χ q) = const (ℓ q) * χ q := hχ q
    show CentredVanishing.evD D x ⊤ trivial (χ q) = 0
    simp only [CentredVanishing.evD, h1, map_mul]
    by_cases h0 : Scheme.evaluation _ ⊤ x trivial (χ q) = 0
    · rw [h0, mul_zero]
    · have h2 := hℓ q h0
      have hc : const (ℓ q) = 0 := by simp [const, h2]
      rw [hc]
      simp
  exact CentredVanishing.evD_zero_aux β (c.V.toScheme.toSpecΓ ≫ Spec.map φu)
    (ULift.{u} (Fin c.m)) c.V.ι sB κ hk (Set.range (AddMonoidAlgebra.of' k c.Q))
    (closure_of'_union_range k c.Q) c.ψ (c.φ ≫ f) c.pr_comp_ψ D x hz' hQ' U₁ hx s

end MMP
