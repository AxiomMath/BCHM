module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DSaturated
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
import all MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension

/-!
# Étale base change preserves `𝒟`-saturation

Let `(B, D_B)` be an SNC base over a field `k` of characteristic zero, `(W, D_W, f)` a log smooth
`B`-scheme and `π : B₁ ⟶ B` an étale morphism with `B₁` affine, and let `(W₁, D_{W₁}, f₁)`, with
`g : W₁ ⟶ W`, be the étale base change of `(W, D_W, f)` along `π`. If an ideal sheaf
`𝒦 ⊆ 𝒪_W` is `𝒟`-saturated, i.e. stable under the logarithmic derivations of `W` relative to `B`,
then its extension `𝒦 𝒪_{W₁}` is `𝒟`-saturated on the log smooth `B₁`-scheme `W₁`, i.e. stable
under the logarithmic derivations of `W₁` relative to `B₁`.

## Main results

* `IsEtaleBaseChange.isLogDSaturated_comap`: the extension of a `𝒟`-saturated ideal sheaf
  along an étale base change is `𝒟`-saturated.

## Implementation notes

* The extension `𝒦 𝒪_{W₁}` of `𝒦` along `g` is the pullback ideal sheaf `𝒦.comap g`.
* `𝒟`-saturation only involves the morphism `f₁` and the boundary `D_{W₁}`; the log smooth
  structure of `W₁` over `(B₁, π⁻¹(D_B)_red)` is `IsEtaleBaseChange.isLogSmoothOver`.
* The proof compares the logarithmic derivations of `W₁` relative to `B₁` with those relative to
  `B`: since `π` is étale, a derivation of `𝒪_{W₁}` killing `𝒪_B` kills `𝒪_{B₁}` as well,
  because `Ω_{B₁/B} = 0`. Saturation of `𝒦 𝒪_{W₁}` then follows from the compatibility of
  derivative ideals with smooth pullback, applied to the étale (hence smooth) projection `g`.
* `B₁` is not assumed connected.
* The base field `k` is an arbitrary field of characteristic zero.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace EtaleBaseSatAux

private theorem d_c_eq_zero_affine {X B₁ B : Scheme.{u}} (a : X ⟶ B₁) (π : B₁ ⟶ B) [Etale π]
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation (a ≫ π).c)
    {U : B.Opens} {U₁ : B₁.Opens} (hU : IsAffineOpen U) (hU₁ : IsAffineOpen U₁)
    (h : U₁ ≤ π ⁻¹ᵁ U) (s : Γ(B₁, U₁)) :
    δ.d (X := op (a ⁻¹ᵁ U₁)) (a.app U₁ s) = 0 := by
  let D : Γ(X, a ⁻¹ᵁ U₁) →+ Γ(X, a ⁻¹ᵁ U₁) := δ.d
  have hD : ∀ x, D x = δ.d (X := op (a ⁻¹ᵁ U₁)) x := fun _ => rfl
  have := MMP.Etale.eq_of_etale (π.appLE U U₁ h).hom (a.app U₁).hom
    (MMP.Etale.etale_appLE π hU hU₁ h)
    (D.comp (a.app U₁).hom.toAddMonoidHom) 0 ?_ ?_ ?_
  · exact (hD _).symm.trans (DFunLike.congr_fun this s)
  · intro x y
    show D ((a.app U₁).hom (x * y)) = _
    rw [map_mul]
    exact δ.d_mul ((a.app U₁).hom x) ((a.app U₁).hom y)
  · intro x y
    show (0 : Γ(B₁, U₁) →+ Γ(X, a ⁻¹ᵁ U₁)) (x * y) = _
    simp only [AddMonoidHom.zero_apply, mul_zero, add_zero]
  · intro t
    have hle : a ⁻¹ᵁ U₁ ≤ (a ≫ π) ⁻¹ᵁ U := a.preimage_mono h
    have e1 : π.appLE U U₁ h ≫ a.app U₁ = (a ≫ π).appLE U (a ⁻¹ᵁ U₁) hle := by
      rw [Scheme.Hom.comp_appLE, Scheme.Hom.appLE, Category.assoc,
        Scheme.Hom.app_eq_appLE a, Scheme.Hom.map_appLE]
    have e2 : (a.app U₁).hom ((π.appLE U U₁ h).hom t) =
        (X.presheaf.map (homOfLE hle).op).hom ((a ≫ π).app U t) := by
      have := congrArg (fun φ => φ.hom t) e1
      exact this
    show D ((a.app U₁).hom ((π.appLE U U₁ h).hom t)) = (0 : Γ(B₁, U₁) →+ Γ(X, a ⁻¹ᵁ U₁)) _
    rw [e2, AddMonoidHom.zero_apply]
    have e3 := δ.d_map (homOfLE hle).op ((a ≫ π).app U t)
    have e4 : δ.d (X := op ((a ≫ π) ⁻¹ᵁ U)) ((a ≫ π).app U t) = 0 := δ.d_app (X := op U) t
    rw [e4, map_zero] at e3
    exact e3

/-- A derivation of `𝒪_X` relative to `a ≫ π`, with `π` étale, kills the sections pulled back
from `B₁` along `a`. -/
private theorem d_c_eq_zero {X B₁ B : Scheme.{u}} (a : X ⟶ B₁) (π : B₁ ⟶ B) [Etale π]
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation (a ≫ π).c)
    (U₁ : B₁.Opens) (s : Γ(B₁, U₁)) :
    δ.d (X := op (a ⁻¹ᵁ U₁)) (a.app U₁ s) = 0 := by
  apply MMP.Etale.ext_of_local
  intro x hx
  obtain ⟨V, W, hV, hW, hxW, hWO, -, hWV⟩ :=
    MMP.Etale.exists_affine_pair π (O := U₁) (P := ⊤) (x := a x) hx trivial
  refine ⟨a ⁻¹ᵁ W, a.preimage_mono hWO, hxW, ?_⟩
  have e1 := δ.d_map (homOfLE (a.preimage_mono hWO)).op (a.app U₁ s)
  have e2 : (X.presheaf.map (homOfLE (a.preimage_mono hWO)).op).hom (a.app U₁ s) =
      a.app W (MMP.Etale.resMap hWO s) := by
    have n : a.app U₁ ≫ X.presheaf.map (homOfLE (a.preimage_mono hWO)).op =
        B₁.presheaf.map (homOfLE hWO).op ≫ a.app W := by
      rw [Scheme.Hom.app_eq_appLE a, Scheme.Hom.app_eq_appLE a, Scheme.Hom.appLE_map,
        Scheme.Hom.map_appLE]
    exact congrArg (fun φ => φ.hom s) n
  have e3 := d_c_eq_zero_affine a π δ hV hW hWV (MMP.Etale.resMap hWO s)
  refine Eq.trans ?_ (map_zero (MMP.Etale.resMap (a.preimage_mono hWO))).symm
  refine Eq.trans e1.symm ?_
  rw [e2]
  exact e3

/-- A derivation of `𝒪_X` relative to `c = a ≫ π`, with `π` étale, is a derivation relative
to `a`. -/
private noncomputable def toBase {X B₁ B : Scheme.{u}} (a : X ⟶ B₁) (π : B₁ ⟶ B) [Etale π]
    {c : X ⟶ B} (hc : a ≫ π = c)
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation c.c) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation a.c where
  d := δ.d
  d_mul := δ.d_mul
  d_map := δ.d_map
  d_app := fun {Y} s => by
    subst hc
    exact d_c_eq_zero a π δ Y.unop s

/-- A derivation of `𝒪_X` relative to `a` is a derivation relative to `c = a ≫ π`. -/
private noncomputable def ofBase {X B₁ B : Scheme.{u}} (a : X ⟶ B₁) (π : B₁ ⟶ B)
    {c : X ⟶ B} (hc : a ≫ π = c)
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation a.c) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation c.c where
  d := δ.d
  d_mul := δ.d_mul
  d_map := δ.d_map
  d_app := fun {Y} s => by
    subst hc
    exact δ.d_app (X := op (π ⁻¹ᵁ Y.unop)) (π.app Y.unop s)

private theorem foldr_map_toBase {X B₁ B : Scheme.{u}} (a : X ⟶ B₁) (π : B₁ ⟶ B) [Etale π]
    {c : X ⟶ B} (hc : a ≫ π = c)
    (l : List ((PresheafOfModulesOfCommRing.unit X.presheaf).Derivation c.c))
    (V : X.Opens) (g : Γ(X, V)) :
    List.foldr (β := Γ(X, V)) (fun δ h ↦ δ.d (X := op V) h) g (l.map (toBase a π hc)) =
      List.foldr (β := Γ(X, V)) (fun δ h ↦ δ.d (X := op V) h) g l := by
  induction l with
  | nil => rfl
  | cons δ l ih => exact congrArg (fun x => δ.d (X := op V) x) ih

private theorem foldr_map_ofBase {X B₁ B : Scheme.{u}} (a : X ⟶ B₁) (π : B₁ ⟶ B)
    {c : X ⟶ B} (hc : a ≫ π = c)
    (l : List ((PresheafOfModulesOfCommRing.unit X.presheaf).Derivation a.c))
    (V : X.Opens) (g : Γ(X, V)) :
    List.foldr (β := Γ(X, V)) (fun δ h ↦ δ.d (X := op V) h) g (l.map (ofBase a π hc)) =
      List.foldr (β := Γ(X, V)) (fun δ h ↦ δ.d (X := op V) h) g l := by
  induction l with
  | nil => rfl
  | cons δ l ih => exact congrArg (fun x => δ.d (X := op V) x) ih

/-- For `π` étale, the derivative ideals relative to `f₁ ≫ π` and relative to `f₁` agree. -/
private theorem logDerivativeIdeal_comp_etale {W B₁ B : Scheme.{u}} (f₁ : W ⟶ B₁) (π : B₁ ⟶ B)
    [Etale π] (DW : W.IdealSheafData) (a : ℕ) (I : W.IdealSheafData) :
    logDerivativeIdeal (f₁ ≫ π) DW a I = logDerivativeIdeal f₁ DW a I := by
  unfold logDerivativeIdeal
  congr 1
  ext J
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hJ W₀ l hl hlog V g hg
    have := hJ W₀ (l.map (ofBase (W₀.ι ≫ f₁) π (Category.assoc _ _ _)))
      (by rw [List.length_map]; exact hl) (by
      intro δ hδ
      obtain ⟨δ', hδ', rfl⟩ := List.mem_map.1 hδ
      exact ⟨trivial, hlog δ' hδ' |>.2⟩) V g hg
    exact Eq.mp (congrArg (fun x => x ∈ (J.comap W₀.ι).ideal V)
      (foldr_map_ofBase (W₀.ι ≫ f₁) π (Category.assoc _ _ _) l V.1 g)) this
  · intro hJ W₀ l hl hlog V g hg
    have := hJ W₀ (l.map (toBase (W₀.ι ≫ f₁) π (Category.assoc _ _ _)))
      (by rw [List.length_map]; exact hl) (by
      intro δ hδ
      obtain ⟨δ', hδ', rfl⟩ := List.mem_map.1 hδ
      exact ⟨trivial, hlog δ' hδ' |>.2⟩) V g hg
    exact Eq.mp (congrArg (fun x => x ∈ (J.comap W₀.ι).ideal V)
      (foldr_map_toBase (W₀.ι ≫ f₁) π (Category.assoc _ _ _) l V.1 g)) this

end EtaleBaseSatAux

/-- **Étale base change preserves `𝒟`-saturation.** Let `(W₁, D_{W₁}, f₁)`, with
`g : W₁ ⟶ W`, be the étale base change of the log smooth `B`-scheme `(W, D_W, f)` along an étale
`π : B₁ ⟶ B` with `B₁` affine. If `𝒦 ⊆ 𝒪_W` is `𝒟`-saturated, then `𝒦 𝒪_{W₁}` is
`𝒟`-saturated on `W₁` relative to `B₁`. -/
@[mmp "lem_tzn1_or_etale_base_saturated"]
public theorem IsEtaleBaseChange.isLogDSaturated_comap {k : Type u} [Field k] [CharZero k]
    {B W B₁ W₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {π : B₁ ⟶ B} [Etale π] [IsAffine B₁]
    {g : W₁ ⟶ W} {f₁ : W₁ ⟶ B₁} {DW₁ : W₁.IdealSheafData}
    (h : IsEtaleBaseChange f DW π g f₁ DW₁) (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} (hK : IsLogDSaturated f DW K) :
    IsLogDSaturated f₁ DW₁ (K.comap g) := by
  have hg : Etale g := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Etale) h.isPullback.flip inferInstance
  have hcomm : f₁ ≫ π = g ≫ f := h.isPullback.w.symm
  unfold IsLogDSaturated at hK ⊢
  rw [h.boundary_eq, ← EtaleBaseSatAux.logDerivativeIdeal_comp_etale f₁ π, hcomm,
    IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth hW g K 1, hK]

end MMP
