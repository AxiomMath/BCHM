module
public import Mathlib
public import MMP.Attr

/-!
# The self-overlap of a base change

Let `p : W̃ ⟶ W` be a morphism of schemes, `Y = W̃ ×_W W̃` with projections `q₁, q₂`, and let
`X̃ ≅ V ×_W W̃` via `(c, π̃)` for morphisms `c : X̃ ⟶ V`, `π̃ : X̃ ⟶ W̃`, `π_V : V ⟶ W` with
`π_V ∘ c = p ∘ π̃`. If `Z ≅ X̃ ×_{W̃} Y` via `(h, π_Z)` (fibre product over `π̃` and `q₂`) and
`u : Z ⟶ X̃` satisfies `π̃ ∘ u = q₁ ∘ π_Z` and `c ∘ u = c ∘ h`, then `(u, h) : Z ⟶ X̃ ×_V X̃` is an
isomorphism, and an ideal sheaf `L` on `X̃` whose pullbacks along `u` and `h` agree has equal
pullbacks along the projections `r₁, r₂ : X̃ ×_V X̃ ⟶ X̃`.

## Main results

* `isIso_pullback_lift_and_comap_fst_eq_comap_snd`: `(u, h)` is an isomorphism onto
  `X̃ ×_V X̃`, and `L` has equal pullbacks along `r₁` and `r₂`.

## Implementation notes

* The extension `g* L · 𝒪` of an ideal sheaf `L` along a morphism `g` is
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`, the ideal sheaf of the scheme-theoretic
  preimage.
* All fibre products are Mathlib's chosen `CategoryTheory.Limits.pullback`; the morphisms
  `(c, π̃)`, `(h, π_Z)` and `(u, h)` are `CategoryTheory.Limits.pullback.lift`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MMP

/-- If `X̃ ≅ V ×_W W̃` via `(c, π̃)`, `Z ≅ X̃ ×_{W̃} (W̃ ×_W W̃)` via `(h, π_Z)` (over `π̃` and the
second projection), and `u : Z ⟶ X̃` lies over the first projection with `c ∘ u = c ∘ h`, then
`(u, h) : Z ⟶ X̃ ×_V X̃` is an isomorphism; and any ideal sheaf on `X̃` with equal pullbacks along
`u` and `h` has equal pullbacks along the two projections of `X̃ ×_V X̃`. -/
@[mmp "lem_tzn1_al_descent_cech"]
public theorem isIso_pullback_lift_and_comap_fst_eq_comap_snd
    {W W' X V Z : Scheme.{u}} (p : W' ⟶ W) (c : X ⟶ V) (π : X ⟶ W') (πV : V ⟶ W)
    (hcπ : c ≫ πV = π ≫ p) [IsIso (pullback.lift c π hcπ : X ⟶ pullback πV p)]
    (h : Z ⟶ X) (πZ : Z ⟶ pullback p p) (hh : h ≫ π = πZ ≫ pullback.snd p p)
    [IsIso (pullback.lift h πZ hh : Z ⟶ pullback π (pullback.snd p p))]
    (u : Z ⟶ X) (hu₁ : u ≫ π = πZ ≫ pullback.fst p p) (hu₂ : u ≫ c = h ≫ c) :
    IsIso (pullback.lift u h hu₂ : Z ⟶ pullback c c) ∧
      ∀ L : X.IdealSheafData, L.comap u = L.comap h →
        L.comap (pullback.fst c c) = L.comap (pullback.snd c c) := by
  have ha : IsPullback c π πV p :=
    IsPullback.of_iso_pullback ⟨hcπ⟩ (asIso (pullback.lift c π hcπ)) (by simp) (by simp)
  have hb : IsPullback h πZ π (pullback.snd p p) :=
    IsPullback.of_iso_pullback ⟨hh⟩ (asIso (pullback.lift h πZ hh)) (by simp) (by simp)
  have hY : IsPullback (pullback.fst p p) (pullback.snd p p) p p :=
    IsPullback.of_hasPullback p p
  have h1 : IsPullback (πZ ≫ pullback.fst p p) h p (π ≫ p) :=
    IsPullback.paste_horiz hb.flip hY
  have h2 : IsPullback (u ≫ π) h p (c ≫ πV) := by
    rw [hu₁, hcπ]; exact h1
  have h3 : IsPullback u h c c :=
    IsPullback.of_right h2 hu₂ ha.flip
  have hiso : IsIso (pullback.lift u h hu₂ : Z ⟶ pullback c c) :=
    inferInstanceAs (IsIso h3.isoPullback.hom)
  refine ⟨hiso, fun L hL => ?_⟩
  generalize hΘ : (pullback.lift u h hu₂ : Z ⟶ pullback c c) = Θ at hiso
  have e1 : Θ ≫ pullback.fst c c = u := by simp [← hΘ]
  have e2 : Θ ≫ pullback.snd c c = h := by simp [← hΘ]
  have key2 : ∀ J : (pullback c c).IdealSheafData, (J.comap Θ).comap (inv Θ) = J := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [← e1, ← e2, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at hL
  rw [← key2 (L.comap (pullback.fst c c)), hL, key2]

end MMP
