module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback

/-!
# Toroidal centres under reassociation of a product

Let `k` be a field, `B` a scheme with a morphism `s_B : B → Spec k` and a divisor `D_B`, and
`(Y, D_Y, f_Y)` a scheme with boundary and a morphism `f_Y : Y → B`, viewed over `Spec k` through
`s_B ∘ f_Y`. Let `A`, `G` be `k`-schemes. Put `P = A × Y` with projection `pr : P → Y`, boundary
`D_P = pr⁻¹(D_Y)_red` and morphism `f_Y ∘ pr`, and `P' = (A × G) × Y` with projection
`pr' : P' → Y`, boundary `pr'⁻¹(D_Y)_red` and morphism `f_Y ∘ pr'`. Let `q : G × P → P` be the
projection, `G × P` carrying the boundary `q⁻¹(D_P)_red` and the morphism `f_Y ∘ pr ∘ q`, and
`α : P' → G × P` the isomorphism `((t, λ), y) ↦ (λ, (t, y))`. Then `pr ∘ q ∘ α = pr'`,
`α⁻¹(q⁻¹(D_P)_red) = pr'⁻¹(D_Y)_red`, and for every ideal sheaf `K ⊆ 𝒪_Y` and every `d`,
`(pr'^* K, d)` is a centre on `P'` relative to `(s_B, D_B)` (`IsToroidalCentre`) if and only if
`(q^* pr^* K, d)` is a centre on `G × P`.

## Main results

* `IsToroidalCentre.tensor_reassoc_iff`: `pr ∘ q ∘ α = pr'`, the boundaries correspond under `α`,
  and `(pr'^* K, d)` is a centre on `P'` if and only if `(q^* pr^* K, d)` is one on `G × P`.

## Implementation notes

* Products are tensor products in the cartesian monoidal category `Over (Spec k)`, i.e. fibre
  products over `Spec k`, and projections are `CategoryTheory.CartesianMonoidalCategory.snd`; the
  morphism `α` is `lift (fst ≫ snd) (lift (fst ≫ fst) snd)`. The schemes `A` and `G` are arbitrary;
  for `A = 𝔾ₘᵉ` and `G = 𝔾ₘ = Spec k[T, T⁻¹]` the space `P'` is `(𝔾ₘᵉ ⊗ 𝔾ₘ) ⊗ Y`.
* Pullbacks of ideal sheaves are scheme-theoretic preimages
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`, and the boundary of a product is the reduced
  preimage `(D.comap pr).radical`. No log smoothness of `Y` is assumed: the centre condition is
  transported along the isomorphism `α`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

open Scheme.IdealSheafData in
private theorem rad_comap_rad {X Z : Scheme.{u}} (I : Z.IdealSheafData) (g : X ⟶ Z) :
    (I.radical.comap g).radical = (I.comap g).radical := by
  rw [← vanishingIdeal_support, ← vanishingIdeal_support (I := I.comap g), support_comap,
    support_comap, support_radical]

open Scheme.IdealSheafData in
private theorem rad_rad {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.radical.radical = I.radical := by
  have := vanishingIdeal_support (I := I.radical)
  rw [support_radical, vanishingIdeal_support] at this
  exact this.symm

open Scheme.IdealSheafData in
private theorem comap_rad_of_isIso {X Z : Scheme.{u}} (I : Z.IdealSheafData) (a : X ⟶ Z)
    [IsIso a] : I.radical.comap a = (I.comap a).radical := by
  apply eq_of_forall_le_iff
  intro J'
  have h1 : J' ≤ I.radical.comap a ↔ J'.comap (inv a) ≤ I.radical := by
    constructor
    · intro h
      have := comap_mono (inv a) h
      simpa [← comap_comp] using this
    · intro h
      have := comap_mono a h
      simpa [← comap_comp] using this
  rw [h1, ← vanishingIdeal_support, ← vanishingIdeal_support (I := I.comap a),
    ← le_support_iff_le_vanishingIdeal, ← le_support_iff_le_vanishingIdeal, support_comap,
    support_comap]
  simp only [SetLike.le_def, TopologicalSpace.Closeds.coe_preimage]
  have e1 : ∀ x, (inv a).base (a.base x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply]; simp
  have e2 : ∀ x, a.base ((inv a).base x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply]; simp
  constructor
  · intro h x hx
    have := h (show a.base x ∈ I.support from hx)
    change (inv a).base (a.base x) ∈ J'.support at this
    rwa [e1] at this
  · intro h z hz
    show (inv a).base z ∈ J'.support
    apply h
    show a.base ((inv a).base z) ∈ I.support
    rwa [e2]

private theorem transport_centre {k : Type u} [Field k] {B X X' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f' : X' ⟶ B} {E' : X'.IdealSheafData}
    {K' : X'.IdealSheafData} {d : ℕ} (h : IsToroidalCentre sB DB f' E' K' d) (e : X ⟶ X')
    [IsIso e] {f : X ⟶ B} {E K : X.IdealSheafData} (hf : f = e ≫ f')
    (hE : E = (E'.comap e).radical) (hK : K = K'.comap e) : IsToroidalCentre sB DB f E K d := by
  subst hf hE hK
  exact h.comap_of_smooth e

private theorem core {k : Type u} [Field k] {B Y X0 X1 X2 : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
    (a : X0 ⟶ X1) [IsIso a] (q : X1 ⟶ X2) (pr : X2 ⟶ Y) (pr' : X0 ⟶ Y)
    (h : a ≫ q ≫ pr = pr') :
    ((DY.comap pr).radical.comap q).radical.comap a = (DY.comap pr').radical ∧
    ∀ (K : Y.IdealSheafData) (d : ℕ),
      IsToroidalCentre sB DB (pr' ≫ fY) (DY.comap pr').radical (K.comap pr') d ↔
        IsToroidalCentre sB DB (q ≫ pr ≫ fY) ((DY.comap pr).radical.comap q).radical
          ((K.comap pr).comap q) d := by
  subst h
  have hE : ((DY.comap pr).radical.comap q).radical = (DY.comap (q ≫ pr)).radical := by
    rw [rad_comap_rad, Scheme.IdealSheafData.comap_comp]
  have hE2 : (((DY.comap pr).radical.comap q).radical.comap a) = (DY.comap (a ≫ q ≫ pr)).radical
      := by
    rw [comap_rad_of_isIso, ← Scheme.IdealSheafData.comap_comp, rad_comap_rad,
      ← Scheme.IdealSheafData.comap_comp, Category.assoc]
  refine ⟨hE2, fun K d => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · refine transport_centre hc (inv a) (by simp) ?_ ?_
    · rw [hE, rad_comap_rad, ← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id_assoc]
    · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        IsIso.inv_hom_id_assoc]
  · refine transport_centre hc a (by simp) ?_ ?_
    · rw [hE2, rad_rad]
    · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Category.assoc]

/-- **One more torus factor along the associator.** Let `Y` be a `B`-scheme with boundary `D_Y`,
`A`, `G` schemes over `k`, `pr : A × Y → Y`, `pr' : (A × G) × Y → Y` and `q : G × (A × Y) → A × Y`
the projections, and `α : (A × G) × Y → G × (A × Y)`, `((t, λ), y) ↦ (λ, (t, y))`. Then
`pr ∘ q ∘ α = pr'`, `α⁻¹(q⁻¹(pr⁻¹(D_Y)_red)_red) = pr'⁻¹(D_Y)_red`, and for every ideal sheaf
`K ⊆ 𝒪_Y` and every `d`, `(pr'^* K, d)` is a centre on `(A × G) × Y` if and only if
`(q^* pr^* K, d)` is a centre on `G × (A × Y)`, each product carrying the reduced preimage of the
boundary and the composite structure morphism. -/
@[mmp "lem_tzn1_al_centre_descends_torus_reduction"]
public theorem IsToroidalCentre.tensor_reassoc_iff {k : Type u} [Field k]
    {B Y : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (fY : Y ⟶ B)
    (DY : Y.IdealSheafData) (A G : Over (Spec (.of k))) :
    (lift (fst _ _ ≫ snd A G) (lift (fst _ _ ≫ fst A G) (snd _ (Over.mk (fY ≫ sB))))).left ≫
        (snd G (A ⊗ Over.mk (fY ≫ sB))).left ≫ (snd A (Over.mk (fY ≫ sB))).left =
      (snd (A ⊗ G) (Over.mk (fY ≫ sB))).left ∧
    ((DY.comap (snd A (Over.mk (fY ≫ sB))).left).radical.comap
          (snd G (A ⊗ Over.mk (fY ≫ sB))).left).radical.comap
        (lift (fst _ _ ≫ snd A G) (lift (fst _ _ ≫ fst A G) (snd _ (Over.mk (fY ≫ sB))))).left =
      (DY.comap (snd (A ⊗ G) (Over.mk (fY ≫ sB))).left).radical ∧
    ∀ (K : Y.IdealSheafData) (d : ℕ),
      IsToroidalCentre sB DB ((snd (A ⊗ G) (Over.mk (fY ≫ sB))).left ≫ fY)
          (DY.comap (snd (A ⊗ G) (Over.mk (fY ≫ sB))).left).radical
          (K.comap (snd (A ⊗ G) (Over.mk (fY ≫ sB))).left) d ↔
        IsToroidalCentre sB DB
          ((snd G (A ⊗ Over.mk (fY ≫ sB))).left ≫ (snd A (Over.mk (fY ≫ sB))).left ≫ fY)
          ((DY.comap (snd A (Over.mk (fY ≫ sB))).left).radical.comap
            (snd G (A ⊗ Over.mk (fY ≫ sB))).left).radical
          ((K.comap (snd A (Over.mk (fY ≫ sB))).left).comap
            (snd G (A ⊗ Over.mk (fY ≫ sB))).left) d := by
  set Yo : Over (Spec (.of k)) := Over.mk (fY ≫ sB) with hYo
  let α : (A ⊗ G) ⊗ Yo ⟶ G ⊗ (A ⊗ Yo) :=
    lift (fst _ _ ≫ snd A G) (lift (fst _ _ ≫ fst A G) (snd _ Yo))
  let β : G ⊗ (A ⊗ Yo) ⟶ (A ⊗ G) ⊗ Yo :=
    lift (lift (snd _ _ ≫ fst A Yo) (fst G _)) (snd _ _ ≫ snd A Yo)
  have hαβ : α ≫ β = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [α, β]
    · simp [α, β]
  have hβα : β ≫ α = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [α, β]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [α, β]
      · simp [α, β]
  haveI : IsIso α := ⟨β, hαβ, hβα⟩
  haveI : IsIso α.left := inferInstance
  have h1 : α.left ≫ (snd G (A ⊗ Yo)).left ≫ (snd A Yo).left = (snd (A ⊗ G) Yo).left := by
    rw [← Over.comp_left, ← Over.comp_left]
    congr 1
    simp [α]
  obtain ⟨h2, h3⟩ := core sB DB fY DY α.left (snd G (A ⊗ Yo)).left (snd A Yo).left
    (snd (A ⊗ G) Yo).left h1
  exact ⟨h1, h2, h3⟩

end MMP
