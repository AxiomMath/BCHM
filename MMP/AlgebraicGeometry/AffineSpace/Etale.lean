module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic

/-!
# Étale morphisms to affine space

Étale morphisms `U ⟶ 𝔸^m_S` are the étale coordinates of a scheme over `S`. This file collects
three ways of producing them, or of recognising the source as a variety.

* If `σ : X ⟶ 𝔸^n_S` is any morphism, then `𝔸^d_X` is the fibre product of `σ` and of the
  projection `𝔸^{n+d}_S ⟶ 𝔸^n_S` onto the first `n` coordinates; the map `𝔸^d_X ⟶ 𝔸^{n+d}_S`
  has as coordinates the pull-backs of those of `σ` followed by the fibre coordinates.
  Consequently, étale coordinates `σ` on `X` over `S` and étale fibre coordinates
  `g : U ⟶ 𝔸^d_X` combine into étale coordinates `U ⟶ 𝔸^{n+d}_S` extending those of `σ`.
* For a `k`-algebra `A` and `g : Fin n → A`, the morphism `Spec A ⟶ 𝔸^n_k` with coordinates
  the `g l` is `Spec` of `k[x_1, …, x_n] → A`, `x_l ↦ g l`, so it is étale when this ring map is.
* An integral affine scheme locally of finite type over a field is a variety.

## Main results

* `AlgebraicGeometry.AffineSpace.isPullback_homOfVector_castAdd`: `𝔸^d_X = X ×_{𝔸^n_S} 𝔸^{n+d}_S`.
* `AlgebraicGeometry.AffineSpace.exists_etale_appTop_coord_castAdd`: étale coordinates on `X` and
  étale fibre coordinates on `U` over `𝔸^d_X` give étale coordinates on `U`.
* `AlgebraicGeometry.AffineSpace.etale_homOfVector_of_etale_aeval`: `Spec A ⟶ 𝔸^n_k` is étale
  when `k[x_1, …, x_n] → A` is.
* `AlgebraicGeometry.IsVariety.of_isAffine`: an integral affine scheme locally of finite type over
  a field is a variety.

## Implementation notes

Affine `n`-space is `𝔸(ULift (Fin n); S)`, so that it lives in the universe of `S`; its
coordinates are indexed by `⟨l⟩ : ULift (Fin n)`, and the first `n` coordinates of `𝔸^{n+d}` are
those indexed by `Fin.castAdd d`, the last `d` those indexed by `Fin.natAdd n`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

namespace AffineSpace

/-- For any morphism `σ : X ⟶ 𝔸^n_S`, the square
```
𝔸^d_X ----ψ----> 𝔸^{n+d}_S
  |                 |
  v                 v
  X  -----σ----->  𝔸^n_S
```
is a pullback, where the right map forgets the last `d` coordinates and `ψ` has as coordinates
the pull-backs of the coordinates of `σ`, followed by the `d` coordinates of `𝔸^d_X`. -/
theorem isPullback_homOfVector_castAdd {S X : Scheme.{u}} {n : ℕ} (d : ℕ)
    (σ : X ⟶ 𝔸(ULift.{u} (Fin n); S)) :
    IsPullback (𝔸(ULift.{u} (Fin d); X) ↘ X)
      (homOfVector (𝔸(ULift.{u} (Fin d); X) ↘ X ≫ σ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S)
        fun j => Fin.addCases (motive := fun _ => Γ(𝔸(ULift.{u} (Fin d); X), ⊤))
          (fun l => (𝔸(ULift.{u} (Fin d); X) ↘ X).appTop (σ.appTop (coord S ⟨l⟩)))
          (fun j => coord X ⟨j⟩) j.down)
      σ
      (homOfVector (𝔸(ULift.{u} (Fin (n + d)); S) ↘ S)
        fun l => coord S ⟨Fin.castAdd d l.down⟩) := by
  set π : 𝔸(ULift.{u} (Fin d); X) ⟶ X := 𝔸(ULift.{u} (Fin d); X) ↘ X
  set ψ : 𝔸(ULift.{u} (Fin d); X) ⟶ 𝔸(ULift.{u} (Fin (n + d)); S) :=
    homOfVector (π ≫ σ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S)
      fun j => Fin.addCases (motive := fun _ => Γ(𝔸(ULift.{u} (Fin d); X), ⊤))
        (fun l => π.appTop (σ.appTop (coord S ⟨l⟩))) (fun j => coord X ⟨j⟩) j.down
  set ρ : 𝔸(ULift.{u} (Fin (n + d)); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
    homOfVector (𝔸(ULift.{u} (Fin (n + d)); S) ↘ S) fun l => coord S ⟨Fin.castAdd d l.down⟩
  have hψS : ψ ≫ 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S = π ≫ σ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S :=
    homOfVector_over _ _
  have hρS : ρ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S :=
    homOfVector_over _ _
  have hψl (l : Fin n) : ψ.appTop (coord S ⟨Fin.castAdd d l⟩) = π.appTop (σ.appTop (coord S ⟨l⟩))
    := by simp only [ψ, homOfVector_appTop_coord, Fin.addCases_left]
  have hψr (j : Fin d) : ψ.appTop (coord S ⟨Fin.natAdd n j⟩) = coord X ⟨j⟩ := by
    simp only [ψ, homOfVector_appTop_coord, Fin.addCases_right]
  have hρl (l : Fin n) : ρ.appTop (coord S ⟨l⟩) = coord S ⟨Fin.castAdd d l⟩ :=
    homOfVector_appTop_coord _ _ _
  have hw : π ≫ σ = ψ ≫ ρ := by
    refine hom_ext ?_ fun ⟨l⟩ => ?_
    · rw [Category.assoc, Category.assoc, hρS, hψS]
    · simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hρl, hψl]
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => homOfVector s.fst fun j => s.snd.appTop (coord S ⟨Fin.natAdd n j.down⟩))
    (fun s => homOfVector_over _ _) (fun s => ?_) fun s m h1 h2 => ?_)
  · have hl : homOfVector s.fst (fun j : ULift.{u} (Fin d) =>
        s.snd.appTop (coord S ⟨Fin.natAdd n j.down⟩)) ≫ π = s.fst := homOfVector_over _ _
    refine hom_ext ?_ fun ⟨i⟩ => ?_
    · rw [Category.assoc, hψS, ← Category.assoc, hl, ← Category.assoc, s.condition,
        Category.assoc, hρS]
    · induction i using Fin.addCases with
      | left l =>
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψl l, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, hl, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          s.condition, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hρl]
      | right j =>
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψr j, homOfVector_appTop_coord]
  · refine hom_ext ?_ fun ⟨j⟩ => ?_
    · rw [homOfVector_over, h1]
    · rw [homOfVector_appTop_coord, ← h2, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψr j]

/-- Over `S`, let `σ : X ⟶ 𝔸^n_S` be étale and `g : U ⟶ 𝔸^d_X` étale. Then there is an étale
morphism `e : U ⟶ 𝔸^{n+d}_S` over `S` whose first `n` coordinates are the pull-backs of the
coordinates of `σ`: it is `g` followed by the base change `𝔸^d_X ⟶ 𝔸^{n+d}_S` of `σ`
(`AffineSpace.isPullback_homOfVector_castAdd`). -/
theorem exists_etale_appTop_coord_castAdd {S X U : Scheme.{u}} (n d : ℕ) (f : X ⟶ S)
    (σ : X ⟶ 𝔸(ULift.{u} (Fin n); S)) [Etale σ] (hσ : σ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = f)
    (g : U ⟶ 𝔸(ULift.{u} (Fin d); X)) [Etale g] :
    ∃ e : U ⟶ 𝔸(ULift.{u} (Fin (n + d)); S), Etale e ∧
      e ≫ 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S = g ≫ 𝔸(ULift.{u} (Fin d); X) ↘ X ≫ f ∧
      ∀ l : Fin n, e.appTop (coord S ⟨Fin.castAdd d l⟩) =
        g.appTop ((𝔸(ULift.{u} (Fin d); X) ↘ X).appTop (σ.appTop (coord S ⟨l⟩))) := by
  subst hσ
  have hψ := MorphismProperty.of_isPullback (P := @Etale) (isPullback_homOfVector_castAdd d σ) ‹_›
  refine ⟨g ≫ _, @Etale.etale_comp _ _ g _ _ _ hψ, ?_, fun l => ?_⟩
  · rw [Category.assoc, homOfVector_over]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord,
      Fin.addCases_left]

/-- Let `A` be a `k`-algebra and `g : Fin n → A` such that `k[x_1, …, x_n] → A`, `x_l ↦ g l`, is
étale. Then the morphism `Spec A ⟶ 𝔸^n_k` whose coordinates `s l` are the images of the `g l` in
`Γ(Spec A, ⊤)` is étale: it is `Spec` of that ring map. -/
theorem etale_homOfVector_of_etale_aeval {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} (g : Fin n → A) (hg : (MvPolynomial.aeval (R := k) g).toRingHom.Etale)
    (s : Fin n → Γ(Spec (.of A), ⊤)) (hs : ∀ l, s l = (Scheme.ΓSpecIso (.of A)).inv (g l)) :
    Etale (homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      fun l : ULift.{u} (Fin n) => s l.down) := by
  let φ : MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] A :=
    (MvPolynomial.aeval g).comp (MvPolynomial.rename ULift.down)
  have heq : homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (fun l : ULift.{u} (Fin n) => s l.down) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (SpecIso (ULift.{u} (Fin n)) (.of k)).inv := by
    refine hom_ext ?_ fun i => ?_
    · rw [homOfVector_over, Category.assoc, SpecIso_inv_over, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (φ.commutes x).symm))
    · have h := congrArg (fun F => F.hom (MvPolynomial.X i))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      rw [homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        SpecIso_inv_appTop_coord]
      erw [← h]
      simp [hs, φ]
  have : Etale (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.Etale.respectsIso.2 _ (MvPolynomial.renameEquiv k Equiv.ulift).toRingEquiv hg
  rw [heq]
  infer_instance

end AffineSpace

/-- An integral affine scheme locally of finite type over a field `k` is a variety over `k`. -/
theorem IsVariety.of_isAffine {k : Type u} [Field k] {W : Scheme.{u}} [IsAffine W] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] : IsVariety k p :=
  ⟨⟩

end AlgebraicGeometry
