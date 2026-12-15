module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.IdealSheafFlatSurjective
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Stability of ideals of sections descends along translation charts

Let a smooth monoid scheme `T` (for instance a split torus) act on a scheme `X`, and let `T` act on
`T × S₁` by translation on the first factor. Let `r : T × S₁ → X` be a `T`-equivariant smooth (e.g.
étale) surjective morphism, `K ⊆ 𝒪_X` and `K₁ ⊆ 𝒪_{S₁}` ideal sheaves and `d ≥ 1`, such that the
ideals of sections `J_e(r* K · 𝒪, d)` and `J_e(pr* K₁ · 𝒪, d)` (`weightedSectionIdeal`) on `T × S₁`
agree for a weight `e`. Then `J_e(K, d)` is `T`-stable: `act* J_e(K, d) · 𝒪 = pr* J_e(K, d) · 𝒪` on
`T × X`. In particular, if the two families agree in every weight, every `J_e(K, d)` is `T`-stable.

The proof pulls `J_e(K, d)` back along `r` and `J_e(K₁, d)` along `pr`, both by the smooth
pullback of ideals of sections, compares the two pullbacks along `id_T × r : T × T × S₁ → T × X`,
and concludes because pulling back ideals along the faithfully flat `id_T × r` is injective.

## Main results

* `comap_smul_weightedSectionIdeal_eq_comap_snd_of_chart`: `J_e(K, d)` is `T`-stable.

## Implementation notes

* As in `IsLogAction` and `SliceChart`, the acting object is a monoid object `G` of a category of
  schemes `Over Y` (in [ATW20] `Y = Spec k` and `G` a split torus); `T × S₁` is `G ⊗ S₁`, the
  translation action on it is `(α_ G G S₁).inv ≫ μ ▷ S₁`, `T`-equivariance of `r` is the equation
  `(α_ G G S₁).inv ≫ μ ▷ S₁ ≫ r = G ◁ r ≫ act`, and the pullback `φ* L · 𝒪` of an ideal sheaf is
  `L.comap φ`. Only smoothness of `G` over `Y` is used of the torus.
* [ATW20] asks `X`, `S₁` to be log smooth `B`-schemes and `r` to be étale; neither the
  log structures nor the base `B` enter the argument, and `r` smooth suffices.
* [ATW20] assumes `J_e(r* K · 𝒪, d) = J_e(pr* K₁ · 𝒪, d)` for every `e` and concludes for
  every `e`; the argument is weight by weight, so the result is stated for one weight `e`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659, §7.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

private theorem isPullback_whiskerLeft_left {Y : Scheme.{u}} (V W W' : Over Y) (f : W ⟶ W') :
    IsPullback (snd V W).left (V ◁ f).left f.left (snd V W').left := by
  have h1 : IsPullback (Limits.pullback.fst V.hom W.hom) (Limits.pullback.snd V.hom W.hom)
      V.hom W.hom := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (Limits.pullback.fst V.hom W'.hom)
      (Limits.pullback.snd V.hom W'.hom) V.hom W'.hom := IsPullback.of_hasPullback _ _
  have e1 : (V ◁ f).left ≫ Limits.pullback.fst V.hom W'.hom = Limits.pullback.fst V.hom W.hom := by
    have := congrArg (·.left) (whiskerLeft_fst V f)
    simpa using this
  have e2 : (V ◁ f).left ≫ Limits.pullback.snd V.hom W'.hom =
      Limits.pullback.snd V.hom W.hom ≫ f.left := by
    have := congrArg (·.left) (whiskerLeft_snd V f)
    simpa using this
  have h3 : IsPullback ((V ◁ f).left ≫ Limits.pullback.fst V.hom W'.hom)
      (Limits.pullback.snd V.hom W.hom) V.hom (f.left ≫ W'.hom) := by
    rw [e1, Over.w f]; exact h1
  exact (IsPullback.of_right h3 e2 h2).flip

private theorem smooth_snd_left {Y : Scheme.{u}} (V W : Over Y) [Smooth V.hom] :
    Smooth (snd V W).left := by
  change Smooth (Limits.pullback.snd V.hom W.hom)
  infer_instance

private theorem whiskerLeft_comp_smul_left {Y : Scheme.{u}} (G : Over Y)
    [MonObj G] {X S₁ : Over Y} [ModObj G X] (r : G ⊗ S₁ ⟶ X)
    (hrG : (α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁) ≫ r = (G ◁ r) ≫ ModObj.smul (M := G) (X := X)) :
    (G ◁ r).left ≫ (ModObj.smul (M := G) (X := X)).left =
      ((α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁)).left ≫ r.left := by
  rw [← Over.comp_left, ← Over.comp_left, ← hrG, Category.assoc]

private theorem whiskerLeft_comp_snd_left {Y : Scheme.{u}} (G : Over Y)
    {X S₁ : Over Y} (r : G ⊗ S₁ ⟶ X) :
    (G ◁ r).left ≫ (snd G X).left = (snd G (G ⊗ S₁)).left ≫ r.left := by
  rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left]

private theorem translate_comp_snd_left {Y : Scheme.{u}} (G : Over Y)
    [MonObj G] {S₁ : Over Y} :
    ((α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁)).left ≫ (snd G S₁).left =
      (snd G (G ⊗ S₁)).left ≫ (snd G S₁).left := by
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  simp

/-- **Stability of the ideals of sections descends along a translation chart.** Let a smooth
monoid `Y`-scheme `G` act on `X`, and let `r : G × S₁ ⟶ X` be a smooth surjective morphism which
is `G`-equivariant for the translation action of `G` on the first factor of `G × S₁`. If `K` and
`K₁` are ideal sheaves on `X` and `S₁`, `d ≥ 1` and `e ∈ ℤ` with
`J_e(r* K · 𝒪, d) = J_e(pr* K₁ · 𝒪, d)`, then `J_e(K, d)` is `G`-stable:
`act* J_e(K, d) · 𝒪 = pr* J_e(K, d) · 𝒪`. -/
@[mmp "lem_tzn1_al_equivariant_concatenation_stable_step"]
public theorem comap_smul_weightedSectionIdeal_eq_comap_snd_of_chart {Y : Scheme.{u}} (G : Over Y)
    [MonObj G] [Smooth G.hom] {X S₁ : Over Y} [ModObj G X] (r : G ⊗ S₁ ⟶ X) [Smooth r.left]
    (hr : Function.Surjective r.left)
    (hrG : (α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁) ≫ r = (G ◁ r) ≫ ModObj.smul (M := G) (X := X))
    (K : X.left.IdealSheafData) (K₁ : S₁.left.IdealSheafData) {d : ℕ} (hd : 0 < d) {e : ℤ}
    (hK : weightedSectionIdeal (K.comap r.left) d e =
      weightedSectionIdeal (K₁.comap (snd G S₁).left) d e) :
    (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := X)).left =
      (weightedSectionIdeal K d e).comap (snd G X).left := by
  have hP := isPullback_whiskerLeft_left G (G ⊗ S₁) X r
  haveI : Smooth (G ◁ r).left :=
    MorphismProperty.of_isPullback (P := @Smooth) hP (show Smooth r.left from inferInstance)
  haveI hsr : Surjective r.left := ⟨hr⟩
  haveI : Surjective (G ◁ r).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hP hsr
  haveI : Smooth (snd G S₁).left := smooth_snd_left G S₁
  have hL : (weightedSectionIdeal K d e).comap r.left =
      (weightedSectionIdeal K₁ d e).comap (snd G S₁).left := by
    rw [← weightedSectionIdeal_comap_of_smooth r.left K hd e, hK,
      weightedSectionIdeal_comap_of_smooth (snd G S₁).left K₁ hd e]
  refine IdealSheafData.eq_of_comap_eq_of_flat_of_surjective (G ◁ r).left ?_
  have A := (Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K d e)
    (G ◁ r).left (ModObj.smul (M := G) (X := X)).left).symm
  have B := (Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K d e)
    (G ◁ r).left (snd G X).left).symm
  have C := Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K₁ d e)
    ((α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁)).left (snd G S₁).left
  have D := Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K₁ d e)
    (snd G (G ⊗ S₁)).left (snd G S₁).left
  have E := Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K d e)
    ((α_ G G S₁).inv ≫ (MonObj.mul ▷ S₁)).left r.left
  have F := Scheme.IdealSheafData.comap_comp (weightedSectionIdeal K d e)
    (snd G (G ⊗ S₁)).left r.left
  rw [whiskerLeft_comp_smul_left G r hrG] at A
  rw [whiskerLeft_comp_snd_left G r] at B
  rw [translate_comp_snd_left] at C
  rw [A, B, E, F, hL, ← C, ← D]

end MMP

end
