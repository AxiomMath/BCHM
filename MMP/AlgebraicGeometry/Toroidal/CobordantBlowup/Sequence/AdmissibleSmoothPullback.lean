module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Admissible
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ControlledTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SmoothPullback

/-!
# Admissibility of cobordant sequences pulls back along smooth morphisms

Let `W_n → ⋯ → W_0 = W` be a cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)`
which is `a`-admissible for an ideal sheaf `ℐ ⊆ 𝒪_W`, with running ideals `ℐ_0 = ℐ`,
`ℐ_{i+1} = σ_{i+1}^c(ℐ_i, a)`. Let `g : W♮ ⟶ W` be smooth. The fibre products
`W_i♮ = W_i ×_W W♮` form a cobordant sequence on `(W♮, g⁻¹(D_W)_red, g ≫ f)`
(`CobordantSequence.exists_pullback_of_smooth`), and this sequence is `a`-admissible for
`ℐ 𝒪_{W♮}`, with running ideals `ℐ_i 𝒪_{W_i♮}`.

## Main results

* `CobordantSequence.IsAdmissible.exists_pullback_of_smooth`: the pullback of an `a`-admissible
  cobordant sequence along a smooth morphism `g` is `a`-admissible for the inverse image ideal
  `ℐ 𝒪_{W♮}`, and its last running ideal is the inverse image of the last running ideal of the
  original sequence.

## Implementation notes

* As in `CobordantSequence.exists_pullback_of_smooth`, the pulled-back sequence is described
  through its last stage: a fibre product `Y = W_n ×_W W♮` (a pullback square
  `CategoryTheory.IsPullback`), the action of `T_n` on the first factor, and a cobordant sequence
  on `W♮` ending at `Y` with boundary `g_n⁻¹(D_{W_n})_red`, structure morphism `g_n ≫ f_n` and
  exceptional coordinates `g_n^* s_i`, where `g_n : Y ⟶ W_n` is the projection.
* The conclusion also records the last running ideal `ℐ_n 𝒪_Y = ℐ_n.comap g_n`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

open Stacks.Divisors

/-- The fibre product of `G`-equivariant maps carries a `G`-action: if `Y'` is the pullback of
`a : X' ⟶ X` and `b : Y ⟶ X`, with `G` acting on `X'`, and `H` acting on `Y` and `X` through a
monoid morphism `ρ : G ⟶ H` for which `a` and `b` are equivariant, then `G` acts on `Y'`, with the
two projections equivariant. -/
private theorem exists_modObj_of_isPullback_equivariant {S : Scheme.{u}}
    {G H : Over S} [MonObj G] [MonObj H] (ρ : G ⟶ H) [IsMonHom ρ]
    {X' Y X Y' : Over S} [ModObj G X'] [ModObj H Y] [ModObj H X]
    (a : X' ⟶ X) (b : Y ⟶ X) (g' : Y' ⟶ X') (σ₁ : Y' ⟶ Y)
    (hpb : IsPullback g'.left σ₁.left a.left b.left)
    (ha : ModObj.smul (M := G) (X := X') ≫ a = (ρ ⊗ₘ a) ≫ ModObj.smul (M := H) (X := X))
    (hb : ModObj.smul (M := H) (X := Y) ≫ b = (H ◁ b) ≫ ModObj.smul (M := H) (X := X)) :
    ∃ _ : ModObj G Y',
      ModObj.smul (M := G) (X := Y') ≫ g' = (G ◁ g') ≫ ModObj.smul (M := G) (X := X') ∧
      ModObj.smul (M := G) (X := Y') ≫ σ₁ = (ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y) := by
  have hw' : g' ≫ a = σ₁ ≫ b := by
    ext
    exact hpb.w
  have e1 : ∀ {P Q : Over S} (u : P ⟶ Q) (c : Q ⟶ X),
      (G ◁ u) ≫ (ρ ⊗ₘ c) = (ρ ▷ P) ≫ (H ◁ (u ≫ c)) := by
    intro P Q u c
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, whisker_exchange, Category.assoc,
      ← whiskerLeft_comp]
  have e2 : ∀ {P Q : Over S} (u : P ⟶ Q) (c : Q ⟶ X),
      (ρ ⊗ₘ u) ≫ (H ◁ c) = (ρ ▷ P) ≫ (H ◁ (u ≫ c)) := by
    intro P Q u c
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← whiskerLeft_comp]
  have hw : ((G ◁ g') ≫ ModObj.smul (M := G) (X := X')).left ≫ a.left =
      ((ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y)).left ≫ b.left := by
    rw [← Over.comp_left, ← Over.comp_left, Category.assoc, Category.assoc, ha, hb,
      ← Category.assoc, ← Category.assoc, e1, e2, hw']
  let a' := hpb.lift ((G ◁ g') ≫ ModObj.smul (M := G) (X := X')).left
    ((ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y)).left hw
  have ha1 : a' ≫ g'.left = ((G ◁ g') ≫ ModObj.smul (M := G) (X := X')).left := hpb.lift_fst _ _ _
  have ha2 : a' ≫ σ₁.left = ((ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y)).left :=
    hpb.lift_snd _ _ _
  let sm : G ⊗ Y' ⟶ Y' := Over.homMk a' (by
    rw [← Over.w g', ← Category.assoc, ha1]
    exact Over.w ((G ◁ g') ≫ ModObj.smul (M := G) (X := X')))
  have e3 : sm ≫ g' = (G ◁ g') ≫ ModObj.smul (M := G) (X := X') := by
    ext
    simpa [sm] using ha1
  have e4 : sm ≫ σ₁ = (ρ ⊗ₘ σ₁) ≫ ModObj.smul (M := H) (X := Y) := by
    ext
    simpa [sm] using ha2
  have hext : ∀ {Z : Over S} (F F' : Z ⟶ Y'), F ≫ g' = F' ≫ g' → F ≫ σ₁ = F' ≫ σ₁ → F = F' := by
    intro Z F F' h1 h2
    ext
    apply hpb.hom_ext
    · simpa using congrArg Over.Hom.left h1
    · simpa using congrArg Over.Hom.left h2
  refine ⟨ModObj.mk sm ?_ ?_, e3, e4⟩
  · change (MonObj.one (X := G) ▷ Y') ≫ sm = (λ_ Y').hom
    apply hext
    · have h1 : (MonObj.one (X := G) ▷ X') ≫ ModObj.smul (M := G) (X := X') = (λ_ X').hom :=
        ModObj.one_smul X'
      rw [Category.assoc, e3, ← whisker_exchange_assoc, h1]
      exact leftUnitor_naturality g'
    · have h1 : (MonObj.one (X := H) ▷ Y) ≫ ModObj.smul (M := H) (X := Y) = (λ_ Y).hom :=
        ModObj.one_smul Y
      have h2 : (MonObj.one (X := G) ▷ Y') ≫ (ρ ▷ Y') = MonObj.one (X := H) ▷ Y' := by
        rw [← comp_whiskerRight, IsMonHom.one_hom]
      rw [Category.assoc, e4, MonoidalCategory.tensorHom_def]
      simp only [Category.assoc]
      rw [reassoc_of% h2, ← whisker_exchange_assoc, h1]
      exact leftUnitor_naturality σ₁
  · change (MonObj.mul (X := G) ▷ Y') ≫ sm = (α_ G G Y').hom ≫ (G ◁ sm) ≫ sm
    have h1 : (MonObj.mul (X := G) ▷ X') ≫ ModObj.smul (M := G) (X := X') =
        (α_ G G X').hom ≫ (G ◁ ModObj.smul (M := G) (X := X')) ≫ ModObj.smul (M := G) (X := X') :=
      ModObj.mul_smul X'
    have h1' : (MonObj.mul (X := H) ▷ Y) ≫ ModObj.smul (M := H) (X := Y) =
        (α_ H H Y).hom ≫ (H ◁ ModObj.smul (M := H) (X := Y)) ≫ ModObj.smul (M := H) (X := Y) :=
      ModObj.mul_smul Y
    apply hext
    · rw [Category.assoc, e3, ← whisker_exchange_assoc, h1]
      simp only [Category.assoc]
      rw [e3, ← Category.assoc (G ◁ sm), ← whiskerLeft_comp, e3, whiskerLeft_comp,
        associator_naturality_right_assoc]
      simp
    · rw [Category.assoc, e4, Category.assoc, Category.assoc, e4]
      have L : (MonObj.mul (X := G) ▷ Y') ≫ (ρ ⊗ₘ σ₁) =
          ((ρ ⊗ₘ ρ) ⊗ₘ σ₁) ≫ (MonObj.mul (X := H) ▷ Y) := by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
          MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          IsMonHom.mul_hom, Category.id_comp, Category.comp_id]
      have R : (G ◁ sm) ≫ (ρ ⊗ₘ σ₁) = (ρ ⊗ₘ (ρ ⊗ₘ σ₁)) ≫ (H ◁ ModObj.smul (M := H) (X := Y)) := by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          e4, Category.comp_id, Category.id_comp]
      rw [reassoc_of% L, reassoc_of% R, ← associator_naturality_assoc, h1']

/-- Pulling back an ideal sheaf along a morphism `gY` commutes with stability under an action:
if `a₁` and `p₁` are the action and the projection upstairs, lying over the action `a` and the
projection `p` downstairs through `u`, and `I` is stable, then so is `I.comap gY`. -/
private theorem comap_comap_eq_of_comm {X Y Z Z' : Scheme.{u}} (I : X.IdealSheafData)
    (gY : Y ⟶ X) (a₁ p₁ : Z' ⟶ Y) (a p : Z ⟶ X) (u : Z' ⟶ Z)
    (ha : a₁ ≫ gY = u ≫ a) (hp : p₁ ≫ gY = u ≫ p) (h : I.comap a = I.comap p) :
    (I.comap gY).comap a₁ = (I.comap gY).comap p₁ := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ha, hp,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h]

open CategoryTheory.Limits in
/-- If `D` is a reduced closed subscheme and `g` is smooth, then the scheme-theoretic preimage
`g⁻¹(D)` is already reduced, i.e. equal to its radical. -/
private theorem radical_comap_eq_comap_of_smooth' {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (g : X ⟶ Y) [Smooth g] [IsReduced I.subscheme] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- Global sections of equal composites. -/
private theorem appTop_comp_eq {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C)
    (g' : C ⟶ D) (h : f ≫ g = f' ≫ g') (x : Γ(D, ⊤)) :
    f.appTop (g.appTop x) = f'.appTop (g'.appTop x) := by
  have := congrArg (fun F => F.appTop x) h
  simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using this

private theorem lift_one_whisker_smul {S : Scheme.{u}} {Tn Gm Y Y'' : Over S} [MonObj Tn]
    [ModObj Tn Y] (σo : Y'' ⟶ Y) :
    ((lift (toUnit Gm ≫ MonObj.one (X := Tn)) (𝟙 Gm) ▷ Y'') ≫ (fst Tn Gm ⊗ₘ σo) ≫
      ModObj.smul (M := Tn) (X := Y)) = snd Gm Y'' ≫ σo := by
  have h1 : (MonObj.one (X := Tn) ▷ Y) ≫ ModObj.smul (M := Tn) (X := Y) = (λ_ Y).hom :=
    ModObj.one_smul Y
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, lift_fst, comp_whiskerRight_assoc, ← whisker_exchange_assoc, h1,
    leftUnitor_naturality, leftUnitor_hom, ← Category.assoc, whiskerRight_snd]

private theorem appTop_smul_pullback {S : Scheme.{u}} {G' Y'' X'' : Over S} [MonObj G']
    [ModObj G' Y''] [ModObj G' X''] (g'o : Y'' ⟶ X'')
    (e3 : ModObj.smul (M := G') (X := Y'') ≫ g'o = (G' ◁ g'o) ≫ ModObj.smul (M := G') (X := X''))
    (c : Γ(G'.left, ⊤)) (s' : Γ(X''.left, ⊤))
    (h : (ModObj.smul (M := G') (X := X'')).left.appTop s' =
      (fst G' X'').left.appTop c * (snd G' X'').left.appTop s') :
    (ModObj.smul (M := G') (X := Y'')).left.appTop (g'o.left.appTop s') =
      (fst G' Y'').left.appTop c * (snd G' Y'').left.appTop (g'o.left.appTop s') := by
  have hf := congrArg (fun F : G' ⊗ Y'' ⟶ G' => F.left.appTop c) (whiskerLeft_fst G' g'o)
  have hs := congrArg (fun F : G' ⊗ Y'' ⟶ X'' => F.left.appTop s') (whiskerLeft_snd G' g'o)
  have h3 := congrArg (fun F : G' ⊗ Y'' ⟶ X'' => F.left.appTop s') e3
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at hf hs h3
  rw [h3, h, map_mul, hf, hs]

private theorem smul_eq_restrict_aux {S : Scheme.{u}} {Tn Gm X'' Y Y'' : Over S} [MonObj Tn]
    [MonObj Gm] (iX : ModObj (Tn ⊗ Gm) X'') [iY : ModObj Tn Y] (iY'' : ModObj (Tn ⊗ Gm) Y'')
    (iGX : ModObj Gm X'') (iGY : ModObj Gm Y'') (g'o : Y'' ⟶ X'') (σo : Y'' ⟶ Y)
    (hext : ∀ {Z : Over S} (F F' : Z ⟶ Y''), F ≫ g'o = F' ≫ g'o → F ≫ σo = F' ≫ σo → F = F')
    (e3 : iY''.smul ≫ g'o = ((Tn ⊗ Gm) ◁ g'o) ≫ iX.smul)
    (e4 : iY''.smul ≫ σo = (fst Tn Gm ⊗ₘ σo) ≫ iY.smul)
    (hh : iGY.smul ≫ g'o = (Gm ◁ g'o) ≫ iGX.smul)
    (hG : iGX.smul = (lift (toUnit Gm ≫ MonObj.one (X := Tn)) (𝟙 Gm) ▷ X'') ≫ iX.smul)
    (hinv : iGY.smul ≫ σo = snd Gm Y'' ≫ σo) :
    iGY.smul = (lift (toUnit Gm ≫ MonObj.one (X := Tn)) (𝟙 Gm) ▷ Y'') ≫ iY''.smul := by
  apply hext
  · rw [hh, hG, Category.assoc, e3, whisker_exchange_assoc]
  · rw [hinv, Category.assoc, e4]
    exact (lift_one_whisker_smul σo).symm

/-- The torus `T_n = 𝔾ₘⁿ` of the `n`-th stage of a cobordant sequence. -/
private noncomputable abbrev Tor (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The composite `σ_1 ∘ ⋯ ∘ σ_n : W_n ⟶ W` of the blow-ups of a cobordant sequence. -/
private noncomputable def seqHom {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

private lemma mem_nonZeroDivisors_of_flat {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (hψ : ψ.Flat) {x : A} (hx : x ∈ nonZeroDivisors A) : ψ x ∈ nonZeroDivisors B := by
  letI := ψ.toAlgebra
  haveI : Module.Flat A B := hψ
  have hreg : IsSMulRegular B x := Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  rw [mem_nonZeroDivisors_iff_right]
  intro b hb
  apply hreg
  show x • b = x • (0 : B)
  rw [Algebra.smul_def, smul_zero]
  rw [mul_comm]
  exact hb

private lemma mem_nonZeroDivisors_of_bijective {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (he : Function.Bijective e) {r : R} (hr : r ∈ nonZeroDivisors R) :
    e r ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  obtain ⟨z, rfl⟩ := he.2 y
  have h1 : z * r = 0 := he.1 (by rw [map_mul, map_zero]; exact hy)
  have h2 := (mem_nonZeroDivisors_iff_right.1 hr) z h1
  rw [h2, map_zero]

private lemma flat_appTop_comp_ΓSpecIso {A : CommRingCat.{u}} (V : Scheme.{u}) [IsAffine V]
    (j : V ⟶ Spec A) [IsOpenImmersion j] :
    RingHom.Flat ((Scheme.ΓSpecIso A).inv ≫ j.appTop).hom := by
  have : Flat j := inferInstance
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv))
    (HasRingHomProperty.appTop @Flat j this)

private lemma T_one_mem_nonZeroDivisors {R : Type*} [CommRing R]
    (A : Subalgebra R R[T;T⁻¹]) (x : A) (hx : (x : R[T;T⁻¹]) = T 1) : x ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  have h1 : (y : R[T;T⁻¹]) * T 1 = 0 := by
    have := congrArg (fun z : A => (z : R[T;T⁻¹])) hy
    simpa [hx] using this
  have h2 : (y : R[T;T⁻¹]) = 0 := by
    have hu : IsUnit (T 1 : R[T;T⁻¹]) := isUnit_T 1
    exact hu.mul_left_eq_zero.1 h1
  exact Subtype.ext h2

private lemma restrict_comp_apply' {X : Scheme.{u}} {A B C : X.Opens} (f : A ⟶ B) (g : B ⟶ C)
    (x : Γ(X, C)) :
    X.presheaf.map f.op (X.presheaf.map g.op x) = X.presheaf.map (f ≫ g).op x := by
  rw [op_comp, Functor.map_comp]; rfl

private lemma topIso_hom_ι_appTop' {W' : Scheme.{u}} (V : W'.Opens) (s : Γ(W', ⊤)) :
    V.topIso.hom (V.ι.appTop s) = W'.presheaf.map (homOfLE le_top).op s := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  exact (restrict_comp_apply' _ _ s).trans (by
    congr 2)

/-- On an affine open of `σ⁻¹(U)`, the exceptional coordinate of a cobordant blow-up is a
non-zero-divisor: it is the image of the non-zero-divisor `T` of the Rees algebra under the flat
ring map of an open immersion. -/
private lemma restrict_mem_nonZeroDivisors {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (U : W.affineOpens) (V : W'.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ σ ⁻¹ᵁ U.1) :
    W'.presheaf.map (homOfLE le_top).op s ∈ nonZeroDivisors Γ(W', V) := by
  obtain ⟨j, hj, -, hcomm, ⟨x, hx, hxs⟩, -⟩ := hσ.exists_chart U
  let A := Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹])
  haveI : IsAffine V.toScheme := hV
  let f := Scheme.homOfLE W' hVU ≫ j
  haveI : IsOpenImmersion f := inferInstance
  have hfl := flat_appTop_comp_ΓSpecIso V f
  have hx0 : x ∈ nonZeroDivisors A := T_one_mem_nonZeroDivisors A x hx
  have h1 := mem_nonZeroDivisors_of_flat _ hfl hx0
  have h2 : ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom x = V.ι.appTop s := by
    have e1 : f.appTop = j.appTop ≫ (Scheme.homOfLE W' hVU).appTop := Scheme.Hom.comp_appTop _ _
    have e2 : V.ι.appTop = (σ ⁻¹ᵁ U.1).ι.appTop ≫ (Scheme.homOfLE W' hVU).appTop := by
      rw [← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι]
    rw [CommRingCat.comp_apply, e1, CommRingCat.comp_apply, hxs, e2, CommRingCat.comp_apply]
  rw [h2] at h1
  have h3 := mem_nonZeroDivisors_of_bijective V.topIso.hom.hom
    (ConcreteCategory.bijective_of_isIso V.topIso.hom) h1
  rwa [topIso_hom_ι_appTop'] at h3

/-- The exceptional coordinate of a cobordant blow-up is a non-zero-divisor: `V(s^a)` is an
effective Cartier divisor. -/
private theorem isEffectiveCartierDivisor_exceptional {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (a : ℕ) :
    IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a})) := by
  refine isEffectiveCartierDivisor_of_forall_mem_support _ fun x _ => ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := σ x) (U := (⊤ : W.Opens)) trivial
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (x := x) (U := σ ⁻¹ᵁ U) hxU
  refine ⟨⟨V, hV⟩, W'.presheaf.map (homOfLE le_top).op s ^ a, hxV, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton, map_pow]
  · exact pow_mem (restrict_mem_nonZeroDivisors hσ ⟨U, hU⟩ V hV hVU) a

private theorem idealColon_eq_colon {X : Scheme.{u}} (A B : X.IdealSheafData)
    (hB : IsEffectiveCartierDivisor B) :
    Resolution.idealColon A B = A.colon B (fg_ideal_of_isEffectiveCartierDivisor B hB) :=
  Scheme.IdealSheafData.ofIdeals_ideal (A.colon B _)

private theorem idealColon_mul_cancel_left {X : Scheme.{u}} (D J : X.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) : Resolution.idealColon (D * J) D = J := by
  rw [idealColon_eq_colon _ _ hD]
  choose U hU hxU b hb hgen using
    fun x : X => exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD x
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun x : X => (⟨U x, hU x⟩ : X.affineOpens))
    (top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hxU z⟩) fun x => ?_
  rw [Scheme.IdealSheafData.ideal_colon, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hgen x]
  ext d
  rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨z, hz, hzd⟩ => ((hb x).left (show b x * d = b x * z by rw [hzd]; ring)) ▸ hz,
    fun hd => ⟨d, hd, mul_comm _ _⟩⟩

/-- The quotient by an effective Cartier divisor `D ⊇ A` commutes with pulling back along any
morphism `f` for which `f⁻¹D` is again an effective Cartier divisor. -/
private theorem idealColon_comap {X Y : Scheme.{u}} (f : Y ⟶ X) {A D : X.IdealSheafData}
    (hD : IsEffectiveCartierDivisor D) (hfD : IsEffectiveCartierDivisor (D.comap f))
    (hAD : A ≤ D) : Resolution.idealColon (A.comap f) (D.comap f) =
      (Resolution.idealColon A D).comap f := by
  conv_lhs => rw [← mul_colon_eq_of_isEffectiveCartierDivisor D A hD hAD,
    AlgebraicGeometry.comap_mul, idealColon_mul_cancel_left _ _ hfD]
  rw [idealColon_eq_colon _ _ hD]

/-- The inverse image of the ideal sheaf generated by `s ^ a` is generated by `h^* s ^ a`. -/
private theorem comap_ofIdealTop_span_pow {X Z : Scheme.{u}} (h : Z ⟶ X) (s : Γ(X, ⊤))
    (a : ℕ) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a})).comap h =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {h.appTop s ^ a}) := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {V : Z.affineOpens // ∃ U : X.affineOpens, V.1 ≤ h ⁻¹ᵁ U.1}) (fun V => V.1) ?_ ?_
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := h x) (U := (⊤ : X.Opens)) trivial
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := h ⁻¹ᵁ U) hxU
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, hVU⟩
    rw [Stacks.IdealSheaf.ideal_comap_appLE _ h U V hVU, Scheme.IdealSheafData.ofIdealTop_ideal,
      Scheme.IdealSheafData.ofIdealTop_ideal]
    simp only [Ideal.map_span, Set.image_singleton, map_pow]
    congr 3
    have e1 := congrArg (fun φ => φ.hom s)
      (Scheme.Hom.map_appLE h hVU (homOfLE (le_top : U.1 ≤ ⊤)).op)
    refine e1.trans ?_
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, CommRingCat.comp_apply]
    rfl

/-- The controlled transform commutes with pullback along `h'` over a morphism of the bases, when
`h'^* s' = tY`, and the exceptional divisors upstairs and downstairs are effective Cartier. -/
private theorem comap_cobordantControlledTransform_of_appTop_eq {X X' Z₀ Z₁ : Scheme.{u}}
    (σ' : X' ⟶ X) (s' : Γ(X', ⊤)) (ℐ : X.IdealSheafData) (a : ℕ)
    (hD : IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a})))
    (hle : ℐ.comap σ' ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a}))
    (σY : Z₁ ⟶ Z₀) (tY : Γ(Z₁, ⊤))
    (hY : IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {tY ^ a})))
    (h₁ : Z₀ ⟶ X) (h' : Z₁ ⟶ X') (hcomm : h' ≫ σ' = σY ≫ h₁) (hs : h'.appTop s' = tY) :
    cobordantControlledTransform σY tY (ℐ.comap h₁) a =
      (cobordantControlledTransform σ' s' ℐ a).comap h' := by
  have hDc : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a})).comap h' =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {tY ^ a}) := by
    rw [comap_ofIdealTop_span_pow, hs]
  have h1 := idealColon_comap h' hD (hDc ▸ hY) hle
  rw [hDc, ← Scheme.IdealSheafData.comap_comp] at h1
  rw [← h1, hcomm, Scheme.IdealSheafData.comap_comp]

/-- The pullback of an admissible cobordant sequence, with the structure morphism, the boundary and
the exceptional coordinates of its last scheme left as variables identified by equations. -/
private theorem exists_pullback_aux {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Tor k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐ : W.IdealSheafData} {a : ℕ} {ℐ' : X.IdealSheafData} (h : S.IsAdmissible ℐ a ℐ')
    {W₁ : Scheme.{u}} (g : W₁ ⟶ W) [Smooth g] :
    ∃ (Y : Scheme.{u}) (gY : Y ⟶ X) (π₁ : Y ⟶ W₁) (c : Y ⟶ B) (hc : gY ≫ fX = c)
      (DY : Y.IdealSheafData) (sY : Fin n → Γ(Y, ⊤))
      (act₁ : ModObj (Tor k n).X (Over.mk (c ≫ sB))),
      IsPullback gY π₁ (seqHom S) g ∧
      act₁.smul.left ≫ gY = (_ ◁ Over.homMk (V := Over.mk (fX ≫ sB)) gY (by simp [← hc]) ≫
        act.smul).left ∧
      act₁.smul.left ≫ π₁ = (snd _ (Over.mk (c ≫ sB))).left ≫ π₁ ∧
      DY = (DX.comap gY).radical ∧ sY = (fun j ↦ gY.appTop (s j)) ∧
      ∃ S₁ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical n Y c DY act₁ sY,
        S₁.IsAdmissible (ℐ.comap g) a (ℐ'.comap gY) := by
  induction h with
  | nil hW =>
    refine ⟨W₁, g, 𝟙 W₁, g ≫ f, rfl, (DW.comap g).radical, Fin.elim0,
      ModObj.instTensorUnit _, ?_, ?_, ?_, rfl, ?_, CobordantSequence.nil
        (IsLogSmoothOver.comp_of_smooth hW g),
      CobordantSequence.IsAdmissible.nil (IsLogSmoothOver.comp_of_smooth hW g)⟩
    · have e : seqHom (CobordantSequence.nil hW) = 𝟙 W := rfl
      rw [e]
      exact IsPullback.of_vert_isIso (CommSq.mk (by simp))
    · simp [ModObj.instTensorUnit]
    · simp [ModObj.instTensorUnit]
    · funext j; exact j.elim0
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsi X' σ s' act' isCB smul_comp_σ smul_s
      hX' hact' ℐn hS hadm ih =>
    obtain ⟨Y, gY, π₁, c, hc, DY, sY, act₁, hpb, h1, h2, hDY, hsY, S₁, hS₁⟩ := ih
    subst hc hDY hsY
    obtain ⟨instG, hsmulG, hσ⟩ := isCB
    haveI : Smooth gY := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
    obtain ⟨Y', g', σ₁, hpb'⟩ : ∃ (Y' : Scheme.{u}) (g' : Y' ⟶ X') (σ₁ : Y' ⟶ Y),
        IsPullback g' σ₁ σ gY := ⟨_, _, _, IsPullback.of_hasPullback σ gY⟩
    haveI : Smooth g' := MorphismProperty.of_isPullback (P := @Smooth) hpb'.flip inferInstance
    have hw : g' ≫ σ = σ₁ ≫ gY := hpb'.w
    obtain ⟨inst₁, hh₁, hCB₁, hbd⟩ :=
      IsCobordantBlowup.of_isPullback_of_smooth (DW := DX) hK.pos hσ gY hpb'
    let a₀ : Over.mk ((σ ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σ (by simp)
    let b : Over.mk ((gY ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk gY (by simp)
    let g'o : Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB) :=
      Over.homMk g' (by simp [reassoc_of% hw])
    let σo : Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB) ⟶ Over.mk ((gY ≫ fX) ≫ sB) :=
      Over.homMk σ₁ (by simp)
    have ha : ModObj.smul (M := (Tor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB)) ≫ a₀ =
        (fst (Tor k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ a₀) ≫
          ModObj.smul (M := (Tor k n).X) (X := Over.mk (fX ≫ sB)) := by
      ext
      exact smul_comp_σ
    have hb : ModObj.smul (M := (Tor k n).X) (X := Over.mk ((gY ≫ fX) ≫ sB)) ≫ b =
        ((Tor k n).X ◁ b) ≫ ModObj.smul (M := (Tor k n).X) (X := Over.mk (fX ≫ sB)) := by
      ext
      exact h1
    obtain ⟨act'', e3, e4⟩ := exists_modObj_of_isPullback_equivariant
      (fst (Tor k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) a₀ b g'o σo
      (by simpa [g'o, σo, a₀, b] using hpb') ha hb
    have hc' : g' ≫ σ ≫ fX = σ₁ ≫ gY ≫ fX := by rw [← Category.assoc, hw, Category.assoc]
    have e3l := congrArg Over.Hom.left e3
    have e4l := congrArg Over.Hom.left e4
    have hK₁ := hK.comap_of_smooth gY
    have comapK₁ : (K.comap gY).comap
        (ModObj.smul (M := (Tor k n).X) (X := Over.mk ((gY ≫ fX) ≫ sB))).left =
        (K.comap gY).comap (snd (Tor k n).X (Over.mk ((gY ≫ fX) ≫ sB))).left := by
      refine comap_comap_eq_of_comm K gY _ _ _ _ ((Tor k n).X ◁ b).left h1 ?_ comap_K
      have := congrArg Over.Hom.left (whiskerLeft_snd (Tor k n).X b)
      exact this.symm
    have comapW₁ : ∀ e : ℤ, (weightedSectionIdeal (K.comap gY) d e).comap
        (ModObj.smul (M := (Tor k n).X) (X := Over.mk ((gY ≫ fX) ≫ sB))).left =
        (weightedSectionIdeal (K.comap gY) d e).comap
          (snd (Tor k n).X (Over.mk ((gY ≫ fX) ≫ sB))).left := by
      intro e
      rw [weightedSectionIdeal_comap_of_smooth gY K hK.pos e]
      refine comap_comap_eq_of_comm _ gY _ _ _ _ ((Tor k n).X ◁ b).left h1 ?_ (comap_wsi e)
      have := congrArg Over.Hom.left (whiskerLeft_snd (Tor k n).X b)
      exact this.symm
    have hsm : ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ₁ ≫ (gY ≫ fX) ≫ sB)) =
        (lift (toUnit ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ≫ MonObj.one)
          (𝟙 ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) ▷ _) ≫
          ModObj.smul (M := (Tor k (n + 1)).X) (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB)) := by
      have hext : ∀ {Z : Over (Spec (.of k))} (F F' : Z ⟶ Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB)),
          F ≫ g'o = F' ≫ g'o → F ≫ σo = F' ≫ σo → F = F' := by
        intro Z F F' hF hF'
        ext
        apply hpb'.hom_ext
        · exact congrArg Over.Hom.left hF
        · exact congrArg Over.Hom.left hF'
      exact smul_eq_restrict_aux (Tn := (Tor k n).X)
        (Gm := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) act' act'' instG inst₁ g'o σo hext
        e3 e4 (by ext; exact hh₁) hsmulG (by ext; exact hCB₁.smul_comp)
    have hs'' : (ModObj.smul (M := (Tor k (n + 1)).X)
          (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left.appTop (g'.appTop s') =
        (fst (Tor k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB)) ≫
          snd (Tor k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd (Tor k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left.appTop (g'.appTop s') := by
      have key := appTop_smul_pullback (G' := (Tor k (n + 1)).X)
        (Y'' := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB)) (X'' := Over.mk ((σ ≫ fX) ≫ sB)) g'o e3
        ((snd (Tor k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) s'
        smul_s
      exact key
    have hX'' : IsLogSmoothOver sB DB (σ₁ ≫ gY ≫ fX)
        (((DX.comap gY).radical.comap σ₁ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s'})).radical) := by
      rw [hbd, ← hc']
      exact hX'.comp_of_smooth g'
    have hact'' : IsLogAction (Tor k (n + 1)).X sB (σ₁ ≫ gY ≫ fX)
        (((DX.comap gY).radical.comap σ₁ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s'})).radical) := by
      haveI : IsReduced (DX.comap σ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical.subscheme := hX'.isReduced
      have hD : ((DX.comap gY).radical.comap σ₁ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s'})).radical =
          (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical.comap g' := by
        rw [hbd]
        exact radical_comap_eq_comap_of_smooth' _ g'
      have hsn : ((Tor k (n + 1)).X ◁ g'o).left ≫
          (snd (Tor k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))).left =
          (snd (Tor k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ g' :=
        congrArg Over.Hom.left (whiskerLeft_snd _ g'o)
      have e3l' : (ModObj.smul (M := (Tor k (n + 1)).X)
          (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ g' =
          ((Tor k (n + 1)).X ◁ g'o).left ≫
            (ModObj.smul (M := (Tor k (n + 1)).X) (X := Over.mk ((σ ≫ fX) ≫ sB))).left := e3l
      refine ⟨?_, ?_⟩
      · have h : (ModObj.smul (M := (Tor k (n + 1)).X)
            (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ (g' ≫ σ ≫ fX) =
            (snd (Tor k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ (g' ≫ σ ≫ fX) := by
          rw [reassoc_of% e3l', hact'.smul_comp, reassoc_of% hsn]
        rw [hc'] at h
        exact h
      · rw [hD]
        exact comap_comap_eq_of_comm _ g' _ _ _ _ ((Tor k (n + 1)).X ◁ g'o).left e3l' hsn.symm
          hact'.comap_eq
    have hadm₁ : IsAdmissibleFor (K.comap gY) d (ℐn.comap gY) a := by
      change ℐn.comap gY ≤ weightedSectionIdeal (K.comap gY) d a
      rw [weightedSectionIdeal_comap_of_smooth gY K hK.pos a]
      exact Scheme.IdealSheafData.comap_mono gY hadm
    have hD₀ := isEffectiveCartierDivisor_exceptional hσ a
    have hle := hσ.comap_le_ofIdealTop_span_pow hadm
    have hY₀ := isEffectiveCartierDivisor_exceptional hCB₁ a
    have hkey := comap_cobordantControlledTransform_of_appTop_eq σ s' ℐn a hD₀ hle σ₁
      (g'.appTop s') hY₀ gY g' hw rfl
    let seq := CobordantSequence.snoc S₁ (K.comap gY) d hK₁ comapK₁ comapW₁ σ₁ (g'.appTop s')
      act'' ⟨inst₁, hsm, hCB₁⟩ e4l hs'' hX'' hact''
    refine ⟨Y', g', σ₁ ≫ π₁, σ₁ ≫ gY ≫ fX, hc', _, _, act'', ?_, ?_, ?_, hbd, ?_, seq, ?_⟩
    · exact (IsPullback.paste_horiz hpb'.flip hpb.flip).flip
    · exact e3l
    · have hts : (fst (Tor k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left ≫
          (snd (Tor k n).X (Over.mk ((gY ≫ fX) ≫ sB))).left =
          (snd (Tor k (n + 1)).X (Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ σ₁ :=
        congrArg Over.Hom.left
          (tensorHom_snd (fst (Tor k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) σo)
      have e4l' : (ModObj.smul (M := (Tor k (n + 1)).X)
          (X := Over.mk ((σ₁ ≫ gY ≫ fX) ≫ sB))).left ≫ σ₁ =
          (fst (Tor k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo).left ≫
            (ModObj.smul (M := (Tor k n).X) (X := Over.mk ((gY ≫ fX) ≫ sB))).left := e4l
      rw [reassoc_of% e4l', h2, reassoc_of% hts]
    · funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp only [Fin.snoc_castSucc]
        exact appTop_comp_eq σ₁ gY g' σ hw.symm (s₀ i)
    · rw [← hkey]
      exact CobordantSequence.IsAdmissible.snoc hS₁ hadm₁

/-- **Admissibility pulls back along smooth morphisms.** Let `S` be a cobordant sequence of length
`n` on `(W, D_W, f)`, ending at `W_n = X` with the action `act` of `T_n` and exceptional
coordinates `s`, which is `a`-admissible for `ℐ` with last running ideal `ℐ'`, and let
`π : X ⟶ W` be the composite of its blow-ups. If `g : W♮ ⟶ W` is smooth, there is a fibre product
`Y = X ×_W W♮` (projections `g_n : Y ⟶ X`, `π♮ : Y ⟶ W♮`), with `T_n` acting on the first factor,
and a cobordant sequence on `(W♮, g⁻¹(D_W)_red, g ≫ f)` ending at `Y`, with boundary
`g_n⁻¹(D_X)_red`, structure morphism `g_n ≫ f_X` and exceptional coordinates `g_n^* s`, which is
`a`-admissible for `ℐ 𝒪_{W♮}` with last running ideal `ℐ' 𝒪_Y`. -/
@[mmp "lem_tzn1_cb_sequence_admissible_pullback"]
public theorem CobordantSequence.IsAdmissible.exists_pullback_of_smooth {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐ : W.IdealSheafData} {a : ℕ} {ℐ' : X.IdealSheafData} (h : S.IsAdmissible ℐ a ℐ')
    {W₁ : Scheme.{u}} (g : W₁ ⟶ W) [Smooth g] :
    let π : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    ∃ (Y : Scheme.{u}) (gY : Y ⟶ X) (π₁ : Y ⟶ W₁)
      (act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk ((gY ≫ fX) ≫ sB))),
      IsPullback gY π₁ π g ∧
      act₁.smul.left ≫ gY = (_ ◁ Over.homMk gY ≫ act.smul).left ∧
      act₁.smul.left ≫ π₁ = (snd _ (Over.mk ((gY ≫ fX) ≫ sB))).left ≫ π₁ ∧
      ∃ S₁ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical n Y (gY ≫ fX)
          (DX.comap gY).radical act₁ (fun j ↦ gY.appTop (s j)),
        S₁.IsAdmissible (ℐ.comap g) a (ℐ'.comap gY) := by
  intro π
  obtain ⟨Y, gY, π₁, c, hc, DY, sY, act₁, hpb, h1, h2, hDY, hsY, S₁, hS₁⟩ :=
    exists_pullback_aux h g
  subst hc hDY hsY
  exact ⟨Y, gY, π₁, act₁, hpb, h1, h2, S₁, hS₁⟩

end MMP

end
