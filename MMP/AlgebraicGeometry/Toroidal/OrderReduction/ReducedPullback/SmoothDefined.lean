module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TrivialTorusFactor
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.KeptCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Exists
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LiftAwayFromCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.VertexPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth

/-!
# Reduced pullbacks along smooth morphisms are defined

Let `k` be a field of characteristic zero, `B` a `k`-scheme with a divisor `D_B`, `W` a scheme
with a morphism `f : W ⟶ B` and a divisor `D_W` such that `(W, D_W, f)` is log smooth over
`(B, D_B)`, `S` a cobordant sequence of length `n` on `(W, D_W, f)` (`CobordantSequence`),
`l : Fin n → Label` a family of labels and `g : Y ⟶ W` a smooth morphism of schemes. Then `Y`, with
boundary the reduced preimage `g⁻¹(D_W)_red` of `D_W` and structure morphism `g ≫ f`, is log smooth
over `(B, D_B)` (`IsLogSmoothOver.comp_of_smooth`), and the reduced pullback of `(S, l)` along `g`
is defined (`CobordantSequence.IsReducedPullback`).

The stages of `S` are schemes `W_0 = W, …, W_n`, where `W_i` carries an action of the torus `𝔾ₘ^i`
and `W_{i+1} ⟶ W_i` is the cobordant blow-up of a toroidal centre `(K_i, d_i)` on `W_i`. The
reduced pullback is built stage by stage: over each `W_i` sits a scheme `Y_i` with an action of a
torus `𝔾ₘ^{m_i}` and a morphism `h_i : Y_i ⟶ W_i`, starting from `Y_0 = Y`, `m_0 = 0` and
`h_0 = g`. If the pullback ideal `h_i^* K_i` is the unit ideal, step `i` is deleted:
`Y_{i+1} = Y_i`, `m_{i+1} = m_i` and `h_i` lifts to a morphism `h_{i+1} : Y_{i+1} ⟶ W_{i+1}`.
Otherwise step `i` is kept: `(h_i^* K_i, d_i)` is a toroidal centre on `Y_i` (`IsToroidalCentre`),
it and its weighted ideals of sections (`weightedSectionIdeal`) are stable under the action of
`𝔾ₘ^{m_i}`, `Y_{i+1}` is its cobordant blow-up, carrying the action of `𝔾ₘ^{m_i + 1}` that extends
the action of `𝔾ₘ^{m_i}` on `Y_i`, `m_{i+1} = m_i + 1`, and `h_i` lifts to a morphism
`h_{i+1} : Y_{i+1} ⟶ W_{i+1}`. The reduced pullback consists of the kept steps, labelled by the
`l_i` of the kept indices `i`, together with `h_n : Y_n ⟶ W_n`.

## Main results

* `CobordantSequence.exists_isReducedPullback_of_smooth`: for a smooth `g : Y ⟶ W`, every cobordant
  sequence on `W` with labels has a reduced pullback along `g`, a cobordant sequence on
  `(Y, g⁻¹(D_W)_red, g ≫ f)`.

## Implementation notes

* "The reduced pullback of `(S, l)` along `g` is defined" is the existence of a cobordant sequence
  `S'` on `(Y, g⁻¹(D_W)_red, g ≫ f)` with labels `l'` and a morphism `h` from the last stage of
  `S'` to the last stage `W_n` of `S` such that
  `CobordantSequence.IsReducedPullback g S l S' l' h`.
* Labels play no role in whether a reduced pullback is defined, so
  `CobordantSequence.exists_isReducedPullback_of_smooth` holds for any family of labels `l`, not
  only for labellings `S.IsLabelling l` (`CobordantSequence.IsLabelling`).
* Włodarczyk (arXiv:2007.13846) works over `ℂ`; here `k` is any field of characteristic zero, which
  is the hypothesis of `IsToroidalCentre.of_comap_snd_torus`, the descent of toroidal centres from
  trivial torus factors.

## References

* J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section SmoothPullbackDefinedAux

/-- The last stage of a cobordant sequence is log smooth over `B`. -/
private theorem seq_isLogSmoothOver' {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- The action of the last stage of a cobordant sequence is an action on a log scheme. -/
private theorem seq_isLogAction' {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X sB fX DX := by
  cases S with
  | nil hW =>
    refine @IsLogAction.mk k _ B W (𝟙_ (Over (Spec (.of k)))) _ sB f (ModObj.instTensorUnit _) DW
      ?_ ?_
    · show (λ_ (Over.mk (f ≫ sB))).hom.left ≫ f = (snd (𝟙_ (Over (Spec (.of k))))
        (Over.mk (f ≫ sB))).left ≫ f
      rw [leftUnitor_hom]
    · show DW.comap (λ_ (Over.mk (f ≫ sB))).hom.left = DW.comap (snd (𝟙_ (Over (Spec (.of k))))
        (Over.mk (f ≫ sB))).left
      rw [leftUnitor_hom]
  | snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' hσ hsm hs hX' hact' => exact hact'

/-- The torus `𝔾ₘᵉ` is smooth over `Spec k`. -/
private theorem smooth_tor_hom' {k : Type u} [Field k] (e : ℕ) :
    Smooth (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X.hom := by
  induction e with
  | zero =>
    change Smooth (𝟙 (Spec (.of k)))
    infer_instance
  | succ e ih =>
    haveI := ih
    haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom :=
      Helpers_lem_tzn1_al_centre_descends_euler.smooth_spec_laurent k
    haveI : Smooth (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    have h : ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⊗
        (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom =
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := (Over.w (snd _ _)).symm
    change Smooth ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⊗
        (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom
    rw [h]
    infer_instance

/-- The lifted action of `G × 𝔾ₘ` on a cobordant blow-up, for a smooth group `G` whose monoid
structure is the given one. -/
private theorem exists_lifted_aux {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    (G : Over (Spec (.of k))) [m : MonObj G] (hG : ∃ g : GrpObj G, g.toMonObj = m)
    [Smooth G.hom] [ModObj G (Over.mk (f ≫ sB))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hact : IsLogAction G sB f DW)
    (hJ : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
        (weightedSectionIdeal K d e).comap (snd G (Over.mk (f ≫ sB))).left) :
    ∃ act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk ((σ ≫ f) ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ f ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
      act'.smul.left ≫ σ =
        ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left ∧
      act'.smul.left.appTop s =
        (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s ∧
      IsLogAction (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) sB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
  obtain ⟨g, rfl⟩ := hG
  exact hσ.exists_liftedAction G hact hJ

section InducedMap

open CategoryTheory.Limits

private lemma restrict_comp_isoSpec_iff {X X' Z Z' : Scheme.{u}} (h : Z ⟶ X) (σ : X' ⟶ X)
    (σ' : Z' ⟶ Z) (U : X.affineOpens) (U₁ : Z.affineOpens) (hU : U₁.1 ≤ h ⁻¹ᵁ U.1)
    (f : (σ' ⁻¹ᵁ U₁.1).toScheme ⟶ (σ ⁻¹ᵁ U.1).toScheme) :
    f ≫ (σ ⁻¹ᵁ U.1).ι ≫ σ = (σ' ⁻¹ᵁ U₁.1).ι ≫ σ' ≫ h ↔
      f ≫ σ ∣_ U.1 ≫ U.2.isoSpec.hom =
        σ' ∣_ U₁.1 ≫ U₁.2.isoSpec.hom ≫ Spec.map (h.appLE U.1 U₁.1 hU) := by
  have hUa : IsAffineOpen U.1 := U.2
  have hU₁a : IsAffineOpen U₁.1 := U₁.2
  have e : U₁.2.isoSpec.hom ≫ hU₁a.fromSpec = U₁.1.ι := by
    rw [← IsAffineOpen.isoSpec_inv_ι hU₁a]
    erw [Iso.hom_inv_id_assoc]
  have hL : (f ≫ σ ∣_ U.1 ≫ U.2.isoSpec.hom) ≫ hUa.isoSpec.inv ≫ U.1.ι =
      f ≫ (σ ⁻¹ᵁ U.1).ι ≫ σ := by
    simp only [Category.assoc]
    erw [Iso.hom_inv_id_assoc]
    rw [morphismRestrict_ι]
  have hR : (σ' ∣_ U₁.1 ≫ U₁.2.isoSpec.hom ≫ Spec.map (h.appLE U.1 U₁.1 hU)) ≫
      hUa.isoSpec.inv ≫ U.1.ι = (σ' ⁻¹ᵁ U₁.1).ι ≫ σ' ≫ h := by
    simp only [Category.assoc]
    rw [IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.SpecMap_appLE_fromSpec _ hUa hU₁a]
    erw [reassoc_of% e]
    rw [reassoc_of% (morphismRestrict_ι σ' U₁.1)]
  constructor
  · intro hf
    rw [← cancel_mono (hUa.isoSpec.inv ≫ U.1.ι), hL, hR, hf]
  · intro hE
    rw [← hL, hE, hR]

private lemma coeff_C_mul_T' {R : Type*} [CommRing R] (a : R) (n m : ℤ) :
    (C a * T n : R[T;T⁻¹]).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

private lemma mapRingHom_C_mul_T' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R)
    (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a * T n : R[T;T⁻¹]) = C (f a) * T n := by
  apply LaurentPolynomial.ext
  intro m
  rw [AddMonoidAlgebra.coeff_mapRingHom, coeff_C_mul_T', coeff_C_mul_T']
  split_ifs <;> simp

private lemma mapRingHom_T' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (T n : R[T;T⁻¹]) = T n := by
  have := mapRingHom_C_mul_T' f 1 n
  simpa using this

private lemma mapRingHom_C' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a : R[T;T⁻¹]) = C (f a) := by
  have := mapRingHom_C_mul_T' f a 0
  simpa using this

/-- The ring map `φ` commutes with the structure maps. -/
private lemma comm_of_coe {R R₁ : CommRingCat.{u}} (f : R ⟶ R₁)
    (A : Subalgebra R R[T;T⁻¹]) (A₁ : Subalgebra R₁ R₁[T;T⁻¹]) (φ : A →+* A₁)
    (hφ : ∀ a : A, (φ a : R₁[T;T⁻¹]) = AddMonoidAlgebra.mapRingHom ℤ f.hom a) :
    CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom φ =
      f ≫ CommRingCat.ofHom (algebraMap R₁ A₁) := by
  refine CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext ?_)
  change ((φ (algebraMap R A c) : A₁) : R₁[T;T⁻¹]) = C (f.hom c)
  rw [hφ]
  exact mapRingHom_C' _ c

private lemma comp_spec_appTop {R R₁ : Type u} [CommRing R] [CommRing R₁] {V : Scheme.{u}}
    (A : Subalgebra R R[T;T⁻¹]) (A₁ : Subalgebra R₁ R₁[T;T⁻¹]) (φ : A →+* A₁)
    (x : A) (x₁ : A₁) (hφx : φ x = x₁) (j' : V ⟶ Spec (.of A₁)) :
    (j' ≫ Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      j'.appTop ((Scheme.ΓSpecIso (.of A₁)).inv x₁) := by
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have := congr($(hnat) x)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [← this]
  change (Scheme.Hom.appTop j') ((Scheme.ΓSpecIso (.of A₁)).inv.hom (φ x)) = _
  rw [hφx]

private lemma mem_zeroLocus_spec_iff {R : CommRingCat.{u}} (S : Set R) (q : Spec R) :
    q ∈ (Spec R).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso R).inv '' S) ↔
      (show PrimeSpectrum R from q) ∈ PrimeSpectrum.zeroLocus S := by
  rw [Scheme.mem_zeroLocus_iff, PrimeSpectrum.mem_zeroLocus]
  constructor
  · intro H a ha
    by_contra hq
    exact H _ ⟨a, ha, rfl⟩ (by rw [basicOpen_eq_of_affine]; exact hq)
  · rintro H _ ⟨a, ha, rfl⟩ hq
    rw [basicOpen_eq_of_affine] at hq
    exact hq (H ha)

private lemma range_comp_subset {V W : Scheme.{u}} {R R₁ : CommRingCat.{u}} (j : W ⟶ Spec R)
    [IsOpenImmersion j] (j' : V ⟶ Spec R₁) [IsOpenImmersion j'] (φ : R ⟶ R₁) (S : Set R)
    (S₁ : Set R₁)
    (hjr : (j.opensRange : Set (Spec R)) =
      ((Spec R).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso R).inv '' S))ᶜ)
    (hjr' : (j'.opensRange : Set (Spec R₁)) =
      ((Spec R₁).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso R₁).inv '' S₁))ᶜ)
    (hvert : PrimeSpectrum.comap φ.hom ⁻¹' PrimeSpectrum.zeroLocus S =
      PrimeSpectrum.zeroLocus S₁) :
    Set.range (j' ≫ Spec.map φ) ⊆ Set.range j := by
  rintro _ ⟨p, rfl⟩
  have hp : j' p ∈ (j'.opensRange : Set (Spec R₁)) := ⟨p, rfl⟩
  rw [hjr'] at hp
  suffices H : (Spec.map φ) (j' p) ∈ (j.opensRange : Set (Spec R)) from H
  rw [hjr]
  intro hq
  refine hp ?_
  rw [mem_zeroLocus_spec_iff] at hq ⊢
  rw [← hvert]
  exact hq

private lemma appLE_top_apply {Y Z : Scheme.{u}} (a : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    a.appLE ⊤ ⊤ le_top x = a.appTop x := by
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  erw [show (homOfLE _ : (⊤ : Y.Opens) ⟶ a⁻¹ᵁ ⊤).op = 𝟙 _ from rfl, Y.presheaf.map_id]
  rfl

private lemma topIso_ι_appTop {Z : Scheme.{u}} (V : Z.Opens) (a : Γ(Z, ⊤)) :
    V.topIso.hom (V.ι.appTop a) = (a |_ V) := by
  rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
  exact (TopCat.Presheaf.restrict_restrict ..)

private lemma exists_lift_of_chart {X X' Z Z' : Scheme.{u}} (h : Z ⟶ X) (σ : X' ⟶ X)
    (σ' : Z' ⟶ Z) (s : Γ(X', ⊤)) (s' : Γ(Z', ⊤))
    (U : X.affineOpens) (U₁ : Z.affineOpens) (hU : U₁.1 ≤ h ⁻¹ᵁ U.1)
    (A : Subalgebra Γ(X, U) Γ(X, U)[T;T⁻¹]) (A₁ : Subalgebra Γ(Z, U₁) Γ(Z, U₁)[T;T⁻¹])
    (φ : A →+* A₁) (hφ : ∀ a : A, (φ a : Γ(Z, U₁)[T;T⁻¹]) =
      AddMonoidAlgebra.mapRingHom ℤ (h.appLE U.1 U₁.1 hU).hom a)
    (j : (σ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)) (j' : (σ' ⁻¹ᵁ U₁.1).toScheme ⟶ Spec (.of A₁))
    [IsOpenImmersion j]
    (hj : σ ∣_ U.1 ≫ U.2.isoSpec.hom = j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)))
    (hjx : ∃ x : A, (x : Γ(X, U)[T;T⁻¹]) = T 1 ∧
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = (σ ⁻¹ᵁ U.1).ι.appTop s)
    (hj' : σ' ∣_ U₁.1 ≫ U₁.2.isoSpec.hom =
      j' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, U₁) A₁)))
    (hjx' : ∃ x : A₁, (x : Γ(Z, U₁)[T;T⁻¹]) = T 1 ∧
      j'.appTop ((Scheme.ΓSpecIso (.of A₁)).inv x) = (σ' ⁻¹ᵁ U₁.1).ι.appTop s')
    (hrange : Set.range (j' ≫ Spec.map (CommRingCat.ofHom φ)) ⊆ Set.range j) :
    ∃ g : (σ' ⁻¹ᵁ U₁.1).toScheme ⟶ X', g ≫ σ = (σ' ⁻¹ᵁ U₁.1).ι ≫ σ' ≫ h ∧
      g.appTop s = (σ' ⁻¹ᵁ U₁.1).ι.appTop s' := by
  obtain ⟨x, hx, hxs⟩ := hjx
  obtain ⟨x₁, hx₁, hxs₁⟩ := hjx'
  have hφx : φ x = x₁ := Subtype.ext (by rw [hφ, hx, hx₁]; exact mapRingHom_T' _ 1)
  have hl := IsOpenImmersion.lift_fac j (j' ≫ Spec.map (CommRingCat.ofHom φ)) hrange
  have hcomm := comm_of_coe (h.appLE U.1 U₁.1 hU) A A₁ φ hφ
  generalize IsOpenImmersion.lift j (j' ≫ Spec.map (CommRingCat.ofHom φ)) hrange = l at hl
  refine ⟨l ≫ (σ ⁻¹ᵁ U.1).ι, ?_, ?_⟩
  · rw [Category.assoc]
    refine (restrict_comp_isoSpec_iff h σ σ' U U₁ hU l).2 ?_
    calc l ≫ σ ∣_ U.1 ≫ U.2.isoSpec.hom
        = l ≫ j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)) := by rw [hj]
      _ = (j' ≫ Spec.map (CommRingCat.ofHom φ)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)) := by rw [← Category.assoc, hl]
      _ = (j' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, U₁) A₁))) ≫
          Spec.map (h.appLE U.1 U₁.1 hU) := by
        rw [Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp, hcomm]
      _ = σ' ∣_ U₁.1 ≫ U₁.2.isoSpec.hom ≫ Spec.map (h.appLE U.1 U₁.1 hU) := by
        rw [← hj', Category.assoc]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← hxs, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, hl, comp_spec_appTop A A₁ φ x x₁ hφx j', hxs₁]

private lemma exists_local_map {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)} {h : Z ⟶ X}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hd : 0 < d) (hσ : IsCobordantBlowup pX K d σ s)
    (hσ' : IsCobordantBlowup pZ (K.comap h) d σ' s')
    (U : X.affineOpens) (U₁ : Z.affineOpens) (hU : U₁.1 ≤ h ⁻¹ᵁ U.1) :
    ∃ g : (σ' ⁻¹ᵁ U₁.1).toScheme ⟶ X', g ≫ σ = (σ' ⁻¹ᵁ U₁.1).ι ≫ σ' ≫ h ∧
      g.appTop s = (σ' ⁻¹ᵁ U₁.1).ι.appTop s' := by
  obtain ⟨j, hj, hjr, hjσ, ⟨x, hx, hxs⟩, -⟩ := hσ.exists_chart U
  obtain ⟨j', hj', hjr', hjσ', ⟨x₁, hx₁, hxs₁⟩, -⟩ := hσ'.exists_chart U₁
  obtain ⟨φ, hφ, hvert⟩ :=
    exists_ringHom_preimage_zeroLocus_weightedReesVertexIdeal h K hd U U₁ hU
  exact exists_lift_of_chart h σ σ' s s' U U₁ hU _ _ φ hφ j j' hjσ ⟨x, hx, hxs⟩ hjσ'
    ⟨x₁, hx₁, hxs₁⟩ (range_comp_subset j j' (CommRingCat.ofHom φ) _ _ hjr hjr' hvert)

/-- For `0 < d`, cobordant blow-ups `σ` of `K` and `σ'` of `K.comap h` admit a morphism
`h' : Z' ⟶ X'` with `h' ≫ σ = σ' ≫ h` and `h'.appTop s = s'`. -/
private theorem exists_induced_map {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)} {h : Z ⟶ X}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hd : 0 < d) (hσ : IsCobordantBlowup pX K d σ s)
    (hσ' : IsCobordantBlowup pZ (K.comap h) d σ' s') :
    ∃ h' : Z' ⟶ X', h' ≫ σ = σ' ≫ h ∧ h'.appTop s = s' := by
  have uniq : ∀ {Y : Scheme.{u}} (a : Y ⟶ Z') [Flat a] (f₁ f₂ : Y ⟶ X'), f₁ ≫ σ = f₂ ≫ σ →
      f₁.appTop s = a.appTop s' → f₂.appTop s = a.appTop s' → f₁ = f₂ := by
    intro Y a _ f₁ f₂ hσf h1 h2
    refine hσ.hom_ext_of_isSMulRegular hσf (h1.trans h2.symm) fun O => ?_
    rw [h1]
    exact (isRegular_iff_mem_nonZeroDivisors.2 (hσ'.appLE_mem_nonZeroDivisors a O)).left
  let I := {p : X.affineOpens × Z.affineOpens // p.2.1 ≤ h ⁻¹ᵁ p.1.1}
  let V : I → Z'.Opens := fun i => σ' ⁻¹ᵁ i.1.2.1
  have hV : TopologicalSpace.IsOpenCover V := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := h (σ' z))
      (U := (⊤ : X.Opens)) trivial
    obtain ⟨U₁, hU₁, hxU₁, hsub⟩ := exists_isAffineOpen_mem_and_subset (x := σ' z)
      (U := h ⁻¹ᵁ U) hxU
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨(⟨U, hU⟩, ⟨U₁, hU₁⟩), hsub⟩, hxU₁⟩
  let 𝒰 : Z'.OpenCover := Z'.openCoverOfIsOpenCover V hV
  choose g0 hg1 hg2 using fun i : I => exists_local_map hd hσ hσ' i.1.1 i.1.2 i.2
  let g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ X' := g0
  have hg1' : ∀ i : 𝒰.I₀, g i ≫ σ = 𝒰.f i ≫ σ' ≫ h := fun i => hg1 i
  have hg2' : ∀ i : 𝒰.I₀, (g i).appTop s = (𝒰.f i).appTop s' := fun i => hg2 i
  have hop : ∀ i : 𝒰.I₀, IsOpenImmersion (𝒰.f i) := fun i =>
    inferInstanceAs (IsOpenImmersion (V i).ι)
  have hglue : ∀ i j : 𝒰.I₀, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    intro i j
    have hc := pullback.condition (f := 𝒰.f i) (g := 𝒰.f j)
    haveI := hop i
    haveI := hop j
    haveI : Flat (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) := inferInstance
    refine uniq (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) _ _ ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, hg1' i, hg1' j, reassoc_of% hc]
    · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg2' i]
    · rw [hc]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg2' j]
  refine ⟨𝒰.glueMorphisms g hglue, ?_, ?_⟩
  · refine 𝒰.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, 𝒰.ι_glueMorphisms g hglue i, hg1' i]
  · refine TopCat.Presheaf.IsSheaf.section_ext Z'.sheaf.property ?_
    intro z _
    have hz : z ∈ ⨆ i, V i := by rw [show ⨆ i, V i = ⊤ from hV]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
    refine ⟨V i, le_top, hi, ?_⟩
    have hi2 : (V i).ι.appTop ((𝒰.glueMorphisms g hglue).appTop s) = (V i).ι.appTop s' := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
      change (𝒰.f i ≫ 𝒰.glueMorphisms g hglue).appTop s = (𝒰.f i).appTop s'
      rw [𝒰.ι_glueMorphisms g hglue i]
      exact hg2' i
    have := congrArg (fun a => (V i).topIso.hom a) hi2
    simp only [topIso_ι_appTop] at this
    exact this

end InducedMap

end SmoothPullbackDefinedAux

/-- **Reduced pullbacks along smooth morphisms are defined.** Let `S` be a cobordant sequence of
length `n` with labels `l` on a log smooth `B`-scheme `(W, D_W, f)`, and `g : Y ⟶ W` smooth. Then
the reduced pullback of `(S, l)` along `g` is defined: there are a cobordant sequence `S'` on
`(Y, g⁻¹(D_W)_red, g ≫ f)` with labels `l'` and a morphism `h` from the last stage of `S'` to the
last stage of `S` such that `IsReducedPullback g S l S' l' h`. -/
@[mmp "lem_tzn1_al_smooth_pullback_defined"]
public theorem CobordantSequence.exists_isReducedPullback_of_smooth {k : Type u} [Field k]
    [CharZero k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (l : Fin n → Label) (g : Y ⟶ W) [Smooth g] :
    ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB)))
      (t : Fin m → Γ(Z, ⊤))
      (S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t)
      (l' : Fin m → Label) (h : Z ⟶ X),
      IsReducedPullback g S l S' l' h := by
  induction S with
  | nil hW =>
    refine ⟨0, Y, g ≫ f, (DW.comap g).radical, ModObj.instTensorUnit _, Fin.elim0,
      .nil (IsLogSmoothOver.comp_of_smooth hW g), Fin.elim0, g, ?_⟩
    have : l = Fin.elim0 := Subsingleton.elim _ _
    subst this
    exact CobordantSequence.IsReducedPullback.nil hW (IsLogSmoothOver.comp_of_smooth hW g)
  | snoc S K d hK comap_K comap_wsI σ s act' hCB smul_comp_σ smul_s hX' hact' ih =>
    obtain ⟨l₀, μ, rfl⟩ : ∃ (l₀ : Fin _ → Label) (μ : Label), l = Fin.snoc l₀ μ :=
      ⟨Fin.init l, l (Fin.last _), (Fin.snoc_init_self l).symm⟩
    obtain ⟨m, Z, fZ, DZ, actZ, t, S', l', h, H⟩ := ih l₀
    by_cases hKtop : K.comap h = ⊤
    · obtain ⟨instG, hres, hσ⟩ := id hCB
      obtain ⟨h', h1, h2⟩ := hσ.exists_lift_appTop_eq_one hK.pos h hKtop
      refine ⟨m, Z, fZ, DZ, actZ, t, S', l', h', ?_⟩
      exact CobordantSequence.IsReducedPullback.delete H hKtop μ h' h1 h2
    · obtain ⟨hK', comap_K', comap_wsI'⟩ := H.isToroidalCentre_comap_of_smooth hK comap_K
      have hZ := seq_isLogSmoothOver' S'
      have hactZ := seq_isLogAction' S'
      obtain ⟨instG, hres, hσ⟩ := id hCB
      obtain ⟨Z', σ', s', instG', hσ'⟩ := IsToroidalCentre.exists_isCobordantBlowup hZ hK'
      haveI := smooth_tor_hom' (k := k) m
      obtain ⟨actZ', hres', smul_comp_σ', smul_s', hactZ'⟩ :=
        exists_lifted_aux (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k m) hσ' hactZ comap_wsI'
      obtain ⟨h', h1, h2⟩ := exists_induced_map hK.pos hσ hσ'
      have hZ' := hσ'.isLogSmoothOver hZ hK'
      refine ⟨m + 1, Z', σ' ≫ fZ, _, actZ', _, 
        .snoc S' (K.comap h) d hK' comap_K' comap_wsI' σ' s' actZ' ⟨instG', hres', hσ'⟩
          smul_comp_σ' smul_s' hZ' hactZ',
        Fin.snoc (α := fun _ ↦ Label) l' μ, h', ?_⟩
      exact CobordantSequence.IsReducedPullback.keep H hKtop μ h' h1 h2

end MMP

end
