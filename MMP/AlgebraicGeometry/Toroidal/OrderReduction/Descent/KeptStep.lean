module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.KeptCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Exists
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.VertexPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux

/-!
# Extending a sequence and its reduced pullback by a kept step

Let `(S₀, λ₀)` be a labelled cobordant sequence of length `n` on a log smooth `B`-scheme
`(W, D_W, f)` with last stage `V` and torus `T_n`, and let `g : Y ⟶ W` be a smooth morphism, `Y`
carrying the boundary `g⁻¹(D_W)_red` and the structure morphism `g ≫ f`. Suppose the reduced
pullback `g^*S₀` is defined, with last stage `Z`, torus `T^Y` and last morphism `h : Z ⟶ V`. If
`(K, d)` is a centre on `V` with `K` and all its ideals of sections `weightedSectionIdeal K d e`
stable under `T_n`, `K 𝒪_Z ≠ 𝒪_Z`, and `μ` is a label smaller than every label of `λ₀`, then `S₀`
extends by the cobordant blow-up `σ_V : V' ⟶ V` along `K^{1/d}` with label `μ` to a labelled
cobordant sequence `(S₀⁺, λ₀⁺)`, and `g^*S₀⁺` is defined: the index `n` is kept, and `g^*S₀⁺` is
`g^*S₀` followed by the cobordant blow-up `σ' : Z' ⟶ Z` along `(K 𝒪_Z)^{1/d}` with label `μ`, its
last morphism `h' : Z' ⟶ V'` lying over `h` and pulling the exceptional coordinate of `σ_V` back to
that of `σ'`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_snoc_of_comap_ne_top`: extension of a labelled
  cobordant sequence and of its reduced pullback along a smooth morphism by a kept step.

## Implementation notes

* The new steps are constructed by `CobordantSequence.snoc`, whose arguments are the data
  of a step: the centre, the stability of the centre and of its ideals of sections under the
  torus, the cobordant blow-up with its exceptional coordinate, the lifted action of
  `T × 𝔾ₘ`, and the log smoothness of the blow-up with the action on it. These are the
  existentially quantified data of the conclusion.
* Włodarczyk works over `ℂ`; here the field is only assumed of characteristic zero.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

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

/-- **Extending a sequence and its reduced pullback by a kept step.** Let `(S₀, l₀)` be a labelled
cobordant sequence of length `n` on `(W, D_W, f)` ending at `V`, `g : Y ⟶ W` smooth, and
`IsReducedPullback g S₀ l₀ S' l' h` its reduced pullback, a sequence on `(Y, g⁻¹(D_W)_red, g ≫ f)`
ending at `Z` with last morphism `h : Z ⟶ V`. Let `(K, d)` be a centre on `V` with `K` and all
`J_e(K, d)` stable under the torus, `K.comap h ≠ ⊤`, and `μ` a label smaller than all `l₀ i`. Then
there are a cobordant blow-up `σ_V : V' ⟶ V` along `K^{1/d}` with exceptional coordinate `s_V` and
the lifted action, making `S₀⁺ = S₀.snoc …` labelled by `Fin.snoc l₀ μ`; a cobordant blow-up
`σ' : Z' ⟶ Z` along `(K.comap h)^{1/d}` with exceptional coordinate `s'` and the lifted action; and
`h' : Z' ⟶ V'` with `h' ≫ σ_V = σ' ≫ h` and `h'^* s_V = s'`, such that the reduced pullback of
`(S₀⁺, Fin.snoc l₀ μ)` along `g` is `(S'.snoc …, Fin.snoc l' μ)` with last morphism `h'`. -/
@[mmp "lem_tzn1_al_descent_extend"]
public theorem CobordantSequence.IsReducedPullback.exists_snoc_of_comap_ne_top {k : Type u}
    [Field k] [CharZero k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
    {n : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fV ≫ sB))}
    {s : Fin n → Γ(V, ⊤)} {S₀ : CobordantSequence sB DB f DW n V fV DV act s}
    {l₀ : Fin n → Label} (hl : S₀.IsLabelling l₀)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ V}
    (H : IsReducedPullback g S₀ l₀ S' l' h) {K : V.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB fV DV K d)
    (comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fV ≫ sB))).left)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fV ≫ sB))).left)
    (comap_ne_top : K.comap h ≠ ⊤) (μ : Label) (hμ : ∀ i, μ < l₀ i) :
    ∃ (V' : Scheme.{u}) (σV : V' ⟶ V) (sV : Γ(V', ⊤))
      (actV' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
        (Over.mk ((σV ≫ fV) ≫ sB)))
      (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σV ≫ fV ≫ sB)),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σV ≫ fV ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actV'.smul ∧
        IsCobordantBlowup (fV ≫ sB) K d σV sV)
      (smul_comp_σ : actV'.smul.left ≫ σV =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σV) ≫
          act.smul).left)
      (smul_s : actV'.smul.left.appTop sV =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σV ≫ fV) ≫ sB))).left.appTop sV)
      (hV' : IsLogSmoothOver sB DB (σV ≫ fV)
        (DV.comap σV ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sV})).radical)
      (hactV' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
          (σV ≫ fV)
        (DV.comap σV ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sV})).radical),
      (CobordantSequence.snoc S₀ K d hK comap_K comap_weightedSectionIdeal σV sV actV'
        isCobordantBlowup smul_comp_σ smul_s hV' hactV').IsLabelling
        (Fin.snoc (α := fun _ ↦ Label) l₀ μ) ∧
      ∃ (hK' : IsToroidalCentre sB DB fZ DZ (K.comap h) d)
        (comap_K' : (K.comap h).comap actZ.smul.left =
          (K.comap h).comap (snd _ (Over.mk (fZ ≫ sB))).left)
        (comap_weightedSectionIdeal' : ∀ e : ℤ,
          (weightedSectionIdeal (K.comap h) d e).comap actZ.smul.left =
            (weightedSectionIdeal (K.comap h) d e).comap (snd _ (Over.mk (fZ ≫ sB))).left)
        (Z' : Scheme.{u}) (σ' : Z' ⟶ Z) (s' : Γ(Z', ⊤))
        (actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X
          (Over.mk ((σ' ≫ fZ) ≫ sB)))
        (isCobordantBlowup' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ' ≫ fZ ≫ sB)),
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (X := Over.mk (σ' ≫ fZ ≫ sB)) =
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actZ'.smul ∧
          IsCobordantBlowup (fZ ≫ sB) (K.comap h) d σ' s')
        (smul_comp_σ' : actZ'.smul.left ≫ σ' =
          ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
            actZ.smul).left)
        (smul_s' : actZ'.smul.left.appTop s' =
          (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
              ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
            (snd _ (Over.mk ((σ' ≫ fZ) ≫ sB))).left.appTop s')
        (hZ' : IsLogSmoothOver sB DB (σ' ≫ fZ)
          (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
        (hactZ' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X sB
            (σ' ≫ fZ)
          (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
        (h' : Z' ⟶ V'),
        h' ≫ σV = σ' ≫ h ∧ h'.appTop sV = s' ∧
        IsReducedPullback g
          (CobordantSequence.snoc S₀ K d hK comap_K comap_weightedSectionIdeal σV sV actV'
            isCobordantBlowup smul_comp_σ smul_s hV' hactV')
          (Fin.snoc (α := fun _ ↦ Label) l₀ μ)
          (CobordantSequence.snoc S' (K.comap h) d hK' comap_K' comap_weightedSectionIdeal' σ'
            s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ' hactZ')
          (Fin.snoc (α := fun _ ↦ Label) l' μ) h' := by
  have hV := seq_isLogSmoothOver' S₀
  have hact := seq_isLogAction' S₀
  obtain ⟨V', σV, sV, instG, hσ⟩ := IsToroidalCentre.exists_isCobordantBlowup hV hK
  haveI := smooth_tor_hom' (k := k) n
  obtain ⟨actV', hres, smul_comp_σ, smul_s, hactV'⟩ :=
    exists_lifted_aux (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n) hσ hact
      comap_weightedSectionIdeal
  have hV' := hσ.isLogSmoothOver hV hK
  obtain ⟨hK', comap_K', comap_wsI'⟩ := H.isToroidalCentre_comap_of_smooth hK comap_K
  have hZ := seq_isLogSmoothOver' S'
  have hactZ := seq_isLogAction' S'
  obtain ⟨Z', σ', s', instG', hσ'⟩ := IsToroidalCentre.exists_isCobordantBlowup hZ hK'
  haveI := smooth_tor_hom' (k := k) m
  obtain ⟨actZ', hres', smul_comp_σ', smul_s', hactZ'⟩ :=
    exists_lifted_aux (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k m) hσ' hactZ comap_wsI'
  have hZ' := hσ'.isLogSmoothOver hZ hK'
  obtain ⟨h', h1, h2⟩ := exists_induced_map hK.pos hσ hσ'
  have hKtop : K ≠ ⊤ := fun hK0 => comap_ne_top (by rw [hK0, Scheme.IdealSheafData.comap_top])
  refine ⟨V', σV, sV, actV', ⟨instG, hres, hσ⟩, smul_comp_σ, smul_s, hV', hactV',
    CobordantSequence.IsLabelling.snoc hl hKtop μ hμ, hK', comap_K', comap_wsI', Z', σ', s',
    actZ', ⟨instG', hres', hσ'⟩, smul_comp_σ', smul_s', hZ', hactZ', h', h1, h2, ?_⟩
  exact CobordantSequence.IsReducedPullback.keep H comap_ne_top μ h' h1 h2

end MMP

end
