module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux

/-!
# Equivariant values under equivariant isomorphisms

Let `𝓕` be an order reduction functor on `𝒞` (`IsLogOrderReductionFunctor`), let a torus `T` act
on log smooth `B`-schemes `(W, D_W, f)` and `(W', D_{W'}, f')` (`IsLogAction`), and let
`α : W' → W` be a `T`-equivariant isomorphism with `α⁻¹(D_W) = D_{W'}` and `f ∘ α = f'`. Let
`(ℐ', b)` be a marked ideal on `W` with `b ≥ 1` and `ℐ'` `T`-stable. If the equivariant value
`𝓕^T(W, ℐ', b)` (`equivariantValue`) is a labelled cobordant sequence `τ`, then `𝓕^T(W', α^*ℐ', b)`
is the reduced pullback `α^*τ` (`CobordantSequence.IsReducedPullback`).

The slice charts of `W'` are the `α⁻¹ ∘ ρ` for the slice charts `ρ` of `W`, with the same
restricted marked ideals `ℐ'_ρ` and hence the same values `τ_ρ`; and `α^*`, `(α⁻¹)^*` are mutually
inverse on labelled sequences, so the characterisation of the equivariant value transports along
`α`.

## Main results

* `equivariantValue_comap_eq_some_of_isIso`: under the hypotheses above, the equivariant value
  at `(W', α^*ℐ', b)` is a labelled sequence `(S', l')` which equals, as a labelled sequence, a
  reduced pullback of `(S, l) = τ` along `α`.

## Implementation notes

* The acting object is an arbitrary monoid object `G` of `Over (Spec k)`, as in `equivariantValue`;
  in [Włodarczyk] it is a split torus. The isomorphism `α` is a morphism of `k`-schemes
  `Over.mk (f' ≫ sB) ⟶ Over.mk (f ≫ sB)`, and its `G`-equivariance is
  `CategoryTheory.IsModHom G α`.
* Pulled-back ideals are `Scheme.IdealSheafData.comap`, so `α^*(ℐ', b) = ⟨ℐ'.comap α, b⟩`, and
  `T`-stability of `ℐ'` is `ℐ'.comap act = ℐ'.comap pr`.
* Cobordant blow-ups, hence reduced pullbacks and the value of `equivariantValue`, are determined
  only up to isomorphism. The equality `𝓕^T(W', α^*ℐ', b) = α^*τ` is therefore that the value is
  some labelled sequence `(S', l')` and some reduced pullback `(S₁, l₁)` of `τ` along `α` equals
  `(S', l')` as a labelled sequence: same length and labels and, recursively, the same ideals of
  sections `J_e(K_i, d_i)` (`weightedSectionIdeal`) on stages identified by isomorphisms over the
  previous ones matching the exceptional coordinates. This is the equality used in
  `equivariantValue`, written out by the recursor of `CobordantSequence`.
* [Włodarczyk] works over `ℂ`; here the base field is any field of characteristic zero.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace EvIso

private noncomputable abbrev TorK (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The equality of labelled sequences of the definition of the equivariant value, with the
comparison morphism `φ` made explicit. -/
private abbrev EqPay {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) : Prop :=
  CobordantSequence.rec
    (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
      ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
        (act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB)))
        (t₂ : Fin n₂ → Γ(X₂, ⊤)),
        CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop)
    (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
      CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W₀) → Prop)
        (fun _ φ ↦ φ = 𝟙 W₀)
        (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
    (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
      CobordantSequence.rec
        (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ ↦ False)
        (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
          l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
          ∃ φ₀ : X₂₀ ⟶ X₁₀,
            ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
            (∀ e : ℤ,
              (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
            IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
        S₂ l₂ φ)
    S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ

section

variable {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}

private theorem EqPay.refl {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f₀ D₀ n X fX DX act t) :
    ∀ l : Fin n → Label, EqPay S l S l (𝟙 X) := by
  induction S with
  | nil hW => intro l; exact rfl
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l
    refine ⟨rfl, 𝟙 _, ih _, fun e => ?_, inferInstance, by simp, by simp⟩
    rw [Scheme.IdealSheafData.comap_id]

private theorem EqPay.isIso {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B}
    {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) {l₁ : Fin n₁ → Label}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) {l₂ : Fin n₂ → Label}
    {φ : X₂ ⟶ X₁} (h : EqPay S₁ l₁ S₂ l₂ φ) : IsIso φ := by
  cases S₁ with
  | nil hW =>
    cases S₂ with
    | nil hW' =>
      have : φ = 𝟙 W₀ := h
      subst this; infer_instance
    | snoc => exact h.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' =>
    cases S₂ with
    | nil hW' => exact h.elim
    | snoc S₀' K' d' hK' cK' cJ' σ' s' act'' hCB' hσ' hs' hX'' hact'' =>
      exact h.2.choose_spec.2.2.1

private theorem EqPay.trans {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B}
    {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) :
    ∀ {l₁ : Fin n₁ → Label}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂} {l₂ : Fin n₂ → Label}
    {n₃ : ℕ} {X₃ : Scheme.{u}} {fX₃ : X₃ ⟶ B} {DX₃ : X₃.IdealSheafData}
    {act₃ : ModObj (TorK k n₃).X (Over.mk (fX₃ ≫ sB))} {t₃ : Fin n₃ → Γ(X₃, ⊤)}
    {S₃ : CobordantSequence sB DB f₀ D₀ n₃ X₃ fX₃ DX₃ act₃ t₃} {l₃ : Fin n₃ → Label}
    {φ₁₂ : X₂ ⟶ X₁} {φ₂₃ : X₃ ⟶ X₂},
    EqPay S₁ l₁ S₂ l₂ φ₁₂ → EqPay S₂ l₂ S₃ l₃ φ₂₃ → EqPay S₁ l₁ S₃ l₃ (φ₂₃ ≫ φ₁₂) := by
  induction S₁ with
  | nil hW =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ n₃ X₃ fX₃ DX₃ act₃ t₃ S₃ l₃ φ₁₂ φ₂₃ h₁ h₂
    cases S₂ with
    | nil hW' =>
      cases S₃ with
      | nil hW'' =>
        have e1 : φ₁₂ = 𝟙 W₀ := h₁
        have e2 : φ₂₃ = 𝟙 W₀ := h₂
        subst e1 e2
        show _ = _
        simp
      | snoc => exact h₂.elim
    | snoc => exact h₁.elim
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ n₃ X₃ fX₃ DX₃ act₃ t₃ S₃ l₃ φ₁₂ φ₂₃ h₁ h₂
    cases S₂ with
    | nil hW' => exact h₁.elim
    | snoc S₀' K' d' hK' cK' cJ' σ' s' act'' hCB' hσ' hs' hX'' hact'' =>
      cases S₃ with
      | nil hW'' => exact h₂.elim
      | snoc S₀'' K'' d'' hK'' cK'' cJ'' σ'' s'' act''' hCB'' hσ'' hs'' hX''' hact''' =>
        obtain ⟨hl1, φ₀, hφ₀, hJ, hiso, hσφ, hsφ⟩ := h₁
        obtain ⟨hl2, ψ₀, hψ₀, hJ', hiso', hσψ, hsψ⟩ := h₂
        refine ⟨hl1.trans hl2, ψ₀ ≫ φ₀, ih hφ₀ hψ₀, fun e => ?_, ?_, ?_, ?_⟩
        · rw [Scheme.IdealSheafData.comap_comp, hJ e, hJ' e]
        · haveI := hiso; haveI := hiso'; infer_instance
        · rw [Category.assoc, hσφ, ← Category.assoc, hσψ, Category.assoc]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsφ, hsψ]

end

section InducedMap

open CategoryTheory.Limits

private theorem restrict_comp_isoSpec_iff {X X' Z Z' : Scheme.{u}} (h : Z ⟶ X) (σ : X' ⟶ X)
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

private theorem coeff_C_mul_T' {R : Type*} [CommRing R] (a : R) (n m : ℤ) :
    (C a * T n : R[T;T⁻¹]).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

private theorem mapRingHom_C_mul_T' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a * T n : R[T;T⁻¹]) = C (f a) * T n := by
  apply LaurentPolynomial.ext
  intro m
  rw [AddMonoidAlgebra.coeff_mapRingHom, coeff_C_mul_T', coeff_C_mul_T']
  split_ifs <;> simp

private theorem mapRingHom_T' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (T n : R[T;T⁻¹]) = T n := by
  have := mapRingHom_C_mul_T' f 1 n
  simpa using this

private theorem mapRingHom_C' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a : R[T;T⁻¹]) = C (f a) := by
  have := mapRingHom_C_mul_T' f a 0
  simpa using this

private theorem comm_of_coe {R R₁ : CommRingCat.{u}} (f : R ⟶ R₁)
    (A : Subalgebra R R[T;T⁻¹]) (A₁ : Subalgebra R₁ R₁[T;T⁻¹]) (φ : A →+* A₁)
    (hφ : ∀ a : A, (φ a : R₁[T;T⁻¹]) = AddMonoidAlgebra.mapRingHom ℤ f.hom a) :
    CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom φ =
      f ≫ CommRingCat.ofHom (algebraMap R₁ A₁) := by
  refine CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext ?_)
  change ((φ (algebraMap R A c) : A₁) : R₁[T;T⁻¹]) = C (f.hom c)
  rw [hφ]
  exact mapRingHom_C' _ c

private theorem comp_spec_appTop {R R₁ : Type u} [CommRing R] [CommRing R₁] {V : Scheme.{u}}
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

private theorem mem_zeroLocus_spec_iff {R : CommRingCat.{u}} (S : Set R) (q : Spec R) :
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

private theorem range_comp_subset {V W : Scheme.{u}} {R R₁ : CommRingCat.{u}} (j : W ⟶ Spec R)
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

private theorem topIso_ι_appTop {Z : Scheme.{u}} (V : Z.Opens) (a : Γ(Z, ⊤)) :
    V.topIso.hom (V.ι.appTop a) = (a |_ V) := by
  rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
  exact (TopCat.Presheaf.restrict_restrict ..)

private theorem exists_lift_of_chart {X X' Z Z' : Scheme.{u}} (h : Z ⟶ X) (σ : X' ⟶ X)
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

private theorem exists_local_map {k : Type u} [Field k]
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

/-- A cobordant blow-up depends only on the ideals of sections of its centre. -/
private theorem isCobordantBlowup_of_sections_eq {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) {K K' : W.IdealSheafData} {d d' : ℕ} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hJ : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e)
    (h : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d' σ s := by
  have hR : ∀ U : W.affineOpens, weightedReesAlgebra K d U = weightedReesAlgebra K' d' U := by
    intro U
    refine Submodule.ext fun g => ?_
    change (∀ e : ℤ, _ ∈ _) ↔ (∀ e : ℤ, _ ∈ _)
    simp only [hJ]
  refine ⟨h.smul_comp, fun U => ?_⟩
  have := h.exists_chart U
  have hV : weightedReesVertexIdeal K d U = weightedReesVertexIdeal K' d' U := by
    unfold weightedReesVertexIdeal
    rw [hR U]
  rw [hR U, hV] at this
  exact this

private theorem blowup_map_exists {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {h : Z ⟶ X} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hd : 0 < d) (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (hJ : ∀ e : ℤ, weightedSectionIdeal L d' e = weightedSectionIdeal (K.comap h) d e) :
    ∃ h' : Z' ⟶ X', h' ≫ σ = σ' ≫ h ∧ h'.appTop s = s' :=
  exists_induced_map hd hσ (isCobordantBlowup_of_sections_eq pZ σ' s' hJ hσ')

private theorem blowup_map_unique' {k : Type u} [Field k]
    {X X' Z Z' Y : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (a : Y ⟶ Z') [Flat a] {u v : Y ⟶ X'} (huv : u ≫ σ = v ≫ σ)
    (hu : u.appTop s = a.appTop s') (hv : v.appTop s = a.appTop s') : u = v := by
  refine hσ.hom_ext_of_isSMulRegular huv (hu.trans hv.symm) fun O => ?_
  rw [hu]
  exact (isRegular_iff_mem_nonZeroDivisors.2 (hσ'.appLE_mem_nonZeroDivisors a O)).left

private theorem blowup_map_unique {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    {u v : Z' ⟶ X'} (huv : u ≫ σ = v ≫ σ) (hu : u.appTop s = s') (hv : v.appTop s = s') :
    u = v :=
  blowup_map_unique' hσ hσ' (𝟙 Z') huv (by rw [hu]; simp) (by rw [hv]; simp)

private theorem blowup_map_unique_one {k : Type u} [Field k]
    {X X' Z : Scheme.{u}} {pX : X ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    {u v : Z ⟶ X'} (huv : u ≫ σ = v ≫ σ) (hu : u.appTop s = 1) (hv : v.appTop s = 1) :
    u = v := by
  refine hσ.hom_ext_of_isSMulRegular huv (hu.trans hv.symm) fun O => ?_
  rw [hu]
  have h1 : ((1 : Γ(Z, ⊤)) |_ O) = 1 := map_one _
  rw [h1]
  exact (isRegular_one : IsRegular (1 : Γ(Z, O))).left

private theorem blowup_isIso_of_maps {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (ψ₀ : Z ⟶ X) [IsIso ψ₀] (ψ : Z' ⟶ X') (ψ' : X' ⟶ Z')
    (h1 : ψ ≫ σ = σ' ≫ ψ₀) (h2 : ψ' ≫ σ' = σ ≫ inv ψ₀)
    (s1 : ψ.appTop s = s') (s2 : ψ'.appTop s' = s) : IsIso ψ := by
  refine ⟨ψ', ?_, ?_⟩
  · refine blowup_map_unique hσ' hσ' (u := ψ ≫ ψ') (v := 𝟙 Z') ?_ ?_ ?_
    · rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc]; simp
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, s2, s1]
    · simp
  · refine blowup_map_unique hσ hσ (u := ψ' ≫ ψ) (v := 𝟙 X') ?_ ?_ ?_
    · rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]; simp
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, s1, s2]
    · simp

private theorem comap_eq_top_iff_of_isIso {X Y : Scheme.{u}} (ψ : Y ⟶ X) [IsIso ψ]
    (I : X.IdealSheafData) : I.comap ψ = ⊤ ↔ I = ⊤ := by
  constructor
  · intro h
    have : (I.comap ψ).comap (inv ψ) = I := by
      rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← this, h, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [h, Scheme.IdealSheafData.comap_top]

private theorem sec_aux {X₁ X₂ Z₁ Z₂ : Scheme.{u}} {K₁ : X₁.IdealSheafData}
    {K₂ : X₂.IdealSheafData} {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (φ₀ : X₂ ⟶ X₁)
    [IsIso φ₀]
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e)
    (h₁ : Z₁ ⟶ X₁) (h₂ : Z₂ ⟶ X₂) (ψ₀ : Z₂ ⟶ Z₁) [IsIso ψ₀] (hc : ψ₀ ≫ h₁ = h₂ ≫ φ₀) :
    (∀ e : ℤ, weightedSectionIdeal (K₂.comap h₂) d₂ e =
      weightedSectionIdeal ((K₁.comap h₁).comap ψ₀) d₁ e) ∧
    (K₂.comap h₂ = ⊤ ↔ K₁.comap h₁ = ⊤) := by
  have hJ' : ∀ e : ℤ, weightedSectionIdeal K₂ d₂ e = weightedSectionIdeal (K₁.comap φ₀) d₁ e := by
    intro e
    rw [weightedSectionIdeal_comap_of_smooth φ₀ K₁ hd₁ e, hJ e]
  obtain ⟨h1, h2⟩ := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq h₂ hd₂ hd₁ hJ'
  have hK : (K₁.comap φ₀).comap h₂ = (K₁.comap h₁).comap ψ₀ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hc]
  rw [hK] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  exact comap_eq_top_iff_of_isIso ψ₀ _

private theorem sec_inv {X Z : Scheme.{u}} {K : X.IdealSheafData} {L : Z.IdealSheafData}
    {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (ψ₀ : Z ⟶ X) [IsIso ψ₀]
    (hJ : ∀ e : ℤ, weightedSectionIdeal L d' e = weightedSectionIdeal (K.comap ψ₀) d e) :
    ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal (L.comap (inv ψ₀)) d' e := by
  intro e
  rw [weightedSectionIdeal_comap_of_smooth (inv ψ₀) L hd' e, hJ e,
    weightedSectionIdeal_comap_of_smooth ψ₀ K hd e, ← Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]

end InducedMap

section RP

open CobordantSequence

variable {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData}

/-- Reduced pullbacks respect the equality of labelled sequences: if `(S₁, l₁) = (S₂, l₂)` via
`φ`, the reduced pullbacks of the two along `g` are equal via an isomorphism `ψ` compatible with
the last morphisms. -/
private theorem rp_aux (g : Y ⟶ W)
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    {S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁} {l₁ : Fin n₁ → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB))} {tZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A₁ : CobordantSequence sB DB fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ tZ₁} {lA₁ : Fin m₁ → Label}
    {h₁ : Z₁ ⟶ X₁}
    (H₁ : IsReducedPullback g S₁ l₁ A₁ lA₁ h₁) :
    ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂} {l₂ : Fin n₂ → Label}
    {φ : X₂ ⟶ X₁}
    {m₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (TorK k m₂).X (Over.mk (fZ₂ ≫ sB))} {tZ₂ : Fin m₂ → Γ(Z₂, ⊤)}
    {A₂ : CobordantSequence sB DB fY DY m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂} {lA₂ : Fin m₂ → Label}
    {h₂ : Z₂ ⟶ X₂},
    EqPay S₁ l₁ S₂ l₂ φ → IsReducedPullback g S₂ l₂ A₂ lA₂ h₂ →
    ∃ ψ : Z₂ ⟶ Z₁, IsIso ψ ∧ EqPay A₁ lA₁ A₂ lA₂ ψ ∧ ψ ≫ h₁ = h₂ ≫ φ := by
  induction H₁ with
  | nil hW hY =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil hW' hY' =>
      have e : φ = 𝟙 W := hE
      subst e
      refine ⟨𝟙 _, inferInstance, ?_, by simp⟩
      exact rfl
    | keep => exact hE.elim
    | delete => exact hE.elim
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil => exact hE.elim
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqPay.isIso S₁ S₂ hφ₀
      have hd₁ := hK₁.pos
      have hd₂ := hK₂.pos
      obtain ⟨hJ', -⟩ := sec_aux hd₁ hd₂ φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      obtain ⟨i₂, -, hb₂⟩ := hCB₂
      obtain ⟨j₁, -, hbA₁⟩ := hCB₁'
      obtain ⟨j₂, -, hbA₂⟩ := hCB₂'
      obtain ⟨ψ, hψσ, hψs⟩ := blowup_map_exists hd₁ hbA₁ hbA₂ hJ'
      obtain ⟨ψ', hψ'σ, hψ's⟩ := blowup_map_exists hd₂ hbA₂ hbA₁ (sec_inv hd₁ hd₂ ψ₀ hJ')
      have hψiso : IsIso ψ := blowup_isIso_of_maps hbA₁ hbA₂ ψ₀ ψ ψ' hψσ hψ'σ hψs hψ's
      refine ⟨ψ, hψiso, ⟨?_, ψ₀, ?_, fun e => ?_, hψiso, hψσ, hψs⟩, ?_⟩
      · simp only [Fin.snoc_last] at hl ⊢
        exact hl
      · rw [Fin.init_snoc, Fin.init_snoc]; exact hEψ₀
      · rw [← weightedSectionIdeal_comap_of_smooth ψ₀ _ hd₁ e]
        exact (hJ' e).symm
      · refine blowup_map_unique hb₁ hbA₂ (u := ψ ≫ h₁') (v := h₂' ≫ φ) ?_ ?_ ?_
        · calc (ψ ≫ h₁') ≫ σ₁ = ψ ≫ σ₁' ≫ h₁ := by rw [Category.assoc, comp₁]
            _ = σ₂' ≫ ψ₀ ≫ h₁ := by rw [← Category.assoc, hψσ, Category.assoc]
            _ = σ₂' ≫ h₂ ≫ φ₀ := by rw [hcψ₀]
            _ = (σ₂' ≫ h₂) ≫ φ₀ := (Category.assoc _ _ _).symm
            _ = (h₂' ≫ σ₂) ≫ φ₀ := by rw [comp₂]
            _ = h₂' ≫ φ ≫ σ₁ := by rw [Category.assoc, hσφ]
            _ = (h₂' ≫ φ) ≫ σ₁ := (Category.assoc _ _ _).symm
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, hψs]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsφ, app₂]
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqPay.isIso S₁ S₂ hφ₀
      obtain ⟨-, htop⟩ := sec_aux hK₁.pos hK₂.pos φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      exact absurd (htop.1 htop₂) hne₁
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ h₂' hE H₂
    cases H₂ with
    | nil => exact hE.elim
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      haveI := hφiso
      haveI := hψ₀
      haveI : IsIso φ₀ := EqPay.isIso S₁ S₂ hφ₀
      obtain ⟨-, htop⟩ := sec_aux hK₁.pos hK₂.pos φ₀ hJ h₁ h₂ ψ₀ hcψ₀
      exact absurd (htop.2 htop₁) hne₂
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      obtain ⟨hl, φ₀, hφ₀, hJ, hφiso, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc, Fin.init_snoc] at hφ₀
      obtain ⟨ψ₀, hψ₀, hEψ₀, hcψ₀⟩ := ih hφ₀ H₂
      refine ⟨ψ₀, hψ₀, hEψ₀, ?_⟩
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      refine blowup_map_unique_one hb₁ (u := ψ₀ ≫ h₁') (v := h₂' ≫ φ) ?_ ?_ ?_
      · calc (ψ₀ ≫ h₁') ≫ σ₁ = ψ₀ ≫ h₁ := by rw [Category.assoc, comp₁]
          _ = h₂ ≫ φ₀ := hcψ₀
          _ = (h₂' ≫ σ₂) ≫ φ₀ := by rw [comp₂]
          _ = h₂' ≫ φ ≫ σ₁ := by rw [Category.assoc, hσφ]
          _ = (h₂' ≫ φ) ≫ σ₁ := (Category.assoc _ _ _).symm
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, map_one]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsφ, app₂]

/-- The constructor `keep` of the reduced pullback, with the extended centre `K.comap h` replaced
by any ideal `K'` equal to it. -/
private theorem keep' {g : Y ⟶ W}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s₀}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))}
    {t₀ : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t₀}
    {l' : Fin m → Label} {h : Z ⟶ X}
    {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
    {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
    {comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
    {X' : Scheme.{u}} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {act' : ModObj (TorK k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))}
    {isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ fX ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
      IsCobordantBlowup (fX ≫ sB) K d σ s}
    {smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left}
    {smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
    {hX' : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    {hact' : IsLogAction (TorK k (n + 1)).X sB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    (K' : Z.IdealSheafData) (eK : K' = K.comap h)
    {hK' : IsToroidalCentre sB DB fZ DZ K' d}
    {comap_K' : K'.comap actZ.smul.left = K'.comap (snd _ (Over.mk (fZ ≫ sB))).left}
    {comap_weightedSectionIdeal' : ∀ e : ℤ,
      (weightedSectionIdeal K' d e).comap actZ.smul.left =
        (weightedSectionIdeal K' d e).comap (snd _ (Over.mk (fZ ≫ sB))).left}
    {Z' : Scheme.{u}} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    {actZ' : ModObj (TorK k (m + 1)).X (Over.mk ((σ' ≫ fZ) ≫ sB))}
    {isCobordantBlowup' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ fZ ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ' ≫ fZ ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actZ'.smul ∧
      IsCobordantBlowup (fZ ≫ sB) K' d σ' s'}
    {smul_comp_σ' : actZ'.smul.left ≫ σ' =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
        actZ.smul).left}
    {smul_s' : actZ'.smul.left.appTop s' =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ' ≫ fZ) ≫ sB))).left.appTop s'}
    {hZ' : IsLogSmoothOver sB DB (σ' ≫ fZ)
      (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    {hactZ' : IsLogAction (TorK k (m + 1)).X sB (σ' ≫ fZ)
      (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    (H : IsReducedPullback g S l S' l' h) (comap_ne_top : K' ≠ ⊤) (μ : Label)
    (h' : Z' ⟶ X') (comp_σ : h' ≫ σ = σ' ≫ h) (appTop_s : h'.appTop s = s') :
    IsReducedPullback g
      (.snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' isCobordantBlowup
        smul_comp_σ smul_s hX' hact')
      (Fin.snoc (α := fun _ ↦ Label) l μ)
      (.snoc S' K' d hK' comap_K' comap_weightedSectionIdeal' σ' s' actZ'
        isCobordantBlowup' smul_comp_σ' smul_s' hZ' hactZ')
      (Fin.snoc (α := fun _ ↦ Label) l' μ) h' := by
  subst eK
  exact .keep H comap_ne_top μ h' comp_σ appTop_s

/-- The reduced pullback of a labelled sequence along the identity is the sequence itself. -/
private theorem rp_self {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act t} {l : Fin n → Label}
    (hl : S.IsLabelling l) : IsReducedPullback (𝟙 W) S l S l (𝟙 X) := by
  induction hl with
  | nil hW => exact .nil hW hW
  | @snoc n X fX DX act s₀ S K d hK cK cJ X' σ s act' hCB hσc hsm hX hact l h hne μ hμ ih =>
    exact keep' (g := 𝟙 W) (h := 𝟙 X) K (Scheme.IdealSheafData.comap_id K).symm ih hne μ
      (𝟙 X') (by simp) (by simp)

/-- The labelling condition, written by recursion on the sequence. -/
private abbrev LabelOK {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act t) : (Fin n → Label) → Prop :=
  CobordantSequence.rec (motive := fun n _ _ _ _ _ _ ↦ (Fin n → Label) → Prop)
    (fun _ _ ↦ True)
    (fun {n _ _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih L ↦
      ∃ (l : Fin n → Label) (μ : Label), L = Fin.snoc l μ ∧ ih l ∧ K ≠ ⊤ ∧ ∀ i, μ < l i) S

private theorem labelOK_of_isLabelling {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act t} {l : Fin n → Label}
    (hl : S.IsLabelling l) : LabelOK S l := by
  induction hl with
  | nil hW => exact trivial
  | snoc h hne μ hμ ih => exact ⟨_, μ, rfl, ih, hne, hμ⟩

private theorem isLabelling_of_labelOK {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act t) :
    ∀ {l : Fin n → Label}, LabelOK S l → S.IsLabelling l := by
  induction S with
  | nil hW =>
    intro l _
    have : l = Fin.elim0 := Subsingleton.elim _ _
    subst this
    exact .nil hW
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    intro l hOK
    obtain ⟨l₀, μ, rfl, h₀, hne, hμ⟩ := hOK
    exact .snoc (ih h₀) hne μ hμ

/-- The reduced pullback of a labelled sequence is labelled. -/
private theorem rp_labelOK {g : Y ⟶ W}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    {S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁} {l₁ : Fin n₁ → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB))} {tZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A₁ : CobordantSequence sB DB fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ tZ₁} {lA₁ : Fin m₁ → Label}
    {h₁ : Z₁ ⟶ X₁}
    (H₁ : IsReducedPullback g S₁ l₁ A₁ lA₁ h₁) :
    LabelOK S₁ l₁ → LabelOK A₁ lA₁ ∧ ∀ i, ∃ j, lA₁ i = l₁ j := by
  induction H₁ with
  | nil hW hY => intro _; exact ⟨trivial, fun i => i.elim0⟩
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro hOK
    obtain ⟨l₁', μ', he, hok, hne, hlt⟩ := hOK
    obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 he
    obtain ⟨hA, hv⟩ := ih hok
    refine ⟨⟨lA₁, μ₁, rfl, hA, hne₁, fun i => ?_⟩, fun i => ?_⟩
    · obtain ⟨j, hj⟩ := hv i
      rw [hj]; exact hlt j
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · exact ⟨Fin.last _, by simp⟩
      · obtain ⟨j, hj⟩ := hv i
        exact ⟨j.castSucc, by simp [hj]⟩
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro hOK
    obtain ⟨l₁', μ', he, hok, hne, hlt⟩ := hOK
    obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 he
    obtain ⟨hA, hv⟩ := ih hok
    refine ⟨hA, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hv i
    exact ⟨j.castSucc, by simp [hj]⟩

private theorem seq_base_isLogSmoothOver {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act t) : IsLogSmoothOver sB DB f DW := by
  induction S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- The reduced pullback along a smooth morphism, with the base data given up to equality. -/
private theorem exists_rp_cast [CharZero k] (g : Y ⟶ W) [Smooth g]
    (hf : g ≫ f = fY) (hD : (DW.comap g).radical = DY)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {t : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act t) (l : Fin n → Label) :
    ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))) (tZ : Fin m → Γ(Z, ⊤))
      (A : CobordantSequence sB DB fY DY m Z fZ DZ actZ tZ) (lA : Fin m → Label) (h : Z ⟶ X),
      IsReducedPullback g S l A lA h := by
  subst hf hD
  exact CobordantSequence.exists_isReducedPullback_of_smooth S l g

private theorem radical_eq_of_isReduced {W : Scheme.{u}} {D : W.IdealSheafData}
    (hred : IsReduced D.subscheme) : D.radical = D := by
  have := Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq hred
    (𝟙 W)
  simpa using this

end RP

section EV

/-- A labelled cobordant sequence on `(W, D_W, f)`, as the output of `F`. -/
private abbrev LSeq (k : Type u) [Field k] {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :=
  Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))) (s : Fin m → Γ(X, ⊤)),
    {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) // p.1.IsLabelling p.2}

/-- The type of assignments `F` sending a marked ideal on a log smooth `B`-scheme `(W, D_W, f)` to
an optional labelled cobordant sequence on it. -/
private abbrev FT (k : Type u) [Field k] :=
  ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData), MarkedIdeal W → Option (LSeq k sB DB f DW)

/-- The class `𝒞_n` / `𝒞_n^max`. -/
private abbrev CCl {k : Type u} [Field k] (n : ℤ) (maxOrder : Bool) {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) {W₀ : Scheme.{u}} (f₀ : W₀ ⟶ B)
    (D₀ : W₀.IdealSheafData) (𝔟 : MarkedIdeal W₀) : Prop :=
  IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f₀ D₀ ∧
    (∀ (w : _) (c : ToroidalChartOverBase sB DB f₀ D₀ w), (c.relativeLogDimension : ℤ) ≤ n) ∧
    1 ≤ 𝔟.m ∧ (maxOrder = true → 𝔟.HasMaximalLogOrder f₀ D₀)

/-- The restriction `(ι^* g^* ℐ', b)` of a marked ideal to a slice with structure morphism `fS`
and chart `g`. -/
private noncomputable abbrev IRho' {k : Type u} [Field k] {B W S₀ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {G : Over (Spec (.of k))} [MonObj G] (I : W.IdealSheafData)
    (m : ℕ) (fS : S₀ ⟶ B) (g : (G ⊗ Over.mk (fS ≫ sB)).left ⟶ W) : MarkedIdeal S₀ :=
  ⟨(I.comap g).comap
    (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (fS ≫ sB) ⟶ G ⊗ Over.mk (fS ≫ sB)).left, m⟩

/-- The restriction `(ι^* ρ^* ℐ', b)` of a marked ideal to a slice. -/
private noncomputable abbrev IRho {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {G : Over (Spec (.of k))} [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
    (ρ : SliceChart G sB DB f DW) (𝔞 : MarkedIdeal W) : MarkedIdeal ρ.S :=
  IRho' (sB := sB) (G := G) 𝔞.I 𝔞.m ρ.fS ρ.ρ.left

/-- Clause (i) of the equivariant value. -/
private abbrev ClauseI {k : Type u} [Field k] (n : ℤ) (maxOrder : Bool) (F : FT k)
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (G : Over (Spec (.of k))) [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
    (𝔞 : MarkedIdeal W) : Prop :=
  ∀ ρ : SliceChart G sB DB f DW,
    CCl n maxOrder sB DB ρ.fS ρ.DS (IRho ρ 𝔞) ∧ F sB DB ρ.fS ρ.DS (IRho ρ 𝔞) ≠ none

/-- The condition `ρ^*τ = pr_S^*τ_ρ` for every slice chart `ρ`. -/
private noncomputable def PPred {k : Type u} [Field k] (F : FT k) {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (G : Over (Spec (.of k))) [MonObj G] [ModObj G (Over.mk (f ≫ sB))] (𝔞 : MarkedIdeal W)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {s : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act s) (l : Fin m → Label) : Prop :=
  ∀ (ρ : SliceChart G sB DB f DW)
    {m' : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (TorK k m').X (Over.mk (fXτ ≫ sB))}
    {sτ : Fin m' → Γ(Xτ, ⊤)}
    (τ : CobordantSequence sB DB ρ.fS ρ.DS m' Xτ fXτ DXτ actτ sτ)
    (lτ : Fin m' → Label) (hτ : τ.IsLabelling lτ),
    F sB DB ρ.fS ρ.DS (IRho ρ 𝔞) = some ⟨m', Xτ, fXτ, DXτ, actτ, sτ, ⟨(τ, lτ), hτ⟩⟩ →
      ∃ (m₁ : ℕ) (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B) (DZ₁ : Z₁.IdealSheafData)
        (actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB)))
        (t₁ : Fin m₁ → Γ(Z₁, ⊤))
        (S₁ : CobordantSequence sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
          (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁)
        (l₁ : Fin m₁ → Label) (h₁ : Z₁ ⟶ X)
        (m₂ : ℕ) (Z₂ : Scheme.{u}) (fZ₂ : Z₂ ⟶ B) (DZ₂ : Z₂.IdealSheafData)
        (actZ₂ : ModObj (TorK k m₂).X (Over.mk (fZ₂ ≫ sB)))
        (t₂ : Fin m₂ → Γ(Z₂, ⊤))
        (S₂ : CobordantSequence sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
          (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) m₂ Z₂ fZ₂ DZ₂ actZ₂ t₂)
        (l₂ : Fin m₂ → Label) (h₂ : Z₂ ⟶ Xτ),
        S.IsReducedPullback ρ.ρ.left l S₁ l₁ h₁ ∧
        τ.IsReducedPullback (snd G (Over.mk (ρ.fS ≫ sB))).left lτ S₂ l₂ h₂ ∧
          ∃ φ : Z₂ ⟶ Z₁, EqPay S₁ l₁ S₂ l₂ φ

private theorem choose_eq_spec {α : Sort*} {p : α → Prop} (h : ∃ x, p x) (a : α)
    (ha : Classical.choose h = a) : p a := ha ▸ Classical.choose_spec h

/-- Unfolding the equivariant value: if it is the labelled sequence `(S, l)`, then clause (i)
holds, `(S, l)` satisfies the slice condition, and it is equal to every other sequence satisfying
it. -/
private theorem value_spec {k : Type u} [Field k] {n : ℤ} {maxOrder : Bool} {F : FT k}
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {G : Over (Spec (.of k))} [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
    {𝔞 : MarkedIdeal W} {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {s : Fin m → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW m X fX DX act s} {l : Fin m → Label} {hl : S.IsLabelling l}
    (hv : equivariantValue k n maxOrder F sB DB f DW G 𝔞 =
      some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩) :
    ClauseI n maxOrder F sB DB f DW G 𝔞 ∧ PPred F sB DB f DW G 𝔞 S l ∧
      ∀ {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
        {act' : ModObj (TorK k m').X (Over.mk (fX' ≫ sB))} {s' : Fin m' → Γ(X', ⊤)}
        (S' : CobordantSequence sB DB f DW m' X' fX' DX' act' s') (l' : Fin m' → Label)
        (hl' : S'.IsLabelling l'), PPred F sB DB f DW G 𝔞 S' l' →
          ∃ φ : X' ⟶ X, EqPay S l S' l' φ := by
  unfold equivariantValue at hv
  simp only [] at hv
  split at hv
  · rename_i hM
    obtain ⟨hC, hex⟩ := hM
    have h2 := choose_eq_spec hex _ (Option.some.inj hv)
    exact ⟨hC, h2.1, fun S' l' hl' hP => h2.2 ⟨_, _, _, _, _, _, ⟨(S', l'), hl'⟩⟩ hP⟩
  · cases hv

/-- The converse: if clause (i) holds and some labelled sequence satisfies the slice condition and
is equal to every other one, the equivariant value is a labelled sequence. -/
private theorem value_ex {k : Type u} [Field k] {n : ℤ} {maxOrder : Bool} {F : FT k}
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {G : Over (Spec (.of k))} [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
    {𝔞 : MarkedIdeal W} (hC : ClauseI n maxOrder F sB DB f DW G 𝔞)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {s : Fin m → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW m X fX DX act s} {l : Fin m → Label} {hl : S.IsLabelling l}
    (hP : PPred F sB DB f DW G 𝔞 S l)
    (hU : ∀ {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
        {act' : ModObj (TorK k m').X (Over.mk (fX' ≫ sB))} {s' : Fin m' → Γ(X', ⊤)}
        (S' : CobordantSequence sB DB f DW m' X' fX' DX' act' s') (l' : Fin m' → Label)
        (hl' : S'.IsLabelling l'), PPred F sB DB f DW G 𝔞 S' l' →
          ∃ φ : X' ⟶ X, EqPay S l S' l' φ) :
    ∃ X : LSeq k sB DB f DW, equivariantValue k n maxOrder F sB DB f DW G 𝔞 = some X := by
  unfold equivariantValue
  simp only []
  refine ⟨_, dif_pos ?_⟩
  exact ⟨hC, ⟨_, _, _, _, _, _, ⟨(S, l), hl⟩⟩, hP,
    fun τ' hP' => hU τ'.2.2.2.2.2.2.1.1 τ'.2.2.2.2.2.2.1.2 τ'.2.2.2.2.2.2.2 hP'⟩

/-- The slice charts of `W'` are the slice charts of `W` precomposed with the inverse of `α`. -/
private noncomputable def transportChart {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {f' : W' ⟶ B} {DW' : W'.IdealSheafData} {G : Over (Spec (.of k))} [MonObj G]
    [ModObj G (Over.mk (f ≫ sB))] [ModObj G (Over.mk (f' ≫ sB))]
    (α : Over.mk (f' ≫ sB) ⟶ Over.mk (f ≫ sB)) [IsIso α] [IsModHom G α]
    (hf : α.left ≫ f = f') (hD : DW.comap α.left = DW') (ρ' : SliceChart G sB DB f' DW') :
    SliceChart G sB DB f DW where
  S := ρ'.S
  fS := ρ'.fS
  DS := ρ'.DS
  isLogSmoothOver := ρ'.isLogSmoothOver
  ρ := ρ'.ρ ≫ α
  etale := by
    haveI := ρ'.etale
    haveI : IsIso α.left := inferInstance
    show Etale (ρ'.ρ.left ≫ α.left)
    infer_instance
  smul_comp := by
    have h2 : ModObj.smul (M := G) (X := Over.mk (f' ≫ sB)) ≫ α =
        (G ◁ α) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) :=
      IsModHom.smul_hom (A := G) (f := α)
    calc (α_ G G (Over.mk (ρ'.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ'.fS ≫ sB)) ≫ ρ'.ρ ≫ α
        = ((α_ G G (Over.mk (ρ'.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ'.fS ≫ sB)) ≫ ρ'.ρ) ≫
            α := by simp only [Category.assoc]
      _ = ((G ◁ ρ'.ρ) ≫ ModObj.smul (M := G) (X := Over.mk (f' ≫ sB))) ≫ α := by
        rw [ρ'.smul_comp]
      _ = (G ◁ ρ'.ρ) ≫ (G ◁ α) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) := by
        rw [Category.assoc, h2]
      _ = (G ◁ (ρ'.ρ ≫ α)) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) := by
        rw [MonoidalCategory.whiskerLeft_comp]; simp
  comp_eq := by
    show (ρ'.ρ.left ≫ α.left) ≫ f = _
    rw [Category.assoc, hf]
    exact ρ'.comp_eq
  comap_eq := by
    show DW.comap (ρ'.ρ.left ≫ α.left) = _
    rw [Scheme.IdealSheafData.comap_comp, hD]
    exact ρ'.comap_eq

private theorem IRho_transport {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {f' : W' ⟶ B} {DW' : W'.IdealSheafData} {G : Over (Spec (.of k))} [MonObj G]
    [ModObj G (Over.mk (f ≫ sB))] [ModObj G (Over.mk (f' ≫ sB))]
    (α : Over.mk (f' ≫ sB) ⟶ Over.mk (f ≫ sB)) [IsIso α] [IsModHom G α]
    (hf : α.left ≫ f = f') (hD : DW.comap α.left = DW') (𝔞 : MarkedIdeal W)
    (ρ' : SliceChart G sB DB f' DW') :
    IRho (transportChart α hf hD ρ') 𝔞 = IRho ρ' ⟨𝔞.I.comap α.left, 𝔞.m⟩ := by
  show IRho' (sB := sB) (G := G) 𝔞.I 𝔞.m ρ'.fS (ρ'.ρ.left ≫ α.left) =
    IRho' (sB := sB) (G := G) (𝔞.I.comap α.left) 𝔞.m ρ'.fS ρ'.ρ.left
  unfold IRho'
  rw [Scheme.IdealSheafData.comap_comp]

/-- The slice condition is transported along the reduced pullback along an equivariant
isomorphism. -/
private theorem transport_P {k : Type u} [Field k] [CharZero k] {F : FT k}
    {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {f' : W' ⟶ B} {DW' : W'.IdealSheafData} {G : Over (Spec (.of k))} [MonObj G]
    [ModObj G (Over.mk (f ≫ sB))] [ModObj G (Over.mk (f' ≫ sB))]
    (α : Over.mk (f' ≫ sB) ⟶ Over.mk (f ≫ sB)) [IsIso α] [IsModHom G α]
    (hf : α.left ≫ f = f') (hD : DW.comap α.left = DW') (𝔞 : MarkedIdeal W)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW m X fX DX act t} {l : Fin m → Label}
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB))} {t₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {S₁ : CobordantSequence sB DB f' DW' m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁} {l₁ : Fin m₁ → Label}
    {h₁ : Z₁ ⟶ X}
    (H : CobordantSequence.IsReducedPullback α.left S l S₁ l₁ h₁)
    (hP : PPred F sB DB f DW G 𝔞 S l) :
    PPred F sB DB f' DW' G ⟨𝔞.I.comap α.left, 𝔞.m⟩ S₁ l₁ := by
  intro ρ' m' Xτ fXτ DXτ actτ sτ τ lτ hlτ hF
  have hF' := (congrArg (F sB DB ρ'.fS ρ'.DS) (IRho_transport α hf hD 𝔞 ρ')).trans hF
  obtain ⟨m₁', Z₁', fZ₁', DZ₁', actZ₁', t₁', S₁', l₁', h₁', m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂,
    H₁, H₂, φ, hφ⟩ := hP (transportChart α hf hD ρ') τ lτ hlτ hF'
  have hlog := seq_base_isLogSmoothOver S₁'
  have hrad : (DW'.comap ρ'.ρ.left).radical = ρ'.DS.comap (snd G (Over.mk (ρ'.fS ≫ sB))).left := by
    rw [ρ'.comap_eq]
    exact radical_eq_of_isReduced hlog.isReduced
  obtain ⟨mC, ZC, fZC, DZC, actZC, tC, C, lC, hC, HC⟩ :=
    exists_rp_cast (ρ'.ρ.left) ρ'.comp_eq hrad S₁ l₁
  have HComp := CobordantSequence.IsReducedPullback.comp H HC
  obtain ⟨ψ, -, hψ, -⟩ := rp_aux _ HComp (EqPay.refl S l) H₁
  exact ⟨mC, ZC, fZC, DZC, actZC, tC, C, lC, hC, m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂, HC, H₂,
    φ ≫ ψ, EqPay.trans _ hψ hφ⟩

end EV

end EvIso

open EvIso

/-- **Equivariant values under equivariant isomorphisms.** Let `F` be an order reduction functor,
`G` a monoid `k`-scheme acting on the log smooth `B`-schemes `(W, D_W, f)` and `(W', D_{W'}, f')`,
and `α : W' ⟶ W` a `G`-equivariant isomorphism of `k`-schemes with `α⁻¹(D_W) = D_{W'}` and
`f ∘ α = f'`. Let `𝔞 = (ℐ', b)` be a marked ideal on `W` with `b ≥ 1` and `ℐ'` `G`-stable. If the
equivariant value `F^G(W, 𝔞)` is the labelled sequence `τ = (S, l)`, then `F^G(W', α^*𝔞)` is a
labelled sequence `(S', l')` equal, as a labelled sequence, to a reduced pullback `α^*τ`. -/
@[mmp "lem_tzn1_al_equivariant_value_iso"]
public theorem equivariantValue_comap_eq_some_of_isIso {k : Type u} [Field k] [CharZero k]
    {n : ℤ} {maxOrder : Bool}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B} {DW' : W'.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hW' : IsLogSmoothOver sB DB f' DW')
    {G : Over (Spec (.of k))} [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
    [ModObj G (Over.mk (f' ≫ sB))]
    (hact : IsLogAction G sB f DW) (hact' : IsLogAction G sB f' DW')
    -- the `G`-equivariant isomorphism `α : W' ⟶ W` over `B`, matching the boundaries
    (α : Over.mk (f' ≫ sB) ⟶ Over.mk (f ≫ sB)) [IsIso α] [IsModHom G α]
    (hf : α.left ≫ f = f') (hD : DW.comap α.left = DW')
    -- the marked ideal `(ℐ', b)` on `W`, with `b ≥ 1` and `ℐ'` `G`-stable
    {𝔞 : MarkedIdeal W} (h𝔞 : 1 ≤ 𝔞.m)
    (hstable : 𝔞.I.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      𝔞.I.comap (snd G (Over.mk (f ≫ sB))).left)
    -- the value `τ = F^G(W, ℐ', b)`, with labels `l`
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW m X fX DX act s}
    {l : Fin m → Label} {hl : S.IsLabelling l}
    (hτ : equivariantValue k n maxOrder F sB DB f DW G 𝔞 =
      some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩) :
    ∃ (m' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
      (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fX' ≫ sB)))
      (s' : Fin m' → Γ(X', ⊤)) (S' : CobordantSequence sB DB f' DW' m' X' fX' DX' act' s')
      (l' : Fin m' → Label) (hl' : S'.IsLabelling l'),
      equivariantValue k n maxOrder F sB DB f' DW' G ⟨𝔞.I.comap α.left, 𝔞.m⟩ =
        some ⟨m', X', fX', DX', act', s', ⟨(S', l'), hl'⟩⟩ ∧
      -- `F^G(W', α^*ℐ', b) = α^*τ`
      ∃ (m₁ : ℕ) (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B) (DZ₁ : Z₁.IdealSheafData)
        (actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
          (Over.mk (fZ₁ ≫ sB)))
        (t₁ : Fin m₁ → Γ(Z₁, ⊤)) (S₁ : CobordantSequence sB DB f' DW' m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁)
        (l₁ : Fin m₁ → Label) (h₁ : Z₁ ⟶ X) (φ : X' ⟶ Z₁),
        S.IsReducedPullback α.left l S₁ l₁ h₁ ∧
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB f' DW' n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
                (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W') → Prop)
              (fun _ φ ↦ φ = 𝟙 W')
              (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
          (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
            CobordantSequence.rec
              (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
              (fun _ _ _ ↦ False)
              (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
                l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
                ∃ φ₀ : X₂₀ ⟶ X₁₀,
                  ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
                  (∀ e : ℤ,
                    (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                  IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
              S₂ l₂ φ)
          S₁ l₁ m' X' fX' DX' act' s' S' l' φ := by
  haveI : IsIso α.left := inferInstance
  haveI : Smooth α.left := inferInstance
  obtain ⟨hC, hP, hU⟩ := value_spec (F := F) hτ
  have hrad : (DW.comap α.left).radical = DW' := by
    rw [hD]; exact radical_eq_of_isReduced hW'.isReduced
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, HS⟩ := exists_rp_cast α.left hf hrad S l
  have hl₁ : S₁.IsLabelling l₁ :=
    isLabelling_of_labelOK S₁ (rp_labelOK HS (labelOK_of_isLabelling hl)).1
  have hP₁ := transport_P (F := F) α hf hD 𝔞 HS hP
  have hC' : ClauseI n maxOrder F sB DB f' DW' G ⟨𝔞.I.comap α.left, 𝔞.m⟩ := by
    intro ρ'
    have := hC (transportChart α hf hD ρ')
    rw [IRho_transport α hf hD 𝔞 ρ'] at this
    exact this
  have hUniq : ∀ {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
      {act' : ModObj (TorK k m').X (Over.mk (fX' ≫ sB))} {s' : Fin m' → Γ(X', ⊤)}
      (S' : CobordantSequence sB DB f' DW' m' X' fX' DX' act' s') (l' : Fin m' → Label)
      (hl' : S'.IsLabelling l'), PPred F sB DB f' DW' G ⟨𝔞.I.comap α.left, 𝔞.m⟩ S' l' →
        ∃ φ : X' ⟶ Z₁, EqPay S₁ l₁ S' l' φ := by
    intro m' X' fX' DX' act' s' S' l' hl' hP'
    haveI : IsIso (inv α).left := inferInstance
    haveI h1 : IsModHom G (asIso α).hom := inferInstanceAs (IsModHom G α)
    haveI : IsModHom G (inv α) := inferInstanceAs (IsModHom G (asIso α).inv)
    have hαβ : α.left ≫ (inv α).left = 𝟙 W' := by
      rw [← Over.comp_left]; simp
    have hβα : (inv α).left ≫ α.left = 𝟙 W := by
      rw [← Over.comp_left]; simp
    have hfβ : (inv α).left ≫ f' = f := by
      have h := congrArg (fun g => (inv α).left ≫ g) hf
      simp only [← Category.assoc, hβα, Category.id_comp] at h
      exact h.symm
    have hDβ : DW'.comap (inv α).left = DW := by
      rw [← hD, ← Scheme.IdealSheafData.comap_comp, hβα]
      exact Scheme.IdealSheafData.comap_id DW
    have h𝔞β : (⟨(𝔞.I.comap α.left).comap (inv α).left, 𝔞.m⟩ : MarkedIdeal W) = 𝔞 := by
      rw [← Scheme.IdealSheafData.comap_comp, hβα, Scheme.IdealSheafData.comap_id]
    have hradβ : (DW'.comap (inv α).left).radical = DW := by
      rw [hDβ]; exact radical_eq_of_isReduced hW.isReduced
    obtain ⟨m₂, X₂, fX₂, DX₂, actX₂, t₂, S₂, l₂, h₂, HB⟩ :=
      exists_rp_cast (inv α).left hfβ hradβ S' l'
    have hl₂ : S₂.IsLabelling l₂ :=
      isLabelling_of_labelOK S₂ (rp_labelOK HB (labelOK_of_isLabelling hl')).1
    have hP₂ : PPred F sB DB f DW G 𝔞 S₂ l₂ := by
      have := transport_P (F := F) (inv α) hfβ hDβ ⟨𝔞.I.comap α.left, 𝔞.m⟩ HB hP'
      rw [h𝔞β] at this
      exact this
    obtain ⟨φ₁, hφ₁⟩ := hU S₂ l₂ hl₂ hP₂
    obtain ⟨m₃, X₃, fX₃, DX₃, actX₃, t₃, S₃, l₃, h₃, HA⟩ := exists_rp_cast α.left hf hrad S₂ l₂
    obtain ⟨ψ₁, -, hψ₁, -⟩ := rp_aux α.left HS hφ₁ HA
    have HC := CobordantSequence.IsReducedPullback.comp HB HA
    rw [hαβ] at HC
    obtain ⟨ψ₂, -, hψ₂, -⟩ := rp_aux (𝟙 W') HC (EqPay.refl S' l') (rp_self hl')
    exact ⟨ψ₂ ≫ ψ₁, EqPay.trans S₁ hψ₁ hψ₂⟩
  obtain ⟨Xv, hXv⟩ := value_ex (F := F) hC' (S := S₁) (l := l₁) (hl := hl₁) hP₁
    (fun S' l' hl' hP' => hUniq S' l' hl' hP')
  obtain ⟨m', X', fX', DX', act', s', ⟨⟨S', l'⟩, hl'⟩⟩ := Xv
  obtain ⟨-, hP'v, -⟩ := value_spec (F := F) hXv
  obtain ⟨φ, hφ⟩ := hUniq S' l' hl' hP'v
  exact ⟨m', X', fX', DX', act', s', S', l', hl', hXv, m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, φ,
    HS, hφ⟩

end MMP

end
