module
public import MMP.Analysis.Convex.RationalCone.FaceLatticeFunctionals
public import MMP.AlgebraicGeometry.Toric.FaceOpen
public import MMP.AlgebraicGeometry.Toric.OrbitIdealPrime
public import MMP.AlgebraicGeometry.Toroidal.Chart.ImageOpen
public import MMP.AlgebraicGeometry.Toroidal.Chart.FibreEtale

/-!
# The fibre through a general point of a toric divisor

Let `f : X → B` be a morphism and let a toroidal chart of `f` with respect to `(D_X, D_B)` at `x`
be given, with cone `(τ, φ)` and data `(W, p, w, c)`, over an algebraically closed field `k`,
such that `pr_{X_τ}(c(w))` lies on the closed orbit `V(𝔪_τ)`. Let `ρ ∈ τ(1)` be a ray with
primitive generator `v_ρ`, and let `m ∈ M` be a character with `⟨m, v_ρ⟩ = 1` (for instance the
first dual basis vector `e_1^*` of a basis `e_1 = v_ρ, e_2, …, e_n` of `N`). Then there are a
closed point `y` of the affine toric variety `X_ρ` with `χ^m(y) = 0`, a closed point `x' ∈ X`, a
scheme `Ω` of finite type over `k`, a point `ω ∈ Ω` and étale morphisms
`α : Ω → f⁻¹(f(x'))`, `β : Ω → X_φ⁻¹(X_φ(y))` with `α(ω) = x'` and `β(ω) = y`, where
`X_φ : X_ρ → X_{ℝ^k_{≥0}}` is the toric morphism of `φ`.

The point `y` is a closed point of `V(χ^m) ⊆ X_ρ` in the preimage of the open image
`pr_{X_τ}(c(W))`, which contains the generic point of the toric divisor `D_ρ`; the morphisms
`α`, `β` are obtained from the fibres of the chart over a closed point of `W` above `y`, restricted
to the open subscheme `X_ρ ⊆ X_τ`.

## Main results

* `ToroidalChart.exists_etale_fiber_toricMorphism_fiber_of_isRayOf`: for a ray `ρ` of the cone
  of a toroidal chart there are a closed point of `V(χ^m) ⊆ X_ρ` and a closed point of `X` whose
  fibres have a common étale neighbourhood.

## Implementation notes

* The point `y` of `X_ρ = Spec k[P_ρ]` is a prime ideal of `k[P_ρ]`, and `χ^m(y) = 0` says that
  some element of `k[P_ρ]` whose image in `k[M]` is `χ^m = AddMonoidAlgebra.single m 1` lies in
  this prime. The character `m` is any element of `M` with `⟨m, v_ρ⟩ = 1`; such an `m` is the
  first vector of the dual basis of a basis `e_1 = v_ρ, …, e_n` of `N`, and every basis of this
  form gives such an `m`, so this is the same datum as a basis with `e_1 = v_ρ`.
* The primitive generator `v` of `ρ` enters through `ρ = ℝ_{≥0} v`; the condition `⟨m, v⟩ = 1`
  forces `v` to be primitive.
* `X_φ` is the toric morphism `toricMorphism` of `φ` from `X_ρ` to `X_{ℝ^k_{≥0}}`;
  Abramovich–Karu identify `X_{ℝ^k_{≥0}}` with `𝔸^k` by an isomorphism, which does not change the
  fibres. Its defining inclusion `φ_ℝ(ρ) ⊆ ℝ^k_{≥0}` follows from `ρ ⊆ τ`.
* The fibres are Mathlib's `AlgebraicGeometry.Scheme.Hom.fiber`, the image of a point of a fibre
  in the ambient scheme is taken through `AlgebraicGeometry.Scheme.Hom.fiberι`, and "of finite
  type over `k`" is expressed through the structure morphism `Ω → f⁻¹(f(x')) → X → B → Spec k`,
  which is required to be locally of finite type and quasi-compact.
* The standing assumptions of Abramovich–Karu — `(B, D_B)` an snc pair, `X` a normal variety,
  `D_X` reduced and the base point of the chart closed — are not needed and are omitted. The base
  field is an arbitrary algebraically closed field `k` in place of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-! ### Closed points -/

private theorem rayFibre_isSeparated_comp {k : Type u} [Field k] {X U : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsAffine U] (f : U ⟶ X) : IsSeparated (f ≫ s) :=
  haveI : IsAffineHom (f ≫ s) := isAffineHom_of_isAffine _
  IsSeparated.of_isAffineHom _

/-- If `e : Y ⟶ X` has `e ≫ s` an isomorphism, for a morphism `s` to the spectrum of a field,
then the image of `e` is closed in `X`. -/
private theorem rayFibre_isClosed_range_of_isIso_comp {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (e : Y ⟶ X) [IsIso (e ≫ s)] :
    IsClosed (Set.range e) := by
  have hsub : ∀ y₁ y₂ : Y, y₁ = y₂ := by
    intro y₁ y₂
    have h1 : ∀ y, (inv (e ≫ s)) ((e ≫ s) y) = y := fun y => by
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl
    have : (e ≫ s) y₁ = (e ≫ s) y₂ := Subsingleton.elim _ _
    rw [← h1 y₁, ← h1 y₂, this]
  refine closure_subset_iff_isClosed.mp ?_
  intro z hz
  let 𝒰 := X.affineCover
  let i := 𝒰.idx z
  haveI : IsAffine (𝒰.X i) := inferInstance
  obtain ⟨z', hz'⟩ := 𝒰.covers z
  have hopen : IsOpen (Set.range (𝒰.f i)) := (𝒰.f i).isOpenEmbedding.isOpen_range
  obtain ⟨x, hxV, ⟨y, rfl⟩⟩ : (Set.range (𝒰.f i) ∩ Set.range e).Nonempty :=
    mem_closure_iff.mp hz _ hopen ⟨z', hz'⟩
  have hrange : Set.range e ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨y', rfl⟩
    rwa [hsub y' y]
  let e' : Y ⟶ 𝒰.X i := IsOpenImmersion.lift (𝒰.f i) e hrange
  have he' : e' ≫ 𝒰.f i = e := IsOpenImmersion.lift_fac _ _ _
  haveI : IsIso (e' ≫ (𝒰.f i ≫ s)) := by rw [← Category.assoc, he']; infer_instance
  haveI : IsSeparated (𝒰.f i ≫ s) := rayFibre_isSeparated_comp s (𝒰.f i)
  haveI : IsClosedImmersion e' := IsClosedImmersion.of_comp e' (𝒰.f i ≫ s)
  have hcl : IsClosed (Set.range e') := (Scheme.Hom.isClosedEmbedding e').isClosed_range
  have hz2 : z' ∈ closure (Set.range e') := by
    have h := (𝒰.f i).isOpenEmbedding.isInducing.closure_eq_preimage_closure_image (Set.range e')
    rw [h]
    show (𝒰.f i) z' ∈ closure ((𝒰.f i) '' Set.range e')
    rw [hz', ← Set.range_comp]
    have : (𝒰.f i) ∘ e' = e := by
      funext y
      rw [← he']
      rfl
    rwa [this]
  rw [hcl.closure_eq] at hz2
  obtain ⟨y2, hy2⟩ := hz2
  refine ⟨y2, ?_⟩
  rw [← hz', ← hy2, ← he']
  rfl

/-- The image of a point of `W` with residue field `k` is a closed point. -/
private theorem rayFibre_isClosed_singleton {k : Type u} [Field k] {W X : Scheme.{u}}
    (g : W ⟶ X) (s : X ⟶ Spec (.of k)) (t : W ⟶ Spec (.of k)) (hgt : g ≫ s = t) (w : W)
    (hbij : Function.Bijective (t.residueFieldMap w)) :
    IsClosed ({g.base w} : Set X) := by
  have h1 : IsIso (W.fromSpecResidueField w ≫ t) := by
    have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField t w).symm
    have he : IsIso ((Spec (.of k)).fromSpecResidueField (t w)) :=
      Flat.isIso_of_surjective_of_mono _
    have : IsIso (t.residueFieldMap w) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    rw [hcomp]
    infer_instance
  haveI : IsIso ((W.fromSpecResidueField w ≫ g) ≫ s) := by
    rw [Category.assoc, hgt]
    exact h1
  have hr : Set.range (W.fromSpecResidueField w ≫ g) = {g.base w} := by
    show Set.range (g.base ∘ (W.fromSpecResidueField w).base) = _
    rw [Set.range_comp, Scheme.range_fromSpecResidueField, Set.image_singleton]
  rw [← hr]
  exact rayFibre_isClosed_range_of_isIso_comp s (W.fromSpecResidueField w ≫ g)

/-- A nonempty locally closed preimage in a Jacobson space contains a closed point. -/
private theorem rayFibre_exists_closedPoint {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    [JacobsonSpace W] (h : W → Y) (hc : Continuous h) (Z D : Set Y) (hZ : IsClosed Z)
    (hD : IsOpen D) (w₀ : W) (hw₀Z : h w₀ ∈ Z) (hw₀D : h w₀ ∈ D) :
    ∃ w₁ : W, IsClosed ({w₁} : Set W) ∧ h w₁ ∈ Z ∧ h w₁ ∈ D := by
  obtain ⟨w₁, ⟨hw₁Z, hw₁D⟩, hw₁c⟩ := nonempty_inter_closedPoints
    (Z := h ⁻¹' Z ∩ h ⁻¹' D) ⟨w₀, hw₀Z, hw₀D⟩
    ((hZ.preimage hc).isLocallyClosed.inter (hD.preimage hc).isLocallyClosed)
  exact ⟨w₁, mem_closedPoints_iff.mp hw₁c, hw₁Z, hw₁D⟩

/-! ### Restriction of an étale neighbourhood to an open subscheme -/

/-- Let `j : X_ρ ⟶ X_σ` be a quasi-compact open immersion and `β₀ : Ω₀ ⟶ X_σ ×_O V` étale. Then
the preimage of `X_ρ ×_O V` in `Ω₀` is an open subscheme `Ω` of `Ω₀` with an étale morphism to
`X_ρ ×_O V` that sends a point lying over `j y` to a point lying over `y`. -/
private theorem rayFibre_exists_restrict {Xρ Xσ O V Ω₀ : Scheme.{u}} (j : Xρ ⟶ Xσ)
    [IsOpenImmersion j] [QuasiCompact j] (T : Xσ ⟶ O) (z : V ⟶ O) (y : Xρ)
    (β₀ : Ω₀ ⟶ pullback T z) [Etale β₀] (ω₀ : Ω₀)
    (hω₀ : (β₀ ≫ pullback.fst T z).base ω₀ = j.base y) :
    ∃ (Ω : Scheme.{u}) (a : Ω ⟶ Ω₀) (ω : Ω) (β : Ω ⟶ pullback (j ≫ T) z),
      IsOpenImmersion a ∧ QuasiCompact a ∧ Etale β ∧ a.base ω = ω₀ ∧
      (β ≫ pullback.fst (j ≫ T) z).base ω = y := by
  let J : pullback (j ≫ T) z ⟶ pullback T z :=
    pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _) (by simp [pullback.condition])
  have hJfst : J ≫ pullback.fst T z = pullback.fst _ _ ≫ j := by simp [J]
  have hJsnd : J ≫ pullback.snd T z = pullback.snd _ _ := by simp [J]
  have hT : IsPullback (pullback.fst (j ≫ T) z) J j (pullback.fst T z) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd T z) (v₂₂ := T) (h₃₁ := z) ?_ hJfst.symm
      (IsPullback.of_hasPullback T z)
    rw [hJsnd]
    exact IsPullback.of_hasPullback (j ≫ T) z
  haveI : IsOpenImmersion J :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hT inferInstance
  haveI : QuasiCompact J := MorphismProperty.of_isPullback (P := @QuasiCompact) hT inferInstance
  obtain ⟨P, hP1, hP2⟩ := Scheme.Pullback.exists_preimage_pullback (f := j)
    (g := pullback.fst T z) y (β₀.base ω₀) hω₀.symm
  let e := hT.isoPullback
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ↑(pullback (j ≫ T) z),
      (pullback.fst (j ≫ T) z).base a = y ∧ J.base a = β₀.base ω₀ := by
    refine ⟨e.inv.base P, ?_, ?_⟩
    · have h := hT.isoPullback_inv_fst
      rw [← hP1, ← h]
      rfl
    · have h := hT.isoPullback_inv_snd
      rw [← hP2, ← h]
      rfl
  obtain ⟨w', hw'1, hw'2⟩ := Scheme.Pullback.exists_preimage_pullback (f := β₀) (g := J) ω₀ a
    ha2.symm
  exact ⟨pullback β₀ J, pullback.fst β₀ J, w', pullback.snd β₀ J, inferInstance, inferInstance,
    inferInstance, hw'1, by rw [← ha1, ← hw'2]; rfl⟩

/-- A chart morphism over `𝔸^n` is a morphism over the base field. -/
private theorem rayFibre_comp_eq {k : Type u} [Field k] {A D V W : Scheme.{u}}
    (G : A ⟶ D) (z : V ⟶ D) (ϖ : D ⟶ Spec (.of k)) (sA : A ⟶ Spec (.of k))
    (u : V ⟶ Spec (.of k)) (hz : z ≫ ϖ = u)
    (c : W ⟶ pullback G z) (hG : G ≫ ϖ = sA) :
    (c ≫ pullback.fst G z) ≫ sA = (c ≫ pullback.snd G z) ≫ u := by
  have h2 := congrArg (· ≫ ϖ) (pullback.condition (f := G) (g := z))
  simp only [Category.assoc] at h2
  rw [← hG, ← hz]
  simp only [Category.assoc]
  rw [h2]

/-! ### Monoid algebras -/

/-- The character `χ^m ∈ k[P]` of an element `m ∈ P`. -/
private noncomputable def rayFibreChi {k : Type*} [CommRing k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) (m : M) (hm : m ∈ P) : supportedSubalgebra k P :=
  ⟨AddMonoidAlgebra.of' k M m, by
    classical
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)⟩

private theorem rayFibreChi_coe {k : Type*} [CommRing k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) (m : M) (hm : m ∈ P) :
    (rayFibreChi (k := k) P m hm : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m 1 := by
  simp [rayFibreChi, AddMonoidAlgebra.of'_apply]

/-- If `χ^{m + n m'}` lies in a prime ideal of `k[Q]` and `m'` is invertible in `Q`, then so does
`χ^m`. -/
private theorem rayFibre_exists_mem_of_mem {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
    {Q : AddSubmonoid M} (m' p₁ m : M) (n : ℕ) (hm'Q : m' ∈ Q) (hm'Q' : -m' ∈ Q) (hmQ : m ∈ Q)
    (hmp : m + n • m' = p₁) (y : PrimeSpectrum (supportedSubalgebra k Q))
    (hy : ∃ b ∈ y.asIdeal, (b : AddMonoidAlgebra k M) = AddMonoidAlgebra.single p₁ 1) :
    ∃ a ∈ y.asIdeal, (a : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m 1 := by
  classical
  obtain ⟨b, hb, hbe⟩ := hy
  refine ⟨rayFibreChi Q m hmQ, ?_, rayFibreChi_coe _ _ _⟩
  have hunit : IsUnit (rayFibreChi (k := k) Q m' hm'Q) := by
    refine IsUnit.of_mul_eq_one (rayFibreChi (k := k) Q (-m') hm'Q') ?_
    apply Subtype.ext
    show (rayFibreChi (k := k) Q m' hm'Q : AddMonoidAlgebra k M) *
      (rayFibreChi (k := k) Q (-m') hm'Q' : AddMonoidAlgebra k M) = 1
    rw [rayFibreChi_coe, rayFibreChi_coe, AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def]
  have hprod : rayFibreChi (k := k) Q m hmQ * rayFibreChi (k := k) Q m' hm'Q ^ n = b := by
    apply Subtype.ext
    show (rayFibreChi (k := k) Q m hmQ : AddMonoidAlgebra k M) *
      (rayFibreChi (k := k) Q m' hm'Q : AddMonoidAlgebra k M) ^ n = b
    rw [rayFibreChi_coe, rayFibreChi_coe, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, mul_one, hbe, hmp]
  have hpow : rayFibreChi (k := k) Q m' hm'Q ^ n ∉ y.asIdeal := fun h =>
    y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (hunit.pow n))
  exact (y.isPrime.mem_or_mem (hprod ▸ hb)).resolve_right hpow

/-- A monomial of `k[P_σ]` lying in the orbit ideal `𝔭_{σ,F}` of a subset `F ⊆ σ` is nonzero
on some point of `F`. -/
private theorem rayFibre_exists_ne_zero_of_single_mem_orbitIdeal {k : Type*} [Field k]
    {M N : Type*} [AddCommMonoid M] [Module ℤ M] [AddCommMonoid N] [Module ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {σ F : Set (ℝ ⊗[ℤ] N)} (hF : F ⊆ σ) (x : supportedSubalgebra k (toricMonoid ℝ p σ)) (m : M)
    (hx : (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m 1)
    (hmem : x ∈ orbitIdeal k ℝ p σ F) :
    ∃ u ∈ F, pairingBaseChange ℝ p.flip u (1 ⊗ₜ m) ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  let Q : Set M := {m | ∃ u ∈ F, pairingBaseChange ℝ p.flip u (1 ⊗ₜ m) ≠ 0}
  have hP : ∀ a ∈ toricMonoid ℝ p σ, ∀ u ∈ σ, 0 ≤ pairingBaseChange ℝ p.flip u (1 ⊗ₜ[ℤ] a) :=
    fun a ha => (Iff.rfl : a ∈ toricMonoid ℝ p σ ↔ ∀ u ∈ σ,
      0 ≤ pairingBaseChange ℝ p.flip u (1 ⊗ₜ[ℤ] a)).1 ha
  have hQ : ∀ a ∈ Q, ∀ b ∈ toricMonoid ℝ p σ, a ∈ toricMonoid ℝ p σ → a + b ∈ Q := by
    rintro a ⟨u, hu, ha⟩ b hb haP
    refine ⟨u, hu, ?_⟩
    have h1 := hP a haP u (hF hu)
    have h2 := hP b hb u (hF hu)
    rw [TensorProduct.tmul_add, map_add]
    have : 0 < pairingBaseChange ℝ p.flip u (1 ⊗ₜ[ℤ] a) := lt_of_le_of_ne h1 (Ne.symm ha)
    exact (add_pos_of_pos_of_nonneg this h2).ne'
  let J : Ideal (supportedSubalgebra k (toricMonoid ℝ p σ)) :=
    { carrier := {a | ∀ m ∈ (a : AddMonoidAlgebra k M).coeff.support, m ∈ Q}
      zero_mem' := by intro m hm; simp at hm
      add_mem' := by
        intro a b ha hb m hm
        have : m ∈ (a : AddMonoidAlgebra k M).coeff.support ∪
            (b : AddMonoidAlgebra k M).coeff.support := by
          have := Finsupp.support_add hm
          simpa using this
        exact (Finset.mem_union.1 this).elim (ha m) (hb m)
      smul_mem' := by
        intro c a ha m hm
        have hm' : m ∈ ((c : AddMonoidAlgebra k M) * (a : AddMonoidAlgebra k M)).coeff.support :=
          hm
        obtain ⟨i, hi, j, hj, rfl⟩ :=
          Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ hm')
        have hiP : i ∈ toricMonoid ℝ p σ := AddMonoidAlgebra.mem_supported.1 c.2 hi
        have hjP : j ∈ toricMonoid ℝ p σ := AddMonoidAlgebra.mem_supported.1 a.2 hj
        rw [add_comm]
        exact hQ j (ha j hj) i hiP hjP }
  have hle : orbitIdeal k ℝ p σ F ≤ J := by
    refine Ideal.span_le.2 ?_
    rintro a ⟨m', ⟨hm'P, hm'Q⟩, ha⟩ m'' hm''
    rw [← ha, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single] at hm''
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm'')
    exact hm'Q
  obtain ⟨u, hu, h⟩ := hle hmem m (by rw [hx]; simp [AddMonoidAlgebra.coeff_single])
  exact h (hne u hu)

/-! ### Toric morphisms -/

section ToricMorphisms

variable {R N N' : Type*} {M M' : Type} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
  [Module R N']

/-- The toric morphism of a face composed with the toric morphism of `φ` is the toric morphism
of `φ` on the face. -/
private theorem rayFibre_toricMorphism_id_comp (k : Type*) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {τ σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (h1 : Set.MapsTo ((LinearMap.id : N →ₗ[R] N).baseChange A) τ σ)
    (h2 : Set.MapsTo (φ.baseChange A) σ σ') (h3 : Set.MapsTo (φ.baseChange A) τ σ') :
    toricMorphism k A (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl) h1 ≫
      toricMorphism k A (p := p) (p' := p') φ ψ hφψ h2 =
    toricMorphism k A (p := p) (p' := p') φ ψ hφψ h3 := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

/-- A toric morphism commutes with the structure morphisms to `Spec k`. -/
private theorem rayFibre_toricMorphism_comp_algebraMap (k : Type u) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (hσ : Set.MapsTo (φ.baseChange A) σ σ') :
    toricMorphism k A (p := p) (p' := p') φ ψ hφψ hσ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid A p' σ')))) =
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid A p σ)))) := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 1
  have key : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      (F : A →ₐ[k] B), CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom F.toRingHom =
        CommRingCat.ofHom (algebraMap k B) :=
    fun F => CommRingCat.hom_ext (RingHom.ext F.commutes)
  exact key _

/-- An element of `k[P_σ]` lying in the prime of the image `j(y)` of a point `y` under the toric
morphism of the identity, lies in the prime of `y`, as an element of the bigger algebra. -/
private theorem rayFibre_exists_mem_of_mem_base (k : Type u) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {τ σ : Set (A ⊗[R] N)}
    (h : Set.MapsTo ((LinearMap.id : N →ₗ[R] N).baseChange A) τ σ)
    (y : affineToricVariety k A p τ)
    (a : supportedSubalgebra k (toricMonoid A p σ))
    (ha : a ∈ PrimeSpectrum.asIdeal
      ((toricMorphism k A (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl) h).base
        y)) :
    ∃ b ∈ PrimeSpectrum.asIdeal y, (b : AddMonoidAlgebra k M) = a := by
  unfold toricMorphism at ha
  refine ⟨_, ha, ?_⟩
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply]
  ext z
  simp [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_id]

end ToricMorphisms

/-- The fibre version of `rayFibre_exists_restrict`. -/
private theorem rayFibre_exists_restrict_fiber {Xρ Xσ O Ω₀ : Scheme.{u}} (j : Xρ ⟶ Xσ)
    [IsOpenImmersion j] [QuasiCompact j] (T : Xσ ⟶ O) (T' : Xρ ⟶ O) (hT' : j ≫ T = T')
    (y : Xρ) (β₀ : Ω₀ ⟶ T.fiber (T.base (j.base y))) [Etale β₀] (ω₀ : Ω₀)
    (hω₀ : (β₀ ≫ T.fiberι (T.base (j.base y))).base ω₀ = j.base y) :
    ∃ (Ω : Scheme.{u}) (a : Ω ⟶ Ω₀) (ω : Ω) (β : Ω ⟶ T'.fiber (T'.base y)),
      IsOpenImmersion a ∧ QuasiCompact a ∧ Etale β ∧ a.base ω = ω₀ ∧
      (β ≫ T'.fiberι (T'.base y)).base ω = y := by
  subst hT'
  exact @rayFibre_exists_restrict _ _ _ _ _ j _ _ T (O.fromSpecResidueField ((j ≫ T).base y)) y β₀
    ‹Etale β₀› ω₀ hω₀

/-- If `j` is continuous and injective and `{j y}` is closed, then `{y}` is closed. -/
private theorem rayFibre_isClosed_singleton_of_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {j : X → Y} (hj : Continuous j) (hinj : Function.Injective j) {y : X}
    (h : IsClosed ({j y} : Set Y)) : IsClosed ({y} : Set X) := by
  have e : j ⁻¹' {j y} = {y} := by
    ext z
    simp [hinj.eq_iff]
  have := h.preimage hj
  rwa [e] at this

/-- The pairing of `1 ⊗ v` with `1 ⊗ ψ` is `ψ v`. -/
private theorem rayFibre_pairing_tmul_tmul {N : Type*} [AddCommGroup N] (v : N)
    (ψ : Module.Dual ℤ N) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip
      ((1 : ℝ) ⊗ₜ[ℤ] v) ((1 : ℝ) ⊗ₜ[ℤ] ψ) = ((ψ v : ℤ) : ℝ) := by
  simp

set_option maxHeartbeats 2000000 in
/-- The statement for a set `S = σ ∩ m'^⊥` cut out of the cone by a lattice point `m'` of the dual
cone, in place of the ray `ρ`. -/
private theorem rayFibre_core {k : Type u} [Field k] [IsAlgClosed k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X} {x : X}
    (c : ToroidalChart sB DB f DX x) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    ∀ (S : Set (ℝ ⊗[ℤ] c.N)) (hSσ : S ⊆ (c.σ : Set (ℝ ⊗[ℤ] c.N))),
    (c.c ≫ pullback.fst _ _).base c.w ∈
        PrimeSpectrum.zeroLocus
          (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) : Set _) →
      ∀ m' : Module.Dual ℤ c.N,
        m' ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          (c.σ : Set (ℝ ⊗[ℤ] c.N)) →
        S = (c.σ : Set (ℝ ⊗[ℤ] c.N)) ∩
          {u | pairingBaseChange ℝ
            (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N).flip u
            ((1 : ℝ) ⊗ₜ[ℤ] m') = 0} →
      ∀ v : c.N, ((1 : ℝ) ⊗ₜ[ℤ] v) ∈ S →
      ∀ m : Module.Dual ℤ c.N, m v = 1 →
        m ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) S →
        ∃ (y : affineToricVariety k ℝ
            (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) S)
          (x' : X) (Ω : Scheme.{u}) (ω : Ω) (α : Ω ⟶ f.fiber (f.base x'))
          (β : Ω ⟶ (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
            (fun _ _ => rfl) (c.mapsTo.mono_left hSσ)).fiber
              ((toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
                (fun _ _ => rfl) (c.mapsTo.mono_left hSσ)).base y)),
          IsClosed ({y} : Set _) ∧
          (∃ a ∈ PrimeSpectrum.asIdeal y,
            (a : AddMonoidAlgebra k (Module.Dual ℤ c.N)) = AddMonoidAlgebra.single m 1) ∧
          IsClosed ({x'} : Set X) ∧
          LocallyOfFiniteType (α ≫ f.fiberι (f.base x') ≫ f ≫ sB) ∧
          QuasiCompact (α ≫ f.fiberι (f.base x') ≫ f ≫ sB) ∧
          Etale α ∧ Etale β ∧
          (α ≫ f.fiberι (f.base x')).base ω = x' ∧
          (β ≫ Scheme.Hom.fiberι _ _).base ω = y := by
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  classical
  intro S hSσ hw m' hm'P hS v hvS m hmv hmS
  haveI : IsAddTorsionFree (Module.Dual ℤ c.N) := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  haveI := c.etale_c
  haveI hlft : LocallyOfFiniteType (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) :=
    c.isVariety.toLocallyOfFiniteType
  haveI : JacobsonSpace c.W :=
    LocallyOfFiniteType.jacobsonSpace (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB)
  -- the open immersion `j : X_S ⟶ X_σ`
  have hSσ' : Set.MapsTo ((LinearMap.id : c.N →ₗ[ℤ] c.N).baseChange ℝ) S
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) := fun u hu => by
    rw [LinearMap.baseChange_id]
    exact hSσ hu
  let j := toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := LinearMap.id) LinearMap.id LinearMap.id (fun _ _ => rfl) hSσ'
  have hopen : IsOpenImmersion j ∧ Set.range j.base =
      ((PrimeSpectrum.basicOpen (rayFibreChi (k := k) _ m' hm'P) : Set (PrimeSpectrum
        (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          (c.σ : Set (ℝ ⊗[ℤ] c.N))))))) := by
    subst hS
    exact PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
      (k := k) (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      c.isRationalPolyhedral hm'P
  haveI := hopen.1
  haveI : QuasiCompact j := inferInstance
  have hφ : j ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
        (fun _ _ => rfl) c.mapsTo =
      toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
        (fun _ _ => rfl) (c.mapsTo.mono_left hSσ) :=
    rayFibre_toricMorphism_id_comp k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
      (fun _ _ => rfl) hSσ' c.mapsTo (c.mapsTo.mono_left hSσ)
  -- pairing with `1 ⊗ v`
  have hp := rayFibre_pairing_tmul_tmul v
  have hm'v : m' v = 0 := by
    have h1 : ((1 : ℝ) ⊗ₜ[ℤ] v) ∈ (c.σ : Set (ℝ ⊗[ℤ] c.N)) ∩
        {u | pairingBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N).flip u
          ((1 : ℝ) ⊗ₜ[ℤ] m') = 0} := hS ▸ hvS
    have h2 := h1.2
    simp only [Set.mem_setOf_eq] at h2
    rw [hp] at h2
    exact_mod_cast h2
  -- the decomposition `m = p₁ - n m'`
  have hloc : ∀ x, x ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) S ↔
      ∃ q ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)), ∃ k : ℕ, x = q - k • m' := by
    subst hS
    intro x
    exact Set.ext_iff.1 (PointedCone.IsRationalPolyhedral.toricMonoid_inter_ker_eq
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral hm'P) x
  obtain ⟨p₁, hp₁, n, hmn⟩ := (hloc m).1 hmS
  have hmp : m + n • m' = p₁ := by rw [hmn, sub_add_cancel]
  have hp₁v : p₁ v = 1 := by
    rw [← hmp]
    simp [hmv, hm'v]
  -- the generic point of the divisor
  let η : PrimeSpectrum (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)))) :=
    ⟨orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) S,
      isPrime_orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) hSσ⟩
  have hle : orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)) S ≤
      orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    refine Ideal.span_mono (Set.preimage_mono (Set.image_mono ?_))
    rintro m'' ⟨hm, u, hu, h⟩
    exact ⟨hm, u, hSσ hu, h⟩
  obtain ⟨h, hh⟩ : ∃ h : c.W ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)),
      h = c.c ≫ pullback.fst _ _ := ⟨_, rfl⟩
  have hspec : η ⤳ h.base c.w := by
    rw [hh]
    exact (PrimeSpectrum.le_iff_specializes η _).1 (fun a ha => hw (hle ha))
  have hopenh : IsOpen (Set.range h.base) := by
    rw [hh]; exact c.isOpen_range_c_fst
  obtain ⟨w₀, hw₀⟩ : η ∈ Set.range h.base := hspec.mem_open hopenh ⟨c.w, rfl⟩
  have hχ1 : (rayFibreChi (k := k) _ p₁ hp₁) ∈ η.asIdeal := by
    refine Ideal.subset_span ⟨p₁, ⟨hp₁, (1 : ℝ) ⊗ₜ[ℤ] v, hvS, ?_⟩, ?_⟩
    · rw [hp, hp₁v]; simp
    · rw [rayFibreChi_coe, AddMonoidAlgebra.of'_apply]
  have hχ2 : (rayFibreChi (k := k) _ m' hm'P) ∉ η.asIdeal := by
    intro hmem
    obtain ⟨u, hu, hne⟩ := rayFibre_exists_ne_zero_of_single_mem_orbitIdeal
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) hSσ
      (rayFibreChi (k := k) _ m' hm'P) m' (rayFibreChi_coe _ _ _) hmem
    exact hne (hS ▸ hu : u ∈ (c.σ : Set (ℝ ⊗[ℤ] c.N)) ∩
        {u | pairingBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N).flip u
          ((1 : ℝ) ⊗ₜ[ℤ] m') = 0}).2
  -- a closed point of `W` above `V(χ^{p₁}) ∩ D(χ^{m'})`
  obtain ⟨w₁, hw₁c', hw₁Z, hw₁D⟩ := rayFibre_exists_closedPoint h.base h.continuous
    (PrimeSpectrum.zeroLocus {rayFibreChi (k := k) _ p₁ hp₁})
    (SetLike.coe (PrimeSpectrum.basicOpen (rayFibreChi (k := k) _ m' hm'P)))
    (PrimeSpectrum.isClosed_zeroLocus _) (PrimeSpectrum.basicOpen _).isOpen w₀
    (by
      rw [hw₀]
      refine (PrimeSpectrum.mem_zeroLocus _ _).2 (fun a ha => ?_)
      rw [Set.mem_singleton_iff.mp ha]
      exact hχ1)
    (by rw [hw₀]; exact hχ2)
  have hbij := ((closedPoints_of_locallyOfFiniteType_field k).1
    (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) w₁).mp hw₁c'
  -- the images of `w₁` are closed points
  have hx'c : IsClosed ({(c.p ≫ pullback.fst f c.q).base w₁} : Set X) :=
    rayFibre_isClosed_singleton (c.p ≫ pullback.fst f c.q) (f ≫ sB)
      (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB)
      (by rw [Category.assoc, pullback.condition_assoc]) w₁ hbij
  let sσ : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))))))
  have key := rayFibre_comp_eq _ _ (𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k)) sσ
    (c.q ≫ sB) (AffineSpace.homOfVector_over _ _) c.c
    (by
      rw [Category.assoc, AffineSpace.homOfVector_over]
      exact rayFibre_toricMorphism_comp_algebraMap k ℝ (p := LinearMap.id) (p' := LinearMap.id)
        c.φ c.φ.dualMap (fun _ _ => rfl) c.mapsTo)
  have hy'c : IsClosed ({h.base w₁} : Set (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)))) :=
    rayFibre_isClosed_singleton h sσ (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB)
      (by rw [hh, key, c.c_snd, Category.assoc]) w₁ hbij
  -- the point `y` of `X_S`
  obtain ⟨y, hy⟩ : h.base w₁ ∈ Set.range j.base := by
    rw [hopen.2]; exact hw₁D
  have hyc : IsClosed ({y} : Set (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) S)) :=
    rayFibre_isClosed_singleton_of_injective j.continuous j.isOpenEmbedding.injective
      (by rw [hy]; exact hy'c)
  have ha : ∃ a ∈ PrimeSpectrum.asIdeal y,
      (a : AddMonoidAlgebra k (Module.Dual ℤ c.N)) = AddMonoidAlgebra.single m 1 := by
    have hmem : rayFibreChi (k := k) _ p₁ hp₁ ∈ PrimeSpectrum.asIdeal (j.base y) := by
      rw [hy]
      exact (PrimeSpectrum.mem_zeroLocus _ _).1 hw₁Z (Set.mem_singleton _)
    obtain ⟨b, hb, hbe⟩ := rayFibre_exists_mem_of_mem_base k ℝ hSσ' y _ hmem
    exact rayFibre_exists_mem_of_mem m' p₁ m n ((hloc m').2 ⟨m', hm'P, 0, by simp⟩)
      ((hloc (-m')).2 ⟨0, zero_mem _, 1, by simp⟩) hmS hmp y
      ⟨b, hb, by rw [hbe, rayFibreChi_coe]⟩
  -- the common étale neighbourhood
  have hfe := c.exists_etale_fiber_toricMorphism_fiber w₁ hw₁c'
    ((c.p ≫ pullback.fst f c.q).base w₁) rfl
  have hyw : (c.c ≫ pullback.fst _ _).base w₁ = j.base y := by rw [hy, hh]
  obtain ⟨Ω₀, ω₀, α₀, β₀, hlft₀, hqc₀, hα₀, hβ₀, hα₀pt, hβ₀pt⟩ := hfe (j.base y) hyw
  haveI := hβ₀
  obtain ⟨Ω, a, ω, β, ha1, ha2, hβe, haω, hβω⟩ :=
    rayFibre_exists_restrict_fiber j _ _ hφ y β₀ ω₀ hβ₀pt
  haveI := ha1
  haveI := ha2
  haveI := hα₀
  haveI := hlft₀
  haveI := hqc₀
  refine ⟨y, (c.p ≫ pullback.fst f c.q).base w₁, Ω, ω, a ≫ α₀, β, hyc, ha, hx'c, ?_, ?_,
    inferInstance, hβe, ?_, hβω⟩
  · rw [Category.assoc]; infer_instance
  · rw [Category.assoc]; infer_instance
  · show (α₀ ≫ f.fiberι _).base (a.base ω) = _
    rw [haω]; exact hα₀pt

/-- **The fibre through a general point of a toric divisor.** Let `c` be a toroidal chart of
`f : X ⟶ B` with respect to `(D_X, D_B)` over an algebraically closed field `k`, with cone
`(c.σ, c.φ)`, such that `pr_{X_σ}(c.c(c.w))` lies in `V(𝔪_σ)`. Let `ρ` be a ray of `c.σ` with
`ρ = ℝ_{≥0} v`, and let `m` be a character with `⟨m, v⟩ = 1`. Then there are a closed point `y`
of `X_ρ` with `χ^m(y) = 0`, a closed point `x' ∈ X`, a scheme `Ω` of finite type over `k`, a point
`ω ∈ Ω` and étale morphisms `α : Ω ⟶ f⁻¹(f(x'))` and `β : Ω ⟶ X_φ⁻¹(X_φ(y))` with `α(ω) = x'`
and `β(ω) = y`, where `X_φ : X_ρ ⟶ X_{ℝ^k_{≥0}}` is the toric morphism of `c.φ`. -/
@[mmp "lem_tsr_wsc_ray_fibre"]
public theorem ToroidalChart.exists_etale_fiber_toricMorphism_fiber_of_isRayOf {k : Type u}
    [Field k] [IsAlgClosed k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
    {f : X ⟶ B} {DX : Divisor X} {x : X} (c : ToroidalChart sB DB f DX x) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    (c.c ≫ pullback.fst _ _).base c.w ∈
        PrimeSpectrum.zeroLocus
          (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) : Set _) →
      ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N))
        (hρ : PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          ρ c.σ) (v : c.N), ρ = PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ v} →
      ∀ m : Module.Dual ℤ c.N, m v = 1 →
        ∃ (y : affineToricVariety k ℝ
            (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (ρ : Set (ℝ ⊗[ℤ] c.N)))
          (x' : X) (Ω : Scheme.{u}) (ω : Ω) (α : Ω ⟶ f.fiber (f.base x'))
          (β : Ω ⟶ (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
            (fun _ _ => rfl) (c.mapsTo.mono_left (by
              obtain ⟨m, _, hm⟩ := hρ.1
              rw [hm]
              exact Set.inter_subset_left))).fiber
              ((toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
                (fun _ _ => rfl) (c.mapsTo.mono_left (by
                  obtain ⟨m, _, hm⟩ := hρ.1
                  rw [hm]
                  exact Set.inter_subset_left))).base y)),
          IsClosed ({y} : Set _) ∧
          (∃ a ∈ PrimeSpectrum.asIdeal y,
            (a : AddMonoidAlgebra k (Module.Dual ℤ c.N)) = AddMonoidAlgebra.single m 1) ∧
          IsClosed ({x'} : Set X) ∧
          LocallyOfFiniteType (α ≫ f.fiberι (f.base x') ≫ f ≫ sB) ∧
          QuasiCompact (α ≫ f.fiberι (f.base x') ≫ f ≫ sB) ∧
          Etale α ∧ Etale β ∧
          (α ≫ f.fiberι (f.base x')).base ω = x' ∧
          (β ≫ Scheme.Hom.fiberι _ _).base ω = y := by
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  intro hw ρ hρ v hρv m hmv
  obtain ⟨Φ, hΦ, hface⟩ := PointedCone.IsRationalPolyhedral.exists_finset_isExposedFaceOf_eq
    c.isRationalPolyhedral (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
  obtain ⟨m', hm'Φ, hm'⟩ := hface ρ hρ.1
  have hSσ : (ρ : Set (ℝ ⊗[ℤ] c.N)) ⊆ (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    rw [hm']
    exact Set.inter_subset_left
  have hvS : ((1 : ℝ) ⊗ₜ[ℤ] v) ∈ (ρ : Set (ℝ ⊗[ℤ] c.N)) := by
    rw [SetLike.mem_coe, hρv]
    exact Submodule.subset_span rfl
  have hmS : ∀ u ∈ (ρ : Set (ℝ ⊗[ℤ] c.N)),
      0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] m) := by
    intro u hu
    have hu' : u ∈ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) := hu
    rw [hρv] at hu'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu'
    have ht : t • ((1 : ℝ) ⊗ₜ[ℤ] v : ℝ ⊗[ℤ] c.N) = (t : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] v) := rfl
    rw [ht, map_smul, LinearMap.smul_apply,
      rayFibre_pairing_tmul_tmul v m, hmv]
    simpa using t.2
  exact rayFibre_core c (ρ : Set (ℝ ⊗[ℤ] c.N)) hSσ hw m' (hΦ hm'Φ) hm' v hvS m hmv hmS

end MMP
