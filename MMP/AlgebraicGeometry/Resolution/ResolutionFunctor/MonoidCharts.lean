module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.Coaction
public import MMP.AlgebraicGeometry.Toric.MonoidChart
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.Analysis.Convex.RationalCone.ToricMonoidGenerates
public import MMP.RingTheory.MonoidAlgebra.CoactionStableIdeal
public import MMP.AlgebraicGeometry.Toric.MonomialBlowupCharts
public import MMP.AlgebraicGeometry.Resolution.Blowup.FlatBaseChangeCanonicalLift
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence
public import MMP.AlgebraicGeometry.Toric.Torus
public import MMP.AlgebraicGeometry.Resolution.CurveOnSurface.WeakSequenceLengthBound

/-!
# Monoid charts along a torus-stable blow-up sequence

Let `σ ⊆ N_ℝ` be a cone, `X_σ = Spec k[P_σ]` its affine toric variety and
`(X_i, Z_i)_{i ≤ r}` a blow-up sequence starting with `X_σ`, with blow-ups
`π_i : X_{i+1} = Bl_{Z_i} X_i → X_i` and composites `Π_i : X_i → X_σ`. Suppose given morphisms
`a_i : T_N × X_i → X_i` with `a_0 = μ_{P_σ}` the coaction, and, for `i < r`,
`π_i ∘ a_{i+1} = a_i ∘ (id × π_i)` and `a_i⁻¹(Z_i) = T_N × Z_i` as closed subschemes. If every
`X_i` is integral and every centre `Z_i` has nonzero ideal sheaf, then every `X_i` is covered by
the images of monoid charts `(S, ι)` of `Π_i` that are equivariant:
`a_i ∘ (id × ι) = ι ∘ μ_S`.

The proof is by induction on `i`: on an equivariant chart `Spec k[S]` the centre is torus
stable, hence given by a monomial ideal `(χ^a : a ∈ A)`, and the blow-up of `Spec k[S]` along it
is covered by the charts `Spec k[S + ∑_{b ∈ A} ℕ(b - a)]`, which are again equivariant because the
two morphisms agree on a dense open subset of a reduced scheme and `π_i` is separated.

## Main results

* `ClosedBlowupSequence.exists_monoidChart_coaction_comm`: the equivariant monoid charts cover
  every scheme of a torus-stable blow-up sequence starting with `X_σ`.

## Implementation notes

Abramovich and Karu work over `ℂ` with real cones and `M` the dual lattice of `N`; here `k` is
any field, the real numbers are replaced by any linearly ordered field `𝕜`, and the lattice pair
is a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite rank. The torus is
`T_N = Spec k[M]`, the product `T_N × X_i` is the fibre product over `Spec k`, where `X_i` lies
over `Spec k` through `Π_i` and the structure morphism of `X_σ`, and `id × ι`, `id × π_i` are
`CategoryTheory.Limits.pullback.map`. The closed subscheme `a_i⁻¹(Z_i)` is the inverse image
`Scheme.IdealSheafData.comap` along `a_i`, and `T_N × Z_i` that along the second projection.
Of "`X_i` is a variety" only integrality is assumed, and of the nonzero ideal sheaves only
`Z_i ≠ ⊥`.

The statement is made by recursion on the blow-up sequence (`ClosedBlowupSequence.rec`) with a
predicate on pairs `(Π_i, a_i)`: for `i = r` it asserts the covering of `X_r`; for `i < r` it
asserts the covering of `X_i` and, provided `X_i` is integral, `Z_i ≠ ⊥`,
`a_i⁻¹(Z_i) = T_N × Z_i` and `a_{i+1}` is any morphism with `π_i ∘ a_{i+1} = a_i ∘ (id × π_i)`,
the predicate for `(Π_i ∘ π_i, a_{i+1})`. It is evaluated at `(id, μ_{P_σ})`. Thus the
conclusion at stage `i` only uses the hypotheses at the stages `j < i`; in particular it implies
the version of the result in which the hypotheses are made for all stages.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
-/

open TensorProduct AlgebraicGeometry CategoryTheory Limits

public section

namespace MMP.Resolution

universe u

open MMP

/-! ### Ideal sheaves on affine schemes -/

private theorem ideal_map_top_of_affine {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (I : X.IdealSheafData) (f : X ⟶ Y) :
    Scheme.IdealSheafData.equivOfIsAffine (I.map f) =
      (Scheme.IdealSheafData.equivOfIsAffine I).comap (f.appTop).hom := by
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply, Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.ideal_map_of_isAffineHom]
  rfl

private theorem le_iff_equiv {X : Scheme} [IsAffine X] {I J : X.IdealSheafData} :
    I ≤ J ↔ Scheme.IdealSheafData.equivOfIsAffine I ≤ Scheme.IdealSheafData.equivOfIsAffine J :=
  (Scheme.IdealSheafData.equivOfIsAffine (X := X)).toOrderIso.le_iff_le.symm

private theorem equiv_inj {X : Scheme} [IsAffine X] {I J : X.IdealSheafData}
    (h : Scheme.IdealSheafData.equivOfIsAffine I = Scheme.IdealSheafData.equivOfIsAffine J) :
    I = J := le_antisymm (le_iff_equiv.2 h.le) (le_iff_equiv.2 h.ge)

/-- The inverse image of an ideal sheaf along a morphism of affine schemes is the extension of
the ideal. -/
private theorem comap_equivOfIsAffine {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (I : Y.IdealSheafData) (f : X ⟶ Y) :
    Scheme.IdealSheafData.equivOfIsAffine (I.comap f) =
      (Scheme.IdealSheafData.equivOfIsAffine I).map (f.appTop).hom := by
  apply le_antisymm
  · have h1 : I.comap f ≤ (Scheme.IdealSheafData.equivOfIsAffine (X := X)).symm
        ((Scheme.IdealSheafData.equivOfIsAffine I).map (f.appTop).hom) := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, le_iff_equiv, ideal_map_top_of_affine]
      simp
      exact Ideal.le_comap_map
    rw [le_iff_equiv] at h1
    simpa using h1
  · rw [Ideal.map_le_iff_le_comap, ← ideal_map_top_of_affine, ← le_iff_equiv]
    exact Scheme.IdealSheafData.le_map_comap I f

/-- The ideal sheaf on `Spec A` of an ideal `J ⊆ A`. -/
private noncomputable def specIdeal {A : Type u} [CommRing A] (J : Ideal A) :
    (Spec (.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom J)

private theorem equiv_specIdeal {A : Type u} [CommRing A] (J : Ideal A) :
    Scheme.IdealSheafData.equivOfIsAffine (specIdeal J) =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom J := by
  rw [specIdeal, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply]
  simp

private theorem natΓ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (x : A) :
    (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom f))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom x) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (f x) := by
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  have h := congrArg (fun g => g.hom x) this
  exact h.symm

private theorem comap_specIdeal {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (J : Ideal A) :
    (specIdeal J).comap (Spec.map (CommRingCat.ofHom f)) = specIdeal (J.map f) := by
  apply equiv_inj
  rw [comap_equivOfIsAffine, equiv_specIdeal, equiv_specIdeal, Ideal.map_map, Ideal.map_map]
  congr 1
  ext x
  exact natΓ f x

private theorem specIdeal_injective {A : Type u} [CommRing A] :
    Function.Injective (specIdeal (A := A)) := by
  intro J J' h
  have h2 := congrArg Scheme.IdealSheafData.equivOfIsAffine h
  rw [equiv_specIdeal, equiv_specIdeal] at h2
  have e : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
    ((Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv).bijective
  have := congrArg (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) h2
  rwa [Ideal.comap_map_of_bijective _ e, Ideal.comap_map_of_bijective _ e] at this

private theorem exists_eq_specIdeal {A : Type u} [CommRing A]
    (I : (Spec (.of A)).IdealSheafData) : ∃ J : Ideal A, I = specIdeal J := by
  refine ⟨Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
    (Scheme.IdealSheafData.equivOfIsAffine I), ?_⟩
  apply equiv_inj
  rw [equiv_specIdeal, Ideal.map_comap_of_surjective]
  exact ((Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv).surjective

/-- The basic open set of an element of `J` lies off the support of `specIdeal J`. -/
private theorem basicOpen_le_compl_support_specIdeal {A : Type u} [CommRing A] (J : Ideal A)
    {r : A} (hr : r ∈ J) :
    PrimeSpectrum.basicOpen r ≤ (specIdeal J).support.compl := by
  intro x hx hxs
  set I : Ideal Γ(Spec (.of A), ⊤) := Ideal.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom J
  have h0 := Scheme.IdealSheafData.coe_support_ofIdealTop I
  have hxs' : x ∈ (Spec (.of A)).zeroLocus (U := ⊤) (I : Set Γ(Spec (.of A), ⊤)) := by
    rw [← h0]
    exact hxs
  have h2 := (Scheme.mem_zeroLocus_iff (Spec (.of A)) _ (x : Spec (.of A))).1 hxs'
  have := h2 _ (Ideal.mem_map_of_mem _ hr)
  rw [basicOpen_eq_of_affine] at this
  exact this hx

/-! ### Torus-stable ideal sheaves are monomial -/

/-- The comorphism `μ_S^#` of the coaction, characterised by `χ^s ↦ χ^s ⊗ χ^s`. -/
private theorem coaction_eq (k : Type u) [Field k] {M : Type u} [AddCommMonoid M]
    (S : AddSubmonoid M) :
    ∃ μ : supportedSubalgebra k S →ₐ[k] AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S,
      (∀ x, (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
        (supportedSubalgebra k S).val) (μ x) =
          Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (x : AddMonoidAlgebra k M)) ∧
      coaction k S = (pullbackSpecIso k (AddMonoidAlgebra k M) (supportedSubalgebra k S)).hom ≫
        Spec.map (CommRingCat.ofHom μ.toRingHom) := by
  unfold coaction
  simp only []
  refine ⟨_, fun x => ?_, rfl⟩
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  exact AlgEquiv.apply_ofInjective_symm _ _ _

/-- Elements of the extension of `J` along `includeRight` lie in `k[M] ⊗ J`. -/
private theorem mem_range_lTensor_of_mem_map {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {R : Type u} [CommRing R] [Algebra k R] (J : Ideal R)
    {b : AddMonoidAlgebra k M ⊗[k] R}
    (hb : b ∈ J.map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] AddMonoidAlgebra k M ⊗[k] R).toRingHom) :
    b ∈ LinearMap.range
      (LinearMap.lTensor (AddMonoidAlgebra k M) (J.restrictScalars k).subtype) := by
  let L : Ideal (AddMonoidAlgebra k M ⊗[k] R) :=
    { carrier := LinearMap.range
        (LinearMap.lTensor (AddMonoidAlgebra k M) (J.restrictScalars k).subtype)
      add_mem' := fun {x y} hx hy => add_mem hx hy
      zero_mem' := zero_mem _
      smul_mem' := by
        intro b' x hx
        obtain ⟨y, rfl⟩ := hx
        induction b' using TensorProduct.induction_on with
        | zero => simp
        | add b₁ b₂ h₁ h₂ =>
          rw [smul_eq_mul, add_mul]
          exact add_mem (by simpa using h₁) (by simpa using h₂)
        | tmul a c =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y₁ y₂ h₁ h₂ =>
            rw [map_add, smul_eq_mul, mul_add]
            exact add_mem (by simpa using h₁) (by simpa using h₂)
          | tmul a' j =>
            refine ⟨(a * a') ⊗ₜ ⟨c * j.1, J.mul_mem_left c j.2⟩, ?_⟩
            simp [Algebra.TensorProduct.tmul_mul_tmul] }
  have : J.map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] AddMonoidAlgebra k M ⊗[k] R).toRingHom ≤
        L := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    refine ⟨1 ⊗ₜ ⟨t, ht⟩, ?_⟩
    simp
  exact this hb

/-- A coaction-stable ideal sheaf on `Spec k[S]` is generated by finitely many monomials. -/
private theorem exists_finset_of_comap_eq {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (S : AddSubmonoid M) [IsNoetherianRing (supportedSubalgebra k S)]
    (ℐ : (Spec (.of (supportedSubalgebra k S))).IdealSheafData)
    (h : ℐ.comap (coaction k S) = ℐ.comap (pullback.snd _ _)) :
    ∃ A : Finset M, (A : Set M) ⊆ S ∧ ℐ = specIdeal (Ideal.span
      {x : supportedSubalgebra k S |
        ∃ a ∈ A, (x : AddMonoidAlgebra k M) = AddMonoidAlgebra.single a 1}) := by
  obtain ⟨J, rfl⟩ := exists_eq_specIdeal ℐ
  obtain ⟨μ, hμ, hco⟩ := coaction_eq k S
  have hsnd : (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) =
      (pullbackSpecIso k (AddMonoidAlgebra k M) (supportedSubalgebra k S)).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
          supportedSubalgebra k S →ₐ[k]
          AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S).toRingHom) :=
    (pullbackSpecIso_hom_snd _ _ _).symm
  rw [hco, hsnd, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    comap_specIdeal, comap_specIdeal] at h
  have h' := congrArg (fun I => I.comap (pullbackSpecIso k (AddMonoidAlgebra k M)
    (supportedSubalgebra k S)).inv) h
  simp only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
    Scheme.IdealSheafData.comap_id] at h'
  have hJ := specIdeal_injective h'
  obtain ⟨A, hA, hJA⟩ := exists_finset_eq_span_monomials_of_comul_mem S J (by
    intro x hx
    have hmem : μ x ∈ Ideal.map (Algebra.TensorProduct.includeRight :
        supportedSubalgebra k S →ₐ[k]
        AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S).toRingHom J := by
      rw [← hJ]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨y, hy⟩ := mem_range_lTensor_of_mem_map J hmem
    refine ⟨y, ?_⟩
    rw [← hμ x, ← hy]
    have key : ∀ z : AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S,
        Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
          (supportedSubalgebra k S).val z =
        LinearMap.lTensor (AddMonoidAlgebra k M) (supportedSubalgebra k S).val.toLinearMap z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul a b => simp
    rw [key, LinearMap.lTensor_comp_apply])
  exact ⟨A, hA, by rw [hJA]⟩

/-- The monomial `χ^a ∈ k[S]` for `a ∈ A ⊆ S`. -/
private noncomputable def monoElt (k : Type u) [Field k] {M : Type u} [AddCommGroup M]
    (S : AddSubmonoid M) {A : Set M} (hA : A ⊆ S) (a : ↥A) : supportedSubalgebra k S :=
  ⟨AddMonoidAlgebra.single (a : M) 1, by
    change _ ∈ AddMonoidAlgebra.supported k k (S : Set M)
    rw [AddMonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨a, hA a.2, rfl⟩⟩

/-- A coaction-stable ideal sheaf on `Spec k[S]` is generated by the monomials of a finite
subset of `S`. -/
private theorem exists_set_of_comap_eq {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (S : AddSubmonoid M) [IsNoetherianRing (supportedSubalgebra k S)]
    (ℐ : (Spec (.of (supportedSubalgebra k S))).IdealSheafData)
    (h : ℐ.comap (coaction k S) = ℐ.comap (pullback.snd _ _)) :
    ∃ (A : Set M) (hA : A ⊆ S), A.Finite ∧
      ℐ = specIdeal (Ideal.span (Set.range (monoElt k S hA))) := by
  obtain ⟨A, hA, hℐ⟩ := exists_finset_of_comap_eq S ℐ h
  refine ⟨(A : Set M), hA, A.finite_toSet, ?_⟩
  rw [hℐ]
  congr 2
  ext x
  constructor
  · rintro ⟨a, ha, hx⟩
    exact ⟨⟨a, ha⟩, Subtype.ext hx.symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩

/-- A finitely generated monoid has a noetherian monoid algebra. -/
private theorem isNoetherianRing_supportedSubalgebra {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] (S : AddSubmonoid M) (hS : S.FG) :
    IsNoetherianRing (supportedSubalgebra k S) := by
  classical
  haveI : Algebra.FiniteType k (supportedSubalgebra k S) := by
    obtain ⟨G, hG, hGfin⟩ := (AddSubmonoid.fg_iff S).mp hS
    rw [← Subalgebra.fg_iff_finiteType]
    refine ⟨hGfin.toFinset.image (fun m => AddMonoidAlgebra.of' k M m), ?_⟩
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro f hf
      simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hf
      obtain ⟨m, hmG, rfl⟩ := hf
      have hmP : m ∈ S := hG ▸ AddSubmonoid.subset_closure hmG
      rw [AddMonoidAlgebra.of'_apply]
      show _ ∈ AddMonoidAlgebra.supported k k (S : Set M)
      rw [AddMonoidAlgebra.supported_eq_span_single]
      exact Submodule.subset_span ⟨m, hmP, rfl⟩
    · intro f hf
      have hf' : f ∈ AddMonoidAlgebra.supported k k (S : Set M) := hf
      rw [AddMonoidAlgebra.supported_eq_span_single] at hf'
      have hle : Submodule.span k
          ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (S : Set M)) ≤
          (Algebra.adjoin k (↑(hGfin.toFinset.image
            (fun m => AddMonoidAlgebra.of' k M m)) :
              Set (AddMonoidAlgebra k M))).toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        rw [← hG] at hm
        induction hm using AddSubmonoid.closure_induction with
        | mem x hx =>
          refine Algebra.subset_adjoin ?_
          simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
          exact ⟨x, hx, rfl⟩
        | zero =>
          have : (AddMonoidAlgebra.single (0 : M) (1 : k)) = 1 := rfl
          simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, this]
          exact Subalgebra.one_mem _
        | add x y hx hy ihx ihy =>
          have : (AddMonoidAlgebra.single (x + y) (1 : k)) =
              AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
            rw [AddMonoidAlgebra.single_mul_single, mul_one]
          simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule] at ihx ihy ⊢
          rw [this]
          exact Subalgebra.mul_mem _ ihx ihy
      exact hle hf'
  exact Algebra.FiniteType.isNoetherianRing k (supportedSubalgebra k S)

/-! ### The morphism `id × g` -/

section Tmap

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- The structure morphism `T_N = Spec k[M] ⟶ Spec k`. -/
private noncomputable abbrev torusHom : Spec (.of (AddMonoidAlgebra k M)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))

/-- The morphism `id × g : T_N × W ⟶ T_N × Y` for a morphism `g : W ⟶ Y` of schemes over
`Spec k`. -/
private noncomputable def tmap {Y W : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    {sW : W ⟶ Spec (.of k)} (g : W ⟶ Y) (h : g ≫ sY = sW) :
    pullback (torusHom k M) sW ⟶ pullback (torusHom k M) sY :=
  pullback.map _ _ _ _ (𝟙 _) g (𝟙 _) (by simp) (by simp [h])

variable {k M}

@[reassoc]
private theorem tmap_fst {Y W : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)}
    (g : W ⟶ Y) (h : g ≫ sY = sW) : tmap k M g h ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [tmap]

@[reassoc]
private theorem tmap_snd {Y W : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)}
    (g : W ⟶ Y) (h : g ≫ sY = sW) :
    tmap k M g h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := by
  simp [tmap]

private theorem tmap_comp {Y W V : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)}
    {sV : V ⟶ Spec (.of k)} (g : W ⟶ Y) (h : g ≫ sY = sW) (g' : V ⟶ W) (h' : g' ≫ sW = sV) :
    tmap k M g' h' ≫ tmap k M g h = tmap k M (g' ≫ g) (by rw [Category.assoc, h, h']) := by
  apply pullback.hom_ext <;> simp [tmap_fst, tmap_snd, tmap_snd_assoc, tmap_fst_assoc]

private theorem tmap_spec {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R]
    [Algebra k R'] (f : R →ₐ[k] R')
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) =
        Spec.map (CommRingCat.ofHom (algebraMap k R'))) :
    tmap k M (Spec.map (CommRingCat.ofHom f.toRingHom)) h ≫
        (pullbackSpecIso k (AddMonoidAlgebra k M) R).hom =
      (pullbackSpecIso k (AddMonoidAlgebra k M) R').hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M)) f).toRingHom) := by
  rw [← cancel_mono (pullbackSpecIso k (AddMonoidAlgebra k M) R).inv]
  apply pullback.hom_ext
  · simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, pullbackSpecIso_inv_fst,
      tmap_fst]
    rw [← Spec.map_comp, ← pullbackSpecIso_hom_fst]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun x => by simp)
  · simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, pullbackSpecIso_inv_snd,
      tmap_snd_assoc]
    rw [tmap_snd, ← pullbackSpecIso_hom_snd, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2

/-- The inclusion `k[S] ⊆ k[S']` for `S ≤ S'`. -/
private noncomputable def inclAlg {S S' : AddSubmonoid M} (hS : S ≤ S') :
    supportedSubalgebra k S →ₐ[k] supportedSubalgebra k S' :=
  Subalgebra.inclusion (fun _ hx => AddMonoidAlgebra.supported_mono (R := k) (S := k) hS hx)

private theorem inclAlg_comm {S S' : AddSubmonoid M} (hS : S ≤ S') :
    Spec.map (CommRingCat.ofHom (inclAlg (k := k) hS).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S'))) := by
  rw [← Spec.map_comp]
  congr 1

private theorem tensor_map_val_injective (S : AddSubmonoid M) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
      (supportedSubalgebra k S).val) :=
  Module.Flat.lTensor_preserves_injective_linearMap
    (supportedSubalgebra k S).val.toLinearMap Subtype.val_injective

/-- The coaction is compatible with the inclusion of monoids `S ≤ S'`:
`μ_{S'}` followed by `Spec k[S'] ⟶ Spec k[S]` is `id × incl` followed by `μ_S`. -/
private theorem coaction_incl {S S' : AddSubmonoid M} (hS : S ≤ S') :
    coaction k S' ≫ Spec.map (CommRingCat.ofHom (inclAlg (k := k) hS).toRingHom) =
      tmap k M (Spec.map (CommRingCat.ofHom (inclAlg (k := k) hS).toRingHom))
        (inclAlg_comm hS) ≫ coaction k S := by
  obtain ⟨μ, hμ, hco⟩ := coaction_eq k S
  obtain ⟨μ', hμ', hco'⟩ := coaction_eq k S'
  have key : Spec.map (CommRingCat.ofHom μ'.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (inclAlg (k := k) hS).toRingHom) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
        (inclAlg (k := k) hS)).toRingHom) ≫ Spec.map (CommRingCat.ofHom μ.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply tensor_map_val_injective S'
    have hcomp : (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
        (supportedSubalgebra k S').val).comp (Algebra.TensorProduct.map
          (AlgHom.id k (AddMonoidAlgebra k M)) (inclAlg (k := k) hS)) =
        Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
          (supportedSubalgebra k S).val := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
      rfl
    calc _ = Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
          (supportedSubalgebra k S').val (μ' (inclAlg (k := k) hS x)) := rfl
      _ = Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (x : AddMonoidAlgebra k M) :=
          hμ' _
      _ = _ := (hμ x).symm
      _ = _ := by rw [← hcomp]; rfl
  rw [hco, hco', ← Category.assoc (tmap k M _ _), tmap_spec (inclAlg hS) (inclAlg_comm hS)]
  simp only [Category.assoc]
  rw [key]

private theorem tensor_val_comp_incl {S S' : AddSubmonoid M} (hS : S ≤ S') :
    (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
        (supportedSubalgebra k S').val).comp (Algebra.TensorProduct.map
          (AlgHom.id k (AddMonoidAlgebra k M)) (inclAlg (k := k) hS)) =
        Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
          (supportedSubalgebra k S).val := by
  rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  rfl

/-- The comultiplication of a group algebra is injective (counitality). -/
private theorem comul_injective : Function.Injective
    (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M)) := by
  intro x y h
  have key : ∀ z : AddMonoidAlgebra k M,
      TensorProduct.lid k (AddMonoidAlgebra k M)
        (LinearMap.rTensor (AddMonoidAlgebra k M)
          (Coalgebra.counit (R := k) (A := AddMonoidAlgebra k M))
          (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) z)) = z := by
    intro z
    have := Coalgebra.rTensor_counit_comul (R := k) z
    simp only [Bialgebra.comulAlgHom_apply]
    rw [this]
    simp
  have := congrArg (fun w => TensorProduct.lid k (AddMonoidAlgebra k M)
    (LinearMap.rTensor (AddMonoidAlgebra k M)
      (Coalgebra.counit (R := k) (A := AddMonoidAlgebra k M)) w)) h
  simpa [key] using this

/-- The morphism `Spec k[M] ⊗ k[S'] ⟶ Spec k[S]` given by `id × incl` followed by `μ_S` is
induced by an injective ring homomorphism. -/
private theorem exists_phi_spec {S S' : AddSubmonoid M} (hS : S ≤ S') :
    ∃ ψ0 : supportedSubalgebra k S →+* AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S',
      Function.Injective ψ0 ∧
      (pullbackSpecIso k (AddMonoidAlgebra k M) (supportedSubalgebra k S')).inv ≫
        (tmap k M (Spec.map (CommRingCat.ofHom (inclAlg (k := k) hS).toRingHom))
          (inclAlg_comm hS) ≫ coaction k S) = Spec.map (CommRingCat.ofHom ψ0) := by
  obtain ⟨μ, hμ, hco⟩ := coaction_eq k S
  refine ⟨((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
      (inclAlg (k := k) hS)).comp μ).toRingHom, ?_, ?_⟩
  · have h1 : ∀ z : supportedSubalgebra k S,
        (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
          (supportedSubalgebra k S').val)
          (((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
            (inclAlg (k := k) hS)).comp μ).toRingHom z) =
          Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (z : AddMonoidAlgebra k M) := by
      intro z
      show (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
          (supportedSubalgebra k S').val)
            ((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
              (inclAlg (k := k) hS)) (μ z)) = _
      rw [← AlgHom.comp_apply, tensor_val_comp_incl, hμ]
    intro x y hxy
    apply Subtype.ext
    apply comul_injective (k := k) (M := M)
    rw [← h1 x, ← h1 y, hxy]
  · rw [hco, ← Category.assoc (tmap k M _ _), tmap_spec (inclAlg hS) (inclAlg_comm hS)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp]
    rfl

/-- `k[M] ⊗_k k[S]` is a domain when `M` is a free abelian group. -/
private theorem isDomain_tensor_supportedSubalgebra [Module.Free ℤ M] (S : AddSubmonoid M) :
    IsDomain (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S) := by
  haveI : UniqueSums (M × M) := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ (M × M)).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ (M × M)).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k (M × M)) := inferInstance
  let e := AddMonoidAlgebra.tensorAlgEquiv k (M := M) (N := M)
  exact Function.Injective.isDomain
    (e.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
      (supportedSubalgebra k S).val)).toRingHom
    (e.injective.comp (tensor_map_val_injective S))

end Tmap

/-! ### Uniqueness of lifts to a blow-up -/

/-- Two lifts of `h : T ⟶ V` through a blow-up `Bl_I V ⟶ V` agree if `T` is reduced and
`h⁻¹(V ∖ V(I))` is dense in `T`: the blow-up is an isomorphism off the centre and separated. -/
private theorem ext_of_comp_blowUpToBase {V T : Scheme.{u}} [IsLocallyNoetherian V]
    [IsReduced T] (I : V.IdealSheafData) (h : T ⟶ V)
    (hdense : Dense ((h ⁻¹ᵁ I.support.compl : T.Opens) : Set T))
    {h₁ h₂ : T ⟶ blowUp I} (e₁ : h₁ ≫ blowUpToBase I = h) (e₂ : h₂ ≫ blowUpToBase I = h) :
    h₁ = h₂ := by
  have : IsProper (blowUpToBase I) := isProper_blowUpToBase I
  haveI := isIso_blowUpToBase_restrict_compl_support I
  set U : V.Opens := I.support.compl with hU
  set π := blowUpToBase I with hπ
  have hlift : ∀ (g : T ⟶ blowUp I), g ≫ π = h →
      ∃ a : (h ⁻¹ᵁ U).toScheme ⟶ (π ⁻¹ᵁ U).toScheme, a ≫ (π ⁻¹ᵁ U).ι = (h ⁻¹ᵁ U).ι ≫ g := by
    intro g hg
    refine ⟨IsOpenImmersion.lift (π ⁻¹ᵁ U).ι ((h ⁻¹ᵁ U).ι ≫ g) ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨x, rfl⟩
    have hx : h x.1 ∈ U := x.2
    simp only [Scheme.Opens.range_ι]
    show π (g x.1) ∈ U
    rw [← Scheme.Hom.comp_apply, hg]
    exact hx
  obtain ⟨a₁, ha₁⟩ := hlift h₁ e₁
  obtain ⟨a₂, ha₂⟩ := hlift h₂ e₂
  have key : a₁ ≫ (π ∣_ U) = a₂ ≫ (π ∣_ U) := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι]
    rw [reassoc_of% ha₁, reassoc_of% ha₂, e₁, e₂]
  have ha : a₁ = a₂ := (cancel_mono (π ∣_ U)).1 key
  haveI : IsDominant (h ⁻¹ᵁ U).ι := Opens.isDominant_ι hdense
  refine ext_of_isDominant_of_isSeparated π (by rw [e₁, e₂]) (h ⁻¹ᵁ U).ι ?_
  rw [← ha₁, ← ha₂, ha]

/-! ### Equivariance of the chart on the blow-up -/

section Equivariance

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- A morphism `T_N × Spec k[S'] ⟶ Bl_{(J)} Spec k[S]` over the morphism `id × incl` followed by
`μ_S` is the coaction of `S'` followed by the chart, if `J` contains a nonzero element. -/
private theorem eq_coaction_comp_of_comp_eq [Module.Free ℤ M] {S S' : AddSubmonoid M}
    [IsNoetherianRing (supportedSubalgebra k S)] (hS : S ≤ S')
    {ℐ : (Spec (.of (supportedSubalgebra k S))).IdealSheafData}
    (J : Ideal (supportedSubalgebra k S)) (hℐ : ℐ = specIdeal J)
    {r : supportedSubalgebra k S} (hr : r ∈ J) (hr0 : r ≠ 0)
    (ψ : Spec (.of (supportedSubalgebra k S')) ⟶ blowUp ℐ)
    (hψ : ψ ≫ blowUpToBase ℐ =
      Spec.map (CommRingCat.ofHom (inclAlg (k := k) hS).toRingHom))
    (G : pullback (torusHom k M) (Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k S')))) ⟶ blowUp ℐ)
    (hG : G ≫ blowUpToBase ℐ =
      tmap k M (Spec.map (CommRingCat.ofHom (inclAlg (k := k) hS).toRingHom))
        (inclAlg_comm hS) ≫ coaction k S) :
    G = coaction k S' ≫ ψ := by
  subst hℐ
  haveI : IsDomain (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S') :=
    isDomain_tensor_supportedSubalgebra S'
  obtain ⟨ψ0, hinj, hψ0⟩ := exists_phi_spec (k := k) (M := M) hS
  rw [← cancel_epi (pullbackSpecIso k (AddMonoidAlgebra k M) (supportedSubalgebra k S')).inv]
  refine ext_of_comp_blowUpToBase (specIdeal J) (Spec.map (CommRingCat.ofHom ψ0)) ?_ ?_ ?_
  · -- density
    set U : (Spec (.of (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S'))).Opens :=
      Spec.map (CommRingCat.ofHom ψ0) ⁻¹ᵁ PrimeSpectrum.basicOpen r with hU
    have hne : (SetLike.coe U).Nonempty := by
      rw [hU, SpecMap_preimage_basicOpen]
      refine ⟨⟨⊥, inferInstance⟩, ?_⟩
      show ψ0 r ∉ (⊥ : Ideal _)
      simpa using (map_ne_zero_iff ψ0 hinj).2 hr0
    refine Dense.mono ?_ (U.isOpen.dense hne)
    intro x hx
    exact basicOpen_le_compl_support_specIdeal J hr hx
  · rw [Category.assoc, hG, hψ0]
  · simp only [Category.assoc]
    rw [hψ, coaction_incl hS]
    exact hψ0

/-- The blow-up charts of the monomial ideal sheaf generated by `χ^a`, `a ∈ A`. -/
private theorem exists_charts_of_eq [Module.Free ℤ M] (S : AddSubmonoid M)
    (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s') (A : Set M) (hA : A ⊆ S)
    {ℐ : (Spec (.of (supportedSubalgebra k S))).IdealSheafData}
    (hℐ : ℐ = specIdeal (Ideal.span (Set.range (monoElt k S hA)))) :
    ∃ (W : ↥A → (blowUp ℐ).Opens)
      (γ : ∀ a : ↥A, (W a).toScheme ≅ Spec (.of (supportedSubalgebra k
        (S ⊔ AddSubmonoid.closure ((· - (a : M)) '' A))))),
      ⨆ a, W a = ⊤ ∧ ∀ a : ↥A, (γ a).hom ≫ Spec.map (CommRingCat.ofHom
        (inclAlg (k := k) (le_sup_left : S ≤ S ⊔ AddSubmonoid.closure
          ((· - (a : M)) '' A))).toRingHom) = (W a).ι ≫ blowUpToBase ℐ := by
  subst hℐ
  exact exists_opens_iso_spec_supportedSubalgebra_of_blowUp (k := k) S hSM A hA

end Equivariance

/-! ### Charts of the blow-up -/

section Charts

variable {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N]
  {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : Set (𝕜 ⊗[ℤ] N)}

/-- The structure morphism `X_σ ⟶ Spec k`. -/
private noncomputable abbrev sXof (k : Type u) [Field k] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (σ : Set (𝕜 ⊗[ℤ] N)) : affineToricVariety k 𝕜 p σ ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k _))

private theorem chart_ι_sX {Y : Scheme.{u}} {ρ : Y ⟶ affineToricVariety k 𝕜 p σ}
    (c : MonoidChart ρ) :
    c.ι ≫ (ρ ≫ sXof k p σ) = Spec.map (CommRingCat.ofHom
      (algebraMap k (supportedSubalgebra k c.monoid))) := by
  rw [reassoc_of% c.ι_comp, ← Spec.map_comp]
  rfl

/-- The equivariance `a ∘ (id × ι) = ι ∘ μ_S` of a monoid chart. -/
private def ChartEq {Y : Scheme.{u}} (ρ : Y ⟶ affineToricVariety k 𝕜 p σ)
    (a : pullback (torusHom k M) (ρ ≫ sXof k p σ) ⟶ Y) (c : MonoidChart ρ) : Prop :=
  tmap k M c.ι (chart_ι_sX c) ≫ a = coaction k c.monoid ≫ c.ι

private theorem tmap_congr {Y W : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)}
    {g g' : W ⟶ Y} (e : g = g') (h : g ≫ sY = sW) (h' : g' ≫ sY = sW) :
    tmap k M g h = tmap k M g' h' := by
  subst e
  rfl

/-- One step of the induction: an equivariant chart `(S, ι)` of `Π_i` containing `π_i(y')`
gives an equivariant chart of `Π_{i+1} = Π_i ∘ π_i` containing `y'`. -/
private theorem exists_chart_blowUp [Module.Free ℤ M]
    (hPM : ∀ m : M, ∃ s ∈ toricMonoid 𝕜 p σ, ∃ s' ∈ toricMonoid 𝕜 p σ, m = s - s')
    {Y : Scheme.{u}} {ρ : Y ⟶ affineToricVariety k 𝕜 p σ}
    {a : pullback (torusHom k M) (ρ ≫ sXof k p σ) ⟶ Y} {Z : Y.IdealSheafData}
    (hZ : Z.comap a = Z.comap (pullback.snd _ _))
    {a' : pullback (torusHom k M) ((blowUpToBase Z ≫ ρ) ≫ sXof k p σ) ⟶ blowUp Z}
    (ha' : a' ≫ blowUpToBase Z = tmap k M (blowUpToBase Z) (Category.assoc _ _ _).symm ≫ a)
    (c : MonoidChart ρ) (hc : ChartEq ρ a c) (y' : blowUp Z)
    (hy : blowUpToBase Z y' ∈ Set.range c.ι.base) :
    ∃ c' : MonoidChart (blowUpToBase Z ≫ ρ),
      y' ∈ Set.range c'.ι.base ∧ ChartEq (blowUpToBase Z ≫ ρ) a' c' := by
  classical
  haveI := c.isOpenImmersion
  have hNoeth : IsNoetherianRing (supportedSubalgebra k c.monoid) :=
    isNoetherianRing_supportedSubalgebra c.monoid c.fg
  -- the centre is stable under the coaction on the chart
  have hstab : (Z.comap c.ι).comap (coaction k c.monoid) =
      (Z.comap c.ι).comap (pullback.snd _ _) := by
    rw [← Scheme.IdealSheafData.comap_comp]
    unfold ChartEq at hc
    rw [← hc, Scheme.IdealSheafData.comap_comp, hZ, ← Scheme.IdealSheafData.comap_comp,
      tmap_snd, Scheme.IdealSheafData.comap_comp]
  obtain ⟨A, hAS, hAfin, hℐ⟩ := exists_set_of_comap_eq c.monoid (Z.comap c.ι) hstab
  have hSM : ∀ m : M, ∃ s ∈ c.monoid, ∃ s' ∈ c.monoid, m = s - s' := fun m => by
    obtain ⟨s, hs, s', hs', h⟩ := hPM m
    exact ⟨s, c.toricMonoid_le hs, s', c.toricMonoid_le hs', h⟩
  obtain ⟨W, γ, hcov, hγ⟩ := exists_charts_of_eq c.monoid hSM A hAS hℐ
  -- the open immersion `κ : Bl_{ι⁻¹Z} V ⟶ Bl_Z Y` over `ι`
  have hP := isPullback_canonicalLift_blowUpToBase_of_flat Z c.ι
  set κ := canonicalLift c.ι Z with hκ
  haveI : IsOpenImmersion κ := MorphismProperty.of_isPullback hP.flip inferInstance
  obtain ⟨x₀, hx₀⟩ := hy
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := blowUpToBase Z)
    (g := c.ι) y' x₀ hx₀.symm
  set w : blowUp (Z.comap c.ι) := hP.isoPullback.inv z with hw
  have hκfst : hP.isoPullback.inv ≫ κ = pullback.fst _ _ := by
    have h3 := hP.isoPullback_hom_fst
    calc hP.isoPullback.inv ≫ κ
        = hP.isoPullback.inv ≫ hP.isoPullback.hom ≫ pullback.fst _ _ := by rw [h3]
      _ = _ := Iso.inv_hom_id_assoc _ _
  have hκw : κ w = y' := by
    have : κ w = (hP.isoPullback.inv ≫ κ) z := rfl
    rw [this, hκfst]
    exact hz1
  have hwW : w ∈ (⨆ a, W a : (blowUp (Z.comap c.ι)).Opens) := by
    rw [hcov]; trivial
  obtain ⟨a₀, ha₀⟩ := TopologicalSpace.Opens.mem_iSup.1 hwW
  set S := c.monoid with hSdef
  have hSa : S ≤ S ⊔ AddSubmonoid.closure ((· - (a₀ : M)) '' A) := le_sup_left
  set Sa := S ⊔ AddSubmonoid.closure ((· - (a₀ : M)) '' A) with hSadef
  let ψ : Spec (.of (supportedSubalgebra k Sa)) ⟶ blowUp (Z.comap c.ι) :=
    (γ a₀).inv ≫ (W a₀).ι
  have hψ : ψ ≫ blowUpToBase (Z.comap c.ι) =
      Spec.map (CommRingCat.ofHom (inclAlg (k := k) hSa).toRingHom) := by
    rw [Category.assoc, ← hγ a₀, Iso.inv_hom_id_assoc]
  haveI : IsOpenImmersion ψ := inferInstance
  have hfg : Sa.FG := AddSubmonoid.FG.sup c.fg
    ((AddSubmonoid.fg_iff _).2 ⟨_, rfl, hAfin.image _⟩)
  let c' : MonoidChart (blowUpToBase Z ≫ ρ) :=
    { monoid := Sa
      fg := hfg
      toricMonoid_le := c.toricMonoid_le.trans hSa
      ι := ψ ≫ κ
      isOpenImmersion := inferInstance
      ι_comp := by
        have h1 : κ ≫ blowUpToBase Z = blowUpToBase (Z.comap c.ι) ≫ c.ι :=
          canonicalLift_comp_blowUpToBase c.ι Z
        rw [Category.assoc, reassoc_of% h1, reassoc_of% hψ, c.ι_comp, ← Spec.map_comp]
        rfl }
  refine ⟨c', ?_, ?_⟩
  · have hγψ : (γ a₀).hom ≫ ψ = (W a₀).ι := by simp [ψ]
    let w₀ : (W a₀).toScheme := ⟨w, ha₀⟩
    refine ⟨(γ a₀).hom w₀, ?_⟩
    have hψw : ψ ((γ a₀).hom w₀) = w := by
      rw [← Scheme.Hom.comp_apply, hγψ]
      rfl
    show κ (ψ ((γ a₀).hom w₀)) = y'
    rw [hψw]
    exact hκw
  · show tmap k M (ψ ≫ κ) (chart_ι_sX c') ≫ a' = coaction k Sa ≫ ψ ≫ κ
    set β := Spec.map (CommRingCat.ofHom (inclAlg (k := k) hSa).toRingHom) with hβ
    have hψκπ : ψ ≫ κ ≫ blowUpToBase Z = β ≫ c.ι := by
      rw [canonicalLift_comp_blowUpToBase, reassoc_of% hψ]
    have hTm : tmap k M (ψ ≫ κ) (chart_ι_sX c') ≫ tmap k M (blowUpToBase Z)
          (Category.assoc _ _ _).symm =
        tmap k M β (inclAlg_comm hSa) ≫ tmap k M c.ι (chart_ι_sX c) := by
      apply pullback.hom_ext
      · simp only [Category.assoc, tmap_fst, tmap_fst_assoc]
      · simp only [Category.assoc, tmap_snd, tmap_snd_assoc, hψκπ]
    have hc' : tmap k M c.ι (chart_ι_sX c) ≫ a = coaction k S ≫ c.ι := hc
    have cond : (tmap k M (ψ ≫ κ) (chart_ι_sX c') ≫ a') ≫ blowUpToBase Z =
        (tmap k M β (inclAlg_comm hSa) ≫ coaction k S) ≫ c.ι := by
      rw [Category.assoc, ha', ← Category.assoc (tmap k M (ψ ≫ κ) _), hTm, Category.assoc,
        hc', ← Category.assoc]
    let G := hP.lift (tmap k M (ψ ≫ κ) (chart_ι_sX c') ≫ a')
      (tmap k M β (inclAlg_comm hSa) ≫ coaction k S) cond
    have hG1 : G ≫ κ = tmap k M (ψ ≫ κ) (chart_ι_sX c') ≫ a' := hP.lift_fst _ _ _
    have hG2 : G ≫ blowUpToBase (Z.comap c.ι) =
        tmap k M β (inclAlg_comm hSa) ≫ coaction k S := hP.lift_snd _ _ _
    have hr : monoElt k S hAS a₀ ∈ Ideal.span (Set.range (monoElt k S hAS)) :=
      Ideal.subset_span ⟨a₀, rfl⟩
    have hr0 : monoElt k S hAS a₀ ≠ 0 := by
      intro h
      have h1 := congrArg (fun x : supportedSubalgebra k S =>
        (x : AddMonoidAlgebra k M).coeff (a₀ : M)) h
      simp [monoElt] at h1
    have hGeq := eq_coaction_comp_of_comp_eq (k := k) (M := M) hSa _ hℐ hr hr0 ψ hψ G hG2
    rw [← hG1, hGeq, Category.assoc]

private theorem tmap_id {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} (h : 𝟙 Y ≫ sY = sY) :
    tmap k M (𝟙 Y) h = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [tmap_fst, tmap_snd]

/-- The base case: the identity of `X_σ` is covered by the equivariant chart `(P_σ, 𝟙)`. -/
private theorem charts_zero (hfg : (toricMonoid 𝕜 p σ).FG) :
    ∀ y : affineToricVariety k 𝕜 p σ,
      ∃ c : MonoidChart (𝟙 (affineToricVariety k 𝕜 p σ)), y ∈ Set.range c.ι.base ∧
        ChartEq (𝟙 _) (coaction k (toricMonoid 𝕜 p σ)) c := by
  intro y
  let c0 : MonoidChart (𝟙 (affineToricVariety k 𝕜 p σ)) :=
    { monoid := toricMonoid 𝕜 p σ
      fg := hfg
      toricMonoid_le := le_rfl
      ι := 𝟙 _
      isOpenImmersion := inferInstance
      ι_comp := (Category.id_comp _).trans (Spec.map_id _).symm }
  refine ⟨c0, ⟨y, rfl⟩, ?_⟩
  show tmap k M (𝟙 _) _ ≫ coaction k (toricMonoid 𝕜 p σ) =
    coaction k (toricMonoid 𝕜 p σ) ≫ 𝟙 _
  rw [Category.comp_id]
  convert Category.id_comp (coaction k (toricMonoid 𝕜 p σ))
  exact tmap_id _

end Charts

/-- **Monoid charts along a torus-stable blow-up sequence.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a strictly
convex rational polyhedral cone, `X_σ = Spec k[P_σ]` and `(X_i, Z_i)_{i ≤ r}` a blow-up sequence
starting with `X_σ`, with composites `Π_i : X_i → X_σ`. Let `a_i : T_N × X_i → X_i` be morphisms,
`T_N = Spec k[M]` and the product over `Spec k`, with `a_0 = μ_{P_σ}` (`coaction`) and, for
`i < r`, `π_i ∘ a_{i+1} = a_i ∘ (id × π_i)` and `a_i⁻¹(Z_i) = T_N × Z_i`; suppose every `X_i`
with `i < r` is integral and every `Z_i ≠ ⊥`. Then for every `i ≤ r`, every point of `X_i` lies
in the image of a monoid chart `(S, ι)` of `Π_i` (`MonoidChart`) with `a_i ∘ (id × ι) = ι ∘ μ_S`.

Formally, the conclusion is a predicate on `(Π_i, a_i)` defined by recursion on `B`: it asserts
the covering of `X_i` and, when `X_i` is integral, `Z_i ≠ ⊥` and `a_i⁻¹(Z_i) = T_N × Z_i`, the
predicate at `(Π_i ∘ π_i, a_{i+1})` for every `a_{i+1}` with `π_i ∘ a_{i+1} = a_i ∘ (id × π_i)`;
it is evaluated at `Π_0 = 𝟙 X_σ`, `a_0 = μ_{P_σ}`. -/
@[mmp "lem_tsr_res2_br_monoid_charts"]
public theorem ClosedBlowupSequence.exists_monoidChart_coaction_comm {k : Type u} [Field k]
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {M : Type u} {N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (B : ClosedBlowupSequence (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
    let X := affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))
    let tN : Spec (.of (AddMonoidAlgebra k M)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k _))
    let sX : X ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k _))
    let Charts : ∀ {Y : Scheme.{u}} (ρ : Y ⟶ X), (Limits.pullback tN (ρ ≫ sX) ⟶ Y) → Prop :=
      fun {Y} ρ a => ∀ y : Y, ∃ c : MonoidChart ρ, y ∈ Set.range c.ι.base ∧
        pullback.map tN (Spec.map (CommRingCat.ofHom
            (algebraMap k (supportedSubalgebra k c.monoid)))) tN (ρ ≫ sX) (𝟙 _) c.ι (𝟙 _)
            (by simp) (by rw [Category.comp_id, reassoc_of% c.ι_comp, ← Spec.map_comp]; rfl) ≫ a =
          coaction k c.monoid ≫ c.ι
    ClosedBlowupSequence.rec
      (motive := fun Y _ => ∀ ρ : Y ⟶ X, (Limits.pullback tN (ρ ≫ sX) ⟶ Y) → Prop)
      (fun _ ρ a => Charts ρ a)
      (fun {Y} Z _ ih ρ a => Charts ρ a ∧ (IsIntegral Y → Z ≠ ⊥ →
        Z.comap a = Z.comap (pullback.snd _ _) →
        ∀ a' : Limits.pullback tN ((blowUpToBase Z ≫ ρ) ≫ sX) ⟶ blowUp Z,
          a' ≫ blowUpToBase Z = pullback.map _ _ _ _ (𝟙 _) (blowUpToBase Z) (𝟙 _)
            (by simp) (by simp) ≫ a →
          ih (blowUpToBase Z ≫ ρ) a'))
      B (𝟙 X) (coaction k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) := by
  intro X tN sX Charts
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  have hPM : ∀ m : M, ∃ s ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)),
      ∃ s' ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)), m = s - s' := fun m => by
    obtain ⟨a, ha, b, hb, h⟩ := exists_mem_toricMonoid_sub_eq p hσ hσs m
    exact ⟨a, ha, b, hb, h.symm⟩
  let P : ∀ {Y : Scheme.{u}}, ClosedBlowupSequence Y → ∀ ρ : Y ⟶ X,
      (Limits.pullback tN (ρ ≫ sX) ⟶ Y) → Prop := fun {Y} B =>
    ClosedBlowupSequence.rec
      (motive := fun Y _ => ∀ ρ : Y ⟶ X, (Limits.pullback tN (ρ ≫ sX) ⟶ Y) → Prop)
      (fun _ ρ a => Charts ρ a)
      (fun {Y} Z _ ih ρ a => Charts ρ a ∧ (IsIntegral Y → Z ≠ ⊥ →
        Z.comap a = Z.comap (pullback.snd _ _) →
        ∀ a' : Limits.pullback tN ((blowUpToBase Z ≫ ρ) ≫ sX) ⟶ blowUp Z,
          a' ≫ blowUpToBase Z = pullback.map _ _ _ _ (𝟙 _) (blowUpToBase Z) (𝟙 _)
            (by simp) (by simp) ≫ a →
          ih (blowUpToBase Z ≫ ρ) a')) B
  have key : ∀ {Y : Scheme.{u}} (B : ClosedBlowupSequence Y) (ρ : Y ⟶ X)
      (a : Limits.pullback tN (ρ ≫ sX) ⟶ Y), Charts ρ a → P B ρ a := by
    intro Y B
    induction B with
    | nil Y => intro ρ a h; exact h
    | cons Z B ih =>
      intro ρ a h
      refine ⟨h, fun _ _ hZ a' ha' => ih _ a' ?_⟩
      intro y'
      obtain ⟨c, hy, hc⟩ := h (blowUpToBase Z y')
      exact exists_chart_blowUp (σ := (σ : Set (𝕜 ⊗[ℤ] N))) hPM hZ ha' c hc y' hy
  exact key B (𝟙 X) _ (charts_zero (fg_toricMonoid p hσ))

end MMP.Resolution

end
