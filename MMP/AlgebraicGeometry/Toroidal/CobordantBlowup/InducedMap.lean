module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.VertexPullback
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt

/-!
# The induced morphism of cobordant blow-ups

Let `h : Z ⟶ X` be a morphism of schemes, `K ⊆ 𝒪_X` an ideal sheaf and `d ≥ 1` a natural number.
Let `σ : X' ⟶ X` be the cobordant blow-up of `X` along `J = K^{1/d}` with exceptional coordinate
`s`, and `σ' : Z' ⟶ Z` the cobordant blow-up of `Z` along `J' = (K 𝒪_Z)^{1/d}`, where
`K 𝒪_Z = K.comap h` is the extension of `K` along `h`, with exceptional coordinate `s'`
(`IsCobordantBlowup`). Then there is a unique morphism `h' : Z' ⟶ X'` with `σ ∘ h' = h ∘ σ'` and
`h'^* s = s'`, where `h'^*` denotes pullback of sections. For `e ∈ ℤ` let `J_e` and `J'_e` be the
ideals of sections of weight `e` of `J` and `J'`, and write `A(J) = ⨁_{e ∈ ℤ} J_e s^{-e}` and
`A(J') = ⨁_{e ∈ ℤ} J'_e s^{-e}` for the Rees algebras (`weightedReesAlgebra`). Over affine opens
`U ⊆ X` and `U₁ ⊆ h⁻¹(U)` the morphism `h'` is induced by the graded homomorphism
`φ : A(J)(U) → A(J')(U₁)`, `g s^{-e} ↦ (h^* g) s^{-e}`, with `h^* g` the pullback of `g` along `h`:
in the charts `σ⁻¹(U) → Spec A(J)(U)` and `σ'⁻¹(U₁) → Spec A(J')(U₁)` of the two blow-ups, the
restriction of `h'` is `Spec φ`.

## Main results

* `IsCobordantBlowup.existsUnique_map`: the morphism `h'` exists and is unique, and every morphism
  `h'` with `h' ≫ σ = σ' ≫ h` and `h'^* s = s'` is `Spec φ` in the charts over affine opens `U` and
  `U₁ ⊆ h⁻¹(U)`.

## Implementation notes

* Włodarczyk (arXiv:2007.13846) constructs `h'` assuming `X` and `Z` log smooth and `J` a centre;
  neither assumption is needed, and only `d ≥ 1` is kept. The actions of `𝔾ₘ` on `X'` and `Z'` are
  part of the data of `IsCobordantBlowup` but play no role.
* The local description is stated for every pair of charts `j` of `σ` over `U` and `j'` of `σ'`
  over `U₁` that lie over `U` and `U₁` and pull the generator `s` of the Rees algebra back to the
  exceptional coordinate. Such a chart is determined by these two conditions, the exceptional
  coordinate being a non-zero-divisor, so these are exactly the charts of
  `IsCobordantBlowup.exists_chart`.
* `φ` is the ring map whose underlying map of Laurent polynomials applies `h^*` to the
  coefficients, `AddMonoidAlgebra.mapRingHom ℤ (h.appLE U U₁ _)`; this condition determines it.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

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

private lemma mapRingHom_C_mul_T' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R)
    (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a * T n : R[T;T⁻¹]) = C (f a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]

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

private lemma induced_eq {X X' Z Z' : Scheme.{u}} (h : Z ⟶ X) (σ : X' ⟶ X)
    (σ' : Z' ⟶ Z) (s : Γ(X', ⊤)) (s' : Γ(Z', ⊤))
    (U : X.affineOpens) (U₁ : Z.affineOpens) (hU : U₁.1 ≤ h ⁻¹ᵁ U.1)
    (A : Subalgebra Γ(X, U) Γ(X, U)[T;T⁻¹]) (A₁ : Subalgebra Γ(Z, U₁) Γ(Z, U₁)[T;T⁻¹])
    (φ : A →+* A₁) (hφ : ∀ a : A, (φ a : Γ(Z, U₁)[T;T⁻¹]) =
      AddMonoidAlgebra.mapRingHom ℤ (h.appLE U.1 U₁.1 hU).hom a)
    (j : (σ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)) (j' : (σ' ⁻¹ᵁ U₁.1).toScheme ⟶ Spec (.of A₁))
    (hj : σ ∣_ U.1 ≫ U.2.isoSpec.hom = j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)))
    (hjx : ∃ x : A, (x : Γ(X, U)[T;T⁻¹]) = T 1 ∧
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = (σ ⁻¹ᵁ U.1).ι.appTop s)
    (hj' : σ' ∣_ U₁.1 ≫ U₁.2.isoSpec.hom =
      j' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, U₁) A₁)))
    (hjx' : ∃ x : A₁, (x : Γ(Z, U₁)[T;T⁻¹]) = T 1 ∧
      j'.appTop ((Scheme.ΓSpecIso (.of A₁)).inv x) = (σ' ⁻¹ᵁ U₁.1).ι.appTop s')
    (f : (σ' ⁻¹ᵁ U₁.1).toScheme ⟶ (σ ⁻¹ᵁ U.1).toScheme)
    (hf : f ≫ (σ ⁻¹ᵁ U.1).ι ≫ σ = (σ' ⁻¹ᵁ U₁.1).ι ≫ σ' ≫ h)
    (hfs : f.appTop ((σ ⁻¹ᵁ U.1).ι.appTop s) = (σ' ⁻¹ᵁ U₁.1).ι.appTop s')
    (hreg : (σ' ⁻¹ᵁ U₁.1).ι.appTop s' ∈ nonZeroDivisors Γ((σ' ⁻¹ᵁ U₁.1), ⊤)) :
    f ≫ j = j' ≫ Spec.map (CommRingCat.ofHom φ) := by
  obtain ⟨x, hx, hxs⟩ := hjx
  obtain ⟨x₁, hx₁, hxs₁⟩ := hjx'
  have hφx : φ x = x₁ := Subtype.ext (by rw [hφ, hx, hx₁]; exact mapRingHom_T' _ 1)
  have key := comp_spec_appTop A A₁ φ x x₁ hφx j'
  refine hom_ext_spec_aux A x hx _ _ ?_ ?_ ?_
  · calc (f ≫ j) ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A))
        = f ≫ σ ∣_ U.1 ≫ U.2.isoSpec.hom := by rw [Category.assoc, ← hj]
      _ = σ' ∣_ U₁.1 ≫ U₁.2.isoSpec.hom ≫ Spec.map (h.appLE U.1 U₁.1 hU) :=
          (restrict_comp_isoSpec_iff h σ σ' U U₁ hU f).1 hf
      _ = (j' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, U₁) A₁))) ≫
          Spec.map (h.appLE U.1 U₁.1 hU) := by rw [← hj', Category.assoc]
      _ = (j' ≫ Spec.map (CommRingCat.ofHom φ)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)) := by
        rw [Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
          comm_of_coe (h.appLE U.1 U₁.1 hU) A A₁ φ hφ]
  · rw [key, hxs₁, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hxs, hfs]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hxs, hfs]
    exact hreg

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

private lemma id_appTop_apply {Z : Scheme.{u}} (x : Γ(Z, ⊤)) : (𝟙 Z : Z ⟶ Z).appTop x = x := by
  simp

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
        rw [Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
          comm_of_coe (h.appLE U.1 U₁.1 hU) A A₁ φ hφ]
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

/-- **The induced morphism of cobordant blow-ups.** Let `h : Z ⟶ X`, let `σ : X' ⟶ X` be the
cobordant blow-up of `X` along `K^{1/d}` with exceptional coordinate `s`, and `σ' : Z' ⟶ Z` the
cobordant blow-up of `Z` along `(K.comap h)^{1/d}` with exceptional coordinate `s'`, `d ≥ 1`. Then
there is a unique `h' : Z' ⟶ X'` with `h' ≫ σ = σ' ≫ h` and `h'^* s = s'`. Moreover, for affine
opens `U ⊆ X`, `U₁ ⊆ h⁻¹(U)` and charts `j : σ⁻¹(U) ⟶ Spec A(K^{1/d})(U)`,
`j' : σ'⁻¹(U₁) ⟶ Spec A((K.comap h)^{1/d})(U₁)` over `U`, `U₁` pulling `T` back to `s`, `s'`, the
restriction of `h'` is `Spec φ` for the graded homomorphism `φ : g s^{-e} ↦ (h^* g) s^{-e}`. -/
@[mmp "lem_tzn1_al_smooth_pullback_defined_induced_map"]
public theorem IsCobordantBlowup.existsUnique_map {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)} {h : Z ⟶ X}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hd : 0 < d) (hσ : IsCobordantBlowup pX K d σ s)
    (hσ' : IsCobordantBlowup pZ (K.comap h) d σ' s') :
    (∃! h' : Z' ⟶ X', h' ≫ σ = σ' ≫ h ∧ h'.appTop s = s') ∧
    ∀ h' : Z' ⟶ X', h' ≫ σ = σ' ≫ h → h'.appTop s = s' →
      ∀ (U : X.affineOpens) (U₁ : Z.affineOpens) (hU : U₁.1 ≤ h ⁻¹ᵁ U.1),
        let A := Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])
        let A₁ := Algebra.adjoin Γ(Z, U₁)
          (weightedReesAlgebra (K.comap h) d U₁ : Set Γ(Z, U₁)[T;T⁻¹])
        ∀ (φ : A →+* A₁), (∀ a : A, (φ a : Γ(Z, U₁)[T;T⁻¹]) =
            AddMonoidAlgebra.mapRingHom ℤ (h.appLE U.1 U₁.1 hU).hom a) →
        ∀ (j : (σ ⁻¹ᵁ U).toScheme ⟶ Spec (.of A)) (j' : (σ' ⁻¹ᵁ U₁).toScheme ⟶ Spec (.of A₁)),
          σ ∣_ U ≫ U.2.isoSpec.hom = j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)) →
          (∃ x : A, (x : Γ(X, U)[T;T⁻¹]) = T 1 ∧
            j.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = (σ ⁻¹ᵁ U).ι.appTop s) →
          σ' ∣_ U₁ ≫ U₁.2.isoSpec.hom =
            j' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, U₁) A₁)) →
          (∃ x : A₁, (x : Γ(Z, U₁)[T;T⁻¹]) = T 1 ∧
            j'.appTop ((Scheme.ΓSpecIso (.of A₁)).inv x) = (σ' ⁻¹ᵁ U₁).ι.appTop s') →
          ∀ hle : σ' ⁻¹ᵁ U₁ ≤ h' ⁻¹ᵁ (σ ⁻¹ᵁ U),
            h'.resLE (σ ⁻¹ᵁ U) (σ' ⁻¹ᵁ U₁) hle ≫ j = j' ≫ Spec.map (CommRingCat.ofHom φ) := by
  have uniq : ∀ {Y : Scheme.{u}} (a : Y ⟶ Z') [Flat a] (f₁ f₂ : Y ⟶ X'), f₁ ≫ σ = f₂ ≫ σ →
      f₁.appTop s = a.appTop s' → f₂.appTop s = a.appTop s' → f₁ = f₂ := by
    intro Y a _ f₁ f₂ hσf h1 h2
    refine hσ.hom_ext hσf (h1.trans h2.symm) fun O => ?_
    rw [h1]
    exact hσ'.appLE_mem_nonZeroDivisors a O
  have hnzd : ∀ {Y : Scheme.{u}} (a : Y ⟶ Z') [Flat a], a.appTop s' ∈ nonZeroDivisors Γ(Y, ⊤) := by
    intro Y a _
    have := hσ'.appLE_mem_nonZeroDivisors a ⊤
    rwa [appLE_top_apply] at this
  have hex : ∃ h' : Z' ⟶ X', h' ≫ σ = σ' ≫ h ∧ h'.appTop s = s' := by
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
  refine ⟨?_, ?_⟩
  · obtain ⟨h', h1, h2⟩ := hex
    refine ⟨h', ⟨h1, h2⟩, fun f hf => ?_⟩
    haveI : Flat (𝟙 Z') := inferInstance
    exact uniq (𝟙 Z') f h' (hf.1.trans h1.symm) (by rw [id_appTop_apply]; exact hf.2)
      (by rw [id_appTop_apply]; exact h2)
  · intro h' hh1 hh2 U U₁ hU A A₁ φ hφ j j' hj hjx hj' hjx' hle
    refine induced_eq h σ σ' s s' U U₁ hU A A₁ φ hφ j j' hj hjx hj' hjx'
      (h'.resLE (σ ⁻¹ᵁ U.1) (σ' ⁻¹ᵁ U₁.1) hle) ?_ ?_ (hnzd (σ' ⁻¹ᵁ U₁.1).ι)
    · rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hh1]
    · rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hh2]

end MMP

end
